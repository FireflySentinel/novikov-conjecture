module

public import Novikov.WallSurgery.Even.ChainLift
public import Novikov.WallSurgery.Even.Duality

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori

open _root_.Set Function Metric Filter Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.LefschetzDuality
open _root_.Novikov.WallSurgery.Even (UniversalCover IsPoincarePair twistRelations twistedCap
  twistedDeckSum IsTwistedCycle chainLift push_chainLift chainLift_supportedIn intCast_int)

theorem exists_augmented_cocycle {π : Type} [Group π] {Y : Type*} [TopologicalSpace Y]
    {U : UniversalCover π Y} {A : Set Y} {N : ℕ} {z : Chains ℤ U.space (N + 1)}
    (hz : IsPoincarePair (1 : π →* ℤˣ) U A N z) :
    ∃ ψ : Chains ℤ Y (N + 1) →ₗ[ℤ] ℤ,
      (∀ r ∈ supportedIn ℤ A (N + 1), ψ r = 0) ∧
      (∀ b, ψ (boundary ℤ (N + 1) b) = 0) ∧ ψ (push ℤ U.proj (N + 1) z) = 1 := by
  have hp := U.isQuotientCoveringMap
  let augm : MonoidAlgebra ℤ π →ₗ[ℤ] ℤ :=
    (Finsupp.linearCombination ℤ fun _ : π => (1 : ℤ)).comp
      (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap
  have augm_single : ∀ (g : π) (r : ℤ), augm (MonoidAlgebra.single g r) = r := fun g r => by
    change Finsupp.linearCombination ℤ (fun _ : π => (1 : ℤ)) (Finsupp.single g r) = r
    rw [Finsupp.linearCombination_single, smul_eq_mul, mul_one]
  have augm_mul : ∀ (g : π) (a : MonoidAlgebra ℤ π),
      augm (MonoidAlgebra.single g 1 * a) = augm a := by
    intro g a
    induction a using MonoidAlgebra.induction_linear with
    | zero => rw [mul_zero]
    | add a b ha hb => rw [mul_add, map_add, map_add, ha, hb]
    | single h r => rw [MonoidAlgebra.single_mul_single, one_mul, augm_single, augm_single]
  let aug0 : Chains ℤ U.space 0 →ₗ[ℤ] ℤ := linearExtend fun _ => (1 : ℤ)
  have aug0_gen : ∀ σ : C(Simplex 0, U.space), aug0 (generator σ) = 1 := fun σ =>
    linearExtend_generator _ _
  have aug0_boundary : ∀ b : Chains ℤ U.space 1, aug0 (boundary ℤ 0 b) = 0 := by
    intro b
    refine DFunLike.congr_fun (show aug0.comp (boundary ℤ 0) = 0 from hom_ext fun σ => ?_) b
    rw [LinearMap.comp_apply, boundary_generator, Fin.sum_univ_two, map_add, map_zsmul,
      map_zsmul, aug0_gen, aug0_gen, LinearMap.zero_apply]
    simp
  have aug0_push : ∀ (g : π) (c : Chains ℤ U.space 0),
      aug0 (push ℤ (translate π g) 0 c) = aug0 c := by
    intro g c
    refine DFunLike.congr_fun (show aug0.comp (push ℤ (translate π g) 0) = aug0 from
      hom_ext fun σ => ?_) c
    rw [LinearMap.comp_apply, push_generator, aug0_gen, aug0_gen]
  have aug0_deck : ∀ (a : MonoidAlgebra ℤ π) (σ : C(Simplex 0, U.space)),
      aug0 (twistedDeckSum (1 : π →* ℤˣ) 0 a (generator σ)) = augm a := by
    intro a σ
    induction a using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero, LinearMap.zero_apply, map_zero, map_zero]
    | add a b ha hb => rw [map_add, LinearMap.add_apply, map_add, map_add, ha, hb]
    | single g r =>
      have e : twistedDeckSum (1 : π →* ℤˣ) 0 (MonoidAlgebra.single g r)
          (generator (R := ℤ) σ) = r • push ℤ (translate π g⁻¹) 0 (generator σ) := by
        change (Finsupp.linearCombination ℤ fun g : π =>
          (((1 : π →* ℤˣ) g : ℤˣ) : ℤ) • push ℤ (translate (E := U.space) π g⁻¹) 0)
            (Finsupp.single g r) (generator σ) = _
        rw [Finsupp.linearCombination_single, MonoidHom.one_apply, Units.val_one, one_smul,
          LinearMap.smul_apply]
      rw [e, map_zsmul, aug0_push, aug0_gen, augm_single, smul_eq_mul, mul_one]
  let u0 : U.space := Classical.arbitrary U.space
  have hu0 : generator (R := ℤ) (ContinuousMap.const (Simplex 0) u0) ∈
      (singularComplex ℤ U.space).cycles 0 := Complex.mem_cycles_zero _ _
  set v := (singularComplex ℤ U.space).cycleClass _ hu0 with hv
  obtain ⟨D, hD⟩ := hz.relative 0 (N + 1) (Nat.zero_add _)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : equivariantCocycles ℤ π (U.proj ⁻¹' A) (N + 1),
      equivariantClass ℤ π ψ = D.symm v := Submodule.mkQ_surjective _ (D.symm v)
  obtain ⟨hc, hDψ⟩ := hD ψ
  rw [hψ, D.apply_symm_apply] at hDψ
  set w := twistedCap (1 : π →* ℤˣ) 0 (N + 1) (N + 1) (Nat.zero_add _) ψ.1 z with hw
  have hdiff : w - generator (ContinuousMap.const (Simplex 0) u0) ∈
      (singularComplex ℤ U.space).cycles 0 := Complex.mem_cycles_zero _ _
  have hzero : (singularComplex ℤ U.space).cycleClass _ hdiff = 0 := by
    have h1 : (singularComplex ℤ U.space).cycleClass _ hdiff =
        (singularComplex ℤ U.space).cycleClass _ hc - v := by
      rw [hv]
      change (singularComplex ℤ U.space).quotientMap 0 ⟨_, hdiff⟩ =
        (singularComplex ℤ U.space).quotientMap 0 ⟨_, hc⟩ -
          (singularComplex ℤ U.space).quotientMap 0 ⟨_, hu0⟩
      rw [← map_sub]
      rfl
    rw [h1, ← hDψ, sub_self]
  obtain ⟨b, hb⟩ : w - generator (ContinuousMap.const (Simplex 0) u0) ∈
      LinearMap.range (boundary ℤ 0 (X := U.space)) := (Complex.cycleClass_eq_zero_iff _ _).1 hzero
  have haw : aug0 w = 1 := by
    have h1 := aug0_boundary b
    rw [hb, map_sub, aug0_gen] at h1
    omega
  have haug : aug0 w = augm (ψ.1 z) := by
    refine DFunLike.congr_fun (show aug0.comp (twistedCap (1 : π →* ℤˣ) 0 (N + 1) (N + 1)
      (Nat.zero_add _) ψ.1) = augm.comp ψ.1 from hom_ext fun σ => ?_) z
    have e : σ.comp (LefschetzDuality.backFace (N + 1) (N + 1) le_rfl) = σ := by
      refine ContinuousMap.ext fun a => congrArg σ ?_
      have h1 : (fun i : Fin (N + 1 + 1) => (⟨N + 1 - (N + 1) + i.val, by omega⟩ :
          Fin (N + 1 + 1))) = id := funext fun i => Fin.ext (by simp)
      change OAI.Analysis.FunctionSimplex.stdSimplex.map _ a = a
      rw [h1]
      exact OAI.Analysis.FunctionSimplex.stdSimplex.map_id_apply a
    rw [LinearMap.comp_apply, LinearMap.comp_apply, twistedCap, linearExtend_generator,
      aug0_deck, e]
  let ψ0 : Chains ℤ Y (N + 1) →ₗ[ℤ] ℤ := augm.comp (ψ.1.comp (chainLift hp (N + 1)))
  have hψ0 : ∀ c : Chains ℤ U.space (N + 1), ψ0 (push ℤ U.proj (N + 1) c) = augm (ψ.1 c) := by
    intro c
    refine DFunLike.congr_fun (show ψ0.comp (push ℤ U.proj (N + 1)) = augm.comp ψ.1 from
      hom_ext fun τ => ?_) c
    change augm (ψ.1 (chainLift hp (N + 1) (push ℤ U.proj (N + 1) (generator τ)))) =
      augm (ψ.1 (generator τ))
    rw [push_generator, chainLift, linearExtend_generator]
    obtain ⟨g, hg⟩ := comp_eq_iff_translate (τ := τ)
      (τ' := (exists_lift_simplex hp (U.proj.comp τ)).choose) hp
      (exists_lift_simplex hp (U.proj.comp τ)).choose_spec.symm
    conv_rhs => rw [hg, ← push_generator ℤ, ψ.2.1.1, augm_mul]
  refine ⟨ψ0, fun r hr => ?_, fun b => ?_, ?_⟩
  · change augm (ψ.1 (chainLift hp (N + 1) r)) = 0
    rw [ψ.2.1.2 _ (chainLift_supportedIn hp hr), map_zero]
  · have e : boundary ℤ (N + 1) b =
        push ℤ U.proj (N + 1) (boundary ℤ (N + 1) (chainLift hp (N + 2) b)) := by
      rw [push_boundary, push_chainLift]
    have h1 : ψ.1 (boundary ℤ (N + 1) (chainLift hp (N + 2) b)) = 0 :=
      DFunLike.congr_fun ψ.2.2 (chainLift hp (N + 2) b)
    rw [e, hψ0, h1, map_zero]
  · rw [hψ0, ← haug, haw]

end Novikov.WallSurgery.Tori
