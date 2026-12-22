module

public import Novikov.LefschetzDuality.Chart

@[expose] public section

noncomputable section

open Set Function Topology Metric OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.LefschetzDuality

universe u v w

set_option maxSynthPendingDepth 3

variable {R : Type v} [CommRing R] {π : Type w} [Group π] {E M : Type u} [TopologicalSpace E]
  [TopologicalSpace M] [MulAction π E] [ContinuousConstSMul π E] {f : C(E, M)}
  {hf : IsQuotientCoveringMap f π} {N q : ℕ} {μ : OrientationFamily M N}

lemma cocycle_cover (hf : IsQuotientCoveringMap f π) {P Q : Set M} (hP : IsOpen P)
    (hQ : IsOpen Q) (hPQ : P ∪ Q = univ) {θ : Chains R E (q + 1) →ₗ[R] MonoidAlgebra R π}
    (hθ : IsEquivariantCochain θ) (hcy : IsCocycle θ)
    (h₁ : ∀ c ∈ supportedIn R (f ⁻¹' P) (q + 1), θ c = 0)
    (h₂ : ∀ c ∈ supportedIn R (f ⁻¹' Q) (q + 1), θ c = 0) :
    ∃ χ : Chains R E q →ₗ[R] MonoidAlgebra R π, IsEquivariantCochain χ ∧
      (∀ c ∈ supportedIn R (f ⁻¹' P) q, χ c = 0) ∧
      (∀ c ∈ supportedIn R (f ⁻¹' Q) q, χ c = 0) ∧ θ = χ.comp (boundary R q) := by
  let D : SplitData R π E :=
    { total := f ⁻¹' (P ∪ Q)
      left := f ⁻¹' P
      right := f ⁻¹' Q
      total_invariant := preimage_invariant hf _
      left_invariant := preimage_invariant hf _
      right_invariant := preimage_invariant hf _
      free := free_of_covering hf
      degree := 0
      fundamental := 0
      fundamental_mem := Submodule.zero_mem _ }
  have hD : D.IsSplit := by
    refine ⟨trivial, fun a _ => map_zero _, fun n x hx hr => ?_⟩
    have hrel : (Excision.smallComplex R (f ⁻¹' P) (f ⁻¹' Q)).projection.f n x ∈
        (Excision.smallComplex R (f ⁻¹' P) (f ⁻¹' Q)).quotientComplex.cycles n := by
      cases n with
      | zero => exact Complex.mem_cycles_zero _ _
      | succ k => exact (Subcomplex.projection_mem_cycles _).mpr hr
    obtain ⟨y, hy, h⟩ := Excision.exists_small_representative (R := R)
      (hP.preimage f.continuous) (hQ.preimage f.continuous) x hx hrel
    exact ⟨y, hy, Submodule.mem_sup_left h⟩
  have hs : ∀ c ∈ D.small (q + 1), θ c = 0 := by
    have h : D.small (q + 1) ≤ LinearMap.ker θ :=
      sup_le (fun c hc => h₁ c hc) (fun c hc => h₂ c hc)
    exact fun c hc => h hc
  refine ⟨θ.comp (D.contraction q), fun g c => ?_, fun c hc => ?_, fun c hc => ?_, ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, D.contraction_translate, hθ]
  · rw [LinearMap.comp_apply, D.contraction_small q (Submodule.mem_sup_left hc), map_zero]
  · rw [LinearMap.comp_apply, D.contraction_small q (Submodule.mem_sup_right hc), map_zero]
  · refine LinearMap.ext fun c => ?_
    have hc' : c ∈ supportedIn R D.total (q + 1) := by
      change c ∈ supportedIn R (f ⁻¹' (P ∪ Q)) (q + 1)
      rw [hPQ, preimage_univ]
      exact mem_supportedIn_univ c
    exact SplitData.vanishing_succ hD hθ hs (fun y _ => DFunLike.congr_fun hcy y)
      (fun h => absurd (show (0 : ℕ) = q + 1 from h) (by omega)) c hc'

omit [MulAction π E] [ContinuousConstSMul π E] in
lemma cochain_zero_cover {P Q : Set M} (hPQ : P ∪ Q = univ)
    {θ : Chains R E 0 →ₗ[R] MonoidAlgebra R π}
    (h₁ : ∀ c ∈ supportedIn R (f ⁻¹' P) 0, θ c = 0)
    (h₂ : ∀ c ∈ supportedIn R (f ⁻¹' Q) 0, θ c = 0) : θ = 0 := by
  refine hom_ext fun σ => ?_
  rw [LinearMap.zero_apply]
  have hσ : ∀ t : Simplex 0, t = vertex 0 := fun t => by
    obtain ⟨s, hs⟩ : ∃ s, s = t := ⟨t, rfl⟩
    refine Subtype.ext (funext fun i => ?_)
    have h := t.2.2
    have h' := (vertex (n := 0) 0).2.2
    rw [Fin.sum_univ_one] at h h'
    rw [Fin.fin_one_eq_zero i, h, h']
  have : f (σ (vertex 0)) ∈ P ∪ Q := hPQ ▸ mem_univ _
  rcases this with h | h
  · refine h₁ _ (generator_mem_supported fun t => ?_)
    rw [hσ t]
    exact h
  · refine h₂ _ (generator_mem_supported fun t => ?_)
    rw [hσ t]
    exact h

variable (R) in
def sheetSum (s : C(Fin N → ℝ, E)) (q : ℕ) :
    (π →₀ Chains R (Fin N → ℝ) q) →ₗ[R] Chains R E q :=
  Finsupp.lsum R fun g => push R ((translate π g).comp s) q

open Classical in
def sheetPart (s : C(Fin N → ℝ, E)) (g : π) (q : ℕ) :
    Chains R E q →ₗ[R] Chains R (Fin N → ℝ) q :=
  linearExtend fun σ =>
    if h : ∃ τ : SingularSimplex (Fin N → ℝ) q, σ = ((translate π g).comp s).comp τ then
      generator h.choose else 0

structure Sheet (hf : IsQuotientCoveringMap f π) (V : Set M) (e : (Fin N → ℝ) ≃ₜ V) where
  lift : C(Fin N → ℝ, E)
  lift_spec : ∀ x, f (lift x) = (e x).1

variable {V : Set M} {e : (Fin N → ℝ) ≃ₜ V}

omit [ContinuousConstSMul π E] in
lemma exists_sheet (hf : IsQuotientCoveringMap f π) (V : Set M) (e : (Fin N → ℝ) ≃ₜ V) :
    Nonempty (Sheet hf V e) := by
  let j : C(Fin N → ℝ, M) := ⟨fun x => (e x).1, continuous_subtype_val.comp e.continuous⟩
  obtain ⟨x₀, hx₀⟩ := hf.surjective (j 0)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hf.isCoveringMap.existsUnique_continuousMap_lifts j 0 x₀ hx₀
  exact ⟨⟨F, fun x => congrFun hF x⟩⟩

variable (S : Sheet hf V e)

include S in
lemma Sheet.inj {g g' : π} {τ τ' : SingularSimplex (Fin N → ℝ) q}
    (h : ((translate π g).comp S.lift).comp τ = ((translate π g').comp S.lift).comp τ') :
    g = g' ∧ τ = τ' := by
  have hτ : τ = τ' := by
    refine ContinuousMap.ext fun t => e.injective (Subtype.ext ?_)
    have h1 := congrArg f (DFunLike.congr_fun h t)
    change f (g • S.lift (τ t)) = f (g' • S.lift (τ' t)) at h1
    rwa [map_smul_eq hf, map_smul_eq hf, S.lift_spec, S.lift_spec] at h1
  subst hτ
  refine ⟨?_, rfl⟩
  have h1 := DFunLike.congr_fun h (vertex 0)
  change g • S.lift (τ (vertex 0)) = g' • S.lift (τ (vertex 0)) at h1
  have h2 := free_of_covering hf (g'⁻¹ * g) (S.lift (τ (vertex 0)))
    (by rw [mul_smul, h1, inv_smul_smul])
  exact (inv_mul_eq_one.mp h2).symm

include S in
open Classical in
lemma sheetPart_push (g g' : π) (c : Chains R (Fin N → ℝ) q) :
    sheetPart S.lift g q (push R ((translate π g').comp S.lift) q c) =
      if g' = g then c else 0 := by
  induction c using Chains.induction with
  | z => simp
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy]
    split_ifs
    exacts [rfl, add_zero 0]
  | unit τ a =>
    rw [map_smul, map_smul, push_generator]
    unfold sheetPart
    rw [linearExtend_generator]
    split_ifs with h hg hg
    · congr 2
      exact (S.inj h.choose_spec).2.symm
    · exact absurd (S.inj h.choose_spec).1 hg
    · exact absurd ⟨τ, by rw [hg]⟩ h
    · rw [smul_zero]

include S in
lemma sheetPart_sum (g : π) (y : π →₀ Chains R (Fin N → ℝ) q) :
    sheetPart S.lift g q (sheetSum R S.lift q y) = y g := by
  classical
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, Finsupp.add_apply]
  | single h c =>
    unfold sheetSum
    rw [Finsupp.lsum_single, sheetPart_push S, Finsupp.single_apply]

lemma sheetSum_single (g : π) (c : Chains R (Fin N → ℝ) q) :
    sheetSum R S.lift q (Finsupp.single g c) = push R ((translate π g).comp S.lift) q c := by
  unfold sheetSum
  rw [Finsupp.lsum_single]

lemma sheetSum_boundary (y : π →₀ Chains R (Fin N → ℝ) (q + 1)) :
    boundary R q (sheetSum R S.lift (q + 1) y) =
      sheetSum R S.lift q (y.mapRange (boundary R q) (map_zero _)) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb, ← map_add, Finsupp.mapRange_add fun x y => map_add _ x y]
  | single g c => rw [Finsupp.mapRange_single, sheetSum_single, sheetSum_single, push_boundary]

include S in
lemma sheetSum_supported {W : Set M} {y : π →₀ Chains R (Fin N → ℝ) q}
    (hy : ∀ g, y g ∈ supportedIn R ((fun x => (e x).1) ⁻¹' W) q) :
    sheetSum R S.lift q y ∈ supportedIn R (f ⁻¹' W) q := by
  unfold sheetSum
  rw [Finsupp.lsum_apply]
  refine Submodule.sum_mem _ fun g _ => push_supportedIn R _ (fun x hx => ?_) q (hy g)
  change f (g • S.lift x) ∈ W
  rw [map_smul_eq hf, S.lift_spec]
  exact hx

include S in
lemma exists_sheetSum {W : Set M} (hW : W ⊆ V) (c : Chains R E q)
    (hc : c ∈ supportedIn R (f ⁻¹' W) q) :
    ∃ y : π →₀ Chains R (Fin N → ℝ) q,
      (∀ g, y g ∈ supportedIn R ((fun x => (e x).1) ⁻¹' W) q) ∧ sheetSum R S.lift q y = c := by
  classical
  let Y : Submodule R (π →₀ Chains R (Fin N → ℝ) q) :=
    { carrier := {y | ∀ g, y g ∈ supportedIn R ((fun x => (e x).1) ⁻¹' W) q}
      add_mem' := fun ha hb g => by
        rw [Finsupp.add_apply]
        exact add_mem (ha g) (hb g)
      zero_mem' := fun g => Submodule.zero_mem _
      smul_mem' := fun r _ ha g => by
        rw [Finsupp.smul_apply]
        exact Submodule.smul_mem _ _ (ha g) }
  have key : supportedIn R (f ⁻¹' W) q ≤ Y.map (sheetSum R S.lift q) := by
    refine supported_le fun σ hσ => ?_
    let τ : SingularSimplex (Fin N → ℝ) q :=
      ⟨fun t => e.symm ⟨f (σ t), hW (hσ t)⟩, e.symm.continuous.comp
        (Continuous.subtype_mk (f.continuous.comp σ.continuous) _)⟩
    have h : f.comp σ = f.comp (S.lift.comp τ) := by
      refine ContinuousMap.ext fun t => ?_
      change f (σ t) = f (S.lift (e.symm ⟨f (σ t), hW (hσ t)⟩))
      rw [S.lift_spec, e.apply_symm_apply]
    obtain ⟨g, hg⟩ := comp_eq_iff_translate hf h
    refine ⟨Finsupp.single g (generator τ), fun g' => ?_, ?_⟩
    · rw [Finsupp.single_apply]
      split_ifs
      · refine generator_mem_supported fun t => ?_
        change (e (e.symm ⟨f (σ t), hW (hσ t)⟩)).1 ∈ W
        rw [e.apply_symm_apply]
        exact hσ t
      · exact Submodule.zero_mem _
    · rw [sheetSum_single, push_generator, hg]
      rfl
  obtain ⟨y, hy, e'⟩ := key hc
  exact ⟨y, hy, e'⟩

include S in
lemma sheetPart_supported {W : Set M} (hW : W ⊆ V) (g : π) {c : Chains R E q}
    (hc : c ∈ supportedIn R (f ⁻¹' W) q) :
    sheetPart S.lift g q c ∈ supportedIn R ((fun x => (e x).1) ⁻¹' W) q := by
  obtain ⟨y, hy, rfl⟩ := exists_sheetSum S hW c hc
  rw [sheetPart_sum S]
  exact hy g

include S in
open Classical in
lemma sheetPart_deck (a : MonoidAlgebra R π) (g : π) (c : Chains R (Fin N → ℝ) q) :
    sheetPart S.lift g q (deckSum R π q a (push R S.lift q c)) = a.coeff g⁻¹ • c := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    have e1 : (a + b).coeff g⁻¹ = a.coeff g⁻¹ + b.coeff g⁻¹ := rfl
    rw [map_add, LinearMap.add_apply, map_add, ha, hb, e1, add_smul]
  | single h r =>
    rw [deckSum_single, push_comp, map_smul, sheetPart_push S, MonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (show h = g⁻¹ by rw [← h1, inv_inv]) h2
    · exact absurd (show h⁻¹ = g by rw [h2, inv_inv]) h1
    · rw [smul_zero, zero_smul]

end Novikov.LefschetzDuality
