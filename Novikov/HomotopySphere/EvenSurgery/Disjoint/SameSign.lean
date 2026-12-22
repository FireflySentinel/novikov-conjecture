module

public import Novikov.PositiveDeterminantPath
public import Novikov.HomotopySphere.EvenSurgery.Disjoint.FrameSign

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Module unitInterval
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (HandleSphere)
open SmoothCobordism.Whitney SmoothCobordism.Slide SmoothCobordism.Slide.Inverse

universe u

variable (q : ℕ)

local notation "𝔼" => EuclideanSpace ℝ (Fin (q + 2))

local notation "ℙ" => Fin (q + 2) → ℝ

variable {EV V : Type*} [NormedAddCommGroup EV] [NormedSpace ℝ EV] [FiniteDimensional ℝ EV]
  [TopologicalSpace V] [ChartedSpace EV V] [IsManifold 𝓘(ℝ, EV) ∞ V]
  (e : (EuclideanSpace ℝ (Fin (q + 2)) × EuclideanSpace ℝ (Fin (q + 2))) ≃L[ℝ] EV)
  {Y : Type u} [TopologicalSpace Y] {ι : C(V, Y)} {f : HandleSphere (q + 3) → V}

theorem eq_of_frameSign_eq (hι : IsOpenEmbedding ι)
    (hf : IsSmoothSheet (EuclideanSpace ℝ (Fin (q + 2))) EV f) (y : HandleSphere (q + 3))
    (A A' : 𝔼 →L[ℝ] EV) (hA : Injective (A.coprod (sheetDerivative q (EV := EV) f y)))
    (hA' : Injective (A'.coprod (sheetDerivative q (EV := EV) f y)))
    (hs : frameSign q e A (sheetDerivative q (EV := EV) f y) =
      frameSign q e A' (sheetDerivative q (EV := EV) f y))
    (a a' : Relative.Homology ℤ (range (ι ∘ f))ᶜ (q + 2)) (ha : IsDiscClass q ι f y A a)
    (ha' : IsDiscClass q ι f y A' a') : a = a' := by
  set B := sheetDerivative q (EV := EV) f y with hB
  have hfin : finrank ℝ (𝔼 × 𝔼) = finrank ℝ EV := e.toLinearEquiv.finrank_eq
  let Φ : (𝔼 × 𝔼) ≃ₗ[ℝ] EV := LinearEquiv.ofBijective (A.coprod B : 𝔼 × 𝔼 →ₗ[ℝ] EV)
    ⟨hA, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hA⟩
  set M : 𝔼 →ₗ[ℝ] 𝔼 := LinearMap.fst ℝ 𝔼 𝔼 ∘ₗ (Φ.symm : EV →ₗ[ℝ] 𝔼 × 𝔼) ∘ₗ (A' : 𝔼 →ₗ[ℝ] EV)
    with hM
  set N : 𝔼 →ₗ[ℝ] 𝔼 := LinearMap.snd ℝ 𝔼 𝔼 ∘ₗ (Φ.symm : EV →ₗ[ℝ] 𝔼 × 𝔼) ∘ₗ (A' : 𝔼 →ₗ[ℝ] EV)
    with hN
  have hA'MN (v : 𝔼) : A (M v) + B (N v) = A' v := by
    change (A.coprod B) (Φ.symm (A' v)) = A' v
    exact Φ.apply_symm_apply (A' v)
  set T : (𝔼 × 𝔼) →ₗ[ℝ] (𝔼 × 𝔼) := (M ∘ₗ LinearMap.fst ℝ 𝔼 𝔼).prod
    (N ∘ₗ LinearMap.fst ℝ 𝔼 𝔼 + LinearMap.snd ℝ 𝔼 𝔼) with hT
  have hcomp : (A'.coprod B : 𝔼 × 𝔼 →ₗ[ℝ] EV) ∘ₗ (e.symm : EV →ₗ[ℝ] 𝔼 × 𝔼) =
      ((A.coprod B : 𝔼 × 𝔼 →ₗ[ℝ] EV) ∘ₗ (e.symm : EV →ₗ[ℝ] 𝔼 × 𝔼)) ∘ₗ
        ((e.toLinearEquiv : 𝔼 × 𝔼 →ₗ[ℝ] EV) ∘ₗ T ∘ₗ (e.toLinearEquiv.symm : EV →ₗ[ℝ] 𝔼 × 𝔼)) := by
    refine LinearMap.ext fun w => ?_
    change A' (e.symm w).1 + B (e.symm w).2 =
      (A.coprod B) (e.symm (e (T (e.symm w))))
    rw [e.symm_apply_apply]
    change _ = A (M (e.symm w).1) + B (N (e.symm w).1 + (e.symm w).2)
    rw [map_add, ← add_assoc, hA'MN]
  have hdet : LinearMap.det ((A'.coprod B : 𝔼 × 𝔼 →ₗ[ℝ] EV) ∘ₗ (e.symm : EV →ₗ[ℝ] 𝔼 × 𝔼)) =
      LinearMap.det ((A.coprod B : 𝔼 × 𝔼 →ₗ[ℝ] EV) ∘ₗ (e.symm : EV →ₗ[ℝ] 𝔼 × 𝔼)) *
        LinearMap.det M := by
    rw [hcomp, LinearMap.det_comp, LinearMap.det_conj, det_block]
  have h₀ := frameDet_ne_zero_of_injective q e A B hA
  have h₁ := frameDet_ne_zero_of_injective q e A' B hA'
  have hMpos : 0 < LinearMap.det M := by
    have hMne : LinearMap.det M ≠ 0 := fun h => h₁ (by rw [hdet, h, mul_zero])
    refine lt_of_le_of_ne (le_of_not_gt fun hneg => ?_) hMne.symm
    have hsign : SignType.sign (LinearMap.det ((A'.coprod B : 𝔼 × 𝔼 →ₗ[ℝ] EV) ∘ₗ
        (e.symm : EV →ₗ[ℝ] 𝔼 × 𝔼))) = -SignType.sign (LinearMap.det
          ((A.coprod B : 𝔼 × 𝔼 →ₗ[ℝ] EV) ∘ₗ (e.symm : EV →ₗ[ℝ] 𝔼 × 𝔼))) := by
      rw [hdet, sign_mul, sign_neg hneg, mul_neg, mul_one]
    have hs' := hs
    rw [frameSign, frameSign, hsign] at hs'
    rcases lt_or_gt_of_ne h₀ with h | h
    · rw [sign_neg h] at hs'
      exact absurd hs' (by decide)
    · rw [sign_pos h] at hs'
      exact absurd hs' (by decide)
  set b := (EuclideanSpace.basisFun (Fin (q + 2)) ℝ).toBasis with hb
  have hmpos : 0 < (LinearMap.toMatrix b b M).det := by
    rw [LinearMap.det_toMatrix]
    exact hMpos
  obtain ⟨γ, hγ⟩ := joinedIn_one_of_det_pos (LinearMap.toMatrix b b M) hmpos
  let L : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ →ₗ[ℝ] (𝔼 →L[ℝ] 𝔼) :=
    (LinearMap.toContinuousLinearMap : (𝔼 →ₗ[ℝ] 𝔼) ≃ₗ[ℝ] (𝔼 →L[ℝ] 𝔼)).toLinearMap ∘ₗ
      (Matrix.toLin b b).toLinearMap
  have hL : Continuous L := L.continuous_of_finiteDimensional
  let Mt : C(I, 𝔼 →L[ℝ] 𝔼) := ⟨fun t => L (γ t), hL.comp γ.continuous⟩
  let Nc : 𝔼 →L[ℝ] 𝔼 := LinearMap.toContinuousLinearMap N
  let At : C(I, 𝔼 →L[ℝ] EV) := ⟨fun t => A.comp (Mt t) + (t : ℝ) • B.comp Nc,
    (continuous_const.clm_comp Mt.continuous).add
      (continuous_subtype_val.smul continuous_const)⟩
  have hAt (t : I) : Injective ((At t).coprod B) := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    have h1 : Φ (Mt t z.1, (t : ℝ) • Nc z.1 + z.2) = 0 := by
      change A (Mt t z.1) + B ((t : ℝ) • Nc z.1 + z.2) = 0
      rw [map_add, map_smul, ← add_assoc]
      exact hz
    have h2 := Φ.map_eq_zero_iff.1 h1
    have h3 : Mt t z.1 = 0 := congrArg Prod.fst h2
    have h4 : (t : ℝ) • Nc z.1 + z.2 = 0 := congrArg Prod.snd h2
    have h5 : z.1 = 0 := by
      have hdetγ : LinearMap.det (Matrix.toLin b b (γ t)) ≠ 0 := by
        rw [LinearMap.det_toLin]
        exact hγ t
      have hu := (LinearMap.isUnit_iff_isUnit_det _).2 hdetγ.isUnit
      exact ((Module.End.isUnit_iff _).1 hu).injective (h3.trans (map_zero _).symm)
    rw [h5, map_zero, smul_zero, zero_add] at h4
    exact Prod.ext h5 h4
  have hA0 : At 0 = A := by
    have h1 : Mt 0 = ContinuousLinearMap.id ℝ 𝔼 := by
      change L (γ 0) = _
      rw [γ.source]
      refine ContinuousLinearMap.ext fun v => ?_
      change Matrix.toLin b b 1 v = v
      rw [Matrix.toLin_one]
      rfl
    refine ContinuousLinearMap.ext fun v => ?_
    change A (Mt 0 v) + (0 : ℝ) • B (Nc v) = A v
    rw [h1, zero_smul, add_zero]
    rfl
  have hA1 : At 1 = A' := by
    have h1 : ∀ v, Mt 1 v = M v := fun v => by
      change L (γ 1) v = M v
      rw [γ.target]
      change Matrix.toLin b b (LinearMap.toMatrix b b M) v = M v
      rw [Matrix.toLin_toMatrix]
    refine ContinuousLinearMap.ext fun v => ?_
    change A (Mt 1 v) + (1 : ℝ) • B (Nc v) = A' v
    rw [h1, one_smul]
    exact hA'MN v
  obtain ⟨δ, hδ, h⟩ := exists_radius_modelDisc q ι hf hι y At hAt (fun p => At p.1 p.2) one_pos
    ((At.continuous.comp continuous_fst).clm_apply continuous_snd).continuousOn
    (fun c hc => Eventually.of_forall fun w t => by
      rw [sub_self, norm_zero]
      positivity)
  obtain ⟨δa, hδa, ka⟩ := ha
  obtain ⟨δa', hδa', ka'⟩ := ha'
  set ε := min δ (min δa δa') with hε
  have hε0 : 0 < ε := lt_min hδ (lt_min hδa hδa')
  obtain ⟨-, h₂⟩ := h (ContinuousMap.const I ε) (ContinuousMap.const I 0)
    (fun _ => ⟨hε0, min_le_left _ _⟩) (fun _ => by
      change ‖(0 : 𝔼)‖ ≤ δ
      rw [norm_zero]
      exact hδ.le)
  change discClass q _ (modelDisc q ι f y ε (At 0) 0) =
    discClass q _ (modelDisc q ι f y ε (At 1) 0) at h₂
  rw [hA0, hA1, (ka ε ⟨hε0, (min_le_right _ _).trans (min_le_left _ _)⟩).2.2,
    (ka' ε ⟨hε0, (min_le_right _ _).trans (min_le_right _ _)⟩).2.2] at h₂
  exact h₂

end Novikov.HomotopySphere.EvenSurgery
