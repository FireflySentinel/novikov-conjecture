module

public import Novikov.WallSurgery.Tori.FramingTransfer

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Tori

theorem exists_fibrewise_inverse {X V W : Type*} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (P : X → V →L[ℝ] V) (Q : X → W →L[ℝ] W) (K : X → V →L[ℝ] W) (hP : Continuous P)
    (hQ : Continuous Q) (hK : Continuous K)
    (hQQ : ∀ x w, Q x (Q x w) = Q x w)
    (hb : ∀ x, BijOn (K x) {v | P x v = v} {w | Q x w = w}) :
    ∃ A : X → W →L[ℝ] V, Continuous A ∧ (∀ x w, A x (Q x w) = A x w) ∧
      (∀ x, BijOn (A x) {w | Q x w = w} {v | P x v = v}) ∧
      ∀ x w, K x (A x w) = Q x w := by
  let eV := toEuclidean (E := V)
  let eW := toEuclidean (E := W)
  let K' : X → EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) →L[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) := fun x =>
    eW.toContinuousLinearMap.comp (((K x).comp (P x)).comp eV.symm.toContinuousLinearMap)
  let R' : X → EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) →L[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) := fun x =>
    eV.toContinuousLinearMap.comp
      ((ContinuousLinearMap.id ℝ V - P x).comp eV.symm.toContinuousLinearMap)
  let L : X → EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) →L[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) := fun x =>
    (ContinuousLinearMap.adjoint (K' x)).comp (K' x) +
      (ContinuousLinearMap.adjoint (R' x)).comp (R' x)
  have hK' : Continuous K' := continuous_const.clm_comp
    ((hK.clm_comp hP).clm_comp continuous_const)
  have hR' : Continuous R' := continuous_const.clm_comp
    ((continuous_const.sub hP).clm_comp continuous_const)
  have hL : Continuous L :=
    ((ContinuousLinearMap.adjoint.continuous.comp hK').clm_comp hK').add
      ((ContinuousLinearMap.adjoint.continuous.comp hR').clm_comp hR')
  have hPf : ∀ x v, v ∈ {v | P x v = v} → K' x (eV v) = eW (K x v) := fun x v hv => by
    change eW (K x (P x (eV.symm (eV v)))) = _
    rw [eV.symm_apply_apply, show P x v = v from hv]
  have hRf : ∀ x v, P x v = v → R' x (eV v) = 0 := fun x v hv => by
    change eV (eV.symm (eV v) - P x (eV.symm (eV v))) = 0
    rw [eV.symm_apply_apply, hv, sub_self, map_zero]
  have inj : ∀ x, Injective (L x) := by
    intro x
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    have h : inner ℝ (L x a) a = (‖K' x a‖ ^ 2 + ‖R' x a‖ ^ 2 : ℝ) := by
      change inner ℝ (ContinuousLinearMap.adjoint (K' x) (K' x a) +
        ContinuousLinearMap.adjoint (R' x) (R' x a)) a = _
      rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq]
    rw [ha, inner_zero_left] at h
    have h₁ : K' x a = 0 := norm_eq_zero.1 (by
      nlinarith [norm_nonneg (K' x a), sq_nonneg ‖R' x a‖])
    have h₂ : R' x a = 0 := norm_eq_zero.1 (by
      nlinarith [norm_nonneg (R' x a), sq_nonneg ‖K' x a‖])
    obtain ⟨v, rfl⟩ := eV.surjective a
    have hv : P x v = v := by
      change eV (eV.symm (eV v) - P x (eV.symm (eV v))) = 0 at h₂
      rw [eV.symm_apply_apply, EmbeddingLike.map_eq_zero_iff, sub_eq_zero] at h₂
      exact h₂.symm
    rw [hPf x v hv, EmbeddingLike.map_eq_zero_iff] at h₁
    have hv0 : v = 0 := (hb x).injOn hv (show P x 0 = 0 from map_zero _)
      (h₁.trans (map_zero _).symm)
    rw [hv0, map_zero]
  have unit : ∀ x, IsUnit (L x) := fun x => by
    have hs : Surjective (L x) :=
      (LinearMap.injective_iff_surjective (f := (L x).toLinearMap)).1 (inj x)
    exact ContinuousLinearMap.isUnit_iff_bijective.2 ⟨inj x, hs⟩
  have hinv : Continuous fun x => Ring.inverse (L x) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    obtain ⟨u, hu⟩ := unit x
    have h := NormedRing.inverse_continuousAt u
    rw [hu] at h
    exact h.comp hL.continuousAt
  let A : X → W →L[ℝ] V := fun x => eV.symm.toContinuousLinearMap.comp
    ((Ring.inverse (L x)).comp ((ContinuousLinearMap.adjoint (K' x)).comp
      (eW.toContinuousLinearMap.comp (Q x))))
  have hA : ∀ x v, P x v = v → A x (K x v) = v := by
    intro x v hv
    have hQv : Q x (K x v) = K x v := (hb x).mapsTo hv
    have e : ContinuousLinearMap.adjoint (K' x) (eW (Q x (K x v))) = L x (eV v) := by
      rw [hQv, ← hPf x v hv]
      change _ = ContinuousLinearMap.adjoint (K' x) (K' x (eV v)) +
        ContinuousLinearMap.adjoint (R' x) (R' x (eV v))
      rw [hRf x v hv, map_zero, add_zero]
    change eV.symm (Ring.inverse (L x) (ContinuousLinearMap.adjoint (K' x)
      (eW (Q x (K x v))))) = v
    rw [e]
    change eV.symm ((Ring.inverse (L x) * L x) (eV v)) = v
    rw [Ring.inverse_mul_cancel _ (unit x)]
    exact eV.symm_apply_apply v
  have hAQ : ∀ x w, A x (Q x w) = A x w := fun x w => by
    change eV.symm (Ring.inverse (L x) (ContinuousLinearMap.adjoint (K' x)
      (eW (Q x (Q x w))))) = _
    rw [hQQ]
    rfl
  have hKA : ∀ x w, K x (A x w) = Q x w ∧ P x (A x w) = A x w := by
    intro x w
    obtain ⟨v, hv, e⟩ := (hb x).surjOn (show Q x (Q x w) = Q x w from hQQ x w)
    have : A x w = v := by rw [← hAQ, ← e, hA x v hv]
    rw [this]
    exact ⟨e, hv⟩
  refine ⟨A, continuous_const.clm_comp (hinv.clm_comp (((ContinuousLinearMap.adjoint.continuous.comp
    hK').clm_comp (continuous_const.clm_comp hQ)))), hAQ, fun x => ?_, fun x w => (hKA x w).1⟩
  refine ⟨fun w _ => (hKA x w).2, fun w hw w' hw' e => ?_, fun v hv => ⟨K x v, (hb x).mapsTo hv,
    hA x v hv⟩⟩
  rw [← show Q x w = w from hw, ← show Q x w' = w' from hw', ← (hKA x w).1, ← (hKA x w').1, e]

end Novikov.WallSurgery.Tori
