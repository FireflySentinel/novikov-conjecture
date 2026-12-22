module

public import Novikov.SmoothCobordism.Whitney.Ambient

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module MeasureTheory
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

theorem exists_isOpen_surjective_mfderiv_retract {EV V : Type*} [NormedAddCommGroup EV]
    [NormedSpace ℝ EV] [FiniteDimensional ℝ EV] [TopologicalSpace V] [ChartedSpace EV V]
    (A : SmoothCobordism.Whitney.Ambient EV V) :
    ∃ W : Set (EuclideanSpace ℝ (Fin A.N)), IsOpen W ∧ (∀ y, A.e y ∈ W) ∧
      (∀ z ∈ W, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) 𝓘(ℝ, EV) ∞ A.retract z) ∧
        ∀ z ∈ W, Surjective
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) 𝓘(ℝ, EV) A.retract z) := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let O : Set (EuclideanSpace ℝ (Fin A.N)) := {z | ∀ᶠ z' in 𝓝 z,
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) 𝓘(ℝ, EV) ∞ A.retract z'}
  have hO : IsOpen O := isOpen_setOfPred_eventually_nhds
  have hAO (y) : A.e y ∈ O := A.contMDiffAt_retract y
  have hret (z) (hz : z ∈ O) : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))
      𝓘(ℝ, EV) ∞ A.retract z := Filter.Eventually.self_of_nhds hz
  let De (y : V) :
      EV →L[ℝ] EuclideanSpace ℝ (Fin A.N) :=
    mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e y
  have her : ContDiffOn ℝ ∞ (A.e ∘ A.retract) O := fun z hz =>
    (contMDiffAt_iff_contDiffAt.1 (A.contMDiff.contMDiffAt.comp z (hret z hz))).contDiffWithinAt
  let W : Set (EuclideanSpace ℝ (Fin A.N)) := ⋃ y,
    interior {z | z ∈ O ∧ Injective ((fderiv ℝ (A.e ∘ A.retract) z).comp (De y))}
  have hWo : IsOpen W := isOpen_iUnion fun _ => isOpen_interior
  have hAW (y) : A.e y ∈ W := by
    refine mem_iUnion.2 ⟨y, mem_interior_iff_mem_nhds.2 (Filter.Eventually.and
      (hO.mem_nhds (hAO y)) ?_)⟩
    have hc : ContinuousAt (fun z => (fderiv ℝ (A.e ∘ A.retract) z).comp (De y)) (A.e y) :=
      ((her.continuousOn_fderiv_of_isOpen hO (by simp)).continuousAt
        (hO.mem_nhds (hAO y))).clm_comp continuousAt_const
    refine hc.preimage_mem_nhds (ContinuousLinearMap.isOpen_injective.mem_nhds ?_)
    have h₁ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))
        𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) (A.e ∘ A.retract) (A.e y) :=
      (A.contMDiff.contMDiffAt.comp _ (hret _ (hAO y))).mdifferentiableAt hne
    have c := mfderiv_comp_of_eq (x := y) h₁ (A.contMDiff.mdifferentiableAt hne) rfl
    have e : (A.e ∘ A.retract) ∘ A.e = A.e := funext fun z => by
      change A.e (A.retract (A.e z)) = A.e z
      rw [A.retract_e]
    rw [e, mfderiv_eq_fderiv] at c
    have c' : De y = (fderiv ℝ (A.e ∘ A.retract) (A.e y)).comp (De y) := c
    change Injective ((fderiv ℝ (A.e ∘ A.retract) (A.e y)).comp (De y))
    rw [← c']
    exact A.injective_mfderiv y
  have hWO : W ⊆ O := iUnion_subset fun y => interior_subset.trans fun z hz => hz.1
  have hWs (z) (hz : z ∈ W) : Surjective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))
      𝓘(ℝ, EV) A.retract z) := by
    obtain ⟨y, hy⟩ := mem_iUnion.1 hz
    obtain ⟨hzO, hinj⟩ := interior_subset hy
    let R : EuclideanSpace ℝ (Fin A.N) →L[ℝ] EV :=
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) 𝓘(ℝ, EV) A.retract z
    have c := mfderiv_comp z (A.contMDiff.mdifferentiableAt hne)
      ((hret z hzO).mdifferentiableAt hne)
    rw [mfderiv_eq_fderiv] at c
    have c' : fderiv ℝ (A.e ∘ A.retract) z = (De (A.retract z)).comp R := c
    have i₁ : Injective (R.comp (De y)) := by
      intro a b hab
      refine hinj ?_
      rw [c']
      exact congrArg (De (A.retract z)) hab
    have s₁ : Surjective (R.comp (De y)) :=
      (LinearMap.injective_iff_surjective (f := (R.comp (De y)).toLinearMap)).1 i₁
    exact fun v => let ⟨a, ha⟩ := s₁ v; ⟨De y a, ha⟩
  exact ⟨W, hWo, hAW, fun z hz => hret z (hWO hz), hWs⟩

end Novikov.WallSurgery.Odd
