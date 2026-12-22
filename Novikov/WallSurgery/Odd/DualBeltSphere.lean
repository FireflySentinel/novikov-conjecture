module

public import Novikov.WallSurgery.Odd.DualBeltDerivDisc

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Odd

open _root_.Novikov.SmoothCobordism (HandleSphere CompactManifold AttachingTube HandleAttachment
  openUnitBall handleCollar rimPoint cobordismModel)

universe u

variable {k n : ℕ} {X Y : CompactManifold.{u} (cobordismModel n)}
  {T : AttachingTube X (k + 1) (k + 1)} (h : HandleAttachment T Y)

local notation "V" => EuclideanSpace ℝ (Fin (k + 1))

theorem mfderiv_openUnitBall_val (y : openUnitBall (k + 1)) :
    mfderiv (𝓡 (k + 1)) (𝓡 (k + 1)) (Subtype.val : openUnitBall (k + 1) → V) y =
      ContinuousLinearMap.id ℝ V := by
  refine HasMFDerivAt.mfderiv ⟨continuous_subtype_val.continuousAt,
    (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq ?_ ?_⟩
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓡 (k + 1)) y] with z hz
    exact (extChartAt (𝓡 (k + 1)) y).right_inv hz
  · exact (extChartAt (𝓡 (k + 1)) y).right_inv (mem_extChartAt_target (I := 𝓡 (k + 1)) y)

theorem cocoreDer_sphere (x : openUnitBall (k + 1)) (hx : (x : V) = 0) (w : HandleSphere (k + 1))
    (a : V) (b : EuclideanSpace ℝ (Fin (k + 1 - 1))) :
    cocoreDer h (w : V) (a, (show V from mfderiv (𝓡 (k + 1 - 1)) 𝓘(ℝ, V)
        ((↑) : HandleSphere (k + 1) → V) w b)) =
      mfderiv ((𝓡 (k + 1)).prod (𝓡 (k + 1 - 1))) (cobordismModel n)
        (fun q : openUnitBall (k + 1) × HandleSphere (k + 1) =>
          h.rim (q.1, ⟨(q.2, 0), show (0 : ℝ) < 1 / 2 by norm_num⟩)) (x, w) (a, b) := by
  have : Fact (Module.finrank ℝ V = k + 1 - 1 + 1) :=
    ⟨finrank_euclideanSpace_fin.trans (by omega)⟩
  set ι : openUnitBall (k + 1) × HandleSphere (k + 1) → V × V :=
    fun q => ((q.1 : V), (q.2 : V)) with hι
  have e : (fun q : openUnitBall (k + 1) × HandleSphere (k + 1) =>
      h.rim (q.1, ⟨(q.2, 0), show (0 : ℝ) < 1 / 2 by norm_num⟩)) = cocoreMap h ∘ ι :=
    funext fun q => (cocoreMap_sphere h q.1 q.2).symm
  have maps : MapsTo ι univ (cocoreDomain k) := fun q _ =>
    ⟨q.1.2, mem_closedBall_zero_iff.2 (mem_sphere_zero_iff_norm.1 q.2.2).le⟩
  have m1 : ContMDiff ((𝓡 (k + 1)).prod (𝓡 (k + 1 - 1))) (𝓡 (k + 1)) ∞
      (fun q : openUnitBall (k + 1) × HandleSphere (k + 1) => (q.1 : V)) :=
    contMDiff_subtype_val.comp contMDiff_fst
  have m2 : ContMDiff ((𝓡 (k + 1)).prod (𝓡 (k + 1 - 1))) (𝓡 (k + 1)) ∞
      (fun q : openUnitBall (k + 1) × HandleSphere (k + 1) => (q.2 : V)) :=
    contMDiff_coe_sphere.comp contMDiff_snd
  have mι : ContMDiff ((𝓡 (k + 1)).prod (𝓡 (k + 1 - 1))) 𝓘(ℝ, V × V) ∞ ι := m1.prodMk_space m2
  have pt : ι (x, w) = (0, (w : V)) := Prod.ext hx rfl
  have dg : MDifferentiableWithinAt 𝓘(ℝ, V × V) (cobordismModel n) (cocoreMap h)
      (cocoreDomain k) (ι (x, w)) :=
    ((contMDiffOn_cocoreMap h) _ (maps (mem_univ _))).mdifferentiableWithinAt (by simp)
  have c := mfderivWithin_comp (I' := 𝓘(ℝ, V × V)) (s := univ) (x, w) dg
    ((mι (x, w)).mdifferentiableAt (by simp)).mdifferentiableWithinAt maps.subset_preimage
    (uniqueMDiffWithinAt_univ _)
  rw [mfderivWithin_univ, mfderivWithin_univ] at c
  have dι : mfderiv ((𝓡 (k + 1)).prod (𝓡 (k + 1 - 1))) 𝓘(ℝ, V × V) ι (x, w) (a, b) =
      (a, (show V from mfderiv (𝓡 (k + 1 - 1)) 𝓘(ℝ, V)
        ((↑) : HandleSphere (k + 1) → V) w b)) := by
    have dm : MDifferentiableAt ((𝓡 (k + 1)).prod (𝓡 (k + 1 - 1))) 𝓘(ℝ, V × V) ι (x, w) :=
      (mι (x, w)).mdifferentiableAt (by simp)
    have pr : ∀ L : (V × V) →L[ℝ] V,
        mfderiv ((𝓡 (k + 1)).prod (𝓡 (k + 1 - 1))) 𝓘(ℝ, V) (L ∘ ι) (x, w) (a, b) =
          L (mfderiv ((𝓡 (k + 1)).prod (𝓡 (k + 1 - 1))) 𝓘(ℝ, V × V) ι (x, w) (a, b)) := by
      intro L
      have c1 := mfderiv_comp (I' := 𝓘(ℝ, V × V)) (x, w) L.differentiableAt.mdifferentiableAt dm
      refine (DFunLike.congr_fun c1 (a, b)).trans ?_
      rw [L.mfderiv_eq]
      rfl
    have q1 : mfderiv ((𝓡 (k + 1)).prod (𝓡 (k + 1 - 1))) (𝓡 (k + 1))
        (fun q : openUnitBall (k + 1) × HandleSphere (k + 1) => (q.1 : V)) (x, w) (a, b) = a := by
      have d1 : MDifferentiableAt (𝓡 (k + 1)) (𝓡 (k + 1))
          (Subtype.val : openUnitBall (k + 1) → V) x :=
        ((contMDiff_subtype_val (I := 𝓡 (k + 1)) (n := ∞) (U := openUnitBall (k + 1)))
          x).mdifferentiableAt (by simp)
      have c1 := mfderiv_comp (I' := 𝓡 (k + 1)) (x, w) d1
        (mdifferentiableAt_fst (I' := 𝓡 (k + 1 - 1)))
      refine (DFunLike.congr_fun c1 (a, b)).trans ?_
      rw [mfderiv_fst]
      exact DFunLike.congr_fun (mfderiv_openUnitBall_val x) a
    have q2 : mfderiv ((𝓡 (k + 1)).prod (𝓡 (k + 1 - 1))) (𝓡 (k + 1))
        (fun q : openUnitBall (k + 1) × HandleSphere (k + 1) => (q.2 : V)) (x, w) (a, b) =
          mfderiv (𝓡 (k + 1 - 1)) 𝓘(ℝ, V) ((↑) : HandleSphere (k + 1) → V) w b := by
      have d2 : MDifferentiableAt (𝓡 (k + 1 - 1)) (𝓡 (k + 1))
          ((↑) : HandleSphere (k + 1) → V) w :=
        ((contMDiff_coe_sphere (m := ∞)) w).mdifferentiableAt (by simp)
      have c2 := mfderiv_comp (I' := 𝓡 (k + 1 - 1)) (x, w) d2
        (mdifferentiableAt_snd (I := 𝓡 (k + 1)))
      refine (DFunLike.congr_fun c2 (a, b)).trans ?_
      rw [mfderiv_snd]
      rfl
    exact Prod.ext ((pr (ContinuousLinearMap.fst ℝ V V)).symm.trans q1)
      ((pr (ContinuousLinearMap.snd ℝ V V)).symm.trans q2)
  rw [e]
  refine Eq.symm ((DFunLike.congr_fun c (a, b)).trans ?_)
  change mfderivWithin 𝓘(ℝ, V × V) (cobordismModel n) (cocoreMap h) (cocoreDomain k) (ι (x, w))
    (mfderiv ((𝓡 (k + 1)).prod (𝓡 (k + 1 - 1))) 𝓘(ℝ, V × V) ι (x, w) (a, b)) = _
  rw [dι]
  have key : ∀ p : V × V, p = (0, (w : V)) →
      (show (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderivWithin 𝓘(ℝ, V × V) (cobordismModel n) (cocoreMap h) (cocoreDomain k) p
          (a, (show V from mfderiv (𝓡 (k + 1 - 1)) 𝓘(ℝ, V)
            ((↑) : HandleSphere (k + 1) → V) w b))) =
      cocoreDer h (w : V) (a, (show V from mfderiv (𝓡 (k + 1 - 1)) 𝓘(ℝ, V)
        ((↑) : HandleSphere (k + 1) → V) w b)) := by
    intro p hp
    subst hp
    rfl
  exact key _ pt

end Novikov.WallSurgery.Odd
