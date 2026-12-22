module

public import Novikov.SmoothCobordism.Whitney.DiskEmbedding

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Whitney

variable {EV V M : Type*} [NormedAddCommGroup EV] [NormedSpace ℝ EV]
  [TopologicalSpace V] [ChartedSpace EV V] [TopologicalSpace M] [CompactSpace M]

theorem exists_homotopic_nhds (A : Ambient EV V) (f : C(M, V)) :
    ∃ δ > 0, ∀ g : C(M, V), (∀ x, dist (A.e (g x)) (A.e (f x)) < δ) → f.Homotopic g := by
  set U : Set (EuclideanSpace ℝ (Fin A.N)) :=
    interior {w | ContinuousAt A.retract w} with hU
  have hsub : range (fun x => A.e (f x)) ⊆ U := by
    rintro _ ⟨x, rfl⟩
    rw [hU, mem_interior_iff_mem_nhds]
    exact (A.contMDiffAt_retract (f x)).mono fun w hw => hw.continuousAt
  obtain ⟨δ, hδ, hsubδ⟩ := (isCompact_range (A.contMDiff.continuous.comp f.continuous)
    ).exists_thickening_subset_open isOpen_interior hsub
  refine ⟨δ, hδ, fun g hg => ?_⟩
  set w : unitInterval × M → EuclideanSpace ℝ (Fin A.N) := fun p =>
    (1 - (p.1 : ℝ)) • A.e (f p.2) + (p.1 : ℝ) • A.e (g p.2) with hw
  have hwc : Continuous w := by
    have h1 : Continuous fun p : unitInterval × M => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub h1).smul
      (A.contMDiff.continuous.comp (f.continuous.comp continuous_snd))).add
      (h1.smul (A.contMDiff.continuous.comp (g.continuous.comp continuous_snd)))
  have hmem : ∀ p, w p ∈ U := by
    intro p
    refine hsubδ (mem_thickening_iff.mpr ⟨A.e (f p.2), mem_range_self _, ?_⟩)
    exact (convex_ball (A.e (f p.2)) δ) (mem_ball_self hδ) (mem_ball.mpr (hg p.2))
      (sub_nonneg.mpr p.1.2.2) p.1.2.1 (sub_add_cancel _ _)
  have hrc : Continuous fun p => A.retract (w p) :=
    continuous_iff_continuousAt.mpr fun p =>
      ContinuousAt.comp (g := A.retract) (f := w)
        (interior_subset (hmem p) : ContinuousAt A.retract (w p)) hwc.continuousAt
  refine ⟨ContinuousMap.Homotopy.mk ⟨fun p => A.retract (w p), hrc⟩ (fun x => ?_) fun x => ?_⟩
  · simp [hw, A.retract_e]
  · simp [hw, A.retract_e]

end Novikov.SmoothCobordism.Whitney
