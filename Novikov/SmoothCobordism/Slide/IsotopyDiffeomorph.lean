module

public import Novikov.SmoothStructure.Smooth
public import Novikov.SmoothCobordism.Whitney.AmbientIsotopy
public import Mathlib.Geometry.Manifold.Diffeomorph

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

theorem contMDiff_of_smoothOn_ofChartedSpace {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] {f : M → N}
    (h : (DiffStructure.ofChartedSpace I M).SmoothOn (DiffStructure.ofChartedSpace I N) f univ) :
    ContMDiff I I ∞ f := by
  obtain ⟨hc, hd⟩ := (DiffStructure.smoothOn_iff _ _ f univ isOpen_univ).mp h
  refine contMDiff_iff.mpr ⟨continuousOn_univ.mp hc, fun x y => ?_⟩
  have h := hd (chartAt H x) (IsManifold.chart_mem_maximalAtlas x) (chartAt H y)
    (IsManifold.chart_mem_maximalAtlas y)
  refine h.mono fun z hz => ?_
  rw [extChartAt_target] at hz
  obtain ⟨⟨hz₁, hz₂⟩, hz₃⟩ := hz
  refine ⟨⟨hz₁, ?_⟩, hz₂⟩
  refine ⟨mem_univ _, ?_⟩
  simpa [extChartAt_source] using hz₃

theorem contMDiff_of_isSmooth {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (F : Isotopy M M)
    (hF : F.IsSmooth (DiffStructure.ofChartedSpace I M) (DiffStructure.ofChartedSpace I M)) :
    ContMDiff ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ F.toHomeomorph ∧
      ContMDiff ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ F.toHomeomorph.symm := by
  change (DiffStructure.interval.prod (DiffStructure.ofChartedSpace I M)).IsImbedding
    (DiffStructure.interval.prod (DiffStructure.ofChartedSpace I M)) F.toHomeomorph at hF
  rw [Isotopy.interval_prod_ofChartedSpace] at hF
  obtain ⟨hf, h⟩ := hF
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨fun z => (hM.false z.2).elim, fun z => (hM.false z.2).elim⟩
  constructor
  · have h₁ := DiffStructure.smoothOn_comap (DiffStructure.ofChartedSpace ((𝓡∂ 1).prod I)
      (unitInterval × M)) hf
    rw [h] at h₁
    exact contMDiff_of_smoothOn_ofChartedSpace h₁
  · have h₂ := DiffStructure.smoothOn_invFun_comap (DiffStructure.ofChartedSpace ((𝓡∂ 1).prod I)
      (unitInterval × M)) hf
    rw [h] at h₂
    have hr : range F.toHomeomorph = univ := F.toHomeomorph.surjective.range_eq
    have hi : invFun F.toHomeomorph = F.toHomeomorph.symm := funext fun y => by
      apply F.toHomeomorph.injective
      rw [F.toHomeomorph.apply_symm_apply]
      exact invFun_eq (F.toHomeomorph.surjective y)
    rw [hr, hi] at h₂
    exact contMDiff_of_smoothOn_ofChartedSpace h₂

theorem exists_diffeomorph_slice {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (F : Isotopy M M)
    (hF : F.IsSmooth (DiffStructure.ofChartedSpace I M) (DiffStructure.ofChartedSpace I M))
    (t : unitInterval) : ∃ Φ : M ≃ₘ⟮I, I⟯ M, Φ.toHomeomorph = F.slice t := by
  have key := contMDiff_of_isSmooth F hF
  have h₁ : ContMDiff I I ∞ (F.slice t) :=
    contMDiff_snd.comp (key.1.comp (contMDiff_const.prodMk contMDiff_id))
  have h₂ : ContMDiff I I ∞ (F.slice t).symm :=
    contMDiff_snd.comp (key.2.comp (contMDiff_const.prodMk contMDiff_id))
  exact ⟨⟨(F.slice t).toEquiv, h₁, h₂⟩, Homeomorph.ext fun _ => rfl⟩

end Novikov.SmoothCobordism.Slide
