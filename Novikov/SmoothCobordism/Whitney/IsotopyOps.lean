module

public import Novikov.SmoothCobordism.Whitney.AmbientIsotopy
public import Novikov.SmoothCobordism.Whitney.Ambient

@[expose] public section

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Novikov.DiffStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem contMDiff_of_isImbedding (F : M ≃ₜ M)
    (h : (ofChartedSpace I M).IsImbedding (ofChartedSpace I M) F) :
    ContMDiff I I ∞ F ∧ ContMDiff I I ∞ F.symm := by
  obtain ⟨hf, he⟩ := h
  have key : ∀ x : M, ContMDiffAt I I ∞ F x ∧ ContMDiffAt I I ∞ F.symm (F x) := by
    intro x
    have : Nonempty M := ⟨x⟩
    set c := chartAt H (F x) with hc
    set g := hf.toOpenPartialHomeomorph F with hg
    have hcm : c ∈ (ofChartedSpace I M).atlas := IsManifold.chart_mem_maximalAtlas (F x)
    have hgc : g.trans c ∈ IsManifold.maximalAtlas I ∞ M := by
      have h1 := (ofChartedSpace I M).mem_atlas_comap hf hcm
      rw [he] at h1
      exact h1
    have hxs : x ∈ (g.trans c).source := by
      refine ⟨mem_univ _, ?_⟩
      change F x ∈ c.source
      exact mem_chart_source H (F x)
    have hFc : F x ∈ c.source := mem_chart_source H (F x)
    constructor
    · have h1 : ContMDiffAt I I ∞ (g.trans c) x :=
        (contMDiffOn_of_mem_maximalAtlas hgc).contMDiffAt ((g.trans c).open_source.mem_nhds hxs)
      have h2 : ContMDiffAt I I ∞ c.symm ((g.trans c) x) :=
        (contMDiffOn_chart_symm (I := I) (n := ∞) (x := F x)).contMDiffAt
          (c.open_target.mem_nhds (c.map_source hFc))
      refine (h2.comp x h1).congr_of_eventuallyEq ?_
      filter_upwards [(g.trans c).open_source.mem_nhds hxs] with y hy
      exact (c.left_inv hy.2).symm
    · have h1 : ContMDiffAt I I ∞ c (F x) :=
        (contMDiffOn_chart (I := I) (n := ∞) (x := F x)).contMDiffAt
          (c.open_source.mem_nhds hFc)
      have h2 : ContMDiffAt I I ∞ (g.trans c).symm (c (F x)) :=
        (contMDiffOn_symm_of_mem_maximalAtlas hgc).contMDiffAt
          ((g.trans c).open_target.mem_nhds ((g.trans c).map_source hxs))
      refine (h2.comp (F x) h1).congr_of_eventuallyEq ?_
      have h3 : ∀ᶠ y in 𝓝 (F x), y ∈ c.source ∧ F.symm y ∈ (g.trans c).source := by
        refine (c.open_source.eventually_mem hFc).and ?_
        have h4 : (g.trans c).source ∈ 𝓝 (F.symm (F x)) := by
          rw [F.symm_apply_apply]
          exact (g.trans c).open_source.mem_nhds hxs
        exact F.symm.continuous.continuousAt.preimage_mem_nhds h4
      filter_upwards [h3] with y hy
      have h5 : (g.trans c) (F.symm y) = c y := by
        change c (F (F.symm y)) = c y
        rw [F.apply_symm_apply]
      change F.symm y = (g.trans c).symm (c y)
      rw [← h5, (g.trans c).left_inv hy.2]
  refine ⟨fun x => (key x).1, fun y => ?_⟩
  have h := (key (F.symm y)).2
  rwa [F.apply_symm_apply] at h

end Novikov.DiffStructure

namespace Novikov.Isotopy

variable {E H V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace V] [ChartedSpace H V] [IsManifold I ∞ V]

open DiffStructure

theorem contMDiff_of_isSmooth (F : Isotopy V V)
    (h : F.IsSmooth (ofChartedSpace I V) (ofChartedSpace I V)) :
    ContMDiff ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ F.toHomeomorph ∧
      ContMDiff ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ F.toHomeomorph.symm := by
  change (DiffStructure.interval.prod (ofChartedSpace I V)).IsImbedding
    (DiffStructure.interval.prod (ofChartedSpace I V)) F.toHomeomorph at h
  rw [interval_prod_ofChartedSpace] at h
  exact contMDiff_of_isImbedding _ h

theorem isSmooth_of_contMDiff (F : Isotopy V V)
    (h : ContMDiff ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ F.toHomeomorph)
    (h' : ContMDiff ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ F.toHomeomorph.symm) :
    F.IsSmooth (ofChartedSpace I V) (ofChartedSpace I V) := by
  change (DiffStructure.interval.prod (ofChartedSpace I V)).IsImbedding
    (DiffStructure.interval.prod (ofChartedSpace I V)) F.toHomeomorph
  rw [interval_prod_ofChartedSpace]
  exact isImbedding_of_contMDiff _ h h'

theorem contMDiff_slice (F : Isotopy V V)
    (h : F.IsSmooth (ofChartedSpace I V) (ofChartedSpace I V)) (t : unitInterval) :
    ContMDiff I I ∞ (F.slice t) ∧ ContMDiff I I ∞ (F.slice t).symm := by
  obtain ⟨h1, h2⟩ := F.contMDiff_of_isSmooth h
  have hi : ContMDiff I ((𝓡∂ 1).prod I) ∞ fun x : V => (t, x) :=
    contMDiff_const.prodMk contMDiff_id
  exact ⟨contMDiff_snd.comp (h1.comp hi), contMDiff_snd.comp (h2.comp hi)⟩

def comp (F G : Isotopy V V) : Isotopy V V where
  toHomeomorph := F.toHomeomorph.trans G.toHomeomorph
  fst_apply z := (G.fst_apply (F.toHomeomorph z)).trans (F.fst_apply z)

omit [ChartedSpace H V] in
theorem comp_slice (F G : Isotopy V V) (t : unitInterval) (x : V) :
    (F.comp G).slice t x = G.slice t (F.slice t x) := by
  have h : (t, F.slice t x) = F.toHomeomorph (t, x) := Prod.ext (F.fst_apply (t, x)).symm rfl
  change (G.toHomeomorph (F.toHomeomorph (t, x))).2 = (G.toHomeomorph (t, F.slice t x)).2
  rw [h]

theorem isSmooth_comp (F G : Isotopy V V)
    (hF : F.IsSmooth (ofChartedSpace I V) (ofChartedSpace I V))
    (hG : G.IsSmooth (ofChartedSpace I V) (ofChartedSpace I V)) :
    (F.comp G).IsSmooth (ofChartedSpace I V) (ofChartedSpace I V) := by
  obtain ⟨f1, f2⟩ := F.contMDiff_of_isSmooth hF
  obtain ⟨g1, g2⟩ := G.contMDiff_of_isSmooth hG
  exact isSmooth_of_contMDiff (F.comp G) (g1.comp f1) (f2.comp g2)

omit [ChartedSpace H V] in
theorem isCompact_support_comp [T2Space V] (F G : Isotopy V V)
    (hF : F.slice 0 = Homeomorph.refl V) (hG : G.slice 0 = Homeomorph.refl V)
    (hFc : IsCompact F.support) (hGc : IsCompact G.support) :
    (F.comp G).slice 0 = Homeomorph.refl V ∧ IsCompact (F.comp G).support := by
  have h0 : (F.comp G).slice 0 = Homeomorph.refl V := by
    ext x
    rw [comp_slice, hF, hG]
    rfl
  refine ⟨h0, (hFc.union hGc).of_isClosed_subset isClosed_closure
    (closure_minimal (fun x hx => ?_) (hFc.isClosed.union hGc.isClosed))⟩
  obtain ⟨t, ht⟩ := hx
  by_contra hc
  rw [mem_union, not_or] at hc
  have key : ∀ K : Isotopy V V, K.slice 0 = Homeomorph.refl V → x ∉ K.support →
      K.slice t x = x := by
    intro K hK hx
    by_contra h
    refine hx (subset_closure ⟨t, ?_⟩)
    rw [hK]
    exact h
  refine ht ?_
  rw [h0, comp_slice, key F hF hc.1, key G hG hc.2]
  rfl

end Novikov.Isotopy

namespace Novikov.SmoothCobordism.Whitney

theorem mfderiv_chart_symm_injective {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] (z : X) :
    Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E z).symm (chartAt E z z)) := by
  set c := chartAt E z with hc
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c z) :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := ∞) (x := z)).contMDiffAt
      (c.open_target.mem_nhds (mem_chart_target E z))).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c (c.symm (c z)) := by
    rw [c.left_inv (mem_chart_source E z)]
    exact ((contMDiffOn_chart (I := 𝓘(ℝ, E)) (n := ∞) (x := z)).contMDiffAt
      (c.open_source.mem_nhds (mem_chart_source E z))).mdifferentiableAt (by simp)
  have h3 := HasMFDerivAt.comp (c z) h2.hasMFDerivAt h1.hasMFDerivAt
  have h4 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (c ∘ c.symm) (c z) (ContinuousLinearMap.id ℝ E) :=
    (hasMFDerivAt_id (c z)).congr_of_eventuallyEq (by
      filter_upwards [c.open_target.mem_nhds (mem_chart_target E z)] with y hy
      exact c.right_inv hy)
  have h5 := hasMFDerivAt_unique h3 h4
  intro a b hab
  have ha := DFunLike.congr_fun h5 a
  have hb := DFunLike.congr_fun h5 b
  exact ha.symm.trans ((congrArg _ hab).trans hb)

theorem fderiv_comp_chart_symm {EV V E X : Type*} [NormedAddCommGroup EV] [NormedSpace ℝ EV]
    [TopologicalSpace V] [ChartedSpace EV V] [IsManifold 𝓘(ℝ, EV) ∞ V] (A : Ambient EV V)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] {f : X → V} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EV) ∞ f) (z : X) (u : E) :
    fderiv ℝ (A.e ∘ f ∘ (chartAt E z).symm) (chartAt E z z) u =
      (show EV →L[ℝ] EuclideanSpace ℝ (Fin A.N) from
        mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e (f z))
      ((show E →L[ℝ] EV from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EV) f z)
        ((show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E z).symm (chartAt E z z)) u)) := by
  set c := chartAt E z with hc
  have hz : c.symm (c z) = z := c.left_inv (mem_chart_source E z)
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c z) :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := ∞) (x := z)).contMDiffAt
      (c.open_target.mem_nhds (mem_chart_target E z))).mdifferentiableAt (by simp)
  have h2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, EV) f (c.symm (c z))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EV) f z) := by
    rw [hz]
    exact (hf.mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 := HasMFDerivAt.comp (c z) h2 h1.hasMFDerivAt
  have h4 : HasMFDerivAt 𝓘(ℝ, EV) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e ((f ∘ c.symm) (c z))
      (mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e (f z)) := by
    change HasMFDerivAt _ _ A.e (f (c.symm (c z))) _
    rw [hz]
    exact (A.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  have h5 := HasMFDerivAt.comp (c z) h4 h3
  have h6 := h5.mfderiv
  rw [mfderiv_eq_fderiv] at h6
  exact DFunLike.congr_fun h6 u

end Novikov.SmoothCobordism.Whitney
