module

public import Novikov.StableSmoothing.TorusLift
public import Novikov.StableSmoothing.LinearGerm

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric Matrix
open scoped Manifold ContDiff

namespace Novikov.StableSmoothing

open DiffStructure Novikov.Cap

section Standard

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

def standardStructure (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    DiffStructure 𝓘(ℝ, V) V := ofChartedSpace _ _

theorem refl_mem_standardStructure :
    OpenPartialHomeomorph.refl V ∈ (standardStructure V).atlas :=
  IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, V)) (n := ∞) (0 : V)

theorem smoothOn_standardStructure_iff {f : V → W} {s : Set V} (hs : IsOpen s) :
    (standardStructure V).SmoothOn (standardStructure W) f s ↔ ContDiffOn ℝ ∞ f s := by
  refine ⟨fun h => ?_,fun h => smoothOn_ofChartedSpace 𝓘(ℝ, V) 𝓘(ℝ, W) hs h.contMDiffOn⟩
  have h1 := ((smoothOn_iff _ _ _ _ hs).mp h).2 _ refl_mem_standardStructure _
    refl_mem_standardStructure
  simpa using h1

theorem smooth_standardStructure {f : V → W} (h : ContDiff ℝ ∞ f) :
    (standardStructure V).Smooth (standardStructure W) f :=
  smooth_ofChartedSpace h.contMDiff

theorem smooth_standardStructure_prod_id :
    ((standardStructure V).prod (standardStructure W)).Smooth (standardStructure (V × W)) id := by
  refine smooth_of_charts fun x => ⟨_,prod_mem_atlas _ _ refl_mem_standardStructure
    refl_mem_standardStructure,_,refl_mem_standardStructure,fun p => (p.1,p.2),⟨mem_univ _,mem_univ _⟩,
    ?_,mem_univ _,Eventually.of_forall fun _ => rfl⟩
  refine contMDiffAt_iff.mpr ⟨(continuous_fst.prodMk continuous_snd).continuousAt,?_⟩
  refine contDiffWithinAt_id.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl) rfl

theorem smooth_standardStructure_id_prod :
    (standardStructure (V × W)).Smooth ((standardStructure V).prod (standardStructure W)) id :=
  Smooth.prodMk (smooth_standardStructure contDiff_fst) (smooth_standardStructure contDiff_snd)

end Standard

theorem contMDiffOn_of_maximal_charts {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → F} {s : Set M}
    (chart : F → OpenPartialHomeomorph F F)
    (hchart : ∀ y, chart y ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) ∞ F ∧ y ∈ (chart y).source)
    (h : ∀ x ∈ s, ContinuousWithinAt f s x ∧
      ContDiffWithinAt ℝ ∞ (chart (f x) ∘ f ∘ (extChartAt I x).symm)
        ((extChartAt I x).symm ⁻¹' s ∩ range I) (extChartAt I x x)) :
    ContMDiffOn I 𝓘(ℝ, F) ∞ f s := by
  intro x hx
  set c : OpenPartialHomeomorph F F := chart (f x) with hc
  have h1 := h x hx
  rw [← hc] at h1
  have hsymm : ContDiffOn ℝ ∞ c.symm c.target :=
    (contMDiffOn_symm_of_mem_maximalAtlas (hchart (f x)).1).contDiffOn
  have hx' : f x ∈ c.source := (hchart (f x)).2
  have e : (extChartAt I x).symm (extChartAt I x x) = x := extChartAt_to_inv x
  have h2 : ContDiffWithinAt ℝ ∞ (c.symm ∘ (c ∘ f ∘ (extChartAt I x).symm))
      ((extChartAt I x).symm ⁻¹' s ∩ range I) (extChartAt I x x) := by
    refine (hsymm.contDiffAt (c.open_target.mem_nhds ?_)).comp_contDiffWithinAt _ h1.2
    change c (f ((extChartAt I x).symm (extChartAt I x x))) ∈ c.target
    rw [e]
    exact c.map_source hx'
  have hcont : ContinuousWithinAt (f ∘ (extChartAt I x).symm)
      ((extChartAt I x).symm ⁻¹' s ∩ range I) (extChartAt I x x) := by
    refine ContinuousWithinAt.comp (t := s) ?_ ?_ fun y hy => hy.1
    · rw [e]
      exact h1.1
    · exact (continuousAt_extChartAt_symm x).continuousWithinAt
  have h3 : ContDiffWithinAt ℝ ∞ (f ∘ (extChartAt I x).symm)
      ((extChartAt I x).symm ⁻¹' s ∩ range I) (extChartAt I x x) := by
    refine h2.congr_of_eventuallyEq ?_ ?_
    · have hm : ∀ᶠ y in 𝓝[(extChartAt I x).symm ⁻¹' s ∩ range I] (extChartAt I x x),
          f ((extChartAt I x).symm y) ∈ c.source :=
        hcont.preimage_mem_nhdsWithin (c.open_source.mem_nhds (show f ((extChartAt I x).symm
          (extChartAt I x x)) ∈ c.source by rw [e]; exact hx'))
      filter_upwards [hm] with y hy
      exact (c.left_inv hy).symm
    · change f ((extChartAt I x).symm (extChartAt I x x)) =
        c.symm (c (f ((extChartAt I x).symm (extChartAt I x x))))
      rw [e,c.left_inv hx']
  exact contMDiffWithinAt_iff.2 ⟨h1.1,h3⟩

theorem contMDiffOn_standardStructure_chartedSpace {V F : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : V → F} {s : Set V}
    (hs : IsOpen s) (h : ContDiffOn ℝ ∞ f s) :
    letI := (standardStructure V).chartedSpace
    ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, F) ∞ f s := by
  let _ := (standardStructure V).chartedSpace
  have := (standardStructure V).isManifold
  have h1 := (smoothOn_standardStructure_iff (W := F) hs).mpr h
  refine contMDiffOn_of_maximal_charts
    (fun y => ((standardStructure F).cover y).choose)
    (fun y => ((standardStructure F).cover y).choose_spec) fun x hx => ?_
  let _ := (standardStructure F).chartedSpace
  exact contMDiffWithinAt_iff.1 (h1 x hx)

def diskCoordinates (k : ℕ) : C(Fin k → ℝ,DiskSpace k) :=
  ⟨WithLp.toLp 2,PiLp.continuous_toLp 2 _⟩

def coverEmbedding {k n d : ℕ} (f : (Fin k → ℝ) × (Fin d → ℝ) → (Fin d → ℝ))
    (x : TorusCover k n × (Fin d → ℝ)) : TorusCover k n × (Fin d → ℝ) :=
  (x.1,f (x.1.1,x.2))

theorem isOpenEmbedding_coverEmbedding {k n d : ℕ}
    {f : (Fin k → ℝ) × (Fin d → ℝ) → (Fin d → ℝ)}
    (hf : IsOpenEmbedding fun z : (Fin k → ℝ) × (Fin d → ℝ) => (z.1,f z)) :
    IsOpenEmbedding (coverEmbedding (n := n) f) := by
  let e : (TorusCover k n × (Fin d → ℝ)) ≃ₜ ((Fin k → ℝ) × (Fin d → ℝ)) × (Fin n → ℝ) :=
    { toFun := fun x => ((x.1.1,x.2),x.1.2)
      invFun := fun y => ((y.1.1,y.2),y.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
        (continuous_snd.comp continuous_fst)
      continuous_invFun := ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
        (continuous_snd.comp continuous_fst) }
  have h : coverEmbedding (n := n) f = e.symm ∘ Prod.map (fun z => (z.1,f z)) id ∘ e := rfl
  rw [h]
  exact e.symm.isOpenEmbedding.comp ((hf.prodMap IsOpenEmbedding.id).comp e.isOpenEmbedding)

structure TorusSmoothing {k d : ℕ} (N : GermNormalForm k d) (n : ℕ) where
  fiber : (Fin k → ℝ) × (Fin d → ℝ) → (Fin d → ℝ)
  isOpenEmbedding_fiber : IsOpenEmbedding fun z : (Fin k → ℝ) × (Fin d → ℝ) => (z.1,fiber z)
  represents : Represents (FiberGerm.changeBase (diskCoordinates k) N.rescale.germ)⁻¹ fiber
  structure' : TorusCoverStructure k n
  isRel : IsRelTorusStructure structure'
  isCoveringInvariant : IsCoveringInvariant structure'
  isotopy : unitInterval × (TorusCover k n × (Fin d → ℝ)) ≃ₜ
    unitInterval × (TorusCover k n × (Fin d → ℝ))
  isotopy_fst : ∀ z, (isotopy z).1 = z.1
  isotopy_zero : ∀ x, isotopy (0,x) = (0,x)
  isotopy_exterior : ∀ t x, 4/5 ≤ ‖diskCoordinates k x.1.1‖ → isotopy (t,x) = (t,x)
  endpoint : (TorusCover k n × (Fin d → ℝ)) ≃ₜ (TorusCover k n × (Fin d → ℝ))
  isotopy_one : ∀ x, isotopy (1,x) = (1,endpoint x)
  comap_endpoint : (structure'.prod (euclidean d)).comap endpoint endpoint.isOpenEmbedding =
    ((standardTorusStructure k n).prod (euclidean d)).comap (coverEmbedding fiber)
      (isOpenEmbedding_coverEmbedding isOpenEmbedding_fiber)

theorem comap_homeomorph_eq {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    {σ τ : DiffStructure I M} (T : M ≃ₜ M) (h : σ.Smooth τ T) (h' : τ.Smooth σ T.symm) :
    τ.comap T T.isOpenEmbedding = σ := by
  refine eq_of_smooth_id ?_ ?_
  · have h1 : (τ.comap T T.isOpenEmbedding).Smooth σ (T.symm ∘ T) :=
      h'.comp (τ.smooth_comap T.isOpenEmbedding)
    have e : (T.symm : M → M) ∘ T = id := funext T.symm_apply_apply
    rwa [e] at h1
  · exact smooth_into_comap (f := id) T.isOpenEmbedding h

theorem smooth_of_comap_homeomorph_eq {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    {σ τ : DiffStructure I M} (T : M ≃ₜ M) (h : τ.comap T T.isOpenEmbedding = σ) :
    σ.Smooth τ T ∧ τ.Smooth σ T.symm := by
  subst h
  refine ⟨τ.smooth_comap T.isOpenEmbedding,smooth_into_comap (f := T.symm) T.isOpenEmbedding ?_⟩
  have e : (T : M → M) ∘ T.symm = id := funext T.apply_symm_apply
  rw [e]
  exact smooth_id_self τ

end Novikov.StableSmoothing
