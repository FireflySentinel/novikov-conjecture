module

public import Novikov.SmoothStructure.Product.Extension

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.DiffStructure

variable {E H E' H' E'' H'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {K : ModelWithCorners ℝ E'' H''}
  {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

def Smooth (σ : DiffStructure I M) (τ : DiffStructure J N) (f : M → N) : Prop :=
  letI := σ.chartedSpace
  letI := τ.chartedSpace
  ContMDiff I J ∞ f

theorem Smooth.continuous {σ : DiffStructure I M} {τ : DiffStructure J N} {f : M → N}
    (h : σ.Smooth τ f) : Continuous f := by
  let _ := σ.chartedSpace
  let _ := τ.chartedSpace
  exact ContMDiff.continuous (I := I) (I' := J) (n := ∞) h

theorem Smooth.comp {σ : DiffStructure I M} {τ : DiffStructure J N} {ρ : DiffStructure K P}
    {g : N → P} {f : M → N} (hg : τ.Smooth ρ g) (hf : σ.Smooth τ f) : σ.Smooth ρ (g ∘ f) := by
  let _ := σ.chartedSpace
  let _ := τ.chartedSpace
  let _ := ρ.chartedSpace
  exact ContMDiff.comp (I' := J) hg hf

theorem smooth_of_charts {σ : DiffStructure I M} {τ : DiffStructure J N} {f : M → N}
    (h : ∀ x, ∃ c ∈ σ.atlas, ∃ c' ∈ τ.atlas, ∃ g : H → H', x ∈ c.source ∧
      ContMDiffAt I J ∞ g (c x) ∧ g (c x) ∈ c'.target ∧
      ∀ᶠ y in 𝓝 x, f y = c'.symm (g (c y))) : σ.Smooth τ f := by
  let _ := σ.chartedSpace
  let _ := τ.chartedSpace
  have := σ.isManifold
  have := τ.isManifold
  intro x
  obtain ⟨c, hc, c', hc', g, hx, hg, ht, he⟩ := h x
  have mc : c ∈ IsManifold.maximalAtlas I ∞ M := IsManifold.subset_maximalAtlas hc
  have mc' : c' ∈ IsManifold.maximalAtlas J ∞ N := IsManifold.subset_maximalAtlas hc'
  exact ((contMDiffAt_symm_of_mem_maximalAtlas mc' ht).comp x
    (hg.comp x (contMDiffAt_of_mem_maximalAtlas mc hx))).congr_of_eventuallyEq he

theorem Smooth.chartRep {σ : DiffStructure I M} {τ : DiffStructure J N} {f : M → N}
    (h : σ.Smooth τ f) {c : OpenPartialHomeomorph M H} {c' : OpenPartialHomeomorph N H'}
    (hc : c ∈ σ.atlas) (hc' : c' ∈ τ.atlas) {x : M} (hx : x ∈ c.source) (hf : f x ∈ c'.source) :
    ContMDiffAt I J ∞ (c' ∘ f ∘ c.symm) (c x) := by
  let _ := σ.chartedSpace
  let _ := τ.chartedSpace
  have := σ.isManifold
  have := τ.isManifold
  have mc : c ∈ IsManifold.maximalAtlas I ∞ M := IsManifold.subset_maximalAtlas hc
  have mc' : c' ∈ IsManifold.maximalAtlas J ∞ N := IsManifold.subset_maximalAtlas hc'
  have h' : ContMDiff I J ∞ f := h
  refine ContMDiffAt.comp (I' := J) (c x) ?_ (ContMDiffAt.comp (I' := I) (c x) ?_
    (contMDiffAt_symm_of_mem_maximalAtlas mc (c.map_source hx)))
  · change ContMDiffAt J J ∞ c' (f (c.symm (c x)))
    rw [c.left_inv hx]
    exact contMDiffAt_of_mem_maximalAtlas mc' hf
  · exact h' _

theorem smooth_ofChartedSpace [ChartedSpace H M] [IsManifold I ∞ M] [ChartedSpace H' N]
    [IsManifold J ∞ N] {f : M → N} (h : ContMDiff I J ∞ f) :
    (ofChartedSpace I M).Smooth (ofChartedSpace J N) f := by
  refine smooth_of_charts fun x => ?_
  have mc : chartAt H x ∈ IsManifold.maximalAtlas I ∞ M := IsManifold.chart_mem_maximalAtlas x
  have mc' : chartAt H' (f x) ∈ IsManifold.maximalAtlas J ∞ N :=
    IsManifold.chart_mem_maximalAtlas _
  have hx := mem_chart_source H x
  have hf := mem_chart_source H' (f x)
  refine ⟨_, mc, _, mc', chartAt H' (f x) ∘ f ∘ (chartAt H x).symm, hx, ?_, ?_, ?_⟩
  · refine ContMDiffAt.comp (I' := J) _ ?_ (ContMDiffAt.comp (I' := I) _ ?_
      (contMDiffAt_symm_of_mem_maximalAtlas mc ((chartAt H x).map_source hx)))
    · change ContMDiffAt J J ∞ (chartAt H' (f x)) (f ((chartAt H x).symm (chartAt H x x)))
      rw [(chartAt H x).left_inv hx]
      exact contMDiffAt_of_mem_maximalAtlas mc' hf
    · exact h _
  · rw [comp_apply, comp_apply, (chartAt H x).left_inv hx]
    exact (chartAt H' (f x)).map_source hf
  · have e2 : ∀ᶠ y in 𝓝 x, f y ∈ (chartAt H' (f x)).source :=
      h.continuous.continuousAt.preimage_mem_nhds ((chartAt H' (f x)).open_source.mem_nhds hf)
    filter_upwards [(chartAt H x).open_source.mem_nhds hx, e2] with y h1 h2
    rw [comp_apply, comp_apply, (chartAt H x).left_inv h1, (chartAt H' (f x)).left_inv h2]

theorem smooth_fst (σ : DiffStructure I M) (τ : DiffStructure J N) :
    (σ.prod τ).Smooth σ Prod.fst := by
  refine smooth_of_charts fun x => ?_
  obtain ⟨c, hc, hx⟩ := σ.cover x.1
  obtain ⟨d, hd, hy⟩ := τ.cover x.2
  have mem : x ∈ (c.prod d).source := ⟨hx, hy⟩
  refine ⟨_, prod_mem_atlas σ τ hc hd, c, hc, Prod.fst, mem, ?_, c.map_source hx, ?_⟩
  · have s := contMDiffAt_fst (I := I) (J := J) (n := ∞) (p := (c x.1, d x.2))
    rw [chartedSpaceSelf_prod] at s
    exact s
  · filter_upwards [(c.prod d).open_source.mem_nhds mem] with y h
    exact (c.left_inv h.1).symm

theorem smooth_snd (σ : DiffStructure I M) (τ : DiffStructure J N) :
    (σ.prod τ).Smooth τ Prod.snd := by
  refine smooth_of_charts fun x => ?_
  obtain ⟨c, hc, hx⟩ := σ.cover x.1
  obtain ⟨d, hd, hy⟩ := τ.cover x.2
  have mem : x ∈ (c.prod d).source := ⟨hx, hy⟩
  refine ⟨_, prod_mem_atlas σ τ hc hd, d, hd, Prod.snd, mem, ?_, d.map_source hy, ?_⟩
  · have s := contMDiffAt_snd (I := I) (J := J) (n := ∞) (p := (c x.1, d x.2))
    rw [chartedSpaceSelf_prod] at s
    exact s
  · filter_upwards [(c.prod d).open_source.mem_nhds mem] with y h
    exact (d.left_inv h.2).symm

theorem Smooth.prodMk {ρ : DiffStructure K P} {σ : DiffStructure I M} {τ : DiffStructure J N}
    {f : P → M} {g : P → N} (hf : ρ.Smooth σ f) (hg : ρ.Smooth τ g) :
    ρ.Smooth (σ.prod τ) fun x => (f x, g x) := by
  refine smooth_of_charts fun x => ?_
  obtain ⟨b, hb, hx⟩ := ρ.cover x
  obtain ⟨c, hc, hfx⟩ := σ.cover (f x)
  obtain ⟨d, hd, hgx⟩ := τ.cover (g x)
  have h1 := hf.chartRep hb hc hx hfx
  have h2 := hg.chartRep hb hd hx hgx
  have l := b.left_inv hx
  refine ⟨b, hb, _, prod_mem_atlas σ τ hc hd, fun z => (c (f (b.symm z)), d (g (b.symm z))), hx,
    ?_, ?_, ?_⟩
  · have s := h1.prodMk h2
    rw [chartedSpaceSelf_prod] at s
    exact s
  · change (c (f (b.symm (b x))), d (g (b.symm (b x)))) ∈ c.target ×ˢ d.target
    rw [l]
    exact ⟨c.map_source hfx, d.map_source hgx⟩
  · have e1 : ∀ᶠ y in 𝓝 x, f y ∈ c.source :=
      hf.continuous.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hfx)
    have e2 : ∀ᶠ y in 𝓝 x, g y ∈ d.source :=
      hg.continuous.continuousAt.preimage_mem_nhds (d.open_source.mem_nhds hgx)
    filter_upwards [b.open_source.mem_nhds hx, e1, e2] with y h3 h4 h5
    change (f y, g y) = (c.symm (c (f (b.symm (b y)))), d.symm (d (g (b.symm (b y)))))
    rw [b.left_inv h3, c.left_inv h4, d.left_inv h5]

theorem Smooth.smoothOn {σ : DiffStructure I M} {τ : DiffStructure J N} {f : M → N}
    (h : σ.Smooth τ f) (s : Set M) : σ.SmoothOn τ f s := by
  let _ := σ.chartedSpace
  let _ := τ.chartedSpace
  exact ContMDiff.contMDiffOn h

theorem Smooth.compOn {σ : DiffStructure I M} {τ : DiffStructure J N} {ρ : DiffStructure K P}
    {g : N → P} {f : M → N} {s : Set N} (hg : τ.SmoothOn ρ g s) (hs : IsOpen s)
    (hf : σ.Smooth τ f) (hm : ∀ x, f x ∈ s) : σ.Smooth ρ (g ∘ f) := by
  let _ := σ.chartedSpace
  let _ := τ.chartedSpace
  let _ := ρ.chartedSpace
  have hg' : ContMDiffOn J K ∞ g s := hg
  intro x
  exact (hg'.contMDiffAt (hs.mem_nhds (hm x))).comp (I' := J) x (hf x)

theorem eq_of_smooth_id {σ τ : DiffStructure I M} (h1 : σ.Smooth τ id) (h2 : τ.Smooth σ id) :
    σ = τ := by
  have key : ∀ (α β : DiffStructure I M), α.Smooth β id → ∀ e ∈ α.atlas, ∀ e' ∈ β.atlas,
      ContDiffOn ℝ ∞ (I ∘ e.symm.trans e' ∘ I.symm)
        (I.symm ⁻¹' (e.symm.trans e').source ∩ range I) := by
    intro α β h e he e' he'
    have := ((α.smoothOn_iff β id univ isOpen_univ).1 (h.smoothOn univ)).2 e he e' he'
    refine this.mono fun x hx => ⟨?_, hx.2⟩
    exact ⟨hx.1.1, mem_univ _, hx.1.2⟩
  refine eq_of_subset_atlas fun e he => τ.maximal e fun c hc => ?_
  refine ⟨key σ τ h1 e he c hc, ?_⟩
  have := key τ σ h2 c hc e he
  exact this

theorem smooth_comap (τ : DiffStructure I N) {f : M → N} (hf : IsOpenEmbedding f) :
    (τ.comap f hf).Smooth τ f := by
  have h := τ.smoothOn_comap hf
  let _ := τ.chartedSpace
  let _ := (τ.comap f hf).chartedSpace
  exact contMDiffOn_univ.1 h

theorem comap_eq_of_smooth {σ : DiffStructure I M} {τ : DiffStructure I N} {f : M → N}
    (hf : IsOpenEmbedding f) (h : σ.Smooth τ f) {g : N → M} (hg : LeftInverse g f)
    (hi : τ.SmoothOn σ g (range f)) : τ.comap f hf = σ := by
  cases isEmpty_or_nonempty M
  · exact Subsingleton.elim _ _
  refine eq_of_smooth_id ?_ ?_
  · have h3 := Smooth.compOn hi hf.isOpen_range (τ.smooth_comap hf) fun x => mem_range_self x
    rwa [show g ∘ f = id from funext hg] at h3
  · have h3 := Smooth.compOn (τ.smoothOn_invFun_comap hf) hf.isOpen_range h
      fun x => mem_range_self x
    rwa [show invFun f ∘ f = id from (leftInverse_invFun hf.injective).comp_eq_id] at h3

end Novikov.DiffStructure
