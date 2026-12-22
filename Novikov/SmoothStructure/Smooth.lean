module

public import Novikov.SmoothStructure.Basic

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.DiffStructure

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

def SmoothOn (σ : DiffStructure I M) (τ : DiffStructure J N) (f : M → N) (s : Set M) : Prop :=
  letI := σ.chartedSpace
  letI := τ.chartedSpace
  ContMDiffOn I J ∞ f s

theorem smoothOn_iff (σ : DiffStructure I M) (τ : DiffStructure J N) (f : M → N) (s : Set M)
    (hs : IsOpen s) :
    σ.SmoothOn τ f s ↔ ContinuousOn f s ∧
      ∀ e ∈ σ.atlas, ∀ e' ∈ τ.atlas,
        ContDiffOn ℝ ∞ (J ∘ e' ∘ f ∘ e.symm ∘ I.symm)
          (I.symm ⁻¹' (e.target ∩ e.symm ⁻¹' (s ∩ f ⁻¹' e'.source)) ∩ range I) := by
  let _ := σ.chartedSpace
  let _ := τ.chartedSpace
  have := σ.isManifold
  have := τ.isManifold
  have me : ∀ e ∈ σ.atlas, e ∈ IsManifold.maximalAtlas I ∞ M := fun e he =>
    IsManifold.subset_maximalAtlas he
  have me' : ∀ e ∈ τ.atlas, e ∈ IsManifold.maximalAtlas J ∞ N := fun e he =>
    IsManifold.subset_maximalAtlas he
  constructor
  · intro h
    have h : ContMDiffOn I J ∞ f s := h
    refine ⟨h.continuousOn, fun e he e' he' => ?_⟩
    have := (contMDiffOn_iff_of_mem_maximalAtlas' (me e he) (me' e' he')
      (s := e.source ∩ (s ∩ f ⁻¹' e'.source)) inter_subset_left
      (fun x hx => hx.2.2)).1 (h.mono (inter_subset_right.trans inter_subset_left))
    refine this.mono ?_
    rintro y ⟨⟨hy, hys⟩, ⟨z, rfl⟩⟩
    have hy : z ∈ e.target := by simpa only [mem_preimage, I.left_inv] using hy
    have hys : e.symm z ∈ s ∩ f ⁻¹' e'.source := by
      simpa only [mem_preimage, I.left_inv] using hys
    refine ⟨e.symm z, ⟨e.map_target hy, hys⟩, ?_⟩
    change I (e (e.symm z)) = I z
    rw [e.right_inv hy]
  · rintro ⟨hc, h⟩
    change ContMDiffOn I J ∞ f s
    intro x hx
    obtain ⟨e, he, hxe⟩ := σ.cover x
    obtain ⟨e', he', hxe'⟩ := τ.cover (f x)
    have ho : IsOpen (s ∩ f ⁻¹' e'.source) := hc.isOpen_inter_preimage hs e'.open_source
    have hu : IsOpen (e.source ∩ (s ∩ f ⁻¹' e'.source)) := e.open_source.inter ho
    have : ContMDiffOn I J ∞ f (e.source ∩ (s ∩ f ⁻¹' e'.source)) := by
      refine (contMDiffOn_iff_of_mem_maximalAtlas' (me e he) (me' e' he')
        inter_subset_left (fun x hx => hx.2.2)).2 ((h e he e' he').mono ?_)
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨?_, mem_range_self (e z)⟩
      rw [mem_preimage, OpenPartialHomeomorph.extend_coe, comp_apply, I.left_inv]
      exact ⟨e.map_source hz.1, by
        rw [mem_preimage, e.left_inv hz.1]
        exact hz.2⟩
    exact (this.contMDiffAt (hu.mem_nhds ⟨hxe, hx, hxe'⟩)).contMDiffWithinAt

theorem smoothOn_of_forall_charts (σ : DiffStructure I M) (τ : DiffStructure I N) {f : M → N}
    {s : Set M} (hs : IsOpen s) (hc : ContinuousOn f s)
    (h : ∀ x ∈ s, ∃ e ∈ σ.atlas, ∃ e' ∈ τ.atlas, x ∈ e.source ∧ f x ∈ e'.source ∧
      ∀ᶠ y in 𝓝 x, y ∈ e.source → f y ∈ e'.source → e' (f y) = e y) :
    σ.SmoothOn τ f s := by
  let _ := σ.chartedSpace
  let _ := τ.chartedSpace
  have := σ.isManifold
  have := τ.isManifold
  change ContMDiffOn I I ∞ f s
  intro x hx
  obtain ⟨e, he, e', he', hxe, hxe', heq⟩ := h x hx
  have me : e ∈ IsManifold.maximalAtlas I ∞ M := IsManifold.subset_maximalAtlas he
  have me' : e' ∈ IsManifold.maximalAtlas I ∞ N := IsManifold.subset_maximalAtlas he'
  have ce : ContMDiffAt I I ∞ e x := contMDiffAt_of_mem_maximalAtlas me hxe
  have ce' : ContMDiffAt I I ∞ e'.symm (e x) := by
    have ex : e' (f x) = e x := heq.self_of_nhds hxe hxe'
    exact ex ▸ contMDiffAt_symm_of_mem_maximalAtlas me' (e'.map_source hxe')
  refine ((ce'.comp x ce).congr_of_eventuallyEq ?_).contMDiffWithinAt
  have fe : ∀ᶠ y in 𝓝 x, f y ∈ e'.source :=
    (hc.continuousAt (hs.mem_nhds hx)).preimage_mem_nhds (e'.open_source.mem_nhds hxe')
  filter_upwards [heq, e.open_source.mem_nhds hxe, fe] with y h1 h2 h3
  rw [comp_apply, ← h1 h2 h3, e'.left_inv h3]

theorem mem_atlas_comap [Nonempty M] (τ : DiffStructure I N) {f : M → N}
    (hf : IsOpenEmbedding f) {e : OpenPartialHomeomorph N H} (he : e ∈ τ.atlas) :
    (hf.toOpenPartialHomeomorph f).trans e ∈ (τ.comap f hf).atlas := by
  intro e' he'
  obtain ⟨_, e₁, h₁, rfl⟩ := he'
  set g := hf.toOpenPartialHomeomorph f with hg
  have hr : ∀ y ∈ g.target, f (g.symm y) = y := fun y hy => g.right_inv hy
  have key : ∀ a ∈ τ.atlas, ∀ b ∈ τ.atlas,
      (g.trans a).symm.trans (g.trans b) ∈ contDiffGroupoid ∞ I := by
    intro a ha b hb
    have hs : IsOpen (a.target ∩ a.symm ⁻¹' g.target) :=
      a.isOpen_inter_preimage_symm g.open_target
    refine (contDiffGroupoid ∞ I).mem_of_eqOnSource
      (closedUnderRestriction' (τ.compatible a ha b hb) hs) ⟨?_, fun x hx => ?_⟩
    · ext x
      rw [OpenPartialHomeomorph.restr_source' _ _ hs]
      constructor
      · rintro ⟨⟨hx, hy⟩, -, h⟩
        change f (g.symm (a.symm x)) ∈ b.source at h
        rw [hr _ hy] at h
        exact ⟨⟨hx, h⟩, hx, hy⟩
      · rintro ⟨⟨hx, h⟩, -, hy⟩
        refine ⟨⟨hx, hy⟩, mem_univ _, ?_⟩
        change f (g.symm (a.symm x)) ∈ b.source
        rwa [hr _ hy]
    · have hy : a.symm x ∈ g.target := hx.1.2
      change b (f (g.symm (a.symm x))) = b (a.symm x)
      rw [hr _ hy]
  exact ⟨key e he e₁ h₁, key e₁ h₁ e he⟩

theorem smoothOn_comap (τ : DiffStructure I N) {f : M → N} (hf : IsOpenEmbedding f) :
    (τ.comap f hf).SmoothOn τ f univ := by
  refine smoothOn_of_forall_charts _ _ isOpen_univ hf.continuous.continuousOn fun x _ => ?_
  have : Nonempty M := ⟨x⟩
  obtain ⟨e, he, hx⟩ := τ.cover (f x)
  refine ⟨_, τ.mem_atlas_comap hf he, e, he, ⟨mem_univ _, hx⟩, hx, ?_⟩
  exact Filter.Eventually.of_forall fun y _ _ => rfl

theorem smoothOn_invFun_comap [Nonempty M] (τ : DiffStructure I N) {f : M → N}
    (hf : IsOpenEmbedding f) : τ.SmoothOn (τ.comap f hf) (invFun f) (range f) := by
  have left : ∀ x, invFun f (f x) = x := leftInverse_invFun hf.injective
  have hc : ContinuousOn (invFun f) (range f) := by
    refine (hf.toOpenPartialHomeomorph f).continuousOn_symm.congr_mono (fun y hy => ?_)
      (by simp)
    obtain ⟨x, rfl⟩ := hy
    rw [left]
    exact ((hf.toOpenPartialHomeomorph f).left_inv (mem_univ x)).symm
  refine smoothOn_of_forall_charts _ _ hf.isOpen_range hc ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨e, he, hx⟩ := τ.cover (f x)
  refine ⟨e, he, _, τ.mem_atlas_comap hf he, hx, ?_, ?_⟩
  · rw [left]
    exact ⟨mem_univ _, hx⟩
  · refine Filter.eventually_of_mem (hf.isOpen_range.mem_nhds (mem_range_self x)) ?_
    rintro _ ⟨z, rfl⟩ _ _
    rw [left]
    rfl

end Novikov.DiffStructure
