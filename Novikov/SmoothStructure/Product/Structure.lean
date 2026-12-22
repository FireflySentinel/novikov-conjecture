module

public import Novikov.SmoothStructure.Smooth
public import OAI.GeometricTopology.InvarianceOfDomain.Embeddings

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.DiffStructure

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

theorem eq_of_subset_atlas {σ τ : DiffStructure I M} (h : σ.atlas ⊆ τ.atlas) : σ = τ := by
  refine DiffStructure.ext (h.antisymm fun e he => σ.maximal e fun e' he' => ?_)
  exact τ.compatible e he e' (h he')

theorem mem_atlas_of_cover (σ : DiffStructure I M) {S : Set (OpenPartialHomeomorph M H)}
    (hS : S ⊆ σ.atlas) (cov : ∀ x : M, ∃ e ∈ S, x ∈ e.source)
    {e : OpenPartialHomeomorph M H}
    (h : ∀ e' ∈ S, e.symm.trans e' ∈ contDiffGroupoid ∞ I) : e ∈ σ.atlas := by
  refine σ.maximal e fun e₁ he₁ => ?_
  refine (contDiffGroupoid ∞ I).locality fun y hy => ?_
  obtain ⟨c, hc, hyc⟩ := cov (e.symm y)
  set s := e.target ∩ e.symm ⁻¹' c.source with hs
  have so : IsOpen s := e.isOpen_inter_preimage_symm c.open_source
  refine ⟨s, so, ⟨hy.1, hyc⟩, ?_⟩
  have h1 : (e.symm.trans c).trans (c.symm.trans e₁) ∈ contDiffGroupoid ∞ I :=
    (contDiffGroupoid ∞ I).trans (h c hc) (σ.compatible c (hS hc) e₁ he₁)
  refine (contDiffGroupoid ∞ I).mem_of_eqOnSource (closedUnderRestriction' h1 so)
    ⟨?_, fun z hz => ?_⟩
  · ext z
    rw [OpenPartialHomeomorph.restr_source' _ _ so, OpenPartialHomeomorph.restr_source' _ _ so]
    simp only [mem_inter_iff, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source, mem_preimage, OpenPartialHomeomorph.coe_trans,
      comp_apply, hs]
    constructor
    · rintro ⟨⟨-, h2⟩, hz, hzc⟩
      refine ⟨⟨⟨hz, hzc⟩, ?_, ?_⟩, hz, hzc⟩
      · exact c.map_source hzc
      · rw [c.left_inv hzc]; exact h2
    · rintro ⟨⟨⟨hz, hzc⟩, -, h2⟩, -⟩
      rw [c.left_inv hzc] at h2
      exact ⟨⟨hz, h2⟩, hz, hzc⟩
  · have hzc : e.symm z ∈ c.source := by
      have := hz.2
      rw [interior_eq_iff_isOpen.2 so] at this
      exact this.2
    change e₁ (e.symm z) = e₁ (c.symm (c (e.symm z)))
    rw [c.left_inv hzc]

theorem mem_atlas_of_eqOnSource (σ : DiffStructure I M) {e e' : OpenPartialHomeomorph M H}
    (he : e ∈ σ.atlas) (h : e' ≈ e) : e' ∈ σ.atlas := by
  refine σ.maximal e' fun c hc => ?_
  exact (contDiffGroupoid ∞ I).mem_of_eqOnSource (σ.compatible e he c hc)
    (OpenPartialHomeomorph.EqOnSource.trans' (OpenPartialHomeomorph.EqOnSource.symm' h)
      (Setoid.refl c))

theorem atlas_nonempty_of_isEmpty [IsEmpty M] (σ : DiffStructure I M)
    (e : OpenPartialHomeomorph M H) : e ∈ σ.atlas := by
  refine σ.maximal e fun e' _ => ?_
  have h : (e.symm.trans e').source = ∅ := by
    refine eq_empty_of_forall_notMem fun y hy => ?_
    exact isEmptyElim (e.symm y)
  refine (contDiffGroupoid ∞ I).locality fun y hy => ?_
  rw [h] at hy
  exact hy.elim

instance [IsEmpty M] : Subsingleton (DiffStructure I M) :=
  ⟨fun _ τ => eq_of_subset_atlas fun e _ => τ.atlas_nonempty_of_isEmpty e⟩

theorem mem_atlas_comap_iff [Nonempty M] (τ : DiffStructure I N) {f : M → N}
    (hf : IsOpenEmbedding f) (e : OpenPartialHomeomorph M H) :
    e ∈ (τ.comap f hf).atlas ↔ (hf.toOpenPartialHomeomorph f).symm.trans e ∈ τ.atlas := by
  set g := hf.toOpenPartialHomeomorph f with hg
  have gsrc : g.source = univ := by simp [hg]
  have hr : ∀ y ∈ g.target, f (g.symm y) = y := fun y hy => g.right_inv hy
  have hl : ∀ x, g.symm (f x) = x := fun x => g.left_inv (by rw [gsrc]; trivial)
  have step : ∀ c ∈ τ.atlas, (g.trans c) ∈ (τ.comap f hf).atlas := fun c hc =>
    τ.mem_atlas_comap hf hc
  constructor
  · intro he
    refine τ.maximal _ fun c hc => ?_
    have h := (τ.comap f hf).compatible e he _ (step c hc)
    refine (contDiffGroupoid ∞ I).mem_of_eqOnSource h ⟨?_, fun x hx => ?_⟩
    · ext x
      simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_symm,
        OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.symm_toPartialEquiv, mem_inter_iff, mem_preimage,
        OpenPartialHomeomorph.coe_trans, comp_apply, gsrc, mem_univ, true_and]
      change (x ∈ e.target ∧ e.symm x ∈ g.source) ∧ g (e.symm x) ∈ c.source ↔
        x ∈ e.target ∧ g (e.symm x) ∈ c.source
      rw [gsrc]
      simp
    · rfl
  · intro he
    refine (τ.comap f hf).mem_atlas_of_cover (S := {d | ∃ c ∈ τ.atlas, d = g.trans c})
      (fun d ⟨c, hc, hd⟩ => hd ▸ step c hc) (fun x => ?_) ?_
    · obtain ⟨c, hc, hx⟩ := τ.cover (f x)
      exact ⟨_, ⟨c, hc, rfl⟩, ⟨by simp [gsrc], hx⟩⟩
    · rintro _ ⟨c, hc, rfl⟩
      have h := τ.compatible _ he c hc
      refine (contDiffGroupoid ∞ I).mem_of_eqOnSource h ⟨?_, fun x hx => rfl⟩
      ext x
      change x ∈ e.target ∧ e.symm x ∈ g.source ∩ g ⁻¹' c.source ↔
        (x ∈ e.target ∧ e.symm x ∈ g.source) ∧ g (e.symm x) ∈ c.source
      exact and_assoc.symm

theorem comap_comp (τ : DiffStructure I P) {f : M → N} {g : N → P} (hf : IsOpenEmbedding f)
    (hg : IsOpenEmbedding g) :
    (τ.comap g hg).comap f hf = τ.comap (g ∘ f) (hg.comp hf) := by
  cases isEmpty_or_nonempty M
  · exact Subsingleton.elim _ _
  have : Nonempty N := ⟨f (Classical.arbitrary M)⟩
  refine eq_of_subset_atlas fun e he => ?_
  rw [mem_atlas_comap_iff] at he ⊢
  rw [mem_atlas_comap_iff] at he
  set a := hf.toOpenPartialHomeomorph f with ha
  set b := hg.toOpenPartialHomeomorph g with hb
  set c := (hg.comp hf).toOpenPartialHomeomorph (g ∘ f) with hc
  have asrc : a.source = univ := by simp [ha]
  have bsrc : b.source = univ := by simp [hb]
  have csrc : c.source = univ := by simp [hc]
  have key : c.symm.trans e ≈ (b.symm.trans a.symm).trans e := by
    refine OpenPartialHomeomorph.EqOnSource.trans' ?_ (Setoid.refl e)
    have l : ∀ x, c.symm (g (f x)) = x := fun x => c.left_inv (by rw [csrc]; trivial)
    have la : ∀ x, a.symm (f x) = x := fun x => a.left_inv (by rw [asrc]; trivial)
    have lb : ∀ y, b.symm (g y) = y := fun y => b.left_inv (by rw [bsrc]; trivial)
    have ct : c.target = range (g ∘ f) := by simp [hc]
    have bt : b.target = range g := by simp [hb]
    have at' : a.target = range f := by simp [ha]
    have src : c.symm.source = (b.symm.trans a.symm).source := by
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.symm_source, ct, bt, at']
      ext z
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨⟨f x, rfl⟩, ?_⟩
        rw [mem_preimage, comp_apply, lb]
        exact mem_range_self x
      · rintro ⟨⟨y, rfl⟩, h⟩
        rw [mem_preimage, lb] at h
        obtain ⟨x, rfl⟩ := h
        exact mem_range_self x
    refine ⟨src, fun z hz => ?_⟩
    rw [OpenPartialHomeomorph.symm_source, ct] at hz
    obtain ⟨x, rfl⟩ := hz
    change c.symm (g (f x)) = a.symm (b.symm (g (f x)))
    rw [l, lb, la]
  rw [OpenPartialHomeomorph.trans_assoc b.symm] at key
  exact τ.mem_atlas_of_eqOnSource he key

theorem comap_id (τ : DiffStructure I M) : τ.comap id IsOpenEmbedding.id = τ := by
  cases isEmpty_or_nonempty M
  · exact Subsingleton.elim _ _
  refine (eq_of_subset_atlas fun e he => ?_).symm
  rw [mem_atlas_comap_iff]
  set a := (IsOpenEmbedding.id : IsOpenEmbedding (id : M → M)).toOpenPartialHomeomorph id with ha
  have asrc : a.source = univ := by simp [ha]
  have atgt : a.target = univ := by simp [ha]
  have asymm : ∀ x, a.symm x = x := fun x => by
    have := a.right_inv (x := x) (by rw [atgt]; trivial)
    exact this
  refine τ.maximal _ fun c hc => ?_
  have h : (a.symm.trans e).symm ≈ e.symm := by
    refine OpenPartialHomeomorph.EqOnSource.symm' ⟨?_, fun x _ => ?_⟩
    · ext x
      change x ∈ a.target ∧ a.symm x ∈ e.source ↔ x ∈ e.source
      rw [atgt, asymm]
      simp
    · change e (a.symm x) = e x
      rw [asymm]
  exact (contDiffGroupoid ∞ I).mem_of_eqOnSource (τ.compatible e he c hc)
    (OpenPartialHomeomorph.EqOnSource.trans' h (Setoid.refl c))

theorem eq_of_cover {σ τ : DiffStructure I M} (S : Set (OpenPartialHomeomorph M H))
    (hσ : S ⊆ σ.atlas) (hτ : S ⊆ τ.atlas) (cov : ∀ x : M, ∃ e ∈ S, x ∈ e.source) : σ = τ :=
  eq_of_subset_atlas fun _ he => τ.mem_atlas_of_cover hτ cov fun _ hc =>
    σ.compatible _ he _ (hσ hc)

theorem prod_mem_atlas (σ : DiffStructure I M) (τ : DiffStructure J N)
    {c : OpenPartialHomeomorph M H} {d : OpenPartialHomeomorph N H'} (hc : c ∈ σ.atlas)
    (hd : d ∈ τ.atlas) : c.prod d ∈ (σ.prod τ).atlas := by
  let _ := σ.chartedSpace
  let _ := τ.chartedSpace
  have := σ.isManifold
  have := τ.isManifold
  exact IsManifold.subset_maximalAtlas (I := I.prod J) (n := ∞) ⟨c, hc, d, hd, rfl⟩

theorem comap_prod {M' N' : Type*} [TopologicalSpace M'] [TopologicalSpace N']
    (σ : DiffStructure I M') (τ : DiffStructure J N') {f : M → M'} {g : N → N'}
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g) :
    (σ.prod τ).comap (Prod.map f g) (hf.prodMap hg) = (σ.comap f hf).prod (τ.comap g hg) := by
  cases isEmpty_or_nonempty (M × N)
  · exact Subsingleton.elim _ _
  have : Nonempty M := ⟨(Classical.arbitrary (M × N)).1⟩
  have : Nonempty N := ⟨(Classical.arbitrary (M × N)).2⟩
  set a := hf.toOpenPartialHomeomorph f with ha
  set b := hg.toOpenPartialHomeomorph g with hb
  set k := (hf.prodMap hg).toOpenPartialHomeomorph (Prod.map f g) with hk
  have asrc : a.source = univ := by simp [ha]
  have bsrc : b.source = univ := by simp [hb]
  have ksrc : k.source = univ := by simp [hk]
  refine (eq_of_cover
    {e | ∃ c ∈ σ.atlas, ∃ d ∈ τ.atlas, e = (a.trans c).prod (b.trans d)} ?_ ?_ ?_).symm
  · rintro _ ⟨c, hc, d, hd, rfl⟩
    exact prod_mem_atlas _ _ (σ.mem_atlas_comap hf hc) (τ.mem_atlas_comap hg hd)
  · rintro _ ⟨c, hc, d, hd, rfl⟩
    have h := (σ.prod τ).mem_atlas_comap (hf.prodMap hg) (prod_mem_atlas σ τ hc hd)
    rw [← hk] at h
    refine mem_atlas_of_eqOnSource _ h ⟨?_, fun x _ => rfl⟩
    ext x
    change x.1 ∈ (a.trans c).source ∧ x.2 ∈ (b.trans d).source ↔
      x ∈ k.source ∧ f x.1 ∈ c.source ∧ g x.2 ∈ d.source
    change (x.1 ∈ a.source ∧ f x.1 ∈ c.source) ∧ (x.2 ∈ b.source ∧ g x.2 ∈ d.source) ↔ _
    simp [asrc, bsrc, ksrc]
  · intro x
    obtain ⟨c, hc, hx⟩ := σ.cover (f x.1)
    obtain ⟨d, hd, hy⟩ := τ.cover (g x.2)
    refine ⟨_, ⟨c, hc, d, hd, rfl⟩, ?_⟩
    exact ⟨⟨by simp [asrc], hx⟩, ⟨by simp [bsrc], hy⟩⟩

theorem isImbedding_of_near_univ {σ : DiffStructure I M} {τ : DiffStructure I N} {f : M → N}
    (h : σ.IsImbeddingNear τ f univ) : σ.IsImbedding τ f := by
  obtain ⟨U, hU, hf, e⟩ := h
  have hU' : ∀ x, x ∈ U := fun x => hU (mem_univ x)
  let k : M → U := fun x => ⟨x, hU' x⟩
  have hk : IsOpenEmbedding k :=
    (show M ≃ₜ U from
      { toFun := k
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := continuous_subtype_val }).isOpenEmbedding
  have ff : IsOpenEmbedding f := hf.comp hk
  refine ⟨ff, ?_⟩
  have h2 := congrArg (fun ρ : DiffStructure I U => ρ.comap k hk) e
  simp only [restrict, comap_comp] at h2
  have h3 : (Subtype.val ∘ k : M → M) = id := rfl
  simp only [h3, comap_id] at h2
  exact h2

end Novikov.DiffStructure

namespace Novikov

section Boundary

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]

theorem mem_interior_range_of_chart {e e' : OpenPartialHomeomorph M H} {x : M}
    (hx : x ∈ e.source) (hx' : x ∈ e'.source) (h : I (e x) ∈ interior (range I)) :
    I (e' x) ∈ interior (range I) := by
  set W := interior (range I) ∩ I.symm ⁻¹' (e.target ∩ e.symm ⁻¹' e'.source) with hW
  have Wo : IsOpen W := isOpen_interior.inter
    ((e.isOpen_inter_preimage_symm e'.open_source).preimage I.continuous_symm)
  have mem : I (e x) ∈ W := by
    refine ⟨h, ?_, ?_⟩
    · rw [I.left_inv]; exact e.map_source hx
    · change e.symm (I.symm (I (e x))) ∈ e'.source
      rw [I.left_inv, e.left_inv hx]; exact hx'
  have back : ∀ v ∈ W, I (I.symm v) = v := fun v hv => I.right_inv (interior_subset hv.1)
  let f : E → E := I ∘ e' ∘ e.symm ∘ I.symm
  have fc : ContinuousOn f W := by
    refine I.continuous.comp_continuousOn (e'.continuousOn.comp
      (e.continuousOn_symm.comp I.continuous_symm.continuousOn fun v hv => hv.2.1) fun v hv => ?_)
    exact hv.2.2
  have fi : InjOn f W := by
    intro v hv w hw hvw
    have h1 := e'.injOn hv.2.2 hw.2.2 (I.injective hvw)
    have h2 := e.symm.injOn hv.2.1 hw.2.1 h1
    rw [← back v hv, ← back w hw, h2]
  have fo : IsOpen (f '' W) :=
    OAI.GeometricTopology.InvarianceOfDomain.open_eqdim rfl fc fi Wo
  refine interior_maximal ?_ fo ⟨_, mem, ?_⟩
  · rintro _ ⟨v, -, rfl⟩
    exact mem_range_self _
  · change I (e' (e.symm (I.symm (I (e x))))) = I (e' x)
    rw [I.left_inv, e.left_inv hx]

theorem mem_boundary_iff_of_chart [ChartedSpace H M] {e : OpenPartialHomeomorph M H} {x : M}
    (hx : x ∈ e.source) : x ∈ I.boundary M ↔ I (e x) ∈ frontier (range I) := by
  have key : ∀ v : E, v ∈ range I → (v ∈ frontier (range I) ↔ v ∉ interior (range I)) := by
    intro v hv
    rw [I.isClosed_range.frontier_eq]
    exact ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩
  change I (chartAt H x x) ∈ frontier (range I) ↔ _
  rw [key _ (mem_range_self _), key _ (mem_range_self _)]
  exact not_congr ⟨mem_interior_range_of_chart (mem_chart_source H x) hx,
    mem_interior_range_of_chart hx (mem_chart_source H x)⟩

theorem DiffStructure.boundary_eq [ChartedSpace H M] (σ : DiffStructure I M) :
    σ.boundary = I.boundary M := by
  ext x
  obtain ⟨e, he, hx⟩ := σ.cover x
  rw [mem_boundary_iff_of_chart hx]
  let _ := σ.chartedSpace
  exact mem_boundary_iff_of_chart hx

end Boundary

end Novikov
