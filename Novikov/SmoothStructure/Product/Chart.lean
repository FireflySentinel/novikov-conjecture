module

public import Novikov.SmoothStructure.ExtendCompact
public import Novikov.SmoothStructure.Product.Handles
public import Novikov.SmoothStructure.Product.Tube
public import Novikov.SmoothStructure.Handle.Quotient

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff

namespace Novikov

open DiffStructure

theorem exists_fixed_tube {X : Type*} [TopologicalSpace X] {S : Set X}
    {Z : Set (X × unitInterval)} (hZ : IsOpen Z) (h : S ×ˢ univ ⊆ Z) :
    ∃ N : Set X, IsOpen N ∧ S ⊆ N ∧ N ×ˢ univ ⊆ Z := by
  refine ⟨{x | ∀ t : unitInterval, (x, t) ∈ Z}, ?_, fun x hx t => h ⟨hx, mem_univ _⟩,
    fun z hz => hz.1 z.2⟩
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := x)
    (P := fun x t => (x, t) ∈ Z) fun t _ => hZ.mem_nhds (hx t)
  exact this.mono fun y hy t => hy t (mem_univ _)

namespace DiffStructure

variable {E H E' H' E'' H'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {K : ModelWithCorners ℝ E'' H''}
  {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

theorem SmoothOn.trans {α : DiffStructure I M} {β : DiffStructure J N} {γ : DiffStructure K P}
    {f : M → N} {g : N → P} {s : Set M} {t : Set N} (hf : α.SmoothOn β f s)
    (hg : β.SmoothOn γ g t) (h : MapsTo f s t) : α.SmoothOn γ (g ∘ f) s := by
  let _ := α.chartedSpace
  let _ := β.chartedSpace
  let _ := γ.chartedSpace
  have a : ContMDiffOn I J ∞ f s := hf
  have b : ContMDiffOn J K ∞ g t := hg
  exact b.comp a h

theorem SmoothOn.restrictSet {α : DiffStructure I M} {β : DiffStructure J N} {f : M → N}
    {s t : Set M} (h : α.SmoothOn β f s) (hst : t ⊆ s) : α.SmoothOn β f t := by
  let _ := α.chartedSpace
  let _ := β.chartedSpace
  have a : ContMDiffOn I J ∞ f s := h
  exact a.mono hst

theorem SmoothOn.of_eqOn {α : DiffStructure I M} {β : DiffStructure J N} {f g : M → N}
    {s : Set M} (h : α.SmoothOn β f s) (e : ∀ y ∈ s, g y = f y) : α.SmoothOn β g s := by
  let _ := α.chartedSpace
  let _ := β.chartedSpace
  have a : ContMDiffOn I J ∞ f s := h
  exact a.congr e

theorem restrict_eq_of_smoothOn {σ τ : DiffStructure I M} {O : Opens M}
    (h1 : σ.SmoothOn τ id O) (h2 : τ.SmoothOn σ id O) : σ.restrict O = τ.restrict O := by
  cases isEmpty_or_nonempty O
  · exact Subsingleton.elim _ _
  have v : IsOpenEmbedding (Subtype.val : O → M) := O.isOpen.isOpenEmbedding_subtypeVal
  have key : ∀ α β : DiffStructure I M, α.SmoothOn β id O →
      (α.restrict O).Smooth (β.restrict O) id := by
    intro α β h
    have a : (α.restrict O).Smooth β (id ∘ Subtype.val) :=
      Smooth.compOn h O.isOpen (α.smooth_comap v) fun x => x.2
    have b := β.smoothOn_invFun_comap v
    have c := Smooth.compOn b v.isOpen_range a fun x => ⟨x, rfl⟩
    have e : invFun (Subtype.val : O → M) ∘ id ∘ Subtype.val = id :=
      (leftInverse_invFun v.injective).comp_eq_id
    rw [e] at c
    exact c
  exact eq_of_smooth_id (key σ τ h1) (key τ σ h2)

theorem restrict_eq_of_forall {σ τ : DiffStructure I M} {A : Opens M}
    (h : ∀ y ∈ A, ∃ O : Opens M, y ∈ O ∧ σ.restrict O = τ.restrict O) :
    σ.restrict A = τ.restrict A := by
  choose O hy he using h
  refine eq_of_restrict_cover (ι := A) (fun a => ⟨Subtype.val ⁻¹' (O a.1 a.2 : Set M),
    (O a.1 a.2).isOpen.preimage continuous_subtype_val⟩) (fun a => ⟨a, hy a.1 a.2⟩) fun a => ?_
  simp only [DiffStructure.restrict, comap_comp]
  exact comap_eq_of_eq_restrict (he a.1 a.2) _ fun w => w.2

theorem restrict_comap_homeomorph {α β : DiffStructure I M} (φ : M ≃ₜ M) {O : Opens M}
    (h1 : α.SmoothOn β φ O) (h2 : β.SmoothOn α φ.symm (φ '' O)) :
    (β.comap φ φ.isOpenEmbedding).restrict O = α.restrict O := by
  cases isEmpty_or_nonempty M
  · exact Subsingleton.elim _ _
  have s1 : (β.comap φ φ.isOpenEmbedding).SmoothOn β φ univ :=
    β.smoothOn_comap φ.isOpenEmbedding
  have s2 : β.SmoothOn (β.comap φ φ.isOpenEmbedding) φ.symm univ := by
    have k := β.smoothOn_invFun_comap φ.isOpenEmbedding
    have e : invFun φ = φ.symm := by
      funext z
      refine φ.injective ?_
      rw [φ.apply_symm_apply]
      exact invFun_eq (φ.surjective z)
    rw [e, φ.surjective.range_eq] at k
    exact k
  have id1 : φ.symm ∘ φ = id := funext φ.symm_apply_apply
  refine restrict_eq_of_smoothOn ?_ ?_
  · rw [← id1]
    exact SmoothOn.trans (s1.restrictSet (subset_univ _)) h2 (mapsTo_image _ _)
  · rw [← id1]
    exact SmoothOn.trans h1 s2 (mapsTo_univ _ _)

end DiffStructure

namespace DiffStructure

section Std

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]

def stdSet (σ : DiffStructure I M) (Θ : DiffStructure (I.prod (𝓡∂ 1)) (M × unitInterval)) :
    Set M :=
  ⋃₀ {Y | ∃ h : IsOpen Y, Θ.restrict ⟨Y ×ˢ univ, h.prod isOpen_univ⟩
    = (σ.prod interval).restrict ⟨Y ×ˢ univ, h.prod isOpen_univ⟩}

theorem isOpen_stdSet (σ : DiffStructure I M)
    (Θ : DiffStructure (I.prod (𝓡∂ 1)) (M × unitInterval)) : IsOpen (stdSet σ Θ) :=
  isOpen_sUnion fun _ h => h.1

theorem subset_stdSet {σ : DiffStructure I M}
    {Θ : DiffStructure (I.prod (𝓡∂ 1)) (M × unitInterval)} {Y : Set M} (hY : IsOpen Y)
    (h : Θ.restrict ⟨Y ×ˢ univ, hY.prod isOpen_univ⟩
      = (σ.prod interval).restrict ⟨Y ×ˢ univ, hY.prod isOpen_univ⟩) : Y ⊆ stdSet σ Θ :=
  subset_sUnion_of_mem ⟨hY, h⟩

theorem restrict_stdSet (σ : DiffStructure I M)
    (Θ : DiffStructure (I.prod (𝓡∂ 1)) (M × unitInterval)) :
    Θ.restrict ⟨stdSet σ Θ ×ˢ univ, (isOpen_stdSet σ Θ).prod isOpen_univ⟩
      = (σ.prod interval).restrict
        ⟨stdSet σ Θ ×ˢ univ, (isOpen_stdSet σ Θ).prod isOpen_univ⟩ := by
  refine restrict_eq_of_forall fun y hy => ?_
  obtain ⟨Y, ⟨hY, e⟩, m⟩ := hy.1
  exact ⟨⟨Y ×ˢ univ, hY.prod isOpen_univ⟩, ⟨m, mem_univ _⟩, e⟩

theorem restrict_eq_of_comap_eq {N : Type*} [TopologicalSpace N] {α β : DiffStructure I M}
    {j : N → M} (hj : IsOpenEmbedding j) (h : α.comap j hj = β.comap j hj) {O : Opens M}
    (hO : (O : Set M) ⊆ range j) : α.restrict O = β.restrict O := by
  have v : IsOpenEmbedding (Subtype.val : O → M) := O.isOpen.isOpenEmbedding_subtypeVal
  choose k hk using fun x : O => hO x.2
  have ko : IsOpenEmbedding k := by
    refine IsOpenEmbedding.of_comp k hj ?_
    have e : j ∘ k = Subtype.val := funext hk
    rw [e]
    exact v
  have := congrArg (fun τ : DiffStructure I N => τ.comap k ko) h
  simp only [comap_comp] at this
  have e : j ∘ k = Subtype.val := funext hk
  simp only [e] at this
  exact this

theorem boundary_comap [FiniteDimensional ℝ E] {N : Type*} [TopologicalSpace N]
    (τ : DiffStructure I M) {f : N → M} (hf : IsOpenEmbedding f) :
    (τ.comap f hf).boundary = f ⁻¹' τ.boundary := by
  ext x
  have : Nonempty N := ⟨x⟩
  obtain ⟨c, hc, hx⟩ := τ.cover (f x)
  set g := hf.toOpenPartialHomeomorph f with hg
  have h1 : f x ∈ τ.boundary ↔ I (c (f x)) ∈ frontier (range I) := by
    let _ := τ.chartedSpace
    exact mem_boundary_iff_of_chart hx
  have h2 : x ∈ (τ.comap f hf).boundary ↔ I ((g.trans c) x) ∈ frontier (range I) := by
    let _ := (τ.comap f hf).chartedSpace
    exact mem_boundary_iff_of_chart (e := g.trans c) ⟨by simp [hg], hx⟩
  rw [mem_preimage, h1, h2]
  rfl

end Std

theorem smoothOn_ofChartedSpace {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J ∞ N] {f : M → N} {s : Set M} (hs : IsOpen s)
    (h : ContMDiffOn I J ∞ f s) :
    (ofChartedSpace I M).SmoothOn (ofChartedSpace J N) f s := by
  refine (smoothOn_iff_restrict _ _ f ⟨s, hs⟩).2 (smooth_of_charts fun x => ?_)
  have v : IsOpenEmbedding (Subtype.val : (⟨s, hs⟩ : Opens M) → M) :=
    hs.isOpenEmbedding_subtypeVal
  have : Nonempty (⟨s, hs⟩ : Opens M) := ⟨x⟩
  have mc : chartAt H x.1 ∈ IsManifold.maximalAtlas I ∞ M := IsManifold.chart_mem_maximalAtlas _
  have mc' : chartAt H' (f x.1) ∈ IsManifold.maximalAtlas J ∞ N :=
    IsManifold.chart_mem_maximalAtlas _
  have hx := mem_chart_source H x.1
  have hf := mem_chart_source H' (f x.1)
  have fx : ContMDiffAt I J ∞ f x.1 := h.contMDiffAt (hs.mem_nhds x.2)
  have m1 : chartAt H x.1 ∈ (ofChartedSpace I M).atlas := mc
  have m2 : chartAt H' (f x.1) ∈ (ofChartedSpace J N).atlas := mc'
  set g := v.toOpenPartialHomeomorph (Subtype.val : (⟨s, hs⟩ : Opens M) → M) with hg
  refine ⟨_, (ofChartedSpace I M).mem_atlas_comap v m1, _, m2,
    chartAt H' (f x.1) ∘ f ∘ (chartAt H x.1).symm, ⟨by simp, hx⟩, ?_, ?_, ?_⟩
  · change ContMDiffAt I J ∞ (chartAt H' (f x.1) ∘ f ∘ (chartAt H x.1).symm) (chartAt H x.1 x.1)
    refine ContMDiffAt.comp (I' := J) _ ?_ (ContMDiffAt.comp (I' := I) _ ?_
      (contMDiffAt_symm_of_mem_maximalAtlas mc ((chartAt H x.1).map_source hx)))
    · change ContMDiffAt J J ∞ (chartAt H' (f x.1))
        (f ((chartAt H x.1).symm (chartAt H x.1 x.1)))
      rw [(chartAt H x.1).left_inv hx]
      exact contMDiffAt_of_mem_maximalAtlas mc' hf
    · rw [(chartAt H x.1).left_inv hx]
      exact fx
  · change chartAt H' (f x.1) (f ((chartAt H x.1).symm (chartAt H x.1 x.1)))
      ∈ (chartAt H' (f x.1)).target
    rw [(chartAt H x.1).left_inv hx]
    exact (chartAt H' (f x.1)).map_source hf
  · have e1 : ∀ᶠ y : (⟨s, hs⟩ : Opens M) in 𝓝 x, y.1 ∈ (chartAt H x.1).source :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds
        ((chartAt H x.1).open_source.mem_nhds hx)
    have e2 : ∀ᶠ y : (⟨s, hs⟩ : Opens M) in 𝓝 x, f y.1 ∈ (chartAt H' (f x.1)).source :=
      (fx.continuousAt.comp continuous_subtype_val.continuousAt).preimage_mem_nhds
        ((chartAt H' (f x.1)).open_source.mem_nhds hf)
    filter_upwards [e1, e2] with y h1 h2
    change f y.1 = (chartAt H' (f x.1)).symm (chartAt H' (f x.1)
      (f ((chartAt H x.1).symm (chartAt H x.1 y.1))))
    rw [(chartAt H x.1).left_inv h1, (chartAt H' (f x.1)).left_inv h2]

end DiffStructure

theorem surjective_of_eq_id_outside {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [Nontrivial F] {f : F → F} (hf : Continuous f) (hi : Injective f)
    {R : ℝ} (h : ∀ y, R < ‖y‖ → f y = y) : Surjective f := by
  have o : IsOpen (range f) := by
    rw [← image_univ]
    exact OAI.GeometricTopology.InvarianceOfDomain.open_eqdim rfl hf.continuousOn hi.injOn
      isOpen_univ
  have far : EqOn f id (closure {y | R < ‖y‖}) := EqOn.closure (fun y hy => h y hy) hf continuous_id
  have e : range f = f '' closedBall 0 R ∪ closure {y | R < ‖y‖} := by
    refine Subset.antisymm ?_ (union_subset (image_subset_range _ _) fun y hy => ⟨y, far hy⟩)
    rintro _ ⟨y, rfl⟩
    by_cases hy : ‖y‖ ≤ R
    · exact Or.inl ⟨y, mem_closedBall_zero_iff.2 hy, rfl⟩
    · have m : y ∈ closure {y : F | R < ‖y‖} := subset_closure (not_le.1 hy)
      exact Or.inr (by rwa [far m])
  have c : IsClosed (range f) := by
    have := FiniteDimensional.proper_real F
    rw [e]
    exact (((isCompact_closedBall 0 R).image hf).isClosed).union isClosed_closure
  rw [← range_eq_univ]
  exact IsClopen.eq_univ ⟨c, o⟩ (range_nonempty f)


theorem exists_concordance_pull {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace (m + 1)) M]
    (hb : (manifoldModel (m + 1)).boundary M = ∅)
    {σ σ₁ : DiffStructure (manifoldModel (m + 1)) M} (Γ : σ.Concordance σ₁)
    (hΓ0 : Γ.total.AgreeNear (σ.prod interval) (univ ×ˢ {0}))
    (g : (M × unitInterval) ≃ₜ (M × unitInterval))
    (g0 : ∃ Z : Set (M × unitInterval), IsOpen Z ∧ univ ×ˢ {0} ⊆ Z ∧ ∀ z ∈ Z, g z = z)
    (g1 : ∀ x : M, (g (x, 1)).2 = 1) (g1' : ∀ x : M, (g.symm (x, 1)).2 = 1) :
    ∃ (σ₂ : DiffStructure (manifoldModel (m + 1)) M) (Γ' : σ.Concordance σ₂),
      Γ'.total = Γ.total.comap g g.isOpenEmbedding ∧
      Γ'.total.AgreeNear (σ.prod interval) (univ ×ˢ {0}) := by
  set Θ := Γ.total.comap g g.isOpenEmbedding with hΘ
  obtain ⟨Z, hZ, subZ, fixZ⟩ := g0
  obtain ⟨P, hP, eP⟩ := hΓ0
  let k : M ≃ₜ M :=
    { toFun := fun x => (g (x, 1)).1
      invFun := fun x => (g.symm (x, 1)).1
      left_inv := fun x => by
        have e : ((g (x, 1)).1, (1 : unitInterval)) = g (x, 1) := Prod.ext rfl (g1 x).symm
        change (g.symm ((g (x, 1)).1, 1)).1 = x
        rw [e, g.symm_apply_apply]
      right_inv := fun x => by
        have e : ((g.symm (x, 1)).1, (1 : unitInterval)) = g.symm (x, 1) :=
          Prod.ext rfl (g1' x).symm
        change (g ((g.symm (x, 1)).1, 1)).1 = x
        rw [e, g.apply_symm_apply]
      continuous_toFun := continuous_fst.comp (g.continuous.comp
        (continuous_id.prodMk continuous_const))
      continuous_invFun := continuous_fst.comp (g.symm.continuous.comp
        (continuous_id.prodMk continuous_const)) }
  have bd : σ.boundary = ∅ := (DiffStructure.boundary_eq σ).trans hb
  let O : Opens (M × unitInterval) := ⟨Z ∩ P, hZ.inter P.isOpen⟩
  have v : IsOpenEmbedding (Subtype.val : O → M × unitInterval) :=
    O.isOpen.isOpenEmbedding_subtypeVal
  have eO : Θ.restrict O = (σ.prod interval).restrict O := by
    change Θ.comap _ v = (σ.prod interval).comap _ v
    rw [hΘ, comap_comp]
    have c : g ∘ (Subtype.val : O → M × unitInterval) = Subtype.val :=
      funext fun w => fixZ _ w.2.1
    simp only [c]
    exact comap_eq_of_eq_restrict eP v fun w => w.2.2
  have zero : univ ×ˢ {0} ⊆ (O : Set (M × unitInterval)) := fun z hz => ⟨subZ hz, hP hz⟩
  have corners : Θ.HasProductCorners σ.boundary interval.boundary := by
    rw [bd]
    intro c hc z hz
    have : Nonempty (M × unitInterval) := ⟨z⟩
    set e := g.isOpenEmbedding.toOpenPartialHomeomorph g with he
    have mm := (mem_atlas_comap_iff Γ.total g.isOpenEmbedding c).1 hc
    have gz : e.symm (g z) = z := e.left_inv (by simp [he])
    have q := Γ.corners _ mm (g z) ⟨by simp, by
      change e.symm (g z) ∈ c.source
      rwa [gz]⟩
    change (manifoldModel (m + 1) (c (e.symm (g z))).1 ∈ _ ∧ (𝓡∂ 1) (c (e.symm (g z))).2 ∈ _)
      ↔ _ at q
    rw [gz, bd] at q
    exact q.trans ⟨fun a => a.1.elim, fun a => a.1.elim⟩
  have s0 : σ.IsSliceOf Θ 0 :=
    (isSliceOf_prod σ interval 0).of_restrict_eq eO.symm fun x => zero ⟨mem_univ _, mem_singleton _⟩
  have s1 : (σ₁.comap k k.isOpenEmbedding).IsSliceOf Θ 1 :=
    Γ.slice_one.comap (f := k) k.isOpenEmbedding g.isOpenEmbedding fun x =>
      Prod.ext rfl (g1 x)
  exact ⟨_, ⟨Θ, corners, s0, s1⟩, rfl, O, zero, eO⟩

theorem exists_handle_isotopy {m k n : ℕ} (hm : 5 ≤ k + n) {M : Type*} [MetricSpace M]
    [ChartedSpace (ManifoldHalfSpace (m + 1)) M]
    (hb : (manifoldModel (m + 1)).boundary M = ∅)
    {σ σ₁ : DiffStructure (manifoldModel (m + 1)) M} (Γ : σ.Concordance σ₁)
    (hΓ0 : Γ.total.AgreeNear (σ.prod interval) (univ ×ˢ {0}))
    (χ : HandleSpace k n → M) (hχ : IsOpenEmbedding χ)
    (s1 : (DiffStructure.handleSpace k n).Smooth σ χ)
    (s2 : σ.SmoothOn (DiffStructure.handleSpace k n) (invFun χ) (range χ))
    (hZ : ∀ w : HandleSpace k n, 1 ≤ ‖w.1‖ → χ w ∈ stdSet σ Γ.total) :
    ∃ g : Isotopy (M × unitInterval) (M × unitInterval),
      g.slice 0 = Homeomorph.refl _ ∧
      g.IsRel ((χ '' {w | ‖w.1‖ < 1})ᶜ ×ˢ univ ∪ univ ×ˢ {0}) ∧
      g.Respects (univ ×ˢ {1}) ∧
      (∀ t, SurjOn (g.slice t) (univ ×ˢ {1}) (univ ×ˢ {1})) ∧
      stdSet σ Γ.total \ χ '' {w | ‖w.1‖ < 1}
        ⊆ stdSet σ (Γ.total.comap (g.slice 1) (g.slice 1).isOpenEmbedding) ∧
      χ '' (closedBall 0 1 ×ˢ {0})
        ⊆ stdSet σ (Γ.total.comap (g.slice 1) (g.slice 1).isOpenEmbedding) := by
  set τ := σ.comap χ hχ with hτdef
  have ne : Nonempty (HandleSpace k n) := ⟨0⟩
  have τ1 : (DiffStructure.handleSpace k n).SmoothOn τ id univ := by
    have a := σ.smoothOn_invFun_comap hχ
    have b := SmoothOn.trans (Smooth.smoothOn s1 univ) a fun w _ => mem_range_self w
    rwa [show invFun χ ∘ χ = id from (leftInverse_invFun hχ.injective).comp_eq_id] at b
  have τ2 : τ.SmoothOn (DiffStructure.handleSpace k n) id univ := by
    have a : τ.SmoothOn σ χ univ := σ.smoothOn_comap hχ
    have b := SmoothOn.trans a s2 fun w _ => mem_range_self w
    rwa [show invFun χ ∘ χ = id from (leftInverse_invFun hχ.injective).comp_eq_id] at b
  set j : HandleSpace k n × unitInterval → M × unitInterval := Prod.map χ id with hj
  have jo : IsOpenEmbedding j := hχ.prodMap IsOpenEmbedding.id
  have bd : σ.boundary = ∅ := (DiffStructure.boundary_eq σ).trans hb
  have bdτ : τ.boundary = ∅ := by rw [hτdef, boundary_comap, bd, preimage_empty]
  have prodj : (σ.prod interval).comap j jo = τ.prod interval := by
    rw [show (σ.prod interval).comap j jo = τ.prod (interval.comap id IsOpenEmbedding.id) from
      comap_prod σ interval hχ IsOpenEmbedding.id, DiffStructure.comap_id]
  have corners : (Γ.total.comap j jo).HasProductCorners τ.boundary interval.boundary := by
    have h := HasProductCorners.comap (k := m) Γ.corners (f := χ) jo fun _ => rfl
    rw [bd, preimage_empty] at h
    rwa [bdτ]
  have slice : ∀ (ρ : DiffStructure (manifoldModel (m + 1)) M) (t : unitInterval),
      ρ.IsSliceOf Γ.total t → (ρ.comap χ hχ).IsSliceOf (Γ.total.comap j jo) t := fun ρ t h =>
    h.comap hχ jo fun _ => rfl
  let Γχ : τ.Concordance (σ₁.comap χ hχ) :=
    ⟨Γ.total.comap j jo, corners, slice σ 0 Γ.slice_zero, slice σ₁ 1 Γ.slice_one⟩
  obtain ⟨P, hP, eP⟩ := hΓ0
  set S := stdSet σ Γ.total with hS
  have So : IsOpen S := isOpen_stdSet σ Γ.total
  let Q : Opens (M × unitInterval) :=
    ⟨S ×ˢ univ ∪ P, (So.prod isOpen_univ).union P.isOpen⟩
  have eQ : Γ.total.restrict Q = (σ.prod interval).restrict Q := by
    refine restrict_eq_of_forall fun y hy => ?_
    rcases hy with hy | hy
    · exact ⟨⟨S ×ˢ univ, So.prod isOpen_univ⟩, hy, restrict_stdSet σ Γ.total⟩
    · exact ⟨P, hy, eP⟩
  have near : Γχ.total.AgreeNear (τ.prod interval) {x | 1 ≤ ‖x.1.1‖ ∨ x.2 = 0} := by
    let O : Opens (HandleSpace k n × unitInterval) := ⟨j ⁻¹' Q, Q.isOpen.preimage jo.continuous⟩
    have v : IsOpenEmbedding (Subtype.val : O → HandleSpace k n × unitInterval) :=
      O.isOpen.isOpenEmbedding_subtypeVal
    refine ⟨O, fun x hx => ?_, ?_⟩
    · rcases hx with hx | hx
      · exact Or.inl ⟨hZ x.1 hx, mem_univ _⟩
      · exact Or.inr (hP ⟨mem_univ _, hx⟩)
    · change (Γ.total.comap j jo).comap _ v = (τ.prod interval).comap _ v
      rw [← prodj, comap_comp, comap_comp]
      exact comap_eq_of_eq_restrict eQ _ fun w => w.2
  obtain ⟨h, h0, himb, hrel, hresp, r, hsupp⟩ :=
    exists_isotopy_straightening_handle hm τ (σ₁.comap χ hχ) τ1 τ2 Γχ near
  obtain ⟨N, hN, subN, fixN⟩ := hrel
  set B : Set (HandleSpace k n) := closedBall 0 1 ×ˢ closedBall 0 (max r 0) with hB
  have Bc : IsCompact B := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have fixh : ∀ (t : unitInterval) (z : HandleSpace k n × unitInterval), z ∈ N →
      h.slice t z = z := by
    intro t z hz
    rw [fixN t hz, h0]
    rfl
  have supp : ∀ (t : unitInterval) (z : HandleSpace k n × unitInterval), z.1 ∉ B →
      h.slice t z = z := by
    intro t z hz
    rw [hB, mem_prod, mem_closedBall_zero_iff, mem_closedBall_zero_iff, not_and_or] at hz
    rcases hz with hz | hz
    · exact fixh t z (subN (Or.inl (not_le.1 hz).le))
    · exact hsupp t z ((le_max_left _ _).trans (not_le.1 hz).le)
  set K : Set (unitInterval × (HandleSpace k n × unitInterval)) := univ ×ˢ (B ×ˢ univ) with hK
  have Kc : IsCompact K := isCompact_univ.prod (Bc.prod isCompact_univ)
  have outK : ∀ y ∉ K, h.toHomeomorph y = y := by
    rintro ⟨t, z⟩ hy
    have nz : z.1 ∉ B := fun c => hy ⟨mem_univ _, c, mem_univ _⟩
    exact Prod.ext (h.fst_apply _) (supp t z nz)
  have Jo : IsOpenEmbedding (Prod.map (id : unitInterval → _) j) := IsOpenEmbedding.id.prodMap jo
  obtain ⟨Hx, Hxj, Hxc⟩ := exists_homeomorph_extend_compact Jo h.toHomeomorph Kc outK
  have Hx1 : ∀ p, (Hx p).1 = p.1 := by
    intro p
    by_cases hp : p ∈ Prod.map id j '' K
    · obtain ⟨q, -, rfl⟩ := hp
      rw [Hxj]
      exact h.fst_apply q
    · rw [Hxc p hp]
  let g : Isotopy (M × unitInterval) (M × unitInterval) := ⟨Hx, Hx1⟩
  have gin : ∀ t z, g.slice t (j z) = j (h.slice t z) := fun t z =>
    congrArg Prod.snd (Hxj (t, z))
  have gout : ∀ t z, z ∉ j '' (B ×ˢ univ) → g.slice t z = z := by
    intro t z hz
    have nq : (t, z) ∉ Prod.map id j '' K := fun ⟨q, hq, e⟩ =>
      hz ⟨q.2, hq.2, congrArg Prod.snd e⟩
    exact congrArg Prod.snd (Hxc _ nq)
  have g0 : g.slice 0 = Homeomorph.refl _ := by
    refine Homeomorph.ext fun z => ?_
    by_cases hz : z ∈ range j
    · obtain ⟨w, rfl⟩ := hz
      rw [gin, h0]
      rfl
    · exact gout 0 z fun ⟨w, _, e⟩ => hz ⟨w, e⟩
  have Kj : IsClosed (j '' (B ×ˢ univ)) :=
    ((Bc.prod isCompact_univ).image jo.continuous).isClosed
  set Z : Set (M × unitInterval) := (j '' (B ×ˢ univ))ᶜ ∪ j '' N with hZdef
  have Zo : IsOpen Z := Kj.isOpen_compl.union (jo.isOpenMap _ hN)
  have fixZ : ∀ t, ∀ z ∈ Z, g.slice t z = z := by
    rintro t z (hz | ⟨w, hw, rfl⟩)
    · exact gout t z hz
    · rw [gin, fixh t w hw]
  have subZ : (χ '' {w | ‖w.1‖ < 1})ᶜ ×ˢ univ ∪ univ ×ˢ {0} ⊆ Z := by
    intro z hz
    by_cases hk : z ∈ j '' (B ×ˢ univ)
    swap
    · exact Or.inl hk
    obtain ⟨w, hw, rfl⟩ := hk
    refine Or.inr ⟨w, subN ?_, rfl⟩
    rcases hz with hz | hz
    · exact Or.inl (not_lt.1 fun c => hz.1 ⟨w.1, c, rfl⟩)
    · exact Or.inr hz.2
  have rel : g.IsRel ((χ '' {w | ‖w.1‖ < 1})ᶜ ×ˢ univ ∪ univ ×ˢ {0}) :=
    ⟨Z, Zo, subZ, fun t z hz => by
      rw [fixZ t z hz, g0]
      rfl⟩
  have resp : g.Respects (univ ×ˢ {1}) := by
    intro t z hz
    refine ⟨mem_univ _, ?_⟩
    by_cases hr : z ∈ range j
    · obtain ⟨w, rfl⟩ := hr
      rw [gin]
      exact (hresp t ⟨mem_univ _, hz.2⟩).2
    · rw [gout t z fun ⟨w, _, e⟩ => hr ⟨w, e⟩]
      exact hz.2
  have surj : ∀ t, SurjOn (g.slice t) (univ ×ˢ {1}) (univ ×ˢ {1}) := by
    rintro t ⟨y, s⟩ hys
    have s1' : s = 1 := hys.2
    subst s1'
    by_cases hr : y ∈ range χ
    swap
    · refine ⟨(y, 1), ⟨mem_univ _, mem_singleton _⟩, gout t _ fun ⟨w, _, e⟩ => hr ⟨w.1, ?_⟩⟩
      exact congrArg Prod.fst e
    obtain ⟨w, rfl⟩ := hr
    have h1 : ∀ x : HandleSpace k n, (h.slice t (x, 1)).2 = 1 := fun x =>
      (hresp t ⟨mem_univ x, mem_singleton _⟩).2
    let f : HandleSpace k n → HandleSpace k n := fun x => (h.slice t (x, 1)).1
    have fe : ∀ x, (f x, (1 : unitInterval)) = h.slice t (x, 1) := fun x =>
      Prod.ext rfl (h1 x).symm
    have fc : Continuous f :=
      continuous_fst.comp ((h.slice t).continuous.comp (continuous_id.prodMk continuous_const))
    have fi : Injective f := by
      intro a b e
      have : h.slice t (a, 1) = h.slice t (b, 1) := by rw [← fe, ← fe, e]
      exact congrArg Prod.fst ((h.slice t).injective this)
    have : Nontrivial (HandleSpace k n) := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
        infer_instance
      · have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
        infer_instance
    obtain ⟨R, hR⟩ := Bc.isBounded.exists_norm_le
    have far : ∀ x : HandleSpace k n, R < ‖x‖ → f x = x := fun x hx =>
      congrArg Prod.fst (supp t (x, 1) fun c => (hR x c).not_gt hx)
    obtain ⟨x, hx⟩ := surjective_of_eq_id_outside fc fi far w
    refine ⟨(χ x, 1), ⟨mem_univ _, mem_singleton _⟩, ?_⟩
    change g.slice t (j (x, 1)) = j (w, 1)
    rw [gin, ← fe, hx]
  set Θ := Γ.total.comap (g.slice 1) (g.slice 1).isOpenEmbedding with hΘ
  refine ⟨g, g0, rel, resp, surj, ?_, ?_⟩
  · intro x hx
    have sub : ({x} : Set M) ×ˢ univ ⊆ Z := fun z hz => subZ (Or.inl ⟨by
      rw [mem_singleton_iff.1 hz.1]
      exact hx.2, mem_univ _⟩)
    obtain ⟨Y, Yo, xY, tube⟩ := exists_fixed_tube Zo sub
    have YS : IsOpen (Y ∩ S) := Yo.inter So
    refine subset_stdSet (σ := σ) YS ?_ ⟨xY rfl, hx.1⟩
    let A : Opens (M × unitInterval) := ⟨(Y ∩ S) ×ˢ univ, YS.prod isOpen_univ⟩
    have v : IsOpenEmbedding (Subtype.val : A → M × unitInterval) :=
      A.isOpen.isOpenEmbedding_subtypeVal
    change Θ.comap _ v = (σ.prod interval).comap _ v
    rw [hΘ, comap_comp]
    have c : (g.slice 1) ∘ (Subtype.val : A → M × unitInterval) = Subtype.val :=
      funext fun z => fixZ 1 _ (tube ⟨z.2.1.1, mem_univ _⟩)
    simp only [c]
    exact comap_eq_of_eq_restrict (restrict_stdSet σ Γ.total) v fun z => ⟨z.2.1.2, mem_univ _⟩
  · rintro _ ⟨w0, hw0, rfl⟩
    obtain ⟨O, hO, hfO, eO⟩ := himb
    have sub : ({w0} : Set (HandleSpace k n)) ×ˢ univ
        ⊆ (O : Set (HandleSpace k n × unitInterval)) := by
      intro z hz
      refine hO ⟨?_, mem_univ _⟩
      rw [mem_singleton_iff.1 hz.1]
      refine ⟨hw0.1, ?_⟩
      rw [mem_singleton_iff.1 hw0.2]
      exact mem_closedBall_self zero_le_one
    obtain ⟨W, Wo, wW, tube⟩ := exists_fixed_tube O.isOpen sub
    have Yo : IsOpen (χ '' W) := hχ.isOpenMap _ Wo
    refine subset_stdSet (σ := σ) Yo ?_ (mem_image_of_mem χ (wW rfl))
    let A : Opens (HandleSpace k n × unitInterval) := ⟨W ×ˢ univ, Wo.prod isOpen_univ⟩
    have AO : (A : Set (HandleSpace k n × unitInterval)) ⊆ O := tube
    have a : IsOpenEmbedding (j ∘ (Subtype.val : A → HandleSpace k n × unitInterval)) :=
      jo.comp A.isOpen.isOpenEmbedding_subtypeVal
    refine restrict_eq_of_comap_eq (j := j ∘ Subtype.val) a ?_ ?_
    swap
    · rintro ⟨_, s⟩ ⟨⟨x, hx, rfl⟩, -⟩
      exact ⟨⟨(x, s), hx, mem_univ _⟩, rfl⟩
    have inc : IsOpenEmbedding (Set.inclusion AO) :=
      Opens.isOpenEmbedding_of_le (U := A) (V := O) AO
    have q := congrArg (fun ρ : DiffStructure _ O => ρ.comap (Set.inclusion AO) inc) eO
    simp only [DiffStructure.restrict, comap_comp] at q
    change (Γ.total.comap j jo).comap _ _ = (τ.prod interval).comap _ _ at q
    rw [← prodj] at q
    simp only [comap_comp] at q
    rw [comap_comp]
    have c : (g.slice 1) ∘ j ∘ (Subtype.val : A → _)
        = j ∘ (h.slice 1) ∘ (Subtype.val : O → _) ∘ Set.inclusion AO :=
      funext fun z => gin 1 z.1
    simp only [c]
    exact q

namespace KuhnSimplex

variable {m : ℕ} (S T : KuhnSimplex m)

theorem hull_subset_of_range {δ : ℝ} (h : range T.vertex ⊆ range S.vertex) :
    T.hull δ ⊆ S.hull δ := by
  classical
  choose φ hφ using fun j => h (mem_range_self j)
  rintro _ ⟨w, hw, rfl⟩
  let u : Fin (S.dim + 1) → ℝ := fun i => ∑ j, if φ j = i then w j else 0
  refine ⟨u, ⟨fun i => Finset.sum_nonneg fun j _ => ?_, ?_⟩, ?_⟩
  · split_ifs
    exacts [hw.1 j, le_rfl]
  · change ∑ i, ∑ j, (if φ j = i then w j else 0) = 1
    rw [Finset.sum_comm, ← hw.2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  · funext c
    refine congrArg (δ * ·) ?_
    change ∑ i, (∑ j, if φ j = i then w j else 0) * (S.vertex i c : ℝ)
      = ∑ j, w j * (T.vertex j c : ℝ)
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), hφ]

theorem dim_le_of_range (h : range T.vertex ⊆ range S.vertex) : T.dim ≤ S.dim := by
  classical
  have := Finset.card_le_card (s := Finset.univ.image T.vertex) (t := Finset.univ.image S.vertex)
    (by
      intro v hv
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hv ⊢
      obtain ⟨j, rfl⟩ := hv
      exact h (mem_range_self j))
  rw [Finset.card_image_of_injective _ T.strictMono.injective,
    Finset.card_image_of_injective _ S.strictMono.injective] at this
  simp at this
  omega

theorem eq_of_range_eq (h : range T.vertex = range S.vertex) : T = S := by
  have d : T.dim = S.dim :=
    le_antisymm (S.dim_le_of_range T h.le) (T.dim_le_of_range S h.ge)
  obtain ⟨a, va, ma, na⟩ := T
  obtain ⟨b, vb, mb, nb⟩ := S
  subst d
  obtain rfl : va = vb := (StrictMono.range_inj_of_wellFoundedLT ma mb).1 h
  rfl

theorem dim_le : S.dim ≤ m := by
  have h := S.linearIndependent_edges.fintype_card_le_finrank
  rwa [Fintype.card_fin, Module.finrank_fin_fun] at h

theorem finite_faces : {T : KuhnSimplex m | range T.vertex ⊆ range S.vertex}.Finite := by
  classical
  let data : KuhnSimplex m → Σ k, Fin (k + 1) → Fin m → ℤ := fun T => ⟨T.dim, T.vertex⟩
  have inj : Injective data := by
    rintro ⟨a, va, _, _⟩ ⟨b, vb, _, _⟩ h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
    subst h1
    cases eq_of_heq h2
    rfl
  have fin : (⋃ k ∈ Iic m, Sigma.mk (β := fun k => Fin (k + 1) → Fin m → ℤ) k ''
      Set.pi univ fun _ => range S.vertex).Finite :=
    (finite_Iic m).biUnion fun k _ => (Set.Finite.pi fun _ => finite_range _).image _
  refine (fin.preimage inj.injOn).subset fun T hT => ?_
  exact mem_biUnion (show T.dim ∈ Iic m from T.dim_le)
    ⟨T.vertex, fun j _ => hT (mem_range_self j), rfl⟩

theorem mem_hull_cases {δ : ℝ} {z : Fin m → ℝ} (h : z ∈ S.hull δ) :
    (∃ w : Fin (S.dim + 1) → ℝ, (∀ j, 0 < w j) ∧ ∑ j, w j = 1 ∧ S.point δ w = z) ∨
      ∃ T : KuhnSimplex m, range T.vertex ⊆ range S.vertex ∧ T.dim < S.dim ∧ z ∈ T.hull δ := by
  obtain ⟨w, hw, rfl⟩ := h
  by_cases pos : ∀ j, 0 < w j
  · exact Or.inl ⟨w, pos, hw.2, rfl⟩
  obtain ⟨J, k, hk, mem, upos, usum, up⟩ := S.exists_face_pos (δ := δ) hw
  refine Or.inr ⟨S.face J k hk, ?_, ?_, ?_⟩
  · rintro _ ⟨l, rfl⟩
    exact ⟨_, rfl⟩
  · change k < S.dim
    obtain ⟨j, hj⟩ := not_forall.1 pos
    have lt : J.card < (Finset.univ : Finset (Fin (S.dim + 1))).card :=
      Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.subset_univ J)).2
        ⟨j, Finset.mem_univ j, fun c => hj ((mem j).1 c)⟩)
    rw [Finset.card_univ, Fintype.card_fin, hk] at lt
    omega
  · exact ⟨_, ⟨fun l => (upos l).le, usum⟩, up⟩

end KuhnSimplex

def euclideanCoords (k : ℕ) : EuclideanSpace ℝ (Fin k) ≃L[ℝ] (Fin k → ℝ) :=
  EuclideanSpace.equiv (Fin k) ℝ

theorem abs_coord_le_norm {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    ‖euclideanCoords k x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => PiLp.norm_apply_le x i

theorem concordance_implies_isotopy_chart {m : ℕ} (hm : 5 ≤ m) {M : Type*} [MetricSpace M]
    [ChartedSpace (ManifoldHalfSpace m) M] (hb : (manifoldModel m).boundary M = ∅)
    {σ σ₁ : DiffStructure (manifoldModel m) M} (Γ : σ.Concordance σ₁)
    (hΓ0 : Γ.total.AgreeNear (σ.prod interval) (univ ×ˢ {0}))
    {C U D V : Set M} (hC : IsClosed C) (hU : IsOpen U) (hCU : C ⊆ U)
    (hΓU : Γ.total.restrict ⟨U ×ˢ univ, hU.prod isOpen_univ⟩
      = (σ.prod interval).restrict ⟨U ×ˢ univ, hU.prod isOpen_univ⟩)
    (hD : IsClosed D) (hV : IsOpen V) (hDV : D \ C ⊆ V)
    (hchart : ∃ e ∈ σ.atlas, closure V ⊆ e.source ∧ IsCompact (closure V)) :
    ∃ h : Isotopy (M × unitInterval) (M × unitInterval),
      h.slice 0 = Homeomorph.refl _ ∧
      (σ.prod interval).IsImbeddingNear Γ.total (h.slice 1) ((C ∪ D) ×ˢ univ) ∧
      h.IsRel (Vᶜ ×ˢ univ ∪ univ ×ˢ {0} ∪ C ×ˢ univ) ∧
      h.Respects (univ ×ˢ {1}) ∧
      (∀ t, SurjOn (h.slice t) (univ ×ˢ {1}) (univ ×ˢ {1})) := by
  classical
  obtain ⟨n₀, rfl⟩ : ∃ n₀, m = n₀ + 1 := ⟨m - 1, by omega⟩
  obtain ⟨e, he, Ve, Vc⟩ := hchart
  have me : ∀ x ∈ e.source, 0 < (e x).1 0 := by
    intro x hx
    have nb : x ∉ (manifoldModel (n₀ + 1)).boundary M := by
      rw [hb]
      exact fun h => h
    rw [mem_boundary_iff_of_chart hx,
      (manifoldModel (n₀ + 1)).isClosed_range.frontier_eq] at nb
    have inter : manifoldModel (n₀ + 1) (e x) ∈ interior (range (manifoldModel (n₀ + 1))) :=
      not_not.1 fun c => nb ⟨mem_range_self _, c⟩
    have r : range (manifoldModel (n₀ + 1)) = (fun v : Fin (n₀ + 1) → ℝ => v 0) ⁻¹' Ici 0 := by
      rw [SmoothCobordism.MorseExistence.range_manifoldModel]
      rfl
    rw [r] at inter
    have := (isOpenMap_eval (X := fun _ : Fin (n₀ + 1) => ℝ) 0).preimage_interior_eq_interior_preimage
      (continuous_apply (A := fun _ : Fin (n₀ + 1) => ℝ) 0) (Ici (0 : ℝ))
    rw [interior_Ici] at this
    have h2 : manifoldModel (n₀ + 1) (e x)
        ∈ (fun v : Fin (n₀ + 1) → ℝ => v 0) ⁻¹' Ioi 0 := this ▸ inter
    exact h2
  have inv_mem : ∀ v : Fin (n₀ + 1) → ℝ, 0 < v 0 →
      manifoldModel (n₀ + 1) ((manifoldModel (n₀ + 1)).symm v) = v := by
    intro v hv
    refine (manifoldModel (n₀ + 1)).right_inv ?_
    rw [SmoothCobordism.MorseExistence.range_manifoldModel]
    exact hv.le
  let Ψ : OpenPartialHomeomorph M (Fin (n₀ + 1) → ℝ) :=
    { toFun := fun x => manifoldModel (n₀ + 1) (e x)
      invFun := fun v => e.symm ((manifoldModel (n₀ + 1)).symm v)
      source := e.source
      target := {v | 0 < v 0} ∩ (manifoldModel (n₀ + 1)).symm ⁻¹' e.target
      map_source' := fun x hx => ⟨me x hx, by
        change (manifoldModel (n₀ + 1)).symm (manifoldModel (n₀ + 1) (e x)) ∈ e.target
        rw [(manifoldModel (n₀ + 1)).left_inv]
        exact e.map_source hx⟩
      map_target' := fun v hv => e.map_target hv.2
      left_inv' := fun x hx => by
        rw [(manifoldModel (n₀ + 1)).left_inv]
        exact e.left_inv hx
      right_inv' := fun v hv => by
        rw [e.right_inv hv.2]
        exact inv_mem v hv.1
      open_source := e.open_source
      open_target := (isOpen_lt continuous_const (continuous_apply 0)).inter
        (e.open_target.preimage (manifoldModel (n₀ + 1)).continuous_symm)
      continuousOn_toFun := (manifoldModel (n₀ + 1)).continuous.comp_continuousOn e.continuousOn
      continuousOn_invFun := e.continuousOn_symm.comp
        (manifoldModel (n₀ + 1)).continuous_symm.continuousOn fun v hv => hv.2 }
  set std := ofChartedSpace 𝓘(ℝ, Fin (n₀ + 1) → ℝ) (Fin (n₀ + 1) → ℝ) with hstd
  have Ψs : σ.SmoothOn std Ψ Ψ.source := by
    let _ := σ.chartedSpace
    have := σ.isManifold
    have mc : e ∈ IsManifold.maximalAtlas (manifoldModel (n₀ + 1)) ∞ M :=
      IsManifold.subset_maximalAtlas he
    have h : ContMDiffOn (manifoldModel (n₀ + 1)) 𝓘(ℝ, Fin (n₀ + 1) → ℝ) ∞
        (manifoldModel (n₀ + 1) ∘ e) e.source :=
      ((manifoldModel (n₀ + 1)).contMDiff (n := ∞)).comp_contMDiffOn
        (contMDiffOn_of_mem_maximalAtlas mc)
    refine (smoothOn_iff_restrict σ std Ψ ⟨Ψ.source, Ψ.open_source⟩).2
      ((smooth_vector_iff _ _).2 ?_)
    have v := σ.smooth_comap (M := (⟨Ψ.source, Ψ.open_source⟩ : Opens M)) (f := Subtype.val)
      Ψ.open_source.isOpenEmbedding_subtypeVal
    let _ := (σ.restrict ⟨Ψ.source, Ψ.open_source⟩).chartedSpace
    exact h.comp_contMDiff v fun x => x.2
  have Ψi : std.SmoothOn σ Ψ.symm Ψ.target := by
    let _ := σ.chartedSpace
    have := σ.isManifold
    have mc : e ∈ IsManifold.maximalAtlas (manifoldModel (n₀ + 1)) ∞ M :=
      IsManifold.subset_maximalAtlas he
    have h : ContMDiffOn 𝓘(ℝ, Fin (n₀ + 1) → ℝ) (manifoldModel (n₀ + 1)) ∞
        (e.symm ∘ (manifoldModel (n₀ + 1)).symm) Ψ.target := by
      refine (contMDiffOn_symm_of_mem_maximalAtlas mc).comp
        (((manifoldModel (n₀ + 1)).contMDiffOn_symm (n := ∞)).mono fun v hv => ?_)
        fun v hv => hv.2
      rw [SmoothCobordism.MorseExistence.range_manifoldModel]
      exact (show 0 < v 0 from hv.1).le
    refine (smoothOn_iff_restrict std σ Ψ.symm ⟨Ψ.target, Ψ.open_target⟩).2 ?_
    have v : (std.restrict ⟨Ψ.target, Ψ.open_target⟩).Smooth std Subtype.val :=
      std.smooth_comap Ψ.open_target.isOpenEmbedding_subtypeVal
    have v' := (smooth_vector_iff (std.restrict ⟨Ψ.target, Ψ.open_target⟩) _).1 v
    let _ := (std.restrict ⟨Ψ.target, Ψ.open_target⟩).chartedSpace
    exact h.comp_contMDiff v' fun x => x.2
  obtain ⟨W', W'o, CW, W'U⟩ := normal_exists_closure_subset hC hU hCU
  have W'V : ∀ x, x ∈ D \ W' → x ∈ V := fun x hx => hDV ⟨hx.1, fun c => hx.2 (CW c)⟩
  have Pc : IsCompact (D \ W') :=
    Vc.of_isClosed_subset (hD.sdiff W'o) fun x hx => subset_closure (W'V x hx)
  have PΨ : D \ W' ⊆ Ψ.source := fun x hx => Ve (subset_closure (W'V x hx))
  set K := Ψ '' (D \ W') with hK
  have Kc : IsCompact K := Pc.image_of_continuousOn (Ψ.continuousOn.mono PΨ)
  set Ω := Ψ.target ∩ Ψ.symm ⁻¹' V with hΩ
  have Ωo : IsOpen Ω := Ψ.isOpen_inter_preimage_symm hV
  have KΩ : K ⊆ Ω := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨Ψ.map_source (PΨ hx), ?_⟩
    change Ψ.symm (Ψ x) ∈ V
    rw [Ψ.left_inv (PΨ hx)]
    exact W'V x hx
  obtain ⟨r1, r1p, r1Ω⟩ := Kc.exists_cthickening_subset_open Ωo KΩ
  set Cc := closure W' ∩ Ψ.symm '' cthickening r1 K with hCc
  have Ccc : IsCompact Cc := by
    refine IsCompact.inter_left ?_ isClosed_closure
    exact (Kc.cthickening).image_of_continuousOn
      (Ψ.continuousOn_symm.mono fun v hv => (r1Ω hv).1)
  set ΩU := Ω ∩ Ψ.symm ⁻¹' U with hΩU
  have ΩUo : IsOpen ΩU := by
    rw [hΩU, hΩ, inter_assoc, ← preimage_inter]
    exact Ψ.isOpen_inter_preimage_symm (hV.inter hU)
  have CcΩ : Ψ '' Cc ⊆ ΩU := by
    rintro _ ⟨x, ⟨hx, v, hv, rfl⟩, rfl⟩
    have vt := r1Ω hv
    rw [Ψ.right_inv vt.1]
    exact ⟨vt, W'U hx⟩
  have ΨCc : IsCompact (Ψ '' Cc) := by
    refine Ccc.image_of_continuousOn (Ψ.continuousOn.mono ?_)
    rintro x ⟨-, v, hv, rfl⟩
    exact Ψ.map_target (r1Ω hv).1
  obtain ⟨r2, r2p, r2Ω⟩ := ΨCc.exists_cthickening_subset_open ΩUo CcΩ
  set δ := min r1 r2 with hδ
  have δp : 0 < δ := lt_min r1p r2p
  set F0 : Set (KuhnSimplex (n₀ + 1)) := {S | (S.hull δ ∩ K).Nonempty} with hF0
  set F : Set (KuhnSimplex (n₀ + 1)) := {T | ∃ S ∈ F0, range T.vertex ⊆ range S.vertex} with hF
  have Ff : F.Finite := by
    have h0 : F0.Finite := KuhnSimplex.finite_meeting δp Kc.isBounded
    refine (h0.biUnion fun S _ => S.finite_faces).subset fun T hT => ?_
    obtain ⟨S, hS, sub⟩ := hT
    exact mem_biUnion hS sub
  have Fface : ∀ T ∈ F, ∀ T' : KuhnSimplex (n₀ + 1), range T'.vertex ⊆ range T.vertex →
      T' ∈ F := by
    rintro T ⟨S, hS, sub⟩ T' sub'
    exact ⟨S, hS, sub'.trans sub⟩
  have Fthick : ∀ T ∈ F, T.hull δ ⊆ cthickening δ K := by
    rintro T ⟨S, ⟨z, hz, zK⟩, sub⟩ y hy
    exact mem_cthickening_of_dist_le y z δ K zK
      (S.dist_le_of_mem_hull δp.le (S.hull_subset_of_range T sub hy) hz)
  have FΩ : ∀ T ∈ F, T.hull δ ⊆ Ω := fun T hT =>
    (Fthick T hT).trans ((cthickening_mono (min_le_left _ _) K).trans r1Ω)
  have FW : ∀ T ∈ F, ∀ z ∈ T.hull δ, Ψ.symm z ∈ closure W' → T.hull δ ⊆ ΩU := by
    intro T hT z hz zW y hy
    have zK : z ∈ cthickening r1 K :=
      cthickening_mono (min_le_left _ _) K (Fthick T hT hz)
    have zC : z ∈ Ψ '' Cc :=
      ⟨Ψ.symm z, ⟨zW, z, zK, rfl⟩, Ψ.right_inv (FΩ T hT hz).1⟩
    refine r2Ω (mem_cthickening_of_dist_le y z r2 _ zC ?_)
    exact (T.dist_le_of_mem_hull δp.le hy hz).trans (min_le_right _ _)
  set N0 : Set (KuhnSimplex (n₀ + 1)) := {T ∈ F | T.hull δ ⊆ ΩU} with hN0
  have compactHull : ∀ T ∈ F, IsCompact (Ψ.symm '' T.hull δ) := fun T hT =>
    (T.isCompact_hull δ).image_of_continuousOn
      (Ψ.continuousOn_symm.mono fun v hv => (FΩ T hT hv).1)
  let Good : Set (KuhnSimplex (n₀ + 1)) → Prop := fun Q =>
    ∃ g : Isotopy (M × unitInterval) (M × unitInterval),
      g.slice 0 = Homeomorph.refl _ ∧
      g.IsRel (Vᶜ ×ˢ univ ∪ univ ×ˢ {0} ∪ closure W' ×ˢ univ) ∧
      g.Respects (univ ×ˢ {1}) ∧
      (∀ t, SurjOn (g.slice t) (univ ×ˢ {1}) (univ ×ˢ {1})) ∧
      closure W' ⊆ stdSet σ (Γ.total.comap (g.slice 1) (g.slice 1).isOpenEmbedding) ∧
      ∀ T ∈ Q, Ψ.symm '' T.hull δ
        ⊆ stdSet σ (Γ.total.comap (g.slice 1) (g.slice 1).isOpenEmbedding)
  have stdU : U ⊆ stdSet σ Γ.total := subset_stdSet hU hΓU
  have start : Good N0 := by
    let g : Isotopy (M × unitInterval) (M × unitInterval) :=
      ⟨Homeomorph.refl _, fun _ => rfl⟩
    have gs : ∀ t, g.slice t = Homeomorph.refl _ := fun t => Homeomorph.ext fun _ => rfl
    have e : Γ.total.comap (g.slice 1) (g.slice 1).isOpenEmbedding = Γ.total := by
      have : (g.slice 1 : M × unitInterval → M × unitInterval) = id := by
        rw [gs]
        rfl
      simp only [this, DiffStructure.comap_id]
    refine ⟨g, gs 0, ⟨univ, isOpen_univ, subset_univ _, fun t z _ => ?_⟩, fun t z hz => ?_,
      fun t z hz => ⟨z, hz, ?_⟩, ?_, fun T hT => ?_⟩
    · rw [gs, gs]
    · rw [gs]
      exact hz
    · rw [gs]
      rfl
    · rw [e]
      exact W'U.trans stdU
    · rw [e]
      rintro _ ⟨v, hv, rfl⟩
      exact stdU (hT.2 hv).2
  have step : ∀ (Q : Set (KuhnSimplex (n₀ + 1))) (T : KuhnSimplex (n₀ + 1)), T ∈ F → T ∉ Q →
      N0 ⊆ Q → Q ⊆ F → (∀ T' ∈ F, T'.dim < T.dim → T' ∈ Q) →
      (∀ T' ∈ Q, T' ∈ N0 ∨ T'.dim ≤ T.dim) → Good Q → Good (insert T Q) := by
    intro Q T TF TQ N0Q QF low high ⟨g, g0, grel, gresp, gsurj, gW, gQ⟩
    have g1 : ∀ x : M, (g.slice 1 (x, 1)).2 = 1 := fun x =>
      (gresp 1 ⟨mem_univ x, mem_singleton _⟩).2
    have g1' : ∀ x : M, ((g.slice 1).symm (x, 1)).2 = 1 := by
      intro x
      obtain ⟨z, hz, ez⟩ := gsurj 1 (show (x, (1 : unitInterval)) ∈ univ ×ˢ {1} from
        ⟨mem_univ _, mem_singleton _⟩)
      rw [← ez, (g.slice 1).symm_apply_apply]
      exact hz.2
    have gnear : ∃ Z : Set (M × unitInterval), IsOpen Z ∧ univ ×ˢ {0} ⊆ Z ∧
        ∀ z ∈ Z, g.slice 1 z = z := by
      obtain ⟨Z, Zo, subZ, fixZ⟩ := grel
      refine ⟨Z, Zo, fun z hz => subZ (Or.inl (Or.inr hz)), fun z hz => ?_⟩
      rw [fixZ 1 hz, g0]
      rfl
    obtain ⟨σ₂, Γ', eΓ', Γ'0⟩ := exists_concordance_pull hb Γ hΓ0 (g.slice 1) gnear g1 g1'
    set S := stdSet σ Γ'.total with hS
    have So : IsOpen S := isOpen_stdSet σ Γ'.total
    have gW' : closure W' ⊆ S := by
      rw [hS, eΓ']
      exact gW
    have gQ' : ∀ T' ∈ Q, Ψ.symm '' T'.hull δ ⊆ S := by
      rw [hS, eΓ']
      exact gQ
    set E := closure W' ∪ ⋃ T' ∈ Q, Ψ.symm '' T'.hull δ with hE
    have Qf : Q.Finite := Ff.subset QF
    have Ec : IsClosed E := isClosed_closure.union
      (Qf.isClosed_biUnion fun T' h => (compactHull T' (QF h)).isClosed)
    have ES : E ⊆ S := union_subset gW' (iUnion₂_subset gQ')
    set faces : Set (KuhnSimplex (n₀ + 1)) :=
      {T' | range T'.vertex ⊆ range T.vertex ∧ T'.dim < T.dim} with hfaces
    have facesf : faces.Finite := T.finite_faces.subset fun T' h => h.1
    set bd := ⋃ T' ∈ faces, T'.hull δ with hbd
    have bdc : IsCompact bd := facesf.isCompact_biUnion fun T' _ => T'.isCompact_hull δ
    have facesQ : ∀ T' ∈ faces, T' ∈ Q := fun T' h => low T' (Fface T TF T' h.1) h.2
    have bdT : bd ⊆ T.hull δ := iUnion₂_subset fun T' h => T.hull_subset_of_range T' h.1
    have bdOpen : bd ⊆ Ω ∩ Ψ.symm ⁻¹' S := by
      intro z hz
      refine ⟨FΩ T TF (bdT hz), ?_⟩
      obtain ⟨T', hT', zT'⟩ := mem_iUnion₂.1 hz
      exact ES (Or.inr (mem_biUnion (facesQ T' hT') ⟨z, zT', rfl⟩))
    have ΩSo : IsOpen (Ω ∩ Ψ.symm ⁻¹' S) := by
      rw [hΩ, inter_assoc, ← preimage_inter]
      exact Ψ.isOpen_inter_preimage_symm (hV.inter So)
    obtain ⟨η2, η2p, η2sub⟩ := bdc.exists_cthickening_subset_open ΩSo bdOpen
    set η := η2 / 2 with hη
    have ηp : 0 < η := by positivity
    obtain ⟨n, hkn, ⟨Fr⟩⟩ := exists_simplexFrame T
    set zr : EuclideanSpace ℝ (Fin T.dim) → (Fin (n₀ + 1) → ℝ) :=
      fun x => Fr.affine δ (soft (euclideanCoords T.dim x), 0) with hzr
    set Rel : Set (Fin (n₀ + 1) → ℝ) :=
      {z | ∃ w : Fin (T.dim + 1) → ℝ, (∀ j, 0 < w j) ∧ ∑ j, w j = 1 ∧ T.point δ w = z} with hRel
    have weights_pt : ∀ μ ∈ openWeights T.dim, Fr.affine δ (μ, 0) ∈ Rel := by
      intro μ hμ
      refine ⟨Fin.cons (1 - ∑ j, μ j) μ, fun j => ?_, ?_, (Fr.affine_weights δ μ).symm⟩
      · refine Fin.cases ?_ (fun i => ?_) j
        · rw [Fin.cons_zero]
          exact sub_pos.2 hμ.2
        · rw [Fin.cons_succ]
          exact hμ.1 i
      · rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
        ring
    have Rel_coords : ∀ z ∈ Rel, (Fr.affineInv δ z).1 ∈ openWeights T.dim ∧
        Fr.affine δ ((Fr.affineInv δ z).1, 0) = z := by
      rintro z ⟨w, wp, ws, rfl⟩
      set μ : Fin T.dim → ℝ := fun i => w i.succ with hμ
      have w0 : 1 - ∑ i, μ i = w 0 := by
        rw [Fin.sum_univ_succ] at ws
        change 1 - ∑ i : Fin T.dim, w i.succ = w 0
        linarith
      have mem : μ ∈ openWeights T.dim := by
        refine ⟨fun i => wp _, ?_⟩
        have := wp 0
        linarith
      have c : Fin.cons (1 - ∑ i, μ i) μ = w := by
        rw [w0]
        exact Fin.cons_self_tail w
      have ez : Fr.affine δ (μ, 0) = T.point δ w := by
        rw [Fr.affine_weights, c]
      rw [← ez, Fr.affineInv_affine δ δp.ne']
      exact ⟨mem, rfl⟩
    have RelT : Rel ⊆ T.hull δ := by
      rintro _ ⟨w, wp, ws, rfl⟩
      exact ⟨w, ⟨fun j => (wp j).le, ws⟩, rfl⟩
    have zrRel : ∀ x, zr x ∈ Rel := fun x => weights_pt _ (soft_mem _)
    have split : ∀ z ∈ T.hull δ, z ∈ Rel ∨ z ∈ bd := by
      intro z hz
      rcases T.mem_hull_cases hz with h | ⟨T', sub, lt, zT'⟩
      · exact Or.inl h
      · exact Or.inr (mem_biUnion (show T' ∈ faces from ⟨sub, lt⟩) zT')
    set Q0 := T.hull δ \ thickening η bd with hQ0
    have Q0c : IsCompact Q0 := (T.isCompact_hull δ).diff isOpen_thickening
    have Q0Rel : Q0 ⊆ Rel := fun z hz => (split z hz.1).resolve_right fun c =>
      hz.2 (self_subset_thickening ηp _ c)
    have lc : ContinuousOn (fun z => (euclideanCoords T.dim).symm
        (logit (Fr.affineInv δ z).1)) Q0 := by
      refine (euclideanCoords T.dim).symm.continuous.comp_continuousOn
        (contDiffOn_logit.continuousOn.comp (continuous_fst.comp
          (Fr.contDiff_affineInv δ).continuous).continuousOn fun z hz => ?_)
      exact (Rel_coords z (Q0Rel hz)).1
    obtain ⟨B, hB⟩ := Q0c.exists_bound_of_continuousOn lc
    set R := max B 0 + 1 with hR
    have Rp : 0 < R := by positivity
    have far : ∀ x : EuclideanSpace ℝ (Fin T.dim), 1 ≤ ‖x‖ → zr (R • x) ∈ thickening η bd := by
      intro x hx
      by_contra c
      have q : zr (R • x) ∈ Q0 := ⟨RelT (zrRel _), c⟩
      have h1 := hB _ q
      have e1 : (Fr.affineInv δ (zr (R • x))).1 = soft (euclideanCoords T.dim (R • x)) := by
        rw [hzr, Fr.affineInv_affine δ δp.ne']
      rw [e1, logit_soft, ContinuousLinearEquiv.symm_apply_apply, norm_smul,
        Real.norm_eq_abs, abs_of_pos Rp] at h1
      have h2 : R ≤ R * ‖x‖ := le_mul_of_one_le_right Rp.le hx
      have h3 : B < R := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
      linarith
    have zrc : Continuous fun x => zr (R • x) :=
      (Fr.contDiff_affine δ).continuous.comp ((contDiff_soft.continuous.comp
        ((euclideanCoords T.dim).continuous.comp (continuous_const_smul R))).prodMk
          continuous_const)
    set L := (fun x => zr (R • x)) '' closedBall (0 : EuclideanSpace ℝ (Fin T.dim)) 1 with hL
    have Lc : IsCompact L := (isCompact_closedBall _ _).image zrc
    have RelE : ∀ z ∈ Rel, Ψ.symm z ∉ E := by
      intro z hz c
      have zT := RelT hz
      rcases c with c | c
      · exact TQ (N0Q ⟨TF, FW T TF z zT c⟩)
      obtain ⟨T', hT', y, hy, ey⟩ := mem_iUnion₂.1 c
      have zy : y = z := by
        have := congrArg Ψ ey
        rwa [Ψ.right_inv (FΩ T' (QF hT') hy).1, Ψ.right_inv (FΩ T TF zT).1] at this
      subst zy
      obtain ⟨w, wp, ws, ew⟩ := hz
      have sub : range T.vertex ⊆ range T'.vertex :=
        T.range_vertex_subset_of_mem T' δp.ne' wp ws (ew.symm ▸ hy)
      rcases high T' hT' with h | h
      · exact TQ (N0Q ⟨TF, (T'.hull_subset_of_range T sub).trans h.2⟩)
      · have d : T'.dim = T.dim := le_antisymm h (T'.dim_le_of_range T sub)
        have eqr : range T.vertex = range T'.vertex := by
          refine Set.eq_of_subset_of_ncard_le sub ?_ (finite_range _)
          rw [ncard_range_of_injective T.strictMono.injective,
            ncard_range_of_injective T'.strictMono.injective, Nat.card_fin, Nat.card_fin, d]
        exact TQ (T'.eq_of_range_eq T eqr ▸ hT')
    set O2 := Ω ∩ Ψ.symm ⁻¹' Eᶜ with hO2
    have O2o : IsOpen O2 := by
      rw [hO2, hΩ, inter_assoc, ← preimage_inter]
      exact Ψ.isOpen_inter_preimage_symm (hV.inter Ec.isOpen_compl)
    have LO2 : L ⊆ O2 := by
      rintro _ ⟨x, -, rfl⟩
      exact ⟨FΩ T TF (RelT (zrRel _)), RelE _ (zrRel _)⟩
    obtain ⟨η3, η3p, η3sub⟩ := Lc.exists_cthickening_subset_open O2o LO2
    obtain ⟨η4, η4p, η4sub⟩ := (T.isCompact_hull δ).exists_cthickening_subset_open Ωo (FΩ T TF)
    obtain ⟨c, cp, cb⟩ := Fr.exists_dist_affine_le δ δp.le
    set ε := min (min η η3) η4 / (2 * c) with hε
    have mp : 0 < min (min η η3) η4 := lt_min (lt_min ηp η3p) η4p
    have εp : 0 < ε := by positivity
    have cε : c * ε < min (min η η3) η4 := by
      have e : c * ε = min (min η η3) η4 / 2 := by
        rw [hε]
        field_simp
      rw [e]
      exact half_lt_self mp
    let χ0 : HandleSpace T.dim n → (Fin (n₀ + 1) → ℝ) := fun w =>
      Fr.affine δ (soft (euclideanCoords T.dim (R • w.1)),
        ε • euclideanCoords n (intoBall w.2))
    have near : ∀ w, dist (χ0 w) (zr (R • w.1)) < min (min η η3) η4 := by
      intro w
      refine lt_of_le_of_lt (cb _ _) (lt_of_le_of_lt ?_ cε)
      refine mul_le_mul_of_nonneg_left ?_ cp.le
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos εp]
      refine mul_le_of_le_one_right εp.le ?_
      exact (abs_coord_le_norm _).trans (norm_intoBall _).le
    have χ0Ω : ∀ w, χ0 w ∈ Ω := fun w => η4sub (mem_cthickening_of_dist_le _ _ _ _
      (RelT (zrRel (R • w.1))) ((near w).le.trans (min_le_right _ _)))
    set Rg : Set (Fin (n₀ + 1) → ℝ) := {z | (Fr.affineInv δ z).1 ∈ openWeights T.dim ∧
      (euclideanCoords n).symm (ε⁻¹ • (Fr.affineInv δ z).2) ∈ ball 0 1} with hRg
    let inv : (Fin (n₀ + 1) → ℝ) → HandleSpace T.dim n := fun z =>
      (R⁻¹ • (euclideanCoords T.dim).symm (logit (Fr.affineInv δ z).1),
        outOfBall ((euclideanCoords n).symm (ε⁻¹ • (Fr.affineInv δ z).2)))
    have ai : ∀ w, Fr.affineInv δ (χ0 w)
        = (soft (euclideanCoords T.dim (R • w.1)), ε • euclideanCoords n (intoBall w.2)) :=
      fun w => Fr.affineInv_affine δ δp.ne' _
    have coords2 : ∀ y : EuclideanSpace ℝ (Fin n),
        (euclideanCoords n).symm (ε⁻¹ • ε • euclideanCoords n y) = y := by
      intro y
      rw [inv_smul_smul₀ εp.ne', ContinuousLinearEquiv.symm_apply_apply]
    have inv_χ0 : ∀ w, inv (χ0 w) = w := by
      intro w
      refine Prod.ext ?_ ?_
      · change R⁻¹ • (euclideanCoords T.dim).symm (logit (Fr.affineInv δ (χ0 w)).1) = w.1
        rw [ai, logit_soft, ContinuousLinearEquiv.symm_apply_apply, inv_smul_smul₀ Rp.ne']
      · change outOfBall ((euclideanCoords n).symm (ε⁻¹ • (Fr.affineInv δ (χ0 w)).2)) = w.2
        rw [ai, coords2, outOfBall_intoBall]
    have χ0Rg : ∀ w, χ0 w ∈ Rg := by
      intro w
      refine ⟨?_, ?_⟩
      · rw [ai]
        exact soft_mem _
      · rw [ai, coords2]
        exact mem_ball_zero_iff.2 (norm_intoBall _)
    have χ0_inv : ∀ z ∈ Rg, χ0 (inv z) = z := by
      intro z hz
      have e1 : soft (euclideanCoords T.dim (R • (inv z).1)) = (Fr.affineInv δ z).1 := by
        change soft (euclideanCoords T.dim (R • R⁻¹ •
          (euclideanCoords T.dim).symm (logit (Fr.affineInv δ z).1))) = _
        rw [smul_inv_smul₀ Rp.ne', ContinuousLinearEquiv.apply_symm_apply, soft_logit hz.1]
      have e2 : ε • euclideanCoords n (intoBall (inv z).2) = (Fr.affineInv δ z).2 := by
        change ε • euclideanCoords n (intoBall (outOfBall
          ((euclideanCoords n).symm (ε⁻¹ • (Fr.affineInv δ z).2)))) = _
        rw [intoBall_outOfBall (mem_ball_zero_iff.1 hz.2),
          ContinuousLinearEquiv.apply_symm_apply, smul_inv_smul₀ εp.ne']
      change Fr.affine δ (soft (euclideanCoords T.dim (R • (inv z).1)),
        ε • euclideanCoords n (intoBall (inv z).2)) = z
      rw [e1, e2]
      exact Fr.affine_affineInv δ δp.ne' z
    have ac : Continuous fun z => Fr.affineInv δ z := (Fr.contDiff_affineInv δ).continuous
    have Rgo : IsOpen Rg := by
      refine ((isOpen_openWeights _).preimage (continuous_fst.comp ac)).inter
        (isOpen_ball.preimage ?_)
      have q : Continuous fun z => (Fr.affineInv δ z).2 := continuous_snd.comp ac
      have q' : Continuous fun z => ε⁻¹ • (Fr.affineInv δ z).2 := q.const_smul ε⁻¹
      exact (euclideanCoords n).symm.continuous.comp q'
    have χ0d : ContDiff ℝ ∞ χ0 := by
      refine (Fr.contDiff_affine δ).comp (ContDiff.prodMk ?_ ?_)
      · exact contDiff_soft.comp ((euclideanCoords T.dim).contDiff.comp
          (contDiff_fst.const_smul R))
      · exact ((euclideanCoords n).contDiff.comp
          (contDiff_intoBall.comp contDiff_snd)).const_smul ε
    have invd : ContDiffOn ℝ ∞ inv Rg := by
      have a := (Fr.contDiff_affineInv δ)
      refine ContDiffOn.prodMk ?_ ?_
      · refine ((euclideanCoords T.dim).symm.contDiff.comp_contDiffOn
          (contDiffOn_logit.comp (contDiff_fst.comp a).contDiffOn fun z hz => hz.1)).const_smul _
      · refine contDiffOn_outOfBall.comp (((euclideanCoords n).symm.contDiff.comp
          ((contDiff_snd.comp a).const_smul _)).contDiffOn) fun z hz => hz.2
    have χ0o : IsOpenEmbedding χ0 := by
      refine IsOpenEmbedding.of_continuous_injective_isOpenMap χ0d.continuous
        (LeftInverse.injective inv_χ0) fun O hO => ?_
      have e : χ0 '' O = Rg ∩ inv ⁻¹' O := by
        refine Subset.antisymm ?_ fun z hz => ⟨inv z, hz.2, χ0_inv z hz.1⟩
        rintro _ ⟨w, hw, rfl⟩
        exact ⟨χ0Rg w, by rwa [mem_preimage, inv_χ0]⟩
      rw [e]
      exact invd.continuousOn.isOpen_inter_preimage Rgo hO
    have χ0t : ∀ w, χ0 w ∈ Ψ.target := fun w => (χ0Ω w).1
    let χ : HandleSpace T.dim n → M := fun w => Ψ.symm (χ0 w)
    have χo : IsOpenEmbedding χ := by
      refine IsOpenEmbedding.of_continuous_injective_isOpenMap
        (Ψ.continuousOn_symm.comp_continuous χ0d.continuous χ0t) (fun a b h => ?_) fun O hO => ?_
      · refine χ0o.injective ?_
        have := congrArg Ψ h
        rwa [Ψ.right_inv (χ0t a), Ψ.right_inv (χ0t b)] at this
      · have e : χ '' O = Ψ.symm '' (χ0 '' O) := (image_image _ _ _).symm
        rw [e]
        refine Ψ.isOpen_image_symm_of_subset_target (χ0o.isOpenMap _ hO) ?_
        rintro _ ⟨w, -, rfl⟩
        exact χ0t w
    have handle : (DiffStructure.handleSpace T.dim n).Smooth std χ0 :=
      smooth_ofChartedSpace χ0d.contMDiff
    have s1 : (DiffStructure.handleSpace T.dim n).Smooth σ χ :=
      Smooth.compOn Ψi Ψ.open_target handle χ0t
    have rχ : range χ ⊆ Ψ.source := by
      rintro _ ⟨w, rfl⟩
      exact Ψ.map_target (χ0t w)
    have invχ : ∀ x ∈ range χ, invFun χ x = inv (Ψ x) ∧ Ψ x ∈ Rg := by
      rintro _ ⟨w, rfl⟩
      have e : Ψ (χ w) = χ0 w := Ψ.right_inv (χ0t w)
      rw [leftInverse_invFun χo.injective, e, inv_χ0]
      exact ⟨rfl, χ0Rg w⟩
    have s2 : σ.SmoothOn (DiffStructure.handleSpace T.dim n) (invFun χ) (range χ) := by
      have a : std.SmoothOn (DiffStructure.handleSpace T.dim n) inv Rg :=
        smoothOn_ofChartedSpace Rgo invd.contMDiffOn
      have b := SmoothOn.trans (Ψs.restrictSet rχ) a fun x hx => (invχ x hx).2
      exact b.of_eqOn fun x hx => (invχ x hx).1
    have hZ : ∀ w : HandleSpace T.dim n, 1 ≤ ‖w.1‖ → χ w ∈ S := by
      intro w hw
      obtain ⟨z, hz, dz⟩ := mem_thickening_iff.1 (far w.1 hw)
      have m2 : χ0 w ∈ cthickening η2 bd := by
        refine mem_cthickening_of_dist_le _ z _ _ hz ?_
        have h1 := (near w).trans_le ((min_le_left _ _).trans (min_le_left _ _))
        have h2 := dist_triangle (χ0 w) (zr (R • w.1)) z
        have h3 : η2 = η + η := by
          rw [hη]
          ring
        linarith
      exact (η2sub m2).2
    have hE1 : Disjoint E (χ '' {w | ‖w.1‖ < 1}) := by
      rw [disjoint_right]
      rintro _ ⟨w, hw, rfl⟩ c
      have m3 : χ0 w ∈ cthickening η3 L := mem_cthickening_of_dist_le _ _ _ _
        ⟨w.1, mem_closedBall_zero_iff.2 (le_of_lt hw), rfl⟩
        ((near w).le.trans ((min_le_left _ _).trans (min_le_right _ _)))
      exact (η3sub m3).2 c
    have χV : range χ ⊆ V := by
      rintro _ ⟨w, rfl⟩
      exact (χ0Ω w).2
    obtain ⟨G, G0, Grel, Gresp, Gsurj, Gstd, Gball⟩ := exists_handle_isotopy (k := T.dim) (n := n)
      (by omega) hb Γ' Γ'0 χ χo s1 s2 hZ
    let g' : Isotopy (M × unitInterval) (M × unitInterval) :=
      ⟨G.toHomeomorph.trans g.toHomeomorph, fun z =>
        (g.fst_apply _).trans (G.fst_apply z)⟩
    have g'ap : ∀ t z, g'.slice t z = g.slice t (G.slice t z) := by
      intro t z
      have e : G.toHomeomorph (t, z) = (t, G.slice t z) := Prod.ext (G.fst_apply _) rfl
      change (g.toHomeomorph (G.toHomeomorph (t, z))).2
        = (g.toHomeomorph (t, G.slice t z)).2
      rw [e]
    have std' : stdSet σ (Γ.total.comap (g'.slice 1) (g'.slice 1).isOpenEmbedding)
        = stdSet σ (Γ'.total.comap (G.slice 1) (G.slice 1).isOpenEmbedding) := by
      refine congrArg (stdSet σ) ?_
      rw [eΓ', comap_comp]
      have c : (g'.slice 1 : M × unitInterval → M × unitInterval)
          = g.slice 1 ∘ G.slice 1 := funext (g'ap 1)
      simp only [c]
    have keep : E ⊆ stdSet σ (Γ.total.comap (g'.slice 1) (g'.slice 1).isOpenEmbedding) := by
      rw [std']
      exact fun x hx => Gstd ⟨ES hx, disjoint_left.1 hE1 hx⟩
    refine ⟨g', ?_, ?_, ?_, ?_, fun x hx => keep (Or.inl hx), ?_⟩
    · refine Homeomorph.ext fun z => ?_
      rw [g'ap, G0, g0]
      rfl
    · obtain ⟨Z1, Z1o, sub1, fix1⟩ := grel
      obtain ⟨Z2, Z2o, sub2, fix2⟩ := Grel
      refine ⟨Z1 ∩ Z2, Z1o.inter Z2o, fun z hz => ⟨sub1 hz, sub2 ?_⟩, fun t z hz => ?_⟩
      · rcases hz with (hz | hz) | hz
        · exact Or.inl ⟨fun ⟨w, _, ew⟩ => hz.1 (χV ⟨w, ew⟩), mem_univ _⟩
        · exact Or.inr hz
        · exact Or.inl ⟨disjoint_left.1 hE1 (Or.inl hz.1), mem_univ _⟩
      · rw [g'ap, g'ap, fix2 t hz.2, G0]
        change g.slice t z = g.slice 0 z
        exact fix1 t hz.1
    · intro t z hz
      rw [g'ap]
      exact gresp t (Gresp t hz)
    · intro t z hz
      obtain ⟨y, hy, ey⟩ := gsurj t hz
      obtain ⟨x, hx, ex⟩ := Gsurj t hy
      exact ⟨x, hx, by rw [g'ap, ex, ey]⟩
    · rintro T' (rfl | hT')
      swap
      · exact fun x hx => keep (Or.inr (mem_biUnion hT' hx))
      rintro _ ⟨z, hz, rfl⟩
      rcases split z hz with h | h
      swap
      · obtain ⟨T'', hT'', zT''⟩ := mem_iUnion₂.1 h
        exact keep (Or.inr (mem_biUnion (facesQ T'' hT'') ⟨z, zT'', rfl⟩))
      obtain ⟨μm, ez⟩ := Rel_coords z h
      set x' := R⁻¹ • (euclideanCoords T'.dim).symm (logit (Fr.affineInv δ z).1) with hx'
      have zx : zr (R • x') = z := by
        have e : euclideanCoords T'.dim (R • x') = logit (Fr.affineInv δ z).1 := by
          rw [hx', smul_inv_smul₀ Rp.ne', ContinuousLinearEquiv.apply_symm_apply]
        change Fr.affine δ (soft (euclideanCoords T'.dim (R • x')), 0) = z
        rw [e, soft_logit μm, ez]
      have χx : χ (x', 0) = Ψ.symm z := by
        refine congrArg Ψ.symm ?_
        change Fr.affine δ (soft (euclideanCoords T'.dim (R • x')),
          ε • euclideanCoords n (intoBall 0)) = z
        have b0 : intoBall (0 : EuclideanSpace ℝ (Fin n)) = 0 := by rw [intoBall, smul_zero]
        rw [b0, map_zero, smul_zero]
        exact zx
      rw [std', ← χx]
      by_cases hn : ‖x'‖ ≤ 1
      · exact Gball ⟨(x', 0), ⟨mem_closedBall_zero_iff.2 hn, mem_singleton _⟩, rfl⟩
      · refine Gstd ⟨hZ (x', 0) (not_le.1 hn).le, ?_⟩
        rintro ⟨w, hw, ew⟩
        rw [χo.injective ew] at hw
        exact hn (le_of_lt hw)
  have levels : ∀ d : ℕ, Good (N0 ∪ {T ∈ F | T.dim < d}) := by
    intro d
    induction d with
    | zero =>
      have e : N0 ∪ {T ∈ F | T.dim < 0} = N0 := by
        refine union_eq_self_of_subset_right fun T hT => ?_
        exact absurd hT.2 (Nat.not_lt_zero _)
      rw [e]
      exact start
    | succ d ih =>
      have Fd : {T ∈ F | T.dim = d}.Finite := Ff.subset fun T h => h.1
      have add : ∀ s : Set (KuhnSimplex (n₀ + 1)), s.Finite → s ⊆ {T ∈ F | T.dim = d} →
          Good ((N0 ∪ {T ∈ F | T.dim < d}) ∪ s) := by
        intro s sf
        induction s, sf using Set.Finite.induction_on with
        | empty =>
          intro _
          rwa [union_empty]
        | @insert T s _ _ ih2 =>
          intro sub
          have prev := ih2 ((subset_insert _ _).trans sub)
          have hT := sub (mem_insert T s)
          rw [union_insert]
          by_cases h : T ∈ N0 ∪ {T ∈ F | T.dim < d} ∪ s
          · rwa [insert_eq_of_mem h]
          refine step _ T hT.1 h (subset_union_left.trans subset_union_left) ?_ ?_ ?_ prev
          · refine union_subset (union_subset (fun _ h => h.1) fun _ h => h.1) fun T' h' => ?_
            exact (sub (mem_insert_of_mem _ h')).1
          · intro T' hT' lt
            rw [hT.2] at lt
            exact Or.inl (Or.inr ⟨hT', lt⟩)
          · rintro T' ((h' | h') | h')
            · exact Or.inl h'
            · exact Or.inr (by
                have := h'.2
                have := hT.2
                omega)
            · have := (sub (mem_insert_of_mem _ h')).2
              have := hT.2
              exact Or.inr (by omega)
      have h := add _ Fd subset_rfl
      have e : (N0 ∪ {T ∈ F | T.dim < d}) ∪ {T ∈ F | T.dim = d}
          = N0 ∪ {T ∈ F | T.dim < d + 1} := by
        rw [union_assoc]
        refine congrArg (N0 ∪ ·) ?_
        ext T
        change (T ∈ F ∧ T.dim < d) ∨ (T ∈ F ∧ T.dim = d) ↔ T ∈ F ∧ T.dim < d + 1
        constructor
        · rintro (⟨a, b⟩ | ⟨a, b⟩)
          · exact ⟨a, by omega⟩
          · exact ⟨a, by omega⟩
        · rintro ⟨a, b⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 b with h | h
          · exact Or.inl ⟨a, h⟩
          · exact Or.inr ⟨a, h⟩
      rwa [e] at h
  obtain ⟨g, g0, grel, gresp, gsurj, gW, gQ⟩ := levels (n₀ + 2)
  set S := stdSet σ (Γ.total.comap (g.slice 1) (g.slice 1).isOpenEmbedding) with hS
  have So : IsOpen S := isOpen_stdSet _ _
  have CDS : C ∪ D ⊆ S := by
    rintro x (hx | hx)
    · exact gW (subset_closure (CW hx))
    by_cases hw : x ∈ W'
    · exact gW (subset_closure hw)
    have xP : x ∈ D \ W' := ⟨hx, hw⟩
    have zK : Ψ x ∈ K := mem_image_of_mem _ xP
    obtain ⟨T, hT⟩ := KuhnSimplex.exists_mem_hull δp (Ψ x)
    have TF : T ∈ F := ⟨T, ⟨_, hT, zK⟩, subset_rfl⟩
    refine gQ T (Or.inr ⟨TF, ?_⟩) ⟨Ψ x, hT, Ψ.left_inv (PΨ xP)⟩
    have := T.dim_le
    omega
  refine ⟨g, g0, ?_, ?_, gresp, gsurj⟩
  · let A : Opens (M × unitInterval) := ⟨S ×ˢ univ, So.prod isOpen_univ⟩
    have eA : (Γ.total.comap (g.slice 1) (g.slice 1).isOpenEmbedding).restrict A
        = (σ.prod interval).restrict A := restrict_stdSet σ _
    refine ⟨A, prod_mono CDS subset_rfl,
      (g.slice 1).isOpenEmbedding.comp A.isOpen.isOpenEmbedding_subtypeVal, ?_⟩
    rw [← eA]
    exact (comap_comp Γ.total A.isOpen.isOpenEmbedding_subtypeVal
      (g.slice 1).isOpenEmbedding).symm
  · obtain ⟨Z, Zo, sub, fix⟩ := grel
    refine ⟨Z, Zo, fun z hz => sub ?_, fix⟩
    rcases hz with (hz | hz) | hz
    · exact Or.inl (Or.inl hz)
    · exact Or.inl (Or.inr hz)
    · exact Or.inr ⟨subset_closure (CW hz.1), mem_univ _⟩

end Novikov
