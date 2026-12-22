module

public import Novikov.SmoothStructure.Product.Glue
public import Novikov.SmoothStructure.Product.Local
public import Novikov.SmoothStructure.Handle.Quotient
public import Mathlib.Topology.IsLocalHomeomorph

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.DiffStructure

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

theorem smooth_into_comap {α : DiffStructure I M} {β : DiffStructure J P} {i : N → P}
    (hi : IsOpenEmbedding i) {f : M → N} (h : α.Smooth β (i ∘ f)) :
    α.Smooth (β.comap i hi) f := by
  cases isEmpty_or_nonempty N
  · let _ := α.chartedSpace
    let _ := (β.comap i hi).chartedSpace
    intro x
    exact isEmptyElim (f x)
  have k := Smooth.compOn (β.smoothOn_invFun_comap hi) hi.isOpen_range h fun x => mem_range_self _
  have e : invFun i ∘ i ∘ f = f := funext fun x => leftInverse_invFun hi.injective (f x)
  rwa [e] at k

theorem exists_open_embedding_restrict {f : M → N} (hf : IsLocalHomeomorph f) (x : M) :
    ∃ W : Opens M, x ∈ W ∧ IsOpenEmbedding (f ∘ (Subtype.val : W → M)) := by
  obtain ⟨e, hx, he⟩ := hf x
  refine ⟨⟨e.source, e.open_source⟩, hx, ?_⟩
  rw [he]
  exact e.isOpenEmbedding_restrict

theorem exists_comapLocal (τ : DiffStructure I N) {f : M → N} (hf : IsLocalHomeomorph f) :
    ∃ σ : DiffStructure I M, ∀ x : M, ∃ (W : Opens M) (h : IsOpenEmbedding (f ∘ Subtype.val)),
      x ∈ W ∧ σ.restrict W = τ.comap (f ∘ Subtype.val) h := by
  choose W hx hW using exists_open_embedding_restrict hf
  have compat : ∀ i j : M,
      (τ.comap (f ∘ Subtype.val) (hW i)).comap
          (Opens.inclusion (inf_le_left : W i ⊓ W j ≤ W i))
          (Opens.isOpenEmbedding_of_le inf_le_left)
        = (τ.comap (f ∘ Subtype.val) (hW j)).comap
          (Opens.inclusion (inf_le_right : W i ⊓ W j ≤ W j))
          (Opens.isOpenEmbedding_of_le inf_le_right) := by
    intro i j
    rw [comap_comp, comap_comp]
    rfl
  obtain ⟨σ, hσ⟩ := exists_glue W (fun x => ⟨x, hx x⟩) _ compat
  exact ⟨σ, fun x => ⟨W x, hW x, hx x, hσ x⟩⟩

def comapLocal (τ : DiffStructure I N) (f : M → N) (hf : IsLocalHomeomorph f) :
    DiffStructure I M :=
  Classical.choose (exists_comapLocal τ hf)

theorem smooth_comapLocal (τ : DiffStructure I N) {f : M → N} (hf : IsLocalHomeomorph f) :
    (τ.comapLocal f hf).Smooth τ f := by
  refine smooth_of_locally fun x => ?_
  obtain ⟨W, h, hx, e⟩ := Classical.choose_spec (exists_comapLocal τ hf) x
  refine ⟨W, W.isOpen, hx, (smoothOn_iff_restrict _ _ _ W).2 ?_⟩
  change (restrict (Classical.choose (exists_comapLocal τ hf)) W).Smooth τ _
  rw [e]
  exact τ.smooth_comap h

theorem smoothOn_into_comapLocal {α : DiffStructure J P} (τ : DiffStructure I N) {f : M → N}
    (hf : IsLocalHomeomorph f) {g : P → M} {s : Set P} (hs : IsOpen s) (hg : ContinuousOn g s)
    (h : α.SmoothOn τ (f ∘ g) s) : α.SmoothOn (τ.comapLocal f hf) g s := by
  refine (smoothOn_iff_restrict _ _ _ ⟨s, hs⟩).2 (smooth_of_locally fun p => ?_)
  obtain ⟨W, hW, hx, e⟩ := Classical.choose_spec (exists_comapLocal τ hf) (g p.1)
  set t : Set (⟨s, hs⟩ : Opens P) := (fun q => g q.1) ⁻¹' W with ht
  have ot : IsOpen t := W.isOpen.preimage hg.domRestrict
  refine ⟨t, ot, hx, (smoothOn_iff_restrict _ _ _ ⟨t, ot⟩).2 ?_⟩
  set β := (α.restrict ⟨s, hs⟩).restrict ⟨t, ot⟩ with hβ
  set k : (⟨t, ot⟩ : Opens (⟨s, hs⟩ : Opens P)) → W := fun q => ⟨g q.1.1, q.2⟩ with hk
  have h1 : β.Smooth τ ((f ∘ Subtype.val) ∘ k) := by
    have h' : (α.restrict ⟨s, hs⟩).Smooth τ ((f ∘ g) ∘ Subtype.val) :=
      (smoothOn_iff_restrict _ _ _ ⟨s, hs⟩).1 h
    exact h'.comp ((α.restrict ⟨s, hs⟩).smooth_comap ot.isOpenEmbedding_subtypeVal)
  have h2 : β.Smooth (τ.comap (f ∘ Subtype.val) hW) k := smooth_into_comap hW h1
  rw [← e] at h2
  have h3 : ((τ.comapLocal f hf).restrict W).Smooth (τ.comapLocal f hf) Subtype.val :=
    smooth_comap _ W.isOpen.isOpenEmbedding_subtypeVal
  exact h3.comp h2

theorem smooth_into_comapLocal {α : DiffStructure J P} (τ : DiffStructure I N) {f : M → N}
    (hf : IsLocalHomeomorph f) {g : P → M} (hg : Continuous g) (h : α.Smooth τ (f ∘ g)) :
    α.Smooth (τ.comapLocal f hf) g :=
  smooth_of_locally fun x => ⟨univ, isOpen_univ, mem_univ x,
    smoothOn_into_comapLocal τ hf isOpen_univ hg.continuousOn (h.smoothOn _)⟩

theorem restrict_comapLocal (τ : DiffStructure I N) {f : M → N} (hf : IsLocalHomeomorph f)
    (U : Opens M) (h : IsOpenEmbedding (f ∘ (Subtype.val : U → M))) :
    (τ.comapLocal f hf).restrict U = τ.comap (f ∘ Subtype.val) h := by
  refine eq_of_smooth_id ?_ ?_
  · exact smooth_into_comap (f := id) h ((smooth_comapLocal τ hf).comp (smooth_comap _ _))
  · have c : (τ.comap (f ∘ Subtype.val) h).Smooth (τ.comapLocal f hf) Subtype.val :=
      smooth_into_comapLocal τ hf continuous_subtype_val (τ.smooth_comap h)
    exact smooth_into_comap (f := id) U.isOpen.isOpenEmbedding_subtypeVal c

theorem eq_comapLocal_of_smooth {σ : DiffStructure I M} {τ : DiffStructure I N} {f : M → N}
    (hf : IsLocalHomeomorph f) (h : σ.Smooth τ f)
    (hi : ∀ x, ∃ (s : Set N) (g : N → M), IsOpen s ∧ f x ∈ s ∧ τ.SmoothOn σ g s ∧
      ∀ᶠ y in 𝓝 x, g (f y) = y) : σ = τ.comapLocal f hf := by
  refine eq_of_smooth_id (smooth_into_comapLocal τ hf continuous_id h) ?_
  refine smooth_of_locally fun x => ?_
  obtain ⟨s, g, so, xs, gs, e⟩ := hi x
  obtain ⟨u, ue, uo, xu⟩ := eventually_nhds_iff.1 e
  have uso : IsOpen (u ∩ f ⁻¹' s) := uo.inter (so.preimage hf.continuous)
  refine ⟨u ∩ f ⁻¹' s, uso, ⟨xu, xs⟩, ?_⟩
  have c : (τ.comapLocal f hf).SmoothOn σ (g ∘ f) (u ∩ f ⁻¹' s) :=
    SmoothOn.comp_of_mapsTo gs ((smooth_comapLocal τ hf).smoothOn _) fun y hy => hy.2
  exact c.congr_fun fun y hy => (ue y hy.1).symm

theorem exists_atlas_comapLocal (τ : DiffStructure I N) {f : M → N} (hf : IsLocalHomeomorph f)
    (x : M) {c : OpenPartialHomeomorph N H} (hc : c ∈ τ.atlas) (hx : f x ∈ c.source) :
    ∃ d ∈ (τ.comapLocal f hf).atlas, x ∈ d.source ∧ d x = c (f x) := by
  obtain ⟨W, xW, hW⟩ := exists_open_embedding_restrict hf x
  have hv : IsOpenEmbedding (Subtype.val : W → M) := W.isOpen.isOpenEmbedding_subtypeVal
  have : Nonempty W := ⟨⟨x, xW⟩⟩
  set g := hW.toOpenPartialHomeomorph (f ∘ Subtype.val) with hg
  set v := hv.toOpenPartialHomeomorph (Subtype.val : W → M) with hvv
  have m : g.trans c ∈ ((τ.comapLocal f hf).restrict W).atlas := by
    rw [restrict_comapLocal τ hf W hW]
    exact τ.mem_atlas_comap hW hc
  have m' : v.symm.trans (g.trans c) ∈ (τ.comapLocal f hf).atlas :=
    (mem_atlas_comap_iff _ hv _).1 m
  have vx : v.symm x = ⟨x, xW⟩ := v.left_inv (show (⟨x, xW⟩ : W) ∈ v.source by simp [hvv])
  refine ⟨_, m', ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa [hvv] using xW
  · simp [hg]
  · change f (v.symm x).1 ∈ c.source
    rw [vx]
    exact hx
  · change c (f (v.symm x).1) = c (f x)
    rw [vx]

theorem boundary_comapLocal [FiniteDimensional ℝ E] (τ : DiffStructure I N) {f : M → N} (hf : IsLocalHomeomorph f) :
    (τ.comapLocal f hf).boundary = f ⁻¹' τ.boundary := by
  ext x
  obtain ⟨c, hc, hx⟩ := τ.cover (f x)
  obtain ⟨d, hd, xd, e⟩ := exists_atlas_comapLocal τ hf x hc hx
  have h1 : f x ∈ τ.boundary ↔ I (c (f x)) ∈ frontier (range I) := by
    let _ := τ.chartedSpace
    exact mem_boundary_iff_of_chart hx
  have h2 : x ∈ (τ.comapLocal f hf).boundary ↔ I (d x) ∈ frontier (range I) := by
    let _ := (τ.comapLocal f hf).chartedSpace
    exact mem_boundary_iff_of_chart xd
  rw [mem_preimage, h1, h2, e]

theorem exists_atlas_of_comapLocal (τ : DiffStructure I N) {f : M → N} (hf : IsLocalHomeomorph f)
    {c : OpenPartialHomeomorph M H} (hc : c ∈ (τ.comapLocal f hf).atlas) {x : M}
    (hx : x ∈ c.source) :
    ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ W ⊆ c.source ∧ InjOn f W ∧
      ∃ d ∈ τ.atlas, ∀ y ∈ W, f y ∈ d.source ∧ d (f y) = c y := by
  obtain ⟨U, xU, hU⟩ := exists_open_embedding_restrict hf x
  have hv : IsOpenEmbedding (Subtype.val : U → M) := U.isOpen.isOpenEmbedding_subtypeVal
  have : Nonempty U := ⟨⟨x, xU⟩⟩
  set g := hU.toOpenPartialHomeomorph (f ∘ Subtype.val) with hg
  set v := hv.toOpenPartialHomeomorph (Subtype.val : U → M) with hvv
  have m : v.trans c ∈ (τ.comap (f ∘ Subtype.val) hU).atlas := by
    rw [← restrict_comapLocal τ hf U hU]
    exact (τ.comapLocal f hf).mem_atlas_comap hv hc
  have m' : g.symm.trans (v.trans c) ∈ τ.atlas := (mem_atlas_comap_iff τ hU _).1 m
  have inj : InjOn f U := fun a ha b hb e =>
    Subtype.ext_iff.1 (hU.injective (show (f ∘ Subtype.val) ⟨a, ha⟩ = (f ∘ Subtype.val) ⟨b, hb⟩ from e))
  refine ⟨U ∩ c.source, U.isOpen.inter c.open_source, ⟨xU, hx⟩, inter_subset_right,
    inj.mono inter_subset_left, _, m', fun y hy => ?_⟩
  have gy : g.symm (f y) = ⟨y, hy.1⟩ :=
    g.left_inv (show (⟨y, hy.1⟩ : U) ∈ g.source by simp [hg])
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change f y ∈ g.target
    exact g.map_source (show (⟨y, hy.1⟩ : U) ∈ g.source by simp [hg])
  · change g.symm (f y) ∈ (v.trans c).source
    rw [gy]
    exact ⟨by simp [hvv], hy.2⟩
  · change c (g.symm (f y)).1 = c y
    rw [gy]

theorem smoothOn_invFun_comapLocal [Nonempty M] (τ : DiffStructure I N) {f : M → N}
    (hf : IsLocalHomeomorph f) (x : M) :
    ∃ (s : Set N) (g : N → M), IsOpen s ∧ f x ∈ s ∧
      τ.SmoothOn (τ.comapLocal f hf) g s ∧ ∀ᶠ y in 𝓝 x, g (f y) = y := by
  obtain ⟨e, hx, he⟩ := hf x
  refine ⟨e.target, e.symm, e.open_target, ?_, ?_, ?_⟩
  · rw [he]
    exact e.map_source hx
  · refine smoothOn_into_comapLocal τ hf e.open_target e.continuousOn_symm ?_
    have c : τ.SmoothOn τ id e.target := (smooth_id_self τ).smoothOn _
    refine c.congr_fun fun y hy => ?_
    rw [he]
    exact e.right_inv hy
  · filter_upwards [e.open_source.mem_nhds hx] with y hy
    rw [he]
    exact e.left_inv hy

theorem injective_mfderiv_comapLocal (τ : DiffStructure I N) {f : M → N}
    (hf : IsLocalHomeomorph f) (x : M) :
    letI := (τ.comapLocal f hf).chartedSpace
    letI := τ.chartedSpace
    Injective (mfderiv I I f x) := by
  have : Nonempty M := ⟨x⟩
  let _ := (τ.comapLocal f hf).chartedSpace
  let _ := τ.chartedSpace
  obtain ⟨s, g, so, xs, gs, e⟩ := smoothOn_invFun_comapLocal τ hf x
  have df : MDiffAt f x := ((smooth_comapLocal τ hf : ContMDiff I I ∞ f) x).mdifferentiableAt
    (by simp)
  have dg : MDiffAt g (f x) := (ContMDiffOn.contMDiffAt (gs : ContMDiffOn I I ∞ g s)
    (so.mem_nhds xs)).mdifferentiableAt (by simp)
  have c := mfderiv_comp x dg df
  have i : mfderiv I I (g ∘ f) x = ContinuousLinearMap.id ℝ (TangentSpace I x) := by
    rw [← mfderiv_id]
    exact Filter.EventuallyEq.mfderiv_eq e
  intro a b h
  have k : ∀ v, mfderiv I I g (f x) (mfderiv I I f x v) = v := fun v => by
    have := DFunLike.congr_fun (c.symm.trans i) v
    exact this
  rw [← k a, ← k b, h]

theorem IsSliceOf.comapLocal {σ : DiffStructure I N} {Θ : DiffStructure (I.prod J) (N × P)}
    {p : P} (h : σ.IsSliceOf Θ p) {f : M → N} (hf : IsLocalHomeomorph f) {F : M × P → N × P}
    (hF : IsLocalHomeomorph F) (e : (F ∘ fun y => (y, p)) = (fun y => (y, p)) ∘ f) :
    (σ.comapLocal f hf).IsSliceOf (Θ.comapLocal F hF) p := by
  have j : σ.Smooth Θ fun y => (y, p) := by
    let _ := σ.chartedSpace
    let _ := Θ.chartedSpace
    exact h.1
  have j' : (σ.comapLocal f hf).Smooth (Θ.comapLocal F hF) fun y => (y, p) := by
    refine smooth_into_comapLocal Θ hF (by fun_prop) ?_
    rw [e]
    exact j.comp (smooth_comapLocal σ hf)
  refine ⟨j', fun x => ?_⟩
  let _ := (σ.comapLocal f hf).chartedSpace
  let _ := σ.chartedSpace
  let _ := Θ.chartedSpace
  let _ := (Θ.comapLocal F hF).chartedSpace
  have dj' : MDifferentiableAt I (I.prod J) (fun y : M => (y, p)) x :=
    ((j' : ContMDiff I (I.prod J) ∞ fun y : M => (y, p)) x).mdifferentiableAt (by simp)
  have dF : MDifferentiableAt (I.prod J) (I.prod J) F (x, p) :=
    ((smooth_comapLocal Θ hF : ContMDiff (I.prod J) (I.prod J) ∞ F)
      (x, p)).mdifferentiableAt (by simp)
  have key : Injective (mfderiv I (I.prod J) (F ∘ fun y : M => (y, p)) x) := by
    have df : MDifferentiableAt I I f x :=
      ((smooth_comapLocal σ hf : ContMDiff I I ∞ f) x).mdifferentiableAt (by simp)
    have dj : MDifferentiableAt I (I.prod J) (fun y : N => (y, p)) (f x) :=
      ((j : ContMDiff I (I.prod J) ∞ fun y : N => (y, p)) (f x)).mdifferentiableAt (by simp)
    rw [e, mfderiv_comp x dj df]
    exact (h.2 (f x)).comp (injective_mfderiv_comapLocal σ hf x)
  rw [mfderiv_comp x dF dj'] at key
  exact Injective.of_comp key

theorem HasProductCorners.comapLocal {k : ℕ}
    {Θ : DiffStructure ((manifoldModel (k + 1)).prod (𝓡∂ 1)) (N × unitInterval)}
    {σ : DiffStructure (manifoldModel (k + 1)) N}
    (h : Θ.HasProductCorners σ.boundary interval.boundary) {f : M → N}
    (hf : IsLocalHomeomorph f) (hF : IsLocalHomeomorph (Prod.map f (id : unitInterval → _))) :
    (Θ.comapLocal (Prod.map f id) hF).HasProductCorners (σ.comapLocal f hf).boundary
      interval.boundary := by
  intro d hd z hz
  obtain ⟨c, hc, hx⟩ := Θ.cover (Prod.map f id z)
  obtain ⟨d', hd', xd, e⟩ := exists_atlas_comapLocal Θ hF z hc hx
  let _ := (Θ.comapLocal (Prod.map f id) hF).chartedSpace
  have := (Θ.comapLocal (Prod.map f id) hF).isManifold
  have key : CornerAt d z ↔ CornerAt d' z :=
    ⟨CornerAt.of_atlas _ hd hd' hz xd, CornerAt.of_atlas _ hd' hd xd hz⟩
  change CornerAt d z ↔ _
  rw [key, boundary_comapLocal σ hf]
  unfold CornerAt
  rw [e]
  exact h c hc _ hx

def Concordance.comapLocal {k : ℕ} {σ₀ σ₁ : DiffStructure (manifoldModel (k + 1)) N}
    (Γ : σ₀.Concordance σ₁) {f : M → N} (hf : IsLocalHomeomorph f)
    (hF : IsLocalHomeomorph (Prod.map f (id : unitInterval → _))) :
    (σ₀.comapLocal f hf).Concordance (σ₁.comapLocal f hf) where
  total := Γ.total.comapLocal (Prod.map f id) hF
  corners := HasProductCorners.comapLocal Γ.corners hf hF
  slice_zero := IsSliceOf.comapLocal Γ.slice_zero hf hF rfl
  slice_one := IsSliceOf.comapLocal Γ.slice_one hf hF rfl

end Novikov.DiffStructure
