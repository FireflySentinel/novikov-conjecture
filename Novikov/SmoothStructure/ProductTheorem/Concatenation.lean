module

public import Novikov.SmoothStructure.Product.Chart
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.DiffStructure

section Boundary

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]

theorem boundary_congr (σ τ : DiffStructure I M) : σ.boundary = τ.boundary := by
  let _ := τ.chartedSpace
  exact σ.boundary_eq

theorem mem_interval_boundary {t : unitInterval} : t ∈ interval.boundary ↔ t = 0 ∨ t = 1 := by
  have e : interval.boundary = (𝓡∂ 1).boundary unitInterval := interval.boundary_eq
  rw [e, boundary_Icc]
  rfl

end Boundary

section Interval

theorem smoothOn_affine_projIcc (α β : ℝ) {s : Set unitInterval} (hs : IsOpen s)
    (h : ∀ t ∈ s, α * (t : ℝ) + β ∈ Icc (0 : ℝ) 1) :
    interval.SmoothOn interval (fun t : unitInterval => projIcc (0 : ℝ) 1 zero_le_one (α * (t : ℝ) + β)) s := by
  have a : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ fun t : unitInterval => α * (t : ℝ) + β :=
    ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff.comp contMDiff_subtypeVal_Icc
  exact smoothOn_ofChartedSpace hs
    ((contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp a.contMDiffOn h)

theorem interval_comap_eq {N : Type*} [TopologicalSpace N] {f g : N → unitInterval}
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g) {α β α' β' : ℝ}
    (h : ∀ x, (g x : ℝ) = α * (f x : ℝ) + β) (h' : ∀ x, (f x : ℝ) = α' * (g x : ℝ) + β') :
    interval.comap f hf = interval.comap g hg := by
  cases isEmpty_or_nonempty N
  · exact Subsingleton.elim _ _
  have key : ∀ (f g : N → unitInterval) (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
      (α β : ℝ), (∀ x, (g x : ℝ) = α * (f x : ℝ) + β) →
      (interval.comap f hf).Smooth (interval.comap g hg) id := by
    intro f g hf hg α β h
    have c : interval.SmoothOn interval
        (fun t : unitInterval => projIcc (0 : ℝ) 1 zero_le_one (α * (t : ℝ) + β)) (range f) := by
      refine smoothOn_affine_projIcc α β hf.isOpen_range ?_
      rintro _ ⟨x, rfl⟩
      rw [← h x]
      exact (g x).2
    have a := Smooth.compOn c hf.isOpen_range (interval.smooth_comap hf) fun x => mem_range_self x
    have e : (fun t : unitInterval => projIcc (0 : ℝ) 1 zero_le_one (α * (t : ℝ) + β)) ∘ f = g := by
      funext x
      rw [comp_apply, ← h x, projIcc_val]
    rw [e] at a
    have b := Smooth.compOn (interval.smoothOn_invFun_comap hg) hg.isOpen_range a
      fun x => mem_range_self x
    rwa [show invFun g ∘ g = id from (leftInverse_invFun hg.injective).comp_eq_id] at b
  exact eq_of_smooth_id (key f g hf hg α β h) (key g f hg hf α' β' h')

theorem isOpenEmbedding_symm_interval : IsOpenEmbedding (unitInterval.symm) :=
  unitInterval.symmHomeomorph.isOpenEmbedding

theorem interval_comap_symm :
    interval.comap unitInterval.symm isOpenEmbedding_symm_interval = interval := by
  rw [interval_comap_eq isOpenEmbedding_symm_interval IsOpenEmbedding.id (α := -1) (β := 1)
    (α' := -1) (β' := 1) (fun t => ?_) (fun t => ?_), comap_id]
  · simp only [id_eq, unitInterval.coe_symm_eq]
    ring
  · simp only [id_eq, unitInterval.coe_symm_eq]
    ring

end Interval

section Corners

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]

def CornerChart {W : Type*} [TopologicalSpace W] (Θ : DiffStructure (I.prod (𝓡∂ 1)) W)
    (z : W) (P : Prop) : Prop :=
  ∃ e ∈ Θ.atlas, z ∈ e.source ∧
    (I (e z).1 ∈ frontier (range I) ∧ (𝓡∂ 1) (e z).2 ∈ frontier (range (𝓡∂ 1)) ↔ P)

theorem CornerChart.comap {W N : Type*} [TopologicalSpace W] [TopologicalSpace N]
    {Θ : DiffStructure (I.prod (𝓡∂ 1)) W} {z : N} {P : Prop} {F : N → W}
    (hF : IsOpenEmbedding F) (h : CornerChart Θ (F z) P) : CornerChart (Θ.comap F hF) z P := by
  obtain ⟨c, hc, hx, iff⟩ := h
  have : Nonempty N := ⟨z⟩
  set g := hF.toOpenPartialHomeomorph F with hg
  exact ⟨g.trans c, Θ.mem_atlas_comap hF hc, ⟨by simp [hg], hx⟩, iff⟩

theorem CornerChart.of_comap {W N : Type*} [TopologicalSpace W] [TopologicalSpace N]
    {Θ : DiffStructure (I.prod (𝓡∂ 1)) W} {z : N} {P : Prop} {F : N → W}
    (hF : IsOpenEmbedding F) (h : CornerChart (Θ.comap F hF) z P) : CornerChart Θ (F z) P := by
  obtain ⟨c, hc, hx, iff⟩ := h
  have : Nonempty N := ⟨z⟩
  set g := hF.toOpenPartialHomeomorph F with hg
  have gz : g.symm (F z) = z := g.left_inv (by simp [hg])
  refine ⟨g.symm.trans c, (mem_atlas_comap_iff Θ hF c).1 hc, ⟨by simp [hg], ?_⟩, ?_⟩
  · change g.symm (F z) ∈ c.source
    rwa [gz]
  · change (I (c (g.symm (F z))).1 ∈ _ ∧ (𝓡∂ 1) (c (g.symm (F z))).2 ∈ _) ↔ P
    rwa [gz]

variable [FiniteDimensional ℝ E]

theorem cornerChart_prod (σ : DiffStructure I M) (z : M × unitInterval) :
    CornerChart (σ.prod interval) z (z.1 ∈ σ.boundary ∧ z.2 ∈ interval.boundary) := by
  obtain ⟨c, hc, hx⟩ := σ.cover z.1
  obtain ⟨d, hd, ht⟩ := interval.cover z.2
  refine ⟨c.prod d, prod_mem_atlas _ _ hc hd, ⟨hx, ht⟩, and_congr ?_ ?_⟩
  · let _ := σ.chartedSpace
    exact (mem_boundary_iff_of_chart hx).symm
  · let _ := interval.chartedSpace
    exact (mem_boundary_iff_of_chart ht).symm

end Corners

section Product

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]

theorem prod_interval_restrict_eq {σ τ : DiffStructure I X} {N : Opens X}
    (h : σ.restrict N = τ.restrict N) :
    (σ.prod interval).restrict ⟨(N : Set X) ×ˢ univ, N.isOpen.prod isOpen_univ⟩
      = (τ.prod interval).restrict ⟨(N : Set X) ×ˢ univ, N.isOpen.prod isOpen_univ⟩ := by
  have v : IsOpenEmbedding (Prod.map (Subtype.val : N → X) (id : unitInterval → unitInterval)) :=
    N.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  have k : (σ.prod interval).comap _ v = (τ.prod interval).comap _ v :=
    (comap_prod σ interval N.isOpen.isOpenEmbedding_subtypeVal IsOpenEmbedding.id).trans
      ((congrArg (fun ρ : DiffStructure I N => ρ.prod (interval.comap id IsOpenEmbedding.id)) h).trans
        (comap_prod τ interval N.isOpen.isOpenEmbedding_subtypeVal IsOpenEmbedding.id).symm)
  refine restrict_eq_of_comap_eq v k fun w hw => ?_
  exact ⟨(⟨w.1, hw.1⟩, w.2), rfl⟩

theorem restrict_eq_of_prod_interval_restrict_eq {σ τ : DiffStructure I X}
    {O : Opens (X × unitInterval)}
    (h : (σ.prod interval).restrict O = (τ.prod interval).restrict O) {N : Opens X}
    {t : unitInterval} (ht : ∀ x ∈ N, (x, t) ∈ O) : σ.restrict N = τ.restrict N := by
  refine restrict_eq_of_forall fun x hx => ?_
  obtain ⟨U, V, hU, hV, hxU, htV, sub⟩ := isOpen_prod_iff.1 O.isOpen x t (ht x hx)
  let U' : Opens X := ⟨U, hU⟩
  let V' : Opens unitInterval := ⟨V, hV⟩
  refine ⟨U', hxU, ?_⟩
  have v : IsOpenEmbedding (Prod.map (Subtype.val : U' → X) (Subtype.val : V' → unitInterval)) :=
    U'.isOpen.isOpenEmbedding_subtypeVal.prodMap V'.isOpen.isOpenEmbedding_subtypeVal
  have k : (σ.prod interval).comap _ v = (τ.prod interval).comap _ v :=
    comap_eq_of_eq_restrict h v fun w => sub ⟨w.1.2, w.2.2⟩
  have k' : (σ.restrict U').prod (interval.restrict V')
      = (τ.restrict U').prod (interval.restrict V') :=
    (comap_prod σ interval U'.isOpen.isOpenEmbedding_subtypeVal
      V'.isOpen.isOpenEmbedding_subtypeVal).symm.trans (k.trans (comap_prod τ interval
      U'.isOpen.isOpenEmbedding_subtypeVal V'.isOpen.isOpenEmbedding_subtypeVal))
  have : Nonempty V' := ⟨⟨t, htV⟩⟩
  exact prod_right_cancel k'

theorem prod_interval_comap_time (σ : DiffStructure I X) {V : Opens unitInterval}
    {a : V → unitInterval} (ha : IsOpenEmbedding a) {α β α' β' : ℝ}
    (h : ∀ t : V, ((t : unitInterval) : ℝ) = α * (a t : ℝ) + β)
    (h' : ∀ t : V, (a t : ℝ) = α' * ((t : unitInterval) : ℝ) + β')
    {N : Type*} [TopologicalSpace N] {e : N → X × V} (he : IsOpenEmbedding e)
    {f g : N → X × unitInterval} (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (ef : ∀ z, f z = ((e z).1, a (e z).2)) (eg : ∀ z, g z = ((e z).1, ((e z).2 : unitInterval))) :
    (σ.prod interval).comap f hf = (σ.prod interval).comap g hg := by
  have v : IsOpenEmbedding (Subtype.val : V → unitInterval) := V.isOpen.isOpenEmbedding_subtypeVal
  have i : interval.comap a ha = interval.comap Subtype.val v :=
    interval_comap_eq ha v h h'
  have p : (σ.prod interval).comap (Prod.map id a) (IsOpenEmbedding.id.prodMap ha)
      = (σ.prod interval).comap (Prod.map id Subtype.val) (IsOpenEmbedding.id.prodMap v) := by
    rw [comap_prod σ interval IsOpenEmbedding.id ha, comap_prod σ interval IsOpenEmbedding.id v,
      i]
  have q := congrArg (fun τ : DiffStructure _ (X × V) => τ.comap e he) p
  simp only [comap_comp] at q
  have f' : Prod.map id a ∘ e = f := funext fun z => (ef z).symm
  have g' : Prod.map id Subtype.val ∘ e = g := funext fun z => (eg z).symm
  simp only [f', g'] at q
  exact q

end Product

section Glue

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]

theorem exists_glue_of_lt {ι : Type*} [LinearOrder ι] (W : ι → Opens M) (cov : ∀ x, ∃ i, x ∈ W i)
    (ρ : ∀ i, DiffStructure I (W i))
    (compat : ∀ i j, i < j →
      (ρ i).comap (Opens.inclusion (inf_le_left : W i ⊓ W j ≤ W i))
          (Opens.isOpenEmbedding_of_le inf_le_left)
        = (ρ j).comap (Opens.inclusion (inf_le_right : W i ⊓ W j ≤ W j))
          (Opens.isOpenEmbedding_of_le inf_le_right)) :
    ∃ σ : DiffStructure I M, ∀ i, σ.restrict (W i) = ρ i := by
  refine exists_glue W cov ρ fun i j => ?_
  rcases lt_trichotomy i j with h | h | h
  · exact compat i j h
  · subst h
    rfl
  have le : W i ⊓ W j ≤ W j ⊓ W i := (inf_comm _ _).le
  have := congrArg (fun τ : DiffStructure _ (W j ⊓ W i : Opens M) =>
    τ.comap (Opens.inclusion le) (Opens.isOpenEmbedding_of_le le)) (compat j i h)
  simp only [comap_comp] at this
  exact this.symm

end Glue

section Model

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {k : ℕ} {L : E ≃L[ℝ] (Fin (k + 1) → ℝ)}
  {φ : H ≃ₜ ManifoldHalfSpace (k + 1)} (hφ : ∀ h, manifoldModel (k + 1) (φ h) = L (I h))
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

omit [FiniteDimensional ℝ E] in
include hφ in
theorem hasProductCorners_of_cornerChart {Θ : DiffStructure (I.prod (𝓡∂ 1)) (X × unitInterval)}
    {A : Set X} {B : Set unitInterval}
    (h : ∀ z, CornerChart Θ z (z.1 ∈ A ∧ z.2 ∈ B)) : Θ.HasProductCorners A B :=
  hasProductCorners_of_model hφ h

omit [FiniteDimensional ℝ E] in
theorem isConditioned_of_agreeNear {σ₀ σ₁ : DiffStructure I X} {Γ : σ₀.Concordance σ₁}
    (h0 : Γ.total.AgreeNear (σ₀.prod interval) (univ ×ˢ {0}))
    (h1 : Γ.total.AgreeNear (σ₁.prod interval) (univ ×ˢ {1})) : Γ.IsConditioned := by
  have key : ∀ (σ : DiffStructure I X) (t₀ : unitInterval),
      Γ.total.AgreeNear (σ.prod interval) (univ ×ˢ {t₀}) → ∀ x : X,
      ∃ (U : Opens X) (V : Opens unitInterval) (ρ : DiffStructure I U), x ∈ U ∧ t₀ ∈ V ∧
        Γ.total.comap (Prod.map Subtype.val Subtype.val)
          (U.isOpen.isOpenEmbedding_subtypeVal.prodMap V.isOpen.isOpenEmbedding_subtypeVal)
          = ρ.prod (interval.restrict V) := by
    rintro σ t₀ ⟨O, hO, e⟩ x
    obtain ⟨U, V, hU, hV, hx, ht, sub⟩ := isOpen_prod_iff.1 O.isOpen x t₀ (hO ⟨mem_univ _, rfl⟩)
    let U' : Opens X := ⟨U, hU⟩
    let V' : Opens unitInterval := ⟨V, hV⟩
    refine ⟨U', V', σ.restrict U', hx, ht, ?_⟩
    have p : (σ.restrict U').prod (interval.restrict V')
        = (σ.prod interval).comap (Prod.map Subtype.val Subtype.val)
          (U'.isOpen.isOpenEmbedding_subtypeVal.prodMap V'.isOpen.isOpenEmbedding_subtypeVal) :=
      (comap_prod σ interval _ _).symm
    rw [p]
    exact comap_eq_of_eq_restrict e _ fun w => sub ⟨w.1.2, w.2.2⟩
  rintro ⟨x, t⟩ ⟨-, ht⟩
  rcases ht with rfl | ht
  · exact key σ₀ 0 h0 x
  · rw [mem_singleton_iff] at ht
    subst ht
    exact key σ₁ 1 h1 x

theorem agreeNear_of_isConditioned {σ₀ σ₁ : DiffStructure I X} {Γ : σ₀.Concordance σ₁}
    (h : Γ.IsConditioned) {σ : DiffStructure I X} {t₀ : unitInterval} (ht₀ : t₀ ∈ ({0, 1} : Set _))
    (s : σ.IsSliceOf Γ.total t₀) :
    Γ.total.AgreeNear (σ.prod interval) (univ ×ˢ {t₀}) := by
  choose U V ρ hx ht e using fun x : X => h (x, t₀) ⟨mem_univ _, ht₀⟩
  let O : Opens (X × unitInterval) := ⟨⋃ x, (U x : Set X) ×ˢ (V x : Set unitInterval),
    isOpen_iUnion fun x => (U x).isOpen.prod (V x).isOpen⟩
  refine ⟨O, fun z hz => ?_, restrict_eq_of_forall fun z hz => ?_⟩
  · obtain ⟨-, h⟩ := hz
    rw [mem_singleton_iff] at h
    exact mem_iUnion.2 ⟨z.1, hx z.1, h ▸ ht z.1⟩
  obtain ⟨x, hz⟩ := mem_iUnion.1 hz
  refine ⟨⟨(U x : Set X) ×ˢ (V x : Set unitInterval), (U x).isOpen.prod (V x).isOpen⟩, hz, ?_⟩
  have eρ : σ.restrict (U x) = ρ x := eq_restrict_of_slice s (ht x) (e x)
  have p : (ρ x).prod (interval.restrict (V x))
      = (σ.prod interval).comap (Prod.map Subtype.val Subtype.val)
        ((U x).isOpen.isOpenEmbedding_subtypeVal.prodMap
          (V x).isOpen.isOpenEmbedding_subtypeVal) := by
    rw [← eρ]
    exact (comap_prod σ interval _ _).symm
  have e' := (e x).trans p
  refine restrict_eq_of_comap_eq _ e' fun w hw => ?_
  exact ⟨(⟨w.1, hw.1⟩, ⟨w.2, hw.2⟩), rfl⟩

include hφ in
theorem exists_concordance_of_embedding (θ : DiffStructure I Y)
    (F : X × unitInterval → Y × unitInterval) (hF : IsOpenEmbedding F) {f₀ f₁ : X → Y}
    (hf₀ : IsOpenEmbedding f₀) (hf₁ : IsOpenEmbedding f₁)
    (h0 : ∀ x (t : unitInterval), (t : ℝ) < 1 / 4 → F (x, t) = (f₀ x, t))
    (h1 : ∀ x (t : unitInterval), 3 / 4 < (t : ℝ) → F (x, t) = (f₁ x, t))
    (h2 : ∀ z, (F z).2 = z.2) :
    ∃ Γ : (θ.comap f₀ hf₀).Concordance (θ.comap f₁ hf₁), Γ.IsConditioned ∧
      ∀ C : Set X, IsOpen C → (∀ x ∈ C, ∀ t, F (x, t) = (f₀ x, t)) → Γ.IsRel C := by
  set Θ := (θ.prod interval).comap F hF with hΘ
  have near : ∀ (f : X → Y) (hf : IsOpenEmbedding f) (O : Opens (X × unitInterval)),
      (∀ z ∈ O, F z = (f z.1, z.2)) →
      Θ.restrict O = ((θ.comap f hf).prod interval).restrict O := by
    intro f hf O h
    have v : IsOpenEmbedding (Subtype.val : O → X × unitInterval) :=
      O.isOpen.isOpenEmbedding_subtypeVal
    have P : (θ.comap f hf).prod interval
        = (θ.prod interval).comap (Prod.map f id) (hf.prodMap IsOpenEmbedding.id) := by
      rw [comap_prod θ interval hf IsOpenEmbedding.id, comap_id]
    change Θ.comap _ v = ((θ.comap f hf).prod interval).comap _ v
    rw [hΘ, P, comap_comp, comap_comp]
    congr 1
    funext z
    exact h z z.2
  have tv : Continuous fun z : X × unitInterval => (z.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  let O₀ : Opens (X × unitInterval) := ⟨{z | (z.2 : ℝ) < 1 / 4}, isOpen_Iio.preimage tv⟩
  let O₁ : Opens (X × unitInterval) := ⟨{z | 3 / 4 < (z.2 : ℝ)}, isOpen_Ioi.preimage tv⟩
  have e₀ : Θ.restrict O₀ = ((θ.comap f₀ hf₀).prod interval).restrict O₀ :=
    near f₀ hf₀ O₀ fun z hz => h0 z.1 z.2 hz
  have e₁ : Θ.restrict O₁ = ((θ.comap f₁ hf₁).prod interval).restrict O₁ :=
    near f₁ hf₁ O₁ fun z hz => h1 z.1 z.2 hz
  have z0 : ∀ x : X, (x, (0 : unitInterval)) ∈ O₀ := fun x =>
    show ((0 : unitInterval) : ℝ) < 1 / 4 by norm_num
  have z1 : ∀ x : X, (x, (1 : unitInterval)) ∈ O₁ := fun x =>
    show 3 / 4 < ((1 : unitInterval) : ℝ) by norm_num
  have s0 : (θ.comap f₀ hf₀).IsSliceOf Θ 0 :=
    (isSliceOf_prod (θ.comap f₀ hf₀) interval 0).of_restrict_eq e₀.symm z0
  have s1 : (θ.comap f₁ hf₁).IsSliceOf Θ 1 :=
    (isSliceOf_prod (θ.comap f₁ hf₁) interval 1).of_restrict_eq e₁.symm z1
  have corners : Θ.HasProductCorners (θ.comap f₀ hf₀).boundary interval.boundary := by
    refine hasProductCorners_of_cornerChart hφ fun z => ?_
    obtain ⟨c, hc, hz, iff⟩ := CornerChart.comap hF (cornerChart_prod θ (F z))
    refine ⟨c, hc, hz, iff.trans ?_⟩
    rw [h2]
    refine and_congr_left fun ht => ?_
    rcases mem_interval_boundary.1 ht with h | h
    · have e : F z = (f₀ z.1, z.2) := h0 z.1 z.2 (by rw [h]; norm_num)
      rw [boundary_comap, e]
      rfl
    · have e : F z = (f₁ z.1, z.2) := h1 z.1 z.2 (by rw [h]; norm_num)
      rw [boundary_congr (θ.comap f₀ hf₀) (θ.comap f₁ hf₁), boundary_comap, e]
      rfl
  refine ⟨⟨Θ, corners, s0, s1⟩, ?_, fun C hC h => ?_⟩
  · refine isConditioned_of_agreeNear ⟨O₀, ?_, e₀⟩ ⟨O₁, ?_, e₁⟩
    · rintro ⟨x, t⟩ ⟨-, ht⟩
      rw [mem_singleton_iff] at ht
      subst ht
      exact z0 x
    · rintro ⟨x, t⟩ ⟨-, ht⟩
      rw [mem_singleton_iff] at ht
      subst ht
      exact z1 x
  · exact ⟨⟨C ×ˢ univ, hC.prod isOpen_univ⟩, subset_rfl,
      near f₀ hf₀ _ fun z hz => h z.1 hz.1 z.2⟩

include hφ in
theorem Concordance.exists_symm {σ₀ σ₁ : DiffStructure I X} (Γ : σ₀.Concordance σ₁)
    (hΓ : Γ.IsConditioned) :
    ∃ Γ' : σ₁.Concordance σ₀, Γ'.IsConditioned ∧ ∀ C, Γ.IsRel C → IsOpen C → Γ'.IsRel C := by
  set r : X × unitInterval → X × unitInterval := Prod.map id unitInterval.symm with hr
  have ro : IsOpenEmbedding r := IsOpenEmbedding.id.prodMap isOpenEmbedding_symm_interval
  set Θ := Γ.total.comap r ro with hΘ
  have flip : ∀ σ : DiffStructure I X, (σ.prod interval).comap r ro = σ.prod interval := by
    intro σ
    rw [show (σ.prod interval).comap r ro = (σ.comap id IsOpenEmbedding.id).prod
        (interval.comap unitInterval.symm isOpenEmbedding_symm_interval) from
      comap_prod σ interval IsOpenEmbedding.id isOpenEmbedding_symm_interval, comap_id,
      interval_comap_symm]
  have rc : Continuous r := ro.continuous
  have near : ∀ (σ : DiffStructure I X) (A B : Set (X × unitInterval)), B ⊆ r ⁻¹' A →
      Γ.total.AgreeNear (σ.prod interval) A → Θ.AgreeNear (σ.prod interval) B := by
    rintro σ A B hAB ⟨O, hO, e⟩
    let O' : Opens (X × unitInterval) := ⟨r ⁻¹' O, O.isOpen.preimage rc⟩
    refine ⟨O', fun z hz => hO (hAB hz), ?_⟩
    have v : IsOpenEmbedding (Subtype.val : O' → X × unitInterval) :=
      O'.isOpen.isOpenEmbedding_subtypeVal
    change Θ.comap _ v = (σ.prod interval).comap _ v
    conv_rhs => rw [← flip σ]
    rw [hΘ, comap_comp, comap_comp]
    exact comap_eq_of_eq_restrict e _ fun z => z.2
  have a0 := agreeNear_of_isConditioned hΓ (t₀ := 0) (mem_insert _ _) Γ.slice_zero
  have a1 := agreeNear_of_isConditioned hΓ (t₀ := 1) (mem_insert_of_mem _ rfl) Γ.slice_one
  have b0 : Θ.AgreeNear (σ₁.prod interval) (univ ×ˢ {0}) := by
    refine near σ₁ _ _ (fun z hz => ?_) a1
    have h : z.2 = 0 := hz.2
    refine ⟨mem_univ _, ?_⟩
    change unitInterval.symm z.2 ∈ ({1} : Set unitInterval)
    rw [h, unitInterval.symm_zero]
    rfl
  have b1 : Θ.AgreeNear (σ₀.prod interval) (univ ×ˢ {1}) := by
    refine near σ₀ _ _ (fun z hz => ?_) a0
    have h : z.2 = 1 := hz.2
    refine ⟨mem_univ _, ?_⟩
    change unitInterval.symm z.2 ∈ ({0} : Set unitInterval)
    rw [h, unitInterval.symm_one]
    rfl
  have s0 : σ₁.IsSliceOf Θ 0 := by
    obtain ⟨O, hO, e⟩ := b0
    exact (isSliceOf_prod σ₁ interval 0).of_restrict_eq e.symm fun x => hO ⟨mem_univ _, rfl⟩
  have s1 : σ₀.IsSliceOf Θ 1 := by
    obtain ⟨O, hO, e⟩ := b1
    exact (isSliceOf_prod σ₀ interval 1).of_restrict_eq e.symm fun x => hO ⟨mem_univ _, rfl⟩
  have corners : Θ.HasProductCorners σ₁.boundary interval.boundary := by
    refine hasProductCorners_of_cornerChart hφ fun z => ?_
    obtain ⟨c, hc, hz⟩ := Γ.total.cover (r z)
    have h : CornerChart Γ.total (r z) ((r z).1 ∈ σ₀.boundary ∧ (r z).2 ∈ interval.boundary) :=
      ⟨c, hc, hz, Γ.corners c hc _ hz⟩
    obtain ⟨d, hd, hzd, iff⟩ := h.comap ro
    refine ⟨d, hd, hzd, iff.trans (and_congr ?_ ?_)⟩
    · rw [boundary_congr σ₁ σ₀]
      rfl
    · change unitInterval.symm z.2 ∈ interval.boundary ↔ z.2 ∈ interval.boundary
      have e := boundary_comap interval isOpenEmbedding_symm_interval
      rw [interval_comap_symm] at e
      exact (Set.ext_iff.1 e z.2).symm
  refine ⟨⟨Θ, corners, s0, s1⟩, isConditioned_of_agreeNear b0 b1, fun C hC hCo => ?_⟩
  obtain ⟨O, hO, e⟩ := hC
  have σe : σ₀.restrict ⟨C, hCo⟩ = σ₁.restrict ⟨C, hCo⟩ := by
    obtain ⟨P, hP, e1⟩ := a1
    have k : (σ₀.prod interval).restrict (O ⊓ P) = (σ₁.prod interval).restrict (O ⊓ P) := by
      refine (restrict_eq_of_comap_eq O.isOpen.isOpenEmbedding_subtypeVal e (O := O ⊓ P)
        fun w hw => ⟨⟨w, hw.1⟩, rfl⟩).symm.trans ?_
      exact restrict_eq_of_comap_eq P.isOpen.isOpenEmbedding_subtypeVal e1
        fun w hw => ⟨⟨w, hw.2⟩, rfl⟩
    exact restrict_eq_of_prod_interval_restrict_eq k (t := 1) fun x hx =>
      ⟨hO ⟨hx, mem_univ _⟩, hP ⟨mem_univ _, rfl⟩⟩
  have old : Γ.total.AgreeNear (σ₁.prod interval) (C ×ˢ univ) := by
    let Q : Opens (X × unitInterval) := O ⊓ ⟨C ×ˢ univ, hCo.prod isOpen_univ⟩
    refine ⟨Q, fun z hz => ⟨hO hz, hz⟩, ?_⟩
    refine (restrict_eq_of_comap_eq O.isOpen.isOpenEmbedding_subtypeVal e (O := Q)
      fun w hw => ⟨⟨w, hw.1⟩, rfl⟩).trans ?_
    exact restrict_eq_of_comap_eq (hCo.prod isOpen_univ).isOpenEmbedding_subtypeVal
      (prod_interval_restrict_eq σe) fun w hw => ⟨⟨w, hw.2⟩, rfl⟩
  exact near σ₁ (C ×ˢ univ) (C ×ˢ univ) (fun z hz => ⟨hz.1, mem_univ _⟩) old

def leftHalf : Opens unitInterval :=
  ⟨{t | (t : ℝ) < 1 / 2}, isOpen_Iio.preimage continuous_subtype_val⟩

def rightHalf : Opens unitInterval :=
  ⟨{t | 1 / 2 < (t : ℝ)}, isOpen_Ioi.preimage continuous_subtype_val⟩

def leftDouble (t : leftHalf) : unitInterval :=
  ⟨2 * ((t : unitInterval) : ℝ), mul_nonneg zero_le_two t.1.2.1, by
    have : ((t : unitInterval) : ℝ) < 1 / 2 := t.2
    linarith⟩

def rightDouble (t : rightHalf) : unitInterval :=
  ⟨2 * ((t : unitInterval) : ℝ) - 1, by
    have : 1 / 2 < ((t : unitInterval) : ℝ) := t.2
    linarith, by
    have := t.1.2.2
    linarith⟩

theorem isOpenEmbedding_leftDouble : IsOpenEmbedding leftDouble := by
  let R : Set unitInterval := {s | (s : ℝ) < 1}
  have Ro : IsOpen R := isOpen_Iio.preimage continuous_subtype_val
  have half : ∀ s : R, ((s : unitInterval) : ℝ) / 2 ∈ Icc (0 : ℝ) 1 := fun s => by
    have h0 := s.1.2.1
    have h1 := s.1.2.2
    constructor <;> linarith
  let h : leftHalf ≃ₜ R :=
    { toFun := fun t => ⟨leftDouble t, by
        have : ((t : unitInterval) : ℝ) < 1 / 2 := t.2
        change 2 * ((t : unitInterval) : ℝ) < 1
        linarith⟩
      invFun := fun s => ⟨⟨_, half s⟩, by
        have : ((s : unitInterval) : ℝ) < 1 := s.2
        change ((s : unitInterval) : ℝ) / 2 < 1 / 2
        linarith⟩
      left_inv := fun t => Subtype.ext <| Subtype.ext <| by
        change 2 * ((t : unitInterval) : ℝ) / 2 = _
        ring
      right_inv := fun s => Subtype.ext <| Subtype.ext <| by
        change 2 * (((s : unitInterval) : ℝ) / 2) = _
        ring
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact (continuous_subtype_val.comp continuous_subtype_val).div_const 2 }
  exact Ro.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding

theorem isOpenEmbedding_rightDouble : IsOpenEmbedding rightDouble := by
  let R : Set unitInterval := {s | 0 < (s : ℝ)}
  have Ro : IsOpen R := isOpen_Ioi.preimage continuous_subtype_val
  have half : ∀ s : R, (((s : unitInterval) : ℝ) + 1) / 2 ∈ Icc (0 : ℝ) 1 := fun s => by
    have h0 := s.1.2.1
    have h1 := s.1.2.2
    constructor <;> linarith
  let h : rightHalf ≃ₜ R :=
    { toFun := fun t => ⟨rightDouble t, by
        have : 1 / 2 < ((t : unitInterval) : ℝ) := t.2
        change 0 < 2 * ((t : unitInterval) : ℝ) - 1
        linarith⟩
      invFun := fun s => ⟨⟨_, half s⟩, by
        have : 0 < ((s : unitInterval) : ℝ) := s.2
        change 1 / 2 < (((s : unitInterval) : ℝ) + 1) / 2
        linarith⟩
      left_inv := fun t => Subtype.ext <| Subtype.ext <| by
        change (2 * ((t : unitInterval) : ℝ) - 1 + 1) / 2 = _
        ring
      right_inv := fun s => Subtype.ext <| Subtype.ext <| by
        change 2 * ((((s : unitInterval) : ℝ) + 1) / 2) - 1 = _
        ring
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact (continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).sub
          continuous_const
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact ((continuous_subtype_val.comp continuous_subtype_val).add continuous_const).div_const
          2 }
  exact Ro.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding

include hφ in
theorem Concordance.exists_trans {σ₀ σ₁ σ₂ : DiffStructure I X} (Γ₁ : σ₀.Concordance σ₁)
    (Γ₂ : σ₁.Concordance σ₂) (h₁ : Γ₁.IsConditioned) (h₂ : Γ₂.IsConditioned) :
    ∃ Γ : σ₀.Concordance σ₂, Γ.IsConditioned ∧
      ∀ C, IsOpen C → Γ₁.IsRel C → Γ₂.IsRel C → Γ.IsRel C := by
  have mid1 := agreeNear_of_isConditioned h₁ (t₀ := 1) (mem_insert_of_mem _ rfl) Γ₁.slice_one
  have mid2 := agreeNear_of_isConditioned h₂ (t₀ := 0) (mem_insert _ _) Γ₂.slice_zero
  have beg := agreeNear_of_isConditioned h₁ (t₀ := 0) (mem_insert _ _) Γ₁.slice_zero
  have fin := agreeNear_of_isConditioned h₂ (t₀ := 1) (mem_insert_of_mem _ rfl) Γ₂.slice_one
  obtain ⟨O₁, hO₁, e₁⟩ := mid1
  obtain ⟨O₂, hO₂, e₂⟩ := mid2
  have tv : Continuous fun z : X × unitInterval => (z.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  let W₁ : Opens (X × unitInterval) := ⟨{z | z.2 ∈ leftHalf}, leftHalf.isOpen.preimage
    continuous_snd⟩
  let W₂ : Opens (X × unitInterval) := ⟨{z | z.2 ∈ rightHalf}, rightHalf.isOpen.preimage
    continuous_snd⟩
  let p₁ : X × unitInterval → X × unitInterval := fun z =>
    (z.1, projIcc (0 : ℝ) 1 zero_le_one (2 * (z.2 : ℝ)))
  let p₂ : X × unitInterval → X × unitInterval := fun z =>
    (z.1, projIcc (0 : ℝ) 1 zero_le_one (2 * (z.2 : ℝ) - 1))
  have p₁c : Continuous p₁ :=
    continuous_fst.prodMk (continuous_projIcc.comp (continuous_const.mul tv))
  have p₂c : Continuous p₂ :=
    continuous_fst.prodMk (continuous_projIcc.comp ((continuous_const.mul tv).sub continuous_const))
  let W₀ : Opens (X × unitInterval) :=
    ⟨p₁ ⁻¹' O₁ ∩ p₂ ⁻¹' O₂, (O₁.isOpen.preimage p₁c).inter (O₂.isOpen.preimage p₂c)⟩
  let j₁ : W₁ → X × leftHalf := fun z => (z.1.1, ⟨z.1.2, z.2⟩)
  let j₂ : W₂ → X × rightHalf := fun z => (z.1.1, ⟨z.1.2, z.2⟩)
  have j₁o : IsOpenEmbedding j₁ := by
    refine IsOpenEmbedding.of_comp j₁ (IsOpenEmbedding.id.prodMap
      leftHalf.isOpen.isOpenEmbedding_subtypeVal) ?_
    exact W₁.isOpen.isOpenEmbedding_subtypeVal
  have j₂o : IsOpenEmbedding j₂ := by
    refine IsOpenEmbedding.of_comp j₂ (IsOpenEmbedding.id.prodMap
      rightHalf.isOpen.isOpenEmbedding_subtypeVal) ?_
    exact W₂.isOpen.isOpenEmbedding_subtypeVal
  let k₁ : W₁ → X × unitInterval := Prod.map id leftDouble ∘ j₁
  let k₂ : W₂ → X × unitInterval := Prod.map id rightDouble ∘ j₂
  have k₁o : IsOpenEmbedding k₁ :=
    (IsOpenEmbedding.id.prodMap isOpenEmbedding_leftDouble).comp j₁o
  have k₂o : IsOpenEmbedding k₂ :=
    (IsOpenEmbedding.id.prodMap isOpenEmbedding_rightDouble).comp j₂o
  have k₁p : ∀ z : W₁, k₁ z = p₁ z.1 := by
    intro z
    have h : (z.1.2 : ℝ) < 1 / 2 := z.2
    have m : 2 * (z.1.2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg zero_le_two z.1.2.2.1, by linarith⟩
    exact Prod.ext rfl (projIcc_of_mem zero_le_one m).symm
  have k₂p : ∀ z : W₂, k₂ z = p₂ z.1 := by
    intro z
    have h : 1 / 2 < (z.1.2 : ℝ) := z.2
    have m : 2 * (z.1.2 : ℝ) - 1 ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith, by linarith [z.1.2.2.2]⟩
    exact Prod.ext rfl (projIcc_of_mem zero_le_one m).symm
  have time₁ : ∀ (σ : DiffStructure I X) (Q : Opens (X × unitInterval)) (hQ : Q ≤ W₁),
      (σ.prod interval).comap (k₁ ∘ Opens.inclusion hQ)
        (k₁o.comp (Opens.isOpenEmbedding_of_le hQ)) = (σ.prod interval).restrict Q := by
    intro σ Q hQ
    refine prod_interval_comap_time σ isOpenEmbedding_leftDouble (α := 1 / 2) (β := 0) (α' := 2)
      (β' := 0) (fun t => ?_) (fun t => ?_) (j₁o.comp (Opens.isOpenEmbedding_of_le hQ)) _ _
      (fun _ => rfl) fun _ => rfl
    · change _ = 1 / 2 * (2 * ((t : unitInterval) : ℝ)) + 0
      ring
    · change 2 * ((t : unitInterval) : ℝ) = _
      ring
  have time₂ : ∀ (σ : DiffStructure I X) (Q : Opens (X × unitInterval)) (hQ : Q ≤ W₂),
      (σ.prod interval).comap (k₂ ∘ Opens.inclusion hQ)
        (k₂o.comp (Opens.isOpenEmbedding_of_le hQ)) = (σ.prod interval).restrict Q := by
    intro σ Q hQ
    refine prod_interval_comap_time σ isOpenEmbedding_rightDouble (α := 1 / 2) (β := 1 / 2)
      (α' := 2) (β' := -1) (fun t => ?_) (fun t => ?_)
      (j₂o.comp (Opens.isOpenEmbedding_of_le hQ)) _ _ (fun _ => rfl) fun _ => rfl
    · change _ = 1 / 2 * (2 * ((t : unitInterval) : ℝ) - 1) + 1 / 2
      ring
    · change 2 * ((t : unitInterval) : ℝ) - 1 = _
      ring
  have part₁ : ∀ (σ : DiffStructure I X) (Q : Opens (X × unitInterval)) (hQ : Q ≤ W₁)
      (P : Opens (X × unitInterval))
      (_ : Γ₁.total.restrict P = (σ.prod interval).restrict P)
      (_ : ∀ w : Q, k₁ (Opens.inclusion hQ w) ∈ P),
      (Γ₁.total.comap k₁ k₁o).comap (Opens.inclusion hQ) (Opens.isOpenEmbedding_of_le hQ)
        = (σ.prod interval).restrict Q := by
    intro σ Q hQ P e hP
    rw [comap_comp, comap_eq_of_eq_restrict e
      (k₁o.comp (Opens.isOpenEmbedding_of_le hQ)) hP]
    exact time₁ σ Q hQ
  have part₂ : ∀ (σ : DiffStructure I X) (Q : Opens (X × unitInterval)) (hQ : Q ≤ W₂)
      (P : Opens (X × unitInterval))
      (_ : Γ₂.total.restrict P = (σ.prod interval).restrict P)
      (_ : ∀ w : Q, k₂ (Opens.inclusion hQ w) ∈ P),
      (Γ₂.total.comap k₂ k₂o).comap (Opens.inclusion hQ) (Opens.isOpenEmbedding_of_le hQ)
        = (σ.prod interval).restrict Q := by
    intro σ Q hQ P e hP
    rw [comap_comp, comap_eq_of_eq_restrict e
      (k₂o.comp (Opens.isOpenEmbedding_of_le hQ)) hP]
    exact time₂ σ Q hQ
  obtain ⟨G, G₀, G₁, G₂⟩ : ∃ G : DiffStructure (I.prod (𝓡∂ 1)) (X × unitInterval),
      G.restrict W₀ = (σ₁.prod interval).restrict W₀ ∧
      G.restrict W₁ = Γ₁.total.comap k₁ k₁o ∧ G.restrict W₂ = Γ₂.total.comap k₂ k₂o := by
    let W : Fin 3 → Opens (X × unitInterval) := ![W₀, W₁, W₂]
    let ρ : ∀ i, DiffStructure (I.prod (𝓡∂ 1)) (W i) :=
      Fin.cons ((σ₁.prod interval).restrict W₀)
        (Fin.cons (Γ₁.total.comap k₁ k₁o) (Fin.cons (Γ₂.total.comap k₂ k₂o) finZeroElim))
    have cov : ∀ z : X × unitInterval, ∃ i, z ∈ W i := by
      intro z
      rcases lt_trichotomy (z.2 : ℝ) (1 / 2) with h | h | h
      · exact ⟨1, h⟩
      · refine ⟨0, hO₁ ⟨mem_univ _, ?_⟩, hO₂ ⟨mem_univ _, ?_⟩⟩
        · refine Subtype.ext ?_
          change ((projIcc (0 : ℝ) 1 zero_le_one (2 * (z.2 : ℝ))) : ℝ) = 1
          rw [h, show (2 : ℝ) * (1 / 2) = 1 by norm_num, projIcc_right]
        · refine Subtype.ext ?_
          change ((projIcc (0 : ℝ) 1 zero_le_one (2 * (z.2 : ℝ) - 1)) : ℝ) = 0
          rw [h, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, projIcc_left]
      · exact ⟨2, h⟩
    have c01 : ((σ₁.prod interval).restrict W₀).comap
          (Opens.inclusion (inf_le_left : W₀ ⊓ W₁ ≤ W₀)) (Opens.isOpenEmbedding_of_le inf_le_left)
        = (Γ₁.total.comap k₁ k₁o).comap (Opens.inclusion (inf_le_right : W₀ ⊓ W₁ ≤ W₁))
          (Opens.isOpenEmbedding_of_le inf_le_right) := by
      rw [part₁ σ₁ (W₀ ⊓ W₁) inf_le_right O₁ e₁ fun w => by rw [k₁p]; exact w.2.1.1]
      simp only [DiffStructure.restrict, comap_comp]
      rfl
    have c02 : ((σ₁.prod interval).restrict W₀).comap
          (Opens.inclusion (inf_le_left : W₀ ⊓ W₂ ≤ W₀)) (Opens.isOpenEmbedding_of_le inf_le_left)
        = (Γ₂.total.comap k₂ k₂o).comap (Opens.inclusion (inf_le_right : W₀ ⊓ W₂ ≤ W₂))
          (Opens.isOpenEmbedding_of_le inf_le_right) := by
      rw [part₂ σ₁ (W₀ ⊓ W₂) inf_le_right O₂ e₂ fun w => by rw [k₂p]; exact w.2.1.2]
      simp only [DiffStructure.restrict, comap_comp]
      rfl
    have c12 : (Γ₁.total.comap k₁ k₁o).comap
          (Opens.inclusion (inf_le_left : W₁ ⊓ W₂ ≤ W₁)) (Opens.isOpenEmbedding_of_le inf_le_left)
        = (Γ₂.total.comap k₂ k₂o).comap (Opens.inclusion (inf_le_right : W₁ ⊓ W₂ ≤ W₂))
          (Opens.isOpenEmbedding_of_le inf_le_right) := by
      have : IsEmpty (W₁ ⊓ W₂ : Opens (X × unitInterval)) := ⟨fun w => by
        have a : (w.1.2 : ℝ) < 1 / 2 := w.2.1
        have b : 1 / 2 < (w.1.2 : ℝ) := w.2.2
        linarith⟩
      exact Subsingleton.elim _ _
    have compat : ∀ i j, i < j →
        (ρ i).comap (Opens.inclusion (inf_le_left : W i ⊓ W j ≤ W i))
            (Opens.isOpenEmbedding_of_le inf_le_left)
          = (ρ j).comap (Opens.inclusion (inf_le_right : W i ⊓ W j ≤ W j))
            (Opens.isOpenEmbedding_of_le inf_le_right) := by
      intro i j h
      fin_cases i <;> fin_cases j <;> first
        | exact absurd h (by decide)
        | exact c01
        | exact c02
        | exact c12
    obtain ⟨G, hG⟩ := exists_glue_of_lt W cov ρ compat
    exact ⟨G, hG 0, hG 1, hG 2⟩
  have from₁ : ∀ (σ : DiffStructure I X) (Q : Opens (X × unitInterval)) (hQ : Q ≤ W₁)
      (P : Opens (X × unitInterval))
      (_ : Γ₁.total.restrict P = (σ.prod interval).restrict P)
      (_ : ∀ w : Q, k₁ (Opens.inclusion hQ w) ∈ P),
      G.restrict Q = (σ.prod interval).restrict Q := by
    intro σ Q hQ P e hP
    rw [← part₁ σ Q hQ P e hP, ← G₁]
    simp only [DiffStructure.restrict, comap_comp]
    rfl
  have from₂ : ∀ (σ : DiffStructure I X) (Q : Opens (X × unitInterval)) (hQ : Q ≤ W₂)
      (P : Opens (X × unitInterval))
      (_ : Γ₂.total.restrict P = (σ.prod interval).restrict P)
      (_ : ∀ w : Q, k₂ (Opens.inclusion hQ w) ∈ P),
      G.restrict Q = (σ.prod interval).restrict Q := by
    intro σ Q hQ P e hP
    rw [← part₂ σ Q hQ P e hP, ← G₂]
    simp only [DiffStructure.restrict, comap_comp]
    rfl
  have b0 : G.AgreeNear (σ₀.prod interval) (univ ×ˢ {0}) := by
    obtain ⟨P, hP, e⟩ := beg
    let Q : Opens (X × unitInterval) := W₁ ⊓ ⟨p₁ ⁻¹' P, P.isOpen.preimage p₁c⟩
    refine ⟨Q, ?_, from₁ σ₀ Q inf_le_left P e fun w => by rw [k₁p]; exact w.2.2⟩
    rintro ⟨x, t⟩ ⟨-, ht⟩
    rw [mem_singleton_iff] at ht
    subst ht
    refine ⟨show ((0 : unitInterval) : ℝ) < 1 / 2 by norm_num, hP ⟨mem_univ _, ?_⟩⟩
    refine Subtype.ext ?_
    change ((projIcc (0 : ℝ) 1 zero_le_one (2 * ((0 : unitInterval) : ℝ))) : ℝ) = 0
    rw [Set.Icc.coe_zero, mul_zero, projIcc_left]
  have b1 : G.AgreeNear (σ₂.prod interval) (univ ×ˢ {1}) := by
    obtain ⟨P, hP, e⟩ := fin
    let Q : Opens (X × unitInterval) := W₂ ⊓ ⟨p₂ ⁻¹' P, P.isOpen.preimage p₂c⟩
    refine ⟨Q, ?_, from₂ σ₂ Q inf_le_left P e fun w => by rw [k₂p]; exact w.2.2⟩
    rintro ⟨x, t⟩ ⟨-, ht⟩
    rw [mem_singleton_iff] at ht
    subst ht
    refine ⟨show 1 / 2 < ((1 : unitInterval) : ℝ) by norm_num, hP ⟨mem_univ _, ?_⟩⟩
    refine Subtype.ext ?_
    change ((projIcc (0 : ℝ) 1 zero_le_one (2 * ((1 : unitInterval) : ℝ) - 1)) : ℝ) = 1
    rw [Set.Icc.coe_one, show (2 : ℝ) * 1 - 1 = 1 by norm_num, projIcc_right]
  have s0 : σ₀.IsSliceOf G 0 := by
    obtain ⟨Q, hQ, e⟩ := b0
    exact (isSliceOf_prod σ₀ interval 0).of_restrict_eq e.symm fun x => hQ ⟨mem_univ _, rfl⟩
  have s1 : σ₂.IsSliceOf G 1 := by
    obtain ⟨Q, hQ, e⟩ := b1
    exact (isSliceOf_prod σ₂ interval 1).of_restrict_eq e.symm fun x => hQ ⟨mem_univ _, rfl⟩
  have corners : G.HasProductCorners σ₀.boundary interval.boundary := by
    refine hasProductCorners_of_cornerChart hφ fun z => ?_
    have old : ∀ {σ σ' : DiffStructure I X} (Γ : σ.Concordance σ') (w : X × unitInterval),
        CornerChart Γ.total w (w.1 ∈ σ.boundary ∧ w.2 ∈ interval.boundary) := by
      intro σ σ' Γ w
      obtain ⟨c, hc, hw⟩ := Γ.total.cover w
      exact ⟨c, hc, hw, Γ.corners c hc _ hw⟩
    have push : ∀ (W : Opens (X × unitInterval)) (hz : z ∈ W) (P : Prop),
        CornerChart (G.restrict W) ⟨z, hz⟩ P → CornerChart G z P := fun W hz P h =>
      CornerChart.of_comap (z := (⟨z, hz⟩ : W)) W.isOpen.isOpenEmbedding_subtypeVal h
    rcases lt_trichotomy (z.2 : ℝ) (1 / 2) with h | h | h
    · have hz : z ∈ W₁ := h
      have c := CornerChart.comap (z := (⟨z, hz⟩ : W₁)) k₁o (old Γ₁ (k₁ ⟨z, hz⟩))
      rw [← G₁] at c
      obtain ⟨e, he, hx, iff⟩ := push W₁ hz _ c
      refine ⟨e, he, hx, iff.trans (and_congr Iff.rfl ?_)⟩
      change leftDouble ⟨z.2, h⟩ ∈ interval.boundary ↔ z.2 ∈ interval.boundary
      rw [mem_interval_boundary, mem_interval_boundary]
      simp only [Subtype.ext_iff, leftDouble, Set.Icc.coe_zero, Set.Icc.coe_one]
      constructor
      · rintro (a | a)
        · exact Or.inl (by linarith)
        · exact absurd h (by linarith)
      · rintro (a | a)
        · exact Or.inl (by linarith)
        · exact absurd h (by linarith)
    · have hz : z ∈ W₀ := by
        refine ⟨hO₁ ⟨mem_univ _, ?_⟩, hO₂ ⟨mem_univ _, ?_⟩⟩
        · refine Subtype.ext ?_
          change ((projIcc (0 : ℝ) 1 zero_le_one (2 * (z.2 : ℝ))) : ℝ) = 1
          rw [h, show (2 : ℝ) * (1 / 2) = 1 by norm_num, projIcc_right]
        · refine Subtype.ext ?_
          change ((projIcc (0 : ℝ) 1 zero_le_one (2 * (z.2 : ℝ) - 1)) : ℝ) = 0
          rw [h, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, projIcc_left]
      have c := CornerChart.comap (z := (⟨z, hz⟩ : W₀)) W₀.isOpen.isOpenEmbedding_subtypeVal
        (cornerChart_prod σ₁ z)
      change CornerChart ((σ₁.prod interval).restrict W₀) ⟨z, hz⟩ _ at c
      rw [← G₀] at c
      obtain ⟨e, he, hx, iff⟩ := push W₀ hz _ c
      refine ⟨e, he, hx, iff.trans (and_congr (by rw [boundary_congr σ₁ σ₀]) Iff.rfl)⟩
    · have hz : z ∈ W₂ := h
      have c := CornerChart.comap (z := (⟨z, hz⟩ : W₂)) k₂o (old Γ₂ (k₂ ⟨z, hz⟩))
      rw [← G₂] at c
      obtain ⟨e, he, hx, iff⟩ := push W₂ hz _ c
      refine ⟨e, he, hx, iff.trans (and_congr (by rw [boundary_congr σ₁ σ₀]; rfl) ?_)⟩
      change rightDouble ⟨z.2, h⟩ ∈ interval.boundary ↔ z.2 ∈ interval.boundary
      rw [mem_interval_boundary, mem_interval_boundary]
      simp only [Subtype.ext_iff, rightDouble, Set.Icc.coe_zero, Set.Icc.coe_one]
      constructor
      · rintro (a | a)
        · exact absurd h (by linarith)
        · exact Or.inr (by linarith)
      · rintro (a | a)
        · exact absurd h (by linarith)
        · exact Or.inr (by linarith)
  refine ⟨⟨G, corners, s0, s1⟩, isConditioned_of_agreeNear b0 b1, fun C hC r₁ r₂ => ?_⟩
  obtain ⟨P₁, hP₁, f₁⟩ := r₁
  obtain ⟨P₂, hP₂, f₂⟩ := r₂
  have tube : ∀ x ∈ C, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ×ˢ univ ⊆ (P₁ : Set (X × unitInterval)) ∩ (P₂ : Set (X × unitInterval)) := by
    intro x hx
    obtain ⟨u, v, hu, -, hxu, hv, sub⟩ := generalized_tube_lemma (isCompact_singleton (x := x))
      (isCompact_univ (X := unitInterval)) (P₁.isOpen.inter P₂.isOpen) (by
        rintro ⟨y, t⟩ ⟨hy, -⟩
        rw [mem_singleton_iff] at hy
        subst hy
        exact ⟨hP₁ ⟨hx, mem_univ _⟩, hP₂ ⟨hx, mem_univ _⟩⟩)
    exact ⟨u, hu, hxu rfl, fun z hz => sub ⟨hz.1, hv hz.2⟩⟩
  choose U Uo xU sub using tube
  let N : Opens X := ⟨⋃ x : C, U x.1 x.2, isOpen_iUnion fun x => Uo x.1 x.2⟩
  have CN : C ⊆ N := fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, xU x hx⟩
  let T : Opens (X × unitInterval) := ⟨(N : Set X) ×ˢ univ, N.isOpen.prod isOpen_univ⟩
  have TP : ∀ z ∈ T, z ∈ P₁ ∧ z ∈ P₂ := by
    intro z hz
    obtain ⟨x, hx⟩ := mem_iUnion.1 hz.1
    exact sub x.1 x.2 ⟨hx, mem_univ _⟩
  have g₁ : Γ₁.total.restrict T = (σ₀.prod interval).restrict T :=
    restrict_eq_of_comap_eq P₁.isOpen.isOpenEmbedding_subtypeVal f₁
      fun w hw => ⟨⟨w, (TP w hw).1⟩, rfl⟩
  have g₂ : Γ₂.total.restrict T = (σ₁.prod interval).restrict T :=
    restrict_eq_of_comap_eq P₂.isOpen.isOpenEmbedding_subtypeVal f₂
      fun w hw => ⟨⟨w, (TP w hw).2⟩, rfl⟩
  have σe : σ₀.restrict N = σ₁.restrict N := by
    have k : (σ₀.prod interval).restrict (T ⊓ O₁) = (σ₁.prod interval).restrict (T ⊓ O₁) := by
      refine (restrict_eq_of_comap_eq T.isOpen.isOpenEmbedding_subtypeVal g₁ (O := T ⊓ O₁)
        fun w hw => ⟨⟨w, hw.1⟩, rfl⟩).symm.trans ?_
      exact restrict_eq_of_comap_eq O₁.isOpen.isOpenEmbedding_subtypeVal e₁
        fun w hw => ⟨⟨w, hw.2⟩, rfl⟩
    exact restrict_eq_of_prod_interval_restrict_eq k (t := 1) fun x hx =>
      ⟨⟨hx, mem_univ _⟩, hO₁ ⟨mem_univ _, rfl⟩⟩
  have TT : (σ₀.prod interval).restrict T = (σ₁.prod interval).restrict T :=
    prod_interval_restrict_eq σe
  have sub' : ∀ Q : Opens (X × unitInterval), Q ≤ T →
      (σ₁.prod interval).restrict Q = (σ₀.prod interval).restrict Q := fun Q hQ =>
    (restrict_eq_of_comap_eq T.isOpen.isOpenEmbedding_subtypeVal TT (O := Q)
      fun w hw => ⟨⟨w, hQ hw⟩, rfl⟩).symm
  refine ⟨T, fun z hz => ⟨CN hz.1, mem_univ _⟩, restrict_eq_of_forall fun z hz => ?_⟩
  rcases lt_trichotomy (z.2 : ℝ) (1 / 2) with h | h | h
  · let Q : Opens (X × unitInterval) := T ⊓ W₁
    exact ⟨Q, ⟨hz, h⟩, from₁ σ₀ Q inf_le_right T g₁ fun w => ⟨w.2.1.1, mem_univ _⟩⟩
  · have zW : z ∈ W₀ := by
      refine ⟨hO₁ ⟨mem_univ _, ?_⟩, hO₂ ⟨mem_univ _, ?_⟩⟩
      · refine Subtype.ext ?_
        change ((projIcc (0 : ℝ) 1 zero_le_one (2 * (z.2 : ℝ))) : ℝ) = 1
        rw [h, show (2 : ℝ) * (1 / 2) = 1 by norm_num, projIcc_right]
      · refine Subtype.ext ?_
        change ((projIcc (0 : ℝ) 1 zero_le_one (2 * (z.2 : ℝ) - 1)) : ℝ) = 0
        rw [h, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, projIcc_left]
    refine ⟨T ⊓ W₀, ⟨hz, zW⟩, ?_⟩
    refine (restrict_eq_of_comap_eq W₀.isOpen.isOpenEmbedding_subtypeVal G₀ (O := T ⊓ W₀)
      fun w hw => ⟨⟨w, hw.2⟩, rfl⟩).trans (sub' _ inf_le_left)
  · let Q : Opens (X × unitInterval) := T ⊓ W₂
    refine ⟨Q, ⟨hz, h⟩, ?_⟩
    rw [from₂ σ₁ Q inf_le_right T g₂ fun w => ⟨w.2.1.1, mem_univ _⟩]
    exact sub' Q inf_le_left

include hφ in
theorem Concordance.exists_comap {σ₀ σ₁ : DiffStructure I Y}
    (Γ : σ₀.Concordance σ₁) (hΓ : Γ.IsConditioned) {f : X → Y} (hf : IsOpenEmbedding f) :
    ∃ Γ' : (σ₀.comap f hf).Concordance (σ₁.comap f hf), Γ'.IsConditioned ∧
      ∀ C : Set X, IsOpen C → Γ.IsRel (f '' C) → Γ'.IsRel C := by
  set r : X × unitInterval → Y × unitInterval := Prod.map f id with hr
  have ro : IsOpenEmbedding r := hf.prodMap IsOpenEmbedding.id
  set Θ := Γ.total.comap r ro with hΘ
  have pull : ∀ σ : DiffStructure I Y, (σ.prod interval).comap r ro
      = (σ.comap f hf).prod interval := by
    intro σ
    rw [show (σ.prod interval).comap r ro = (σ.comap f hf).prod
        (interval.comap id IsOpenEmbedding.id) from
      comap_prod σ interval hf IsOpenEmbedding.id, comap_id]
  have near : ∀ (σ : DiffStructure I Y) (A : Set (Y × unitInterval)) (B : Set (X × unitInterval)),
      B ⊆ r ⁻¹' A → Γ.total.AgreeNear (σ.prod interval) A →
      Θ.AgreeNear ((σ.comap f hf).prod interval) B := by
    rintro σ A B hAB ⟨O, hO, e⟩
    let O' : Opens (X × unitInterval) := ⟨r ⁻¹' O, O.isOpen.preimage ro.continuous⟩
    refine ⟨O', fun z hz => hO (hAB hz), ?_⟩
    have v : IsOpenEmbedding (Subtype.val : O' → X × unitInterval) :=
      O'.isOpen.isOpenEmbedding_subtypeVal
    change Θ.comap _ v = ((σ.comap f hf).prod interval).comap _ v
    conv_rhs => rw [← pull σ]
    rw [hΘ, comap_comp, comap_comp]
    exact comap_eq_of_eq_restrict e _ fun z => z.2
  have a0 := agreeNear_of_isConditioned hΓ (t₀ := 0) (mem_insert _ _) Γ.slice_zero
  have a1 := agreeNear_of_isConditioned hΓ (t₀ := 1) (mem_insert_of_mem _ rfl) Γ.slice_one
  have b0 : Θ.AgreeNear ((σ₀.comap f hf).prod interval) (univ ×ˢ {0}) :=
    near σ₀ (univ ×ˢ {0}) (univ ×ˢ {0}) (fun z hz => ⟨mem_univ _, hz.2⟩) a0
  have b1 : Θ.AgreeNear ((σ₁.comap f hf).prod interval) (univ ×ˢ {1}) :=
    near σ₁ (univ ×ˢ {1}) (univ ×ˢ {1}) (fun z hz => ⟨mem_univ _, hz.2⟩) a1
  have s0 : (σ₀.comap f hf).IsSliceOf Θ 0 := by
    obtain ⟨O, hO, e⟩ := b0
    exact (isSliceOf_prod _ interval 0).of_restrict_eq e.symm fun x => hO ⟨mem_univ _, rfl⟩
  have s1 : (σ₁.comap f hf).IsSliceOf Θ 1 := by
    obtain ⟨O, hO, e⟩ := b1
    exact (isSliceOf_prod _ interval 1).of_restrict_eq e.symm fun x => hO ⟨mem_univ _, rfl⟩
  have corners : Θ.HasProductCorners (σ₀.comap f hf).boundary interval.boundary := by
    refine hasProductCorners_of_cornerChart hφ fun z => ?_
    obtain ⟨c, hc, hz⟩ := Γ.total.cover (r z)
    have h : CornerChart Γ.total (r z) ((r z).1 ∈ σ₀.boundary ∧ (r z).2 ∈ interval.boundary) :=
      ⟨c, hc, hz, Γ.corners c hc _ hz⟩
    obtain ⟨d, hd, hzd, iff⟩ := h.comap ro
    refine ⟨d, hd, hzd, iff.trans (and_congr ?_ Iff.rfl)⟩
    rw [boundary_comap]
    rfl
  refine ⟨⟨Θ, corners, s0, s1⟩, isConditioned_of_agreeNear b0 b1, fun C hC h => ?_⟩
  exact near σ₀ ((f '' C) ×ˢ univ) (C ×ˢ univ) (fun z hz => ⟨mem_image_of_mem f hz.1, mem_univ _⟩) h

end Model

end Novikov.DiffStructure
