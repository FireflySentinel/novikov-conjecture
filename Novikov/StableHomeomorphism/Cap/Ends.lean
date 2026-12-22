module

public import Novikov.HomotopySphere.DiscTheorem
public import Novikov.StableHomeomorphism.Torus
public import Mathlib.Topology.SeparatedMap
public import Mathlib.Analysis.Calculus.ContDiff.Basic

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff

namespace Novikov.Cap

open SmoothCobordism (closedModel IsSmoothOpenEmbedding)
open HomotopySphere

variable {m : ℕ}

abbrev endModel (m : ℕ) := (closedModel m).prod 𝓘(ℝ, ℝ)

theorem simplyConnectedSpace_space (S : OrientedHomotopySphere.{0} m) (hm : 2 ≤ m) :
    SimplyConnectedSpace S.space := by
  have := simplyConnectedSpace_model S hm
  exact (modelHomeomorph S).toHomotopyEquiv.simplyConnectedSpace

theorem simplyConnectedSpace_prod_real (X : Type*) [TopologicalSpace X] [SimplyConnectedSpace X] :
    SimplyConnectedSpace (X × ℝ) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit ℝ
  exact (((ContinuousMap.HomotopyEquiv.refl X).prodCongr e).trans
    (Homeomorph.prodUnique X Unit).toHomotopyEquiv).simplyConnectedSpace

theorem isLocalHomeomorph_torusProjection (n : ℕ) : IsLocalHomeomorph (torusProjection n) :=
  isLocalHomeomorph_piMap (f := fun _ : Fin n => ((↑) : ℝ → UnitAddCircle))
    fun _ => (AddCircle.isCoveringMap_coe (1 : ℝ)).isLocalHomeomorph

theorem exists_torus_lift {n : ℕ} {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] (g : C(A, UnitAddTorus (Fin n))) (a : A) (x : Fin n → ℝ)
    (hx : torusProjection n x = g a) :
    ∃ G : C(A, Fin n → ℝ), G a = x ∧ ∀ b, torusProjection n (G b) = g b := by
  have key : ∀ i : Fin n, ∃ G : C(A, ℝ), G a = x i ∧ ∀ b, (G b : UnitAddCircle) = g b i := by
    intro i
    obtain ⟨F, ⟨h0, h1⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
      (ContinuousMap.mk (fun b => g b i) ((continuous_apply i).comp g.continuous)) a (x i)
      (congrFun hx i)
    exact ⟨F, h0, fun b => congrFun h1 b⟩
  choose G h0 h1 using key
  exact ⟨⟨fun b i => G i b, continuous_pi fun i => (G i).continuous⟩, funext h0,
    fun b => funext fun i => h1 i b⟩

theorem eq_of_torus_lifts {n : ℕ} {A : Type*} [TopologicalSpace A] {s : Set A}
    (hs : IsPreconnected s) {G H : A → Fin n → ℝ} (hG : ContinuousOn G s) (hH : ContinuousOn H s)
    (h : ∀ b ∈ s, torusProjection n (G b) = torusProjection n (H b)) {a : A} (ha : a ∈ s)
    (e : G a = H a) : EqOn G H s := by
  intro b hb
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.1 hs
  funext i
  have key := (AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq
    (g₁ := fun c : s => G c i) (g₂ := fun c : s => H c i)
    ((continuous_apply i).comp (continuousOn_iff_continuous_domRestrict.1 hG))
    ((continuous_apply i).comp (continuousOn_iff_continuous_domRestrict.1 hH))
    (funext fun c => congrFun (h c c.2) i) ⟨a, ha⟩ (congrFun e i)
  exact congrFun key ⟨b, hb⟩

theorem exists_open_section {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {q : X → Y} (hq : IsLocalHomeomorph q) {C : Set Y} (hC : IsCompact C) {s : Y → X}
    (hs : ContinuousOn s C) (h : ∀ x ∈ C, q (s x) = x) [Nonempty X] :
    ∃ W : Set Y, IsOpen W ∧ C ⊆ W ∧ ∃ s' : Y → X, ContinuousOn s' W ∧ (∀ x ∈ W, q (s' x) = x) ∧
      EqOn s' s C := by
  have hK : IsCompact (s '' C) := hC.image_of_continuousOn hs
  have hinj : InjOn q (s '' C) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
    rw [h a ha, h b hb] at e
    rw [e]
  obtain ⟨t, ht, htinj⟩ := hinj.exists_mem_nhdsSet hK (fun x _ => hq.continuous.continuousAt)
    fun x _ => by
      obtain ⟨e, hx, rfl⟩ := hq x
      exact ⟨e.source, e.open_source.mem_nhds hx, e.injOn⟩
  obtain ⟨V, hVo, hKV, hVt⟩ := mem_nhdsSet_iff_exists.1 ht
  have hVinj : InjOn q V := htinj.mono hVt
  have hinv : ∀ x ∈ V, invFunOn q V (q x) = x := fun x hx => hVinj.leftInvOn_invFunOn hx
  refine ⟨q '' V, hq.isOpenMap V hVo, fun x hx => ⟨s x, hKV ⟨x, hx, rfl⟩, h x hx⟩,
    invFunOn q V, ?_, ?_, fun x hx => ?_⟩
  · rw [continuousOn_open_iff (hq.isOpenMap V hVo)]
    intro U hU
    have e : q '' V ∩ invFunOn q V ⁻¹' U = q '' (V ∩ U) := by
      ext y
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hy⟩
        rw [mem_preimage, hinv x hx] at hy
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hxU⟩, rfl⟩
        refine ⟨⟨x, hx, rfl⟩, ?_⟩
        rwa [mem_preimage, hinv x hx]
    rw [e]
    exact hq.isOpenMap _ (hVo.inter hU)
  · rintro _ ⟨x, hx, rfl⟩
    rw [hinv x hx]
  · have h1 := hinv (s x) (hKV ⟨x, hx, rfl⟩)
    rwa [h x hx] at h1

theorem exists_partialDiffeomorph_of_isLocalDiffeomorphAt {E F H G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace G] {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ F G} {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace G N] {g : M → N} {x : M}
    (h : IsLocalDiffeomorphAt I J ∞ g x) :
    ∃ Φ : PartialDiffeomorph I J M N ∞, x ∈ Φ.source ∧ EqOn g Φ Φ.source := by
  refine ⟨h.localInverse.symm, h.localInverse_mem_target, fun y hy => ?_⟩
  have hz : h.localInverse.symm y ∈ h.localInverse.source :=
    h.localInverse.toOpenPartialHomeomorph.map_target hy
  have h1 : h.localInverse (h.localInverse.symm y) = y :=
    h.localInverse.toOpenPartialHomeomorph.right_inv hy
  have h2 := h.localInverse_right_inv hz
  rwa [h1] at h2

variable {P : Type} [TopologicalSpace P] [ChartedSpace (Fin (m + 1) → ℝ) P]

structure End (ι : P → UnitAddTorus (Fin (m + 1))) (S : OrientedHomotopySphere.{0} m) where
  core : Set (UnitAddTorus (Fin (m + 1)))
  map : S.space × ℝ → P
  embedding : IsSmoothOpenEmbedding (endModel m) (closedModel (m + 1)) map
  not_mem_core : ∀ p, ι (map p) ∉ core
  isPreconnected_core : IsPreconnected core
  isCompact_hull : ∀ c : ℝ, IsCompact (core ∪ (fun p => ι (map p)) '' (univ ×ˢ Iic c))
  isOpen_deep : ∀ c : ℝ, IsOpen (core ∪ (fun p => ι (map p)) '' (univ ×ˢ Iio c))
  exists_section : ∃ s : UnitAddTorus (Fin (m + 1)) → Fin (m + 1) → ℝ,
    ContinuousOn s core ∧ ∀ x ∈ core, torusProjection (m + 1) (s x) = x

namespace End

variable {ι : P → UnitAddTorus (Fin (m + 1))} {S : OrientedHomotopySphere.{0} m} (E : End ι S)

def point (p : S.space × ℝ) : UnitAddTorus (Fin (m + 1)) := ι (E.map p)

def hull (c : ℝ) : Set (UnitAddTorus (Fin (m + 1))) := E.core ∪ E.point '' (univ ×ˢ Iic c)

def deep (c : ℝ) : Set (UnitAddTorus (Fin (m + 1))) := E.core ∪ E.point '' (univ ×ˢ Iio c)

def region : Set (UnitAddTorus (Fin (m + 1))) := E.core ∪ range E.point

theorem isCompact_hull' (c : ℝ) : IsCompact (E.hull c) := E.isCompact_hull c

theorem isOpen_deep' (c : ℝ) : IsOpen (E.deep c) := E.isOpen_deep c

theorem point_injective (hι : IsOpenEmbedding ι) : Injective E.point :=
  hι.injective.comp E.embedding.isOpenEmbedding.injective

theorem isOpenEmbedding_point (hι : IsOpenEmbedding ι) : IsOpenEmbedding E.point :=
  hι.comp E.embedding.isOpenEmbedding

theorem core_subset_deep (c : ℝ) : E.core ⊆ E.deep c := subset_union_left

theorem deep_subset_hull (c : ℝ) : E.deep c ⊆ E.hull c :=
  union_subset_union_right _ (image_mono (Set.prod_mono Subset.rfl Iio_subset_Iic_self))

theorem hull_subset_deep {c d : ℝ} (h : c < d) : E.hull c ⊆ E.deep d :=
  union_subset_union_right _ (image_mono (Set.prod_mono Subset.rfl (Iic_subset_Iio.2 h)))

theorem hull_subset_region (c : ℝ) : E.hull c ⊆ E.region :=
  union_subset_union_right _ (image_subset_range _ _)

theorem deep_subset_region (c : ℝ) : E.deep c ⊆ E.region :=
  (E.deep_subset_hull c).trans (E.hull_subset_region c)

theorem point_mem_hull_iff (hι : IsOpenEmbedding ι) {p : S.space × ℝ} {c : ℝ} :
    E.point p ∈ E.hull c ↔ p.2 ≤ c := by
  constructor
  · rintro (h | ⟨q, hq, e⟩)
    · exact absurd h (E.not_mem_core p)
    · rw [E.point_injective hι e] at hq
      exact hq.2
  · exact fun h => Or.inr ⟨p, ⟨mem_univ _, h⟩, rfl⟩

theorem point_mem_deep_iff (hι : IsOpenEmbedding ι) {p : S.space × ℝ} {c : ℝ} :
    E.point p ∈ E.deep c ↔ p.2 < c := by
  constructor
  · rintro (h | ⟨q, hq, e⟩)
    · exact absurd h (E.not_mem_core p)
    · rw [E.point_injective hι e] at hq
      exact hq.2
  · exact fun h => Or.inr ⟨p, ⟨mem_univ _, h⟩, rfl⟩

theorem core_eq_iInter (hι : IsOpenEmbedding ι) : E.core = ⋂ c : ℝ, E.hull c := by
  refine Subset.antisymm (subset_iInter fun _ => subset_union_left) fun x hx => ?_
  rcases mem_iInter.1 hx 0 with h | ⟨p, -, rfl⟩
  · exact h
  have h := (E.point_mem_hull_iff hι).1 (mem_iInter.1 hx (p.2 - 1))
  linarith

theorem isCompact_core (hι : IsOpenEmbedding ι) : IsCompact E.core := by
  rw [E.core_eq_iInter hι]
  exact (isClosed_iInter fun c => (E.isCompact_hull' c).isClosed).isCompact

theorem isOpen_region : IsOpen E.region := by
  have e : E.region = ⋃ c : ℝ, E.deep c := by
    refine Subset.antisymm ?_ (iUnion_subset E.deep_subset_region)
    rintro x (h | ⟨p, rfl⟩)
    · exact mem_iUnion.2 ⟨0, Or.inl h⟩
    · exact mem_iUnion.2 ⟨p.2 + 1, Or.inr ⟨p, ⟨mem_univ _, lt_add_one _⟩, rfl⟩⟩
  rw [e]
  exact isOpen_iUnion E.isOpen_deep'

theorem exists_hull_subset (hι : IsOpenEmbedding ι) {W : Set (UnitAddTorus (Fin (m + 1)))}
    (hW : IsOpen W) (h : E.core ⊆ W) : ∃ c : ℝ, E.hull c ⊆ W := by
  obtain ⟨c, hc⟩ := (E.isCompact_hull' 0).elim_directed_family_closed
    (fun c : ℝ => E.hull c ∩ Wᶜ)
    (fun c => (E.isCompact_hull' c).isClosed.inter hW.isClosed_compl)
    (by
      refine disjoint_left.2 fun x _ hx => ?_
      have hx' : x ∈ E.core := by
        rw [E.core_eq_iInter hι]
        exact mem_iInter.2 fun c => (mem_iInter.1 hx c).1
      exact (mem_iInter.1 hx 0).2 (h hx'))
    (by
      refine fun a b => ⟨min a b, ?_, ?_⟩
      · exact inter_subset_inter_left _ (union_subset_union_right _
          (image_mono (Set.prod_mono Subset.rfl (Iic_subset_Iic.2 (min_le_left _ _)))))
      · exact inter_subset_inter_left _ (union_subset_union_right _
          (image_mono (Set.prod_mono Subset.rfl (Iic_subset_Iic.2 (min_le_right _ _))))))
  refine ⟨min c 0, fun x hx => by_contra fun hxW => ?_⟩
  have h1 : x ∈ E.hull 0 := by
    refine union_subset_union_right _ (image_mono (Set.prod_mono Subset.rfl ?_)) hx
    exact Iic_subset_Iic.2 (min_le_right _ _)
  have h2 : x ∈ E.hull c := by
    refine union_subset_union_right _ (image_mono (Set.prod_mono Subset.rfl ?_)) hx
    exact Iic_subset_Iic.2 (min_le_left _ _)
  exact disjoint_left.1 hc h1 ⟨h2, hxW⟩

theorem exists_section_region (hm : 2 ≤ m) (hι : IsOpenEmbedding ι) :
    ∃ s : UnitAddTorus (Fin (m + 1)) → Fin (m + 1) → ℝ,
      ContinuousOn s E.region ∧ ∀ x ∈ E.region, torusProjection (m + 1) (s x) = x := by
  have : SimplyConnectedSpace S.space := simplyConnectedSpace_space S hm
  have : SimplyConnectedSpace (S.space × ℝ) := simplyConnectedSpace_prod_real _
  have : LocallyPathConnectedSpace S.space :=
    ChartedSpace.locallyPathConnectedSpace (Fin m → ℝ) S.space
  obtain ⟨s, hs, hsq⟩ := E.exists_section
  obtain ⟨W, hW, hCW, s', hs', hsq', -⟩ := exists_open_section
    (isLocalHomeomorph_torusProjection (m + 1)) (E.isCompact_core hι) hs hsq
  obtain ⟨c, hc⟩ := E.exists_hull_subset hι hW hCW
  have hpc : Continuous E.point := (E.isOpenEmbedding_point hι).continuous
  obtain ⟨y₀⟩ : Nonempty S.space := PathConnectedSpace.nonempty
  set p₀ : S.space × ℝ := (y₀, c - 1) with hp₀
  have hp₀W : E.point p₀ ∈ W :=
    hc ((E.point_mem_hull_iff hι).2 (by simp [hp₀]))
  obtain ⟨F, hF0, hF⟩ := exists_torus_lift ⟨E.point, hpc⟩ p₀ (s' (E.point p₀)) (hsq' _ hp₀W)
  have hlow : EqOn F (fun p => s' (E.point p)) (univ ×ˢ Iio c) := by
    have hmem : ∀ p ∈ univ ×ˢ Iio c, E.point p ∈ W := fun p hp =>
      hc (E.deep_subset_hull c (Or.inr ⟨p, hp, rfl⟩))
    refine eq_of_torus_lifts (isPreconnected_univ.prod isPreconnected_Iio)
      F.continuous.continuousOn (hs'.comp hpc.continuousOn hmem) (fun p hp => ?_)
      (a := p₀) ⟨mem_univ _, by simp [hp₀]⟩ hF0
    rw [hF, hsq' _ (hmem p hp)]
    rfl
  have : Nonempty (S.space × ℝ) := ⟨p₀⟩
  set e := (E.isOpenEmbedding_point hι).toOpenPartialHomeomorph E.point with he
  set σ : UnitAddTorus (Fin (m + 1)) → Fin (m + 1) → ℝ :=
    fun x => open scoped Classical in if x ∈ range E.point then F (e.symm x) else s' x with hσ
  have hσp : ∀ p, σ (E.point p) = F p := fun p => by
    rw [hσ]
    dsimp only
    rw [ite_eq_left (mem_range_self p), he]
    exact congrArg F ((E.isOpenEmbedding_point hι).toOpenPartialHomeomorph_left_inv E.point)
  have hσc : EqOn σ s' (E.deep c) := by
    rintro x (hx | ⟨p, hp, rfl⟩)
    · have hn : x ∉ range E.point := by
        rintro ⟨p, rfl⟩
        exact E.not_mem_core p hx
      exact ite_eq_right hn
    · rw [hσp, hlow hp]
  have hdeep : E.deep c ⊆ W := (E.deep_subset_hull c).trans hc
  have h1 : ContinuousOn σ (E.deep c) := (hs'.mono hdeep).congr hσc
  have h2 : ContinuousOn σ (range E.point) := by
    have h : ContinuousOn (fun x => F (e.symm x)) (range E.point) := by
      have h := e.continuousOn_symm
      have et : e.target = range E.point := by simp [he]
      rw [et] at h
      exact F.continuous.comp_continuousOn h
    exact h.congr fun x hx => ite_eq_left hx
  have hr : E.region = E.deep c ∪ range E.point := by
    refine Subset.antisymm (union_subset ((E.core_subset_deep c).trans subset_union_left)
      subset_union_right) (union_subset (E.deep_subset_region c) subset_union_right)
  refine ⟨σ, ?_, ?_⟩
  · rw [hr]
    exact h1.union_of_isOpen h2 (E.isOpen_deep' c) (E.isOpenEmbedding_point hι).isOpen_range
  · rintro x (hx | ⟨p, rfl⟩)
    · rw [hσc (E.core_subset_deep c hx)]
      exact hsq' _ (hdeep (E.core_subset_deep c hx))
    · rw [hσp]
      exact hF p

theorem isPreconnected_diff_hull (hm : 2 ≤ m) (hι : IsOpenEmbedding ι)
    {U : Set (UnitAddTorus (Fin (m + 1)))} (hU : IsOpen U) (hUc : IsPreconnected U)
    (h : E.region ⊆ U) : IsPreconnected (U \ E.hull 0) := by
  have : SimplyConnectedSpace S.space := simplyConnectedSpace_space S hm
  obtain ⟨y₀⟩ : Nonempty S.space := PathConnectedSpace.nonempty
  set V := E.deep 1 with hV
  have hVU : V ⊆ U := (E.deep_subset_region 1).trans h
  have hVN : V \ E.hull 0 = E.point '' (univ ×ˢ Ioo 0 1) := by
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨hx | ⟨p, hp, rfl⟩, hx0⟩
      · exact absurd (Or.inl hx) hx0
      · exact ⟨p, ⟨mem_univ _, not_le.1 fun hc => hx0 ((E.point_mem_hull_iff hι).2 hc), hp.2⟩, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨(E.point_mem_deep_iff hι).2 hp.2.2,
        fun hc => (not_le.2 hp.2.1) ((E.point_mem_hull_iff hι).1 hc)⟩
  have hcon : IsPreconnected (V \ E.hull 0) := by
    rw [hVN]
    exact (isPreconnected_univ.prod isPreconnected_Ioo).image _
      (E.isOpenEmbedding_point hι).continuous.continuousOn
  have hne : (V \ E.hull 0).Nonempty := by
    rw [hVN]
    exact ⟨E.point (y₀, 1 / 2), _, ⟨mem_univ _, by norm_num, by norm_num⟩, rfl⟩
  have hNo : IsOpen (U \ E.hull 0) := hU.sdiff (E.isCompact_hull' 0).isClosed
  have key : ∀ A B : Set (UnitAddTorus (Fin (m + 1))), IsOpen A → IsOpen B →
      U \ E.hull 0 ⊆ A ∪ B → (U \ E.hull 0) ∩ (A ∩ B) = ∅ → V \ E.hull 0 ⊆ A →
      (U \ E.hull 0) ∩ B = ∅ := by
    intro A B hA hB hAB hd hVA
    by_contra hBne
    have hBne' : ((U \ E.hull 0) ∩ B).Nonempty := nonempty_iff_ne_empty.2 hBne
    obtain ⟨x, hx⟩ := hUc ((U \ E.hull 0) ∩ A ∪ V) ((U \ E.hull 0) ∩ B)
      ((hNo.inter hA).union (E.isOpen_deep' 1)) (hNo.inter hB) (fun x hx => by
        by_cases hxN : x ∈ E.hull 0
        · exact Or.inl (Or.inr (E.hull_subset_deep one_pos hxN))
        · rcases hAB ⟨hx, hxN⟩ with ha | hb
          · exact Or.inl (Or.inl ⟨⟨hx, hxN⟩, ha⟩)
          · exact Or.inr ⟨⟨hx, hxN⟩, hb⟩)
      (by
        obtain ⟨v, hv⟩ := hne
        exact ⟨v, hVU hv.1, Or.inr hv.1⟩)
      (by
        obtain ⟨b, hb⟩ := hBne'
        exact ⟨b, hb.1.1, hb⟩)
    obtain ⟨-, hxA | hxV, hxN, hxB⟩ := hx
    · exact notMem_empty x (hd ▸ ⟨hxN, hxA.2, hxB⟩)
    · exact notMem_empty x (hd ▸ ⟨hxN, hVA ⟨hxV, hxN.2⟩, hxB⟩)
  intro A B hA hB hAB hAne hBne
  by_contra hd
  have hd' : (U \ E.hull 0) ∩ (A ∩ B) = ∅ := not_nonempty_iff_eq_empty.1 hd
  have hVsub : V \ E.hull 0 ⊆ A ∪ B := (sdiff_subset_sdiff_left hVU).trans hAB
  rcases isPreconnected_iff_subset_of_disjoint.1 hcon A B hA hB hVsub (by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      exact notMem_empty x (hd' ▸ ⟨⟨hVU hx.1.1, hx.1.2⟩, hx.2⟩)) with h1 | h1
  · exact hBne.ne_empty (key A B hA hB hAB hd' h1)
  · exact hAne.ne_empty (key B A hB hA (union_comm A B ▸ hAB) (inter_comm A B ▸ hd') h1)

def reparam (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hd : ∀ x, 0 < deriv φ x)
    (hl : IsLowerSet (range φ)) (hm : Nonempty S.space) : End ι S := by
  have hmono : StrictMono φ := strictMono_of_deriv_pos hd
  have hoe : IsOpenEmbedding φ := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap hφ.continuous hmono.injective
      (isOpenMap_iff_nhds_le.2 fun x => ?_)
    have h : HasStrictDerivAt φ (deriv φ x) x :=
      hφ.contDiffAt.hasStrictDerivAt (by simp)
    exact (h.map_nhds_eq (hd x).ne').ge
  have hsm : IsSmoothOpenEmbedding (endModel m) (closedModel (m + 1))
      (fun p : S.space × ℝ => E.map (p.1, φ p.2)) := by
    have : Nonempty (S.space × ℝ) := ⟨(hm.some, 0)⟩
    have hoe' : IsOpenEmbedding (fun p : S.space × ℝ => E.map (p.1, φ p.2)) :=
      E.embedding.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap hoe)
    have hc : ContMDiff (endModel m) (closedModel (m + 1)) ∞
        (fun p : S.space × ℝ => E.map (p.1, φ p.2)) :=
      E.embedding.isLocalDiffeomorph.contMDiff.comp
        (contMDiff_fst.prodMk (hφ.contMDiff.comp contMDiff_snd))
    have : Nonempty (S.space × ℝ) := ⟨(hm.some, 0)⟩
    obtain ⟨g, hg, hgs⟩ := exists_smooth_inverse E.embedding
    set ψ := hoe.toOpenPartialHomeomorph φ with hψ
    have hψl : ∀ x, ψ.symm (φ x) = x := fun x => hoe.toOpenPartialHomeomorph_left_inv φ
    have hψs : ∀ x, ContDiffAt ℝ ∞ ψ.symm (φ x) := by
      intro x
      have hmem : φ x ∈ ψ.target := by
        rw [hψ, hoe.toOpenPartialHomeomorph_target]
        exact mem_range_self x
      have h : HasDerivAt ψ (deriv φ x) (ψ.symm (φ x)) := by
        rw [hψl]
        exact (hφ.differentiable (by simp) x).hasDerivAt
      refine ψ.contDiffAt_symm_deriv (hd x).ne' hmem h ?_
      rw [hψl]
      exact hφ.contDiffAt
    refine HomotopySphere.isSmoothOpenEmbedding_of_inverse hoe' hc
      (fun z => ((g z).1, ψ.symm (g z).2)) (fun a => ?_) fun a => ?_
    · rw [hg]
      exact Prod.ext rfl (hψl _)
    · have h1 := hgs (a.1, φ a.2)
      refine (contMDiffAt_fst.comp _ h1).prodMk ?_
      have h2 : ContMDiffAt (closedModel (m + 1)) 𝓘(ℝ, ℝ) ∞ (fun z => (g z).2)
          (E.map (a.1, φ a.2)) := contMDiffAt_snd.comp _ h1
      refine ContMDiffAt.comp _ ?_ h2
      change ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ ψ.symm (g (E.map (a.1, φ a.2))).2
      rw [hg]
      exact (hψs a.2).contMDiffAt
  have himg : ∀ J : Set ℝ, (fun p => ι (E.map (p.1, φ p.2))) '' (univ ×ˢ J) =
      E.point '' (univ ×ˢ (φ '' J)) := by
    intro J
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, φ p.2), ⟨mem_univ _, mem_image_of_mem _ hp.2⟩, rfl⟩
    · rintro ⟨⟨y, _⟩, ⟨-, t, ht, rfl⟩, rfl⟩
      exact ⟨(y, t), ⟨mem_univ _, ht⟩, rfl⟩
  have hIic : ∀ c, φ '' Iic c = Iic (φ c) := by
    refine fun c => Subset.antisymm (image_subset_iff.2 fun x hx => hmono.monotone hx)
      fun y hy => ?_
    obtain ⟨x, rfl⟩ := hl hy (mem_range_self c)
    exact ⟨x, hmono.le_iff_le.1 hy, rfl⟩
  have hIio : ∀ c, φ '' Iio c = Iio (φ c) := by
    refine fun c => Subset.antisymm (image_subset_iff.2 fun x hx => hmono hx) fun y hy => ?_
    obtain ⟨x, rfl⟩ := hl (le_of_lt hy) (mem_range_self c)
    exact ⟨x, hmono.lt_iff_lt.1 hy, rfl⟩
  exact
    { core := E.core
      map := fun p => E.map (p.1, φ p.2)
      embedding := hsm
      not_mem_core := fun p => E.not_mem_core _
      isPreconnected_core := E.isPreconnected_core
      isCompact_hull := fun c => by
        rw [himg, hIic]
        exact E.isCompact_hull _
      isOpen_deep := fun c => by
        rw [himg, hIio]
        exact E.isOpen_deep _
      exists_section := E.exists_section }

end End

theorem injective_fderiv_of_eventually_leftInverse {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {G : F → E} {p : E}
    (hg : DifferentiableAt ℝ g p) (hG : DifferentiableAt ℝ G (g p)) (h : G ∘ g =ᶠ[𝓝 p] id) :
    Injective (fderiv ℝ g p) := by
  have h1 := ((hG.hasFDerivAt.comp p hg.hasFDerivAt).congr_of_eventuallyEq h.symm).unique
    (hasFDerivAt_id p)
  intro a b hab
  have h2 := DFunLike.congr_fun h1 a
  have h3 := DFunLike.congr_fun h1 b
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h2 h3
  rw [← h2, ← h3, hab]

def frameEquiv (m : ℕ) : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin m → ℝ) × ℝ :=
  ((LinearEquiv.ofFinrankEq (Fin (m + 1) → ℝ) ((Fin m → ℝ) × ℝ)
    (by simp [Module.finrank_prod])).toContinuousLinearEquiv)

def frameDet (L : (Fin m → ℝ) × ℝ →L[ℝ] (Fin (m + 1) → ℝ)) : ℝ :=
  (L.comp (frameEquiv m : (Fin (m + 1) → ℝ) →L[ℝ] (Fin m → ℝ) × ℝ)).det

theorem frameDet_ne_zero {L : (Fin m → ℝ) × ℝ →L[ℝ] (Fin (m + 1) → ℝ)} (h : Injective L) :
    frameDet L ≠ 0 := by
  have h' : Injective (L.comp (frameEquiv m : (Fin (m + 1) → ℝ) →L[ℝ] (Fin m → ℝ) × ℝ)) :=
    h.comp (frameEquiv m).injective
  exact ((LinearEquiv.ofInjectiveEndo _ h').isUnit_det').ne_zero

theorem continuous_frameDet : Continuous (frameDet (m := m)) :=
  ContinuousLinearMap.continuous_det.comp
    (((ContinuousLinearMap.compL ℝ (Fin (m + 1) → ℝ) ((Fin m → ℝ) × ℝ)
      (Fin (m + 1) → ℝ)).flip
        (frameEquiv m : (Fin (m + 1) → ℝ) →L[ℝ] (Fin m → ℝ) × ℝ)).continuous)

structure PositiveChart (S : OrientedHomotopySphere.{0} m) where
  chart : OpenPartialHomeomorph (Fin m → ℝ) S.space
  smooth : ContMDiffOn 𝓘(ℝ, Fin m → ℝ) (closedModel m) ∞ chart chart.source
  smooth_symm : ContMDiffOn (closedModel m) 𝓘(ℝ, Fin m → ℝ) ∞ chart.symm chart.target
  positive : IsPositiveChart S chart.symm
  zero_mem : (0 : Fin m → ℝ) ∈ chart.source

theorem frameDet_comp (L : (Fin m → ℝ) × ℝ →L[ℝ] (Fin (m + 1) → ℝ))
    (M : (Fin m → ℝ) × ℝ →L[ℝ] (Fin m → ℝ) × ℝ) :
    frameDet (L.comp M) = frameDet L * M.det := by
  set e : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin m → ℝ) × ℝ := frameEquiv m with he
  have h : (L.comp M).comp (e : (Fin (m + 1) → ℝ) →L[ℝ] (Fin m → ℝ) × ℝ) =
      (L.comp (e : (Fin (m + 1) → ℝ) →L[ℝ] (Fin m → ℝ) × ℝ)).comp
        (((e.symm : (Fin m → ℝ) × ℝ →L[ℝ] (Fin (m + 1) → ℝ)).comp M).comp
          (e : (Fin (m + 1) → ℝ) →L[ℝ] (Fin m → ℝ) × ℝ)) := by
    ext1 v
    simp
  have hdet : (((e.symm : (Fin m → ℝ) × ℝ →L[ℝ] (Fin (m + 1) → ℝ)).comp M).comp
      (e : (Fin (m + 1) → ℝ) →L[ℝ] (Fin m → ℝ) × ℝ)).det = M.det :=
    LinearMap.det_conj (M : (Fin m → ℝ) × ℝ →ₗ[ℝ] (Fin m → ℝ) × ℝ) e.symm.toLinearEquiv
  rw [frameDet, frameDet, ← he, h, ← hdet]
  exact LinearMap.det_comp _ _

namespace End

section Sign

variable {ι : P → UnitAddTorus (Fin (m + 1))} {S : OrientedHomotopySphere.{0} m} (E : End ι S)
  {f : P → Fin (m + 1) → ℝ}
  (hf : IsLocalDiffeomorph (closedModel (m + 1)) 𝓘(ℝ, Fin (m + 1) → ℝ) ∞ f)

def jet (f : P → Fin (m + 1) → ℝ) (d : (Fin m → ℝ) → S.space) (p : (Fin m → ℝ) × ℝ) :
    Fin (m + 1) → ℝ :=
  f (E.map (d p.1, p.2))

def jetDet (f : P → Fin (m + 1) → ℝ) (d : (Fin m → ℝ) → S.space) (r : ℝ) : ℝ :=
  frameDet (fderiv ℝ (E.jet f d) (0, r))

include hf

theorem contMDiffOn_family (d : PositiveChart S) (Φ : ℝ → S.space → S.space)
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (closedModel m)) (closedModel m) ∞ (uncurry Φ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ((Fin m → ℝ) × ℝ) => E.jet f (Φ z.1 ∘ d.chart) z.2)
      (univ ×ˢ (d.chart.source ×ˢ univ)) := by
  refine contMDiffOn_iff_contDiffOn.1 ?_
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ((Fin m → ℝ) × ℝ)) (closedModel m) ∞
      (fun z : ℝ × ((Fin m → ℝ) × ℝ) => d.chart z.2.1) (univ ×ˢ (d.chart.source ×ˢ univ)) :=
    d.smooth.comp ((contDiff_fst.comp contDiff_snd).contMDiff.contMDiffOn) fun z hz => hz.2.1
  have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ((Fin m → ℝ) × ℝ)) (closedModel m) ∞
      (fun z : ℝ × ((Fin m → ℝ) × ℝ) => Φ z.1 (d.chart z.2.1))
      (univ ×ˢ (d.chart.source ×ˢ univ)) :=
    hΦ.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk h1)
  have h3 : ContMDiffOn 𝓘(ℝ, ℝ × ((Fin m → ℝ) × ℝ)) (endModel m) ∞
      (fun z : ℝ × ((Fin m → ℝ) × ℝ) => (Φ z.1 (d.chart z.2.1), z.2.2))
      (univ ×ˢ (d.chart.source ×ˢ univ)) :=
    h2.prodMk (contDiff_snd.comp contDiff_snd).contMDiff.contMDiffOn
  exact (hf.contMDiff.comp E.embedding.isLocalDiffeomorph.contMDiff).comp_contMDiffOn h3

theorem exists_leftInverse (z : S.space × ℝ) :
    ∃ κ : (Fin (m + 1) → ℝ) → S.space × ℝ,
      ContMDiffAt 𝓘(ℝ, Fin (m + 1) → ℝ) (endModel m) ∞ κ (f (E.map z)) ∧
        ∀ᶠ w in 𝓝 z, κ (f (E.map w)) = w := by
  have : Nonempty (S.space × ℝ) := ⟨z⟩
  obtain ⟨g, hg, hgs⟩ := exists_smooth_inverse E.embedding
  obtain ⟨Ψ, hz, hΨ⟩ := exists_partialDiffeomorph_of_isLocalDiffeomorphAt (hf (E.map z))
  have hval : f (E.map z) = Ψ (E.map z) := hΨ hz
  have hleft : Ψ.symm (Ψ (E.map z)) = E.map z := Ψ.toOpenPartialHomeomorph.left_inv hz
  refine ⟨fun w => g (Ψ.symm w), ?_, ?_⟩
  · rw [hval]
    refine ContMDiffAt.comp _ ?_ (Ψ.contMDiffOn_invFun.contMDiffAt
      (Ψ.open_target.mem_nhds (Ψ.toOpenPartialHomeomorph.map_source hz)))
    rw [hleft]
    exact hgs z
  · filter_upwards [E.embedding.isOpenEmbedding.continuous.continuousAt.preimage_mem_nhds
      (Ψ.open_source.mem_nhds hz)] with w hw
    have h1 : f (E.map w) = Ψ (E.map w) := hΨ hw
    have h2 : Ψ.symm (Ψ (E.map w)) = E.map w := Ψ.toOpenPartialHomeomorph.left_inv hw
    change g (Ψ.symm (f (E.map w))) = w
    rw [h1, h2, hg]

theorem injective_fderiv_of_leftInverse {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {φ : A → S.space × ℝ}
    {ψ : S.space × ℝ → A} {p : A} (hφ : ContMDiffAt 𝓘(ℝ, A) (endModel m) ∞ φ p)
    (hψ : ContMDiffAt (endModel m) 𝓘(ℝ, A) ∞ ψ (φ p)) (h : ∀ᶠ q in 𝓝 p, ψ (φ q) = q) :
    Injective (fderiv ℝ (fun q => f (E.map (φ q))) p) := by
  obtain ⟨κ, hκ, hκf⟩ := E.exists_leftInverse hf (φ p)
  have hgs : ContMDiffAt 𝓘(ℝ, A) 𝓘(ℝ, Fin (m + 1) → ℝ) ∞ (fun q => f (E.map (φ q))) p :=
    (hf.contMDiff.comp E.embedding.isLocalDiffeomorph.contMDiff).contMDiffAt.comp p hφ
  have hκp : κ (f (E.map (φ p))) = φ p := hκf.self_of_nhds
  have hGs : ContMDiffAt 𝓘(ℝ, Fin (m + 1) → ℝ) 𝓘(ℝ, A) ∞ (fun w => ψ (κ w))
      (f (E.map (φ p))) := by
    refine ContMDiffAt.comp _ ?_ hκ
    rw [hκp]
    exact hψ
  refine injective_fderiv_of_eventually_leftInverse (G := fun w => ψ (κ w))
    ((contMDiffAt_iff_contDiffAt.1 hgs).differentiableAt (by simp))
    ((contMDiffAt_iff_contDiffAt.1 hGs).differentiableAt (by simp)) ?_
  filter_upwards [hφ.continuousAt.eventually hκf, h] with q h1 h2
  change ψ (κ (f (E.map (φ q)))) = q
  rw [h1, h2]

def chartJet (f : P → Fin (m + 1) → ℝ) (φ : OpenPartialHomeomorph S.space (Fin m → ℝ))
    (p : (Fin m → ℝ) × ℝ) : Fin (m + 1) → ℝ :=
  f (E.map (φ.symm p.1, p.2))

theorem contDiffOn_chartJet (φ : OpenPartialHomeomorph S.space (Fin m → ℝ))
    (hφ : φ ∈ IsManifold.maximalAtlas (closedModel m) ∞ S.space) :
    ContDiffOn ℝ ∞ (E.chartJet f φ) (φ.target ×ˢ univ) := by
  refine contMDiffOn_iff_contDiffOn.1 ?_
  have h1 : ContMDiffOn 𝓘(ℝ, (Fin m → ℝ) × ℝ) (closedModel m) ∞
      (fun p : (Fin m → ℝ) × ℝ => φ.symm p.1) (φ.target ×ˢ univ) :=
    (contMDiffOn_symm_of_mem_maximalAtlas hφ).comp contDiff_fst.contMDiff.contMDiffOn
      fun p hp => hp.1
  have h2 : ContMDiffOn 𝓘(ℝ, (Fin m → ℝ) × ℝ) (endModel m) ∞
      (fun p : (Fin m → ℝ) × ℝ => (φ.symm p.1, p.2)) (φ.target ×ˢ univ) :=
    h1.prodMk contDiff_snd.contMDiff.contMDiffOn
  exact (hf.contMDiff.comp E.embedding.isLocalDiffeomorph.contMDiff).comp_contMDiffOn h2

theorem frameDet_chartJet_ne_zero (φ : OpenPartialHomeomorph S.space (Fin m → ℝ))
    (hφ : φ ∈ IsManifold.maximalAtlas (closedModel m) ∞ S.space) {x : Fin m → ℝ}
    (hx : x ∈ φ.target) (r : ℝ) : frameDet (fderiv ℝ (E.chartJet f φ) (x, r)) ≠ 0 := by
  refine frameDet_ne_zero ?_
  have h1 : ContMDiffAt 𝓘(ℝ, (Fin m → ℝ) × ℝ) (closedModel m) ∞
      (fun p : (Fin m → ℝ) × ℝ => φ.symm p.1) (x, r) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_target.mem_nhds hx)).comp (x, r) contDiff_fst.contMDiff.contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℝ, (Fin m → ℝ) × ℝ) (endModel m) ∞
      (fun p : (Fin m → ℝ) × ℝ => (φ.symm p.1, p.2)) (x, r) :=
    h1.prodMk contDiff_snd.contMDiff.contMDiffAt
  have h3 : ContMDiffAt (endModel m) 𝓘(ℝ, (Fin m → ℝ) × ℝ) ∞
      (fun z : S.space × ℝ => (φ z.1, z.2)) (φ.symm x, r) := by
    have h4 : ContMDiffAt (closedModel m) 𝓘(ℝ, Fin m → ℝ) ∞ φ (φ.symm x) :=
      (contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_source.mem_nhds (φ.map_target hx))
    have h5 := (h4.comp (φ.symm x, r) contMDiffAt_fst).prodMk
      (contMDiffAt_snd (I := closedModel m) (J := 𝓘(ℝ, ℝ)) (p := (φ.symm x, r)))
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact h5
  refine E.injective_fderiv_of_leftInverse hf h2 h3 ?_
  have h : ∀ᶠ p in 𝓝 (x, r), p.1 ∈ φ.target :=
    continuousAt_fst.preimage_mem_nhds (φ.open_target.mem_nhds hx)
  filter_upwards [h] with p hp
  exact Prod.ext (φ.right_inv hp) rfl

theorem frameDet_chartJet_mul_pos (φ ψ : OpenPartialHomeomorph S.space (Fin m → ℝ))
    (hφ : φ ∈ IsManifold.maximalAtlas (closedModel m) ∞ S.space)
    (hψ : ψ ∈ IsManifold.maximalAtlas (closedModel m) ∞ S.space) (pφ : IsPositiveChart S φ)
    (pψ : IsPositiveChart S ψ) {y : S.space} (hy : y ∈ φ.source) (hy' : y ∈ ψ.source) (r : ℝ) :
    0 < frameDet (fderiv ℝ (E.chartJet f φ) (φ y, r)) *
      frameDet (fderiv ℝ (E.chartJet f ψ) (ψ y, r)) := by
  set T := φ.symm.trans ψ with hT
  have hne : (fderiv ℝ T (φ y)).det ≠ 0 := det_transition_ne_zero hφ hψ hy hy'
  have hs := chartSign_eq_mul_sign S φ ψ y hy hy' hne
  rw [(isPositiveChart_iff S ψ).1 pψ y hy', (isPositiveChart_iff S φ).1 pφ y hy] at hs
  have hu : generatorSign.{0} m ≠ 0 := (isUnit_generatorSign m).ne_zero
  have hsign : (SignType.sign (fderiv ℝ T (φ y)).det : ℤ) = 1 :=
    mul_right_cancel₀ hu (hs.symm.trans (one_mul _).symm)
  have hdet : 0 < (fderiv ℝ T (φ y)).det := by
    refine sign_eq_one_iff.1 ?_
    revert hsign
    cases SignType.sign (fderiv ℝ T (φ y)).det <;> simp
  have hTy : T (φ y) = ψ y := by
    change ψ (φ.symm (φ y)) = ψ y
    rw [φ.left_inv hy]
  have hsrc : φ y ∈ T.source := by
    refine ⟨φ.map_source hy, ?_⟩
    change φ.symm (φ y) ∈ ψ.source
    rwa [φ.left_inv hy]
  have hTd : HasFDerivAt T (fderiv ℝ T (φ y)) (φ y) :=
    (((contDiffOn_transition hφ hψ).contDiffAt (T.open_source.mem_nhds hsrc)).differentiableAt
      (by simp)).hasFDerivAt
  set g : (Fin m → ℝ) × ℝ → (Fin m → ℝ) × ℝ := Prod.map T id with hg
  have hgd : HasFDerivAt g ((fderiv ℝ T (φ y)).prodMap (ContinuousLinearMap.id ℝ ℝ)) (φ y, r) :=
    hTd.prodMap (φ y, r) (hasFDerivAt_id r)
  have hg0 : g (φ y, r) = (ψ y, r) := Prod.ext hTy rfl
  have hd2 : DifferentiableAt ℝ (E.chartJet f ψ) (g (φ y, r)) := by
    rw [hg0]
    exact ((E.contDiffOn_chartJet hf ψ hψ).contDiffAt ((ψ.open_target.prod isOpen_univ).mem_nhds
      ⟨ψ.map_source hy', mem_univ _⟩)).differentiableAt (by simp)
  have he : E.chartJet f φ =ᶠ[𝓝 (φ y, r)] E.chartJet f ψ ∘ g := by
    have h : ∀ᶠ p in 𝓝 (φ y, r), p.1 ∈ T.source :=
      continuousAt_fst.preimage_mem_nhds (T.open_source.mem_nhds hsrc)
    filter_upwards [h] with p hp
    have h2 : φ.symm p.1 ∈ ψ.source := hp.2
    change f (E.map (φ.symm p.1, p.2)) = f (E.map (ψ.symm (ψ (φ.symm p.1)), p.2))
    rw [ψ.left_inv h2]
  have h1 := (hd2.hasFDerivAt.comp (φ y, r) hgd).congr_of_eventuallyEq he
  rw [h1.fderiv, hg0, frameDet_comp]
  have hdp : ((fderiv ℝ T (φ y)).prodMap (ContinuousLinearMap.id ℝ ℝ)).det =
      (fderiv ℝ T (φ y)).det := by
    change LinearMap.det (LinearMap.prodMap ((fderiv ℝ T (φ y)) : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))
      (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) = _
    rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one]
  rw [hdp]
  have hn := E.frameDet_chartJet_ne_zero hf ψ hψ (ψ.map_source hy') r
  have hsq := mul_self_pos.2 hn
  have e : frameDet (fderiv ℝ (E.chartJet f ψ) (ψ y, r)) * (fderiv ℝ T (φ y)).det *
      frameDet (fderiv ℝ (E.chartJet f ψ) (ψ y, r)) =
      (frameDet (fderiv ℝ (E.chartJet f ψ) (ψ y, r)) *
        frameDet (fderiv ℝ (E.chartJet f ψ) (ψ y, r))) * (fderiv ℝ T (φ y)).det := by ring
  rw [e]
  exact mul_pos hsq hdet

omit hf in
theorem jetDet_eq_chartJet (d : PositiveChart S) (r : ℝ) :
    E.jetDet f d.chart r = frameDet (fderiv ℝ (E.chartJet f d.chart.symm) (0, r)) := by
  unfold jetDet
  rfl

omit [TopologicalSpace P] [ChartedSpace (Fin (m + 1) → ℝ) P] hf in
theorem positiveChart_symm_mem (d : PositiveChart S) :
    d.chart.symm ∈ IsManifold.maximalAtlas (closedModel m) ∞ S.space :=
  OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ d.smooth_symm d.smooth

theorem jetDet_ne_zero (d : PositiveChart S) (r : ℝ) : E.jetDet f d.chart r ≠ 0 := by
  rw [E.jetDet_eq_chartJet]
  exact E.frameDet_chartJet_ne_zero hf _ (positiveChart_symm_mem d) d.zero_mem r

theorem jetDet_mul_jetDet_pos (hm : 1 ≤ m) (d d' : PositiveChart S) (r r' : ℝ) :
    0 < E.jetDet f d.chart r * E.jetDet f d'.chart r' := by
  classical
  have : NeZero m := ⟨by omega⟩
  have : PathConnectedSpace S.space := S.pathConnectedSpace hm
  have hex : ∀ y : S.space, ∃ φ ∈ IsManifold.maximalAtlas (closedModel m) ∞ S.space,
      y ∈ φ.source ∧ IsPositiveChart S φ := fun y => by
    obtain ⟨φ, h1, h2, -, h3⟩ := exists_positiveChart S y isOpen_univ (mem_univ _)
    exact ⟨φ, h1, h2, h3⟩
  choose c hcm hcs hcp using hex
  set s : S.space × ℝ → ℝ := fun z => frameDet (fderiv ℝ (E.chartJet f (c z.1)) (c z.1 z.1, z.2))
    with hs
  have hs0 : ∀ z, s z ≠ 0 := fun z =>
    E.frameDet_chartJet_ne_zero hf _ (hcm _) ((c z.1).map_source (hcs _)) _
  have hloc : ∀ z w : S.space × ℝ, ∀ᶠ z' in 𝓝 z, (0 < s w * s z' ↔ 0 < s w * s z) := by
    intro z w
    set φ := c z.1 with hφ
    have hcont : ContinuousAt (fun z' : S.space × ℝ =>
        frameDet (fderiv ℝ (E.chartJet f φ) (φ z'.1, z'.2))) z := by
      have h1 : ContinuousOn (fun p => fderiv ℝ (E.chartJet f φ) p) (φ.target ×ˢ univ) :=
        (E.contDiffOn_chartJet hf φ (hcm _)).continuousOn_fderiv_of_isOpen
          (φ.open_target.prod isOpen_univ) (by simp)
      have h2 : ContinuousAt (fun z' : S.space × ℝ => (φ z'.1, z'.2)) z :=
        ((φ.continuousAt (hcs z.1)).comp continuousAt_fst).prodMk continuousAt_snd
      have h3 := h1.continuousAt ((φ.open_target.prod isOpen_univ).mem_nhds
        (show (φ z.1, z.2) ∈ φ.target ×ˢ univ from ⟨φ.map_source (hcs _), mem_univ _⟩))
      exact continuous_frameDet.continuousAt.comp (h3.comp (f := fun z' : S.space × ℝ =>
        (φ z'.1, z'.2)) h2)
    have h0 : 0 < s z * frameDet (fderiv ℝ (E.chartJet f φ) (φ z.1, z.2)) :=
      mul_self_pos.2 (hs0 z)
    have h1 : ∀ᶠ z' in 𝓝 z, 0 < s z * frameDet (fderiv ℝ (E.chartJet f φ) (φ z'.1, z'.2)) :=
      (continuousAt_const.mul hcont).eventually (lt_mem_nhds h0)
    have h2 : ∀ᶠ z' in 𝓝 z, z'.1 ∈ φ.source :=
      continuousAt_fst.preimage_mem_nhds (φ.open_source.mem_nhds (hcs z.1))
    filter_upwards [h1, h2] with z' hz1 hz2
    have h3 := E.frameDet_chartJet_mul_pos hf φ (c z'.1) (hcm _) (hcm _) (hcp _) (hcp _)
      hz2 (hcs z'.1) z'.2
    have h4 : 0 < s z * s z' := by
      set u := frameDet (fderiv ℝ (E.chartJet f φ) (φ z'.1, z'.2)) with hu
      have h5 := mul_pos hz1 h3
      have e : s z * u * (u * s z') = (s z * s z') * u ^ 2 := by ring
      change 0 < s z * u * (u * s z') at h5
      rw [e] at h5
      exact pos_of_mul_pos_left h5 (sq_nonneg _)
    constructor
    · intro h
      have h5 := mul_pos h h4
      have e : s w * s z' * (s z * s z') = (s w * s z) * s z' ^ 2 := by ring
      rw [e] at h5
      exact pos_of_mul_pos_left h5 (sq_nonneg _)
    · intro h
      have h5 := mul_pos h h4
      have e : s w * s z * (s z * s z') = (s w * s z') * s z ^ 2 := by ring
      rw [e] at h5
      exact pos_of_mul_pos_left h5 (sq_nonneg _)
  have hall : ∀ w z : S.space × ℝ, 0 < s w * s z := by
    intro w z
    have hcl : IsClopen {z : S.space × ℝ | 0 < s w * s z} := by
      refine ⟨isOpen_compl_iff.1 ?_, ?_⟩
      · refine isOpen_iff_mem_nhds.2 fun a ha => ?_
        filter_upwards [hloc a w] with b hb
        exact fun h => ha (hb.1 h)
      · refine isOpen_iff_mem_nhds.2 fun a ha => ?_
        filter_upwards [hloc a w] with b hb
        exact hb.2 ha
    have hne : w ∈ {z : S.space × ℝ | 0 < s w * s z} := mul_self_pos.2 (hs0 w)
    have h := hcl.eq_univ ⟨w, hne⟩
    have hz : z ∈ {z : S.space × ℝ | 0 < s w * s z} := h ▸ mem_univ z
    exact hz
  have key : ∀ (e : PositiveChart S) (t : ℝ),
      0 < E.jetDet f e.chart t * s (e.chart 0, t) := by
    intro e t
    have hy : e.chart 0 ∈ e.chart.symm.source := e.chart.map_source e.zero_mem
    have h := E.frameDet_chartJet_mul_pos hf e.chart.symm (c (e.chart 0))
      (positiveChart_symm_mem e) (hcm _) e.positive (hcp _) hy (hcs _) t
    rw [e.chart.left_inv e.zero_mem, ← E.jetDet_eq_chartJet] at h
    exact h
  have h1 := key d r
  have h2 := key d' r'
  have h3 := hall (d.chart 0, r) (d'.chart 0, r')
  have h4 := mul_pos (mul_pos h1 h2) h3
  have e : E.jetDet f d.chart r * s (d.chart 0, r) *
      (E.jetDet f d'.chart r' * s (d'.chart 0, r')) * (s (d.chart 0, r) * s (d'.chart 0, r')) =
      (E.jetDet f d.chart r * E.jetDet f d'.chart r') *
        (s (d.chart 0, r) * s (d'.chart 0, r')) ^ 2 := by ring
  rw [e] at h4
  exact pos_of_mul_pos_left h4 (sq_nonneg _)

end Sign

end End

end Novikov.Cap
