module

public import Novikov.StableHomeomorphism.Cap.Ends
public import Novikov.StableHomeomorphism.Cap.Charts
public import Novikov.StableHomeomorphism.Schoenflies

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric Bornology
open scoped Manifold ContDiff

namespace Novikov.Cap

open SmoothCobordism (closedModel IsSmoothOpenEmbedding HandleSphere)
open HomotopySphere

variable {m : ℕ}

theorem exists_filled_structure (hm : 2 ≤ m) {P : Type} [TopologicalSpace P]
    [ChartedSpace (Fin (m + 1) → ℝ) P] [IsManifold (closedModel (m + 1)) ∞ P]
    {ι : P → UnitAddTorus (Fin (m + 1))} (hι : IsOpenEmbedding ι)
    {f : P → Fin (m + 1) → ℝ}
    (hf : IsLocalDiffeomorph (closedModel (m + 1)) 𝓘(ℝ, Fin (m + 1) → ℝ) ∞ f)
    {S : OrientedHomotopySphere.{0} m} (E : End ι S) (hcover : E.coreᶜ ⊆ range ι)
    (δ : S.space ≃ₘ⟮closedModel m, 𝓡 m⟯ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    ∃ cs : ChartedSpace (Fin (m + 1) → ℝ) (UnitAddTorus (Fin (m + 1))),
      (letI := cs; IsManifold (closedModel (m + 1)) ∞ (UnitAddTorus (Fin (m + 1)))) ∧
      ∃ e : OpenPartialHomeomorph (UnitAddTorus (Fin (m + 1))) (Fin (m + 1) → ℝ),
        (letI := cs;
          e ∈ IsManifold.maximalAtlas (closedModel (m + 1)) ∞ (UnitAddTorus (Fin (m + 1)))) ∧
        e.source.Nonempty ∧ ∀ t ∈ e.source, ∃ p, ι p = t ∧ e t = f p := by
  classical
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : PathConnectedSpace S.space := S.pathConnectedSpace (by omega)
  obtain ⟨y₀⟩ : Nonempty S.space := PathConnectedSpace.nonempty
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (m + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < m + 1)
  have : Nontrivial (EuclideanSpace ℝ (Fin (m + 1))) :=
    (rank_pos_iff_nontrivial (R := ℝ)).1 (lt_trans one_pos hrank)
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere hrank 0 zero_le_one)
  obtain ⟨σ, hσ, hσq⟩ := E.exists_section_region hm hι
  have hσinj : InjOn σ E.region := fun a ha b hb h => by
    rw [← hσq a ha, ← hσq b hb, h]
  have hpoint : IsOpenEmbedding E.point := E.isOpenEmbedding_point hι
  have hpr : ∀ p, E.point p ∈ E.region := fun p => Or.inr (mem_range_self p)
  have hq : IsLocalHomeomorph (torusProjection (m + 1)) := isLocalHomeomorph_torusProjection _
  set G : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × ℝ → UnitAddTorus (Fin (m + 1)) :=
    fun p => E.point (δ.symm p.1, p.2) with hG
  set δh : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × ℝ ≃ₜ S.space × ℝ :=
    δ.toHomeomorph.symm.prodCongr (Homeomorph.refl ℝ) with hδh
  have hGoe : IsOpenEmbedding G := hpoint.comp δh.isOpenEmbedding
  set h : Bicollar (EuclideanSpace ℝ (Fin (m + 1))) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun p => discCoords (m + 1) (σ (G (p.1, p.2.1))) with hh
  have hGr : ∀ p, G p ∈ E.region := fun p => hpr _
  have hinc : IsOpenEmbedding fun p : Bicollar (EuclideanSpace ℝ (Fin (m + 1))) =>
      ((p.1, p.2.1) : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × ℝ) :=
    IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal
  have hh0 : IsOpenEmbedding h := by
    have hg : IsOpenEmbedding fun p : Bicollar (EuclideanSpace ℝ (Fin (m + 1))) =>
        G (p.1, p.2.1) := hGoe.comp hinc
    have hc : Continuous fun p : Bicollar (EuclideanSpace ℝ (Fin (m + 1))) =>
        σ (G (p.1, p.2.1)) := hσ.comp_continuous hg.continuous fun p => hGr _
    have hl : IsLocalHomeomorph fun p : Bicollar (EuclideanSpace ℝ (Fin (m + 1))) =>
        σ (G (p.1, p.2.1)) := by
      refine IsLocalHomeomorph.of_comp ?_ hq hc
      have e : torusProjection (m + 1) ∘ (fun p : Bicollar (EuclideanSpace ℝ (Fin (m + 1))) =>
          σ (G (p.1, p.2.1))) = fun p => G (p.1, p.2.1) := funext fun p => hσq _ (hGr _)
      rw [e]
      exact hg.isLocalHomeomorph
    have hinj : Injective fun p : Bicollar (EuclideanSpace ℝ (Fin (m + 1))) =>
        σ (G (p.1, p.2.1)) := fun a b hab =>
      hg.injective (hσinj (hGr _) (hGr _) hab)
    have ho : IsOpenEmbedding fun p : Bicollar (EuclideanSpace ℝ (Fin (m + 1))) =>
        σ (G (p.1, p.2.1)) :=
      IsOpenEmbedding.of_continuous_injective_isOpenMap hc hinj hl.isOpenMap
    exact (discCoords (m + 1)).toHomeomorph.isOpenEmbedding.comp ho
  obtain ⟨D, hDo, hDb, hDc, hDS, hDSc, -, φ, hφ, hφr, hφh⟩ := exists_ball_of_bicollar hh0 hrank
  set Sm := middleSphere h with hSm
  have hmid : Sm = (fun x => discCoords (m + 1) (σ x)) '' (G '' (univ ×ˢ {0})) := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp0 : (p.2 : ℝ) = 0 := hp
      exact ⟨G (p.1, 0), ⟨(p.1, 0), ⟨mem_univ _, rfl⟩, rfl⟩, by
        change discCoords (m + 1) (σ (G (p.1, 0))) = discCoords (m + 1) (σ (G (p.1, p.2.1)))
        rw [hp0]⟩
    · rintro ⟨_, ⟨⟨s, r⟩, ⟨-, hr⟩, rfl⟩, rfl⟩
      have hr0 : r = 0 := hr
      subst hr0
      exact ⟨(s, ⟨0, by norm_num, one_pos⟩), rfl, rfl⟩
  have hGhull : ∀ (s : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) (r c : ℝ),
      G (s, r) ∈ E.hull c ↔ r ≤ c := fun s r c => E.point_mem_hull_iff hι
  have hGdeep : ∀ (s : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) (r c : ℝ),
      G (s, r) ∈ E.deep c ↔ r < c := fun s r c => E.point_mem_deep_iff hι
  have hGsurj : ∀ p : S.space × ℝ, G (δ p.1, p.2) = E.point p := fun p => by
    simp only [hG, δ.symm_apply_apply]
  have hcoreG : ∀ p, G p ∉ E.core := fun p => E.not_mem_core _
  have hdeepsplit : ∀ (c : ℝ) (x : UnitAddTorus (Fin (m + 1))), x ∈ E.deep c →
      x ∈ E.core ∨ ∃ s r, r < c ∧ G (s, r) = x := by
    rintro c x (h | ⟨p, hp, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨δ p.1, p.2, hp.2, hGsurj p⟩
  have hhullsplit : ∀ (c : ℝ) (x : UnitAddTorus (Fin (m + 1))), x ∈ E.hull c →
      x ∈ E.core ∨ ∃ s r, r ≤ c ∧ G (s, r) = x := by
    rintro c x (h | ⟨p, hp, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨δ p.1, p.2, hp.2, hGsurj p⟩
  have hcore0 : E.core.Nonempty := by
    by_contra hc
    have h1 := E.isCompact_hull' 0
    have e : E.hull 0 = E.point '' (univ ×ˢ Iic 0) := by
      rw [End.hull, not_nonempty_iff_eq_empty.1 hc, empty_union]
    rw [e] at h1
    have h2 : IsCompact (E.point ⁻¹' (E.point '' (univ ×ˢ Iic 0))) := by
      refine hpoint.isInducing.isCompact_preimage' h1 (image_subset_range _ _)
    rw [hpoint.injective.preimage_image] at h2
    have h3 := h2.image continuous_snd
    have e2 : Prod.snd '' (univ ×ˢ Iic (0 : ℝ) : Set (S.space × ℝ)) = Iic 0 :=
      snd_image_prod ⟨y₀, mem_univ _⟩ _
    rw [e2] at h3
    obtain ⟨b, hb⟩ := h3.bddBelow
    have h4 := hb (show min b 0 - 1 ∈ Iic (0 : ℝ) from by
      change min b 0 - 1 ≤ 0
      linarith [min_le_right b 0])
    linarith [min_le_left b 0]
  have hmeets : (closure (G '' (univ ×ˢ Iio 0)) ∩ E.core).Nonempty := by
    obtain ⟨s₀⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
      ⟨δ y₀⟩
    have h : (⋂ n : ℕ, closure (G '' (univ ×ˢ Iio 0)) ∩ E.hull (-(n : ℝ))).Nonempty := by
      refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ (fun n => ?_)
        (fun n => ⟨G (s₀, -(n : ℝ) - 1), subset_closure ⟨_, ⟨mem_univ _, ?_⟩, rfl⟩, ?_⟩) ?_
        fun n => ?_
      · refine inter_subset_inter_right _ (union_subset_union_right _
          (image_mono (Set.prod_mono Subset.rfl (Iic_subset_Iic.2 ?_))))
        push_cast
        linarith
      · change -(n : ℝ) - 1 < 0
        linarith [Nat.cast_nonneg (α := ℝ) n]
      · rw [hGhull]
        linarith
      · exact (E.isCompact_hull' _).inter_left isClosed_closure
      · exact isClosed_closure.inter (E.isCompact_hull' _).isClosed
    obtain ⟨z, hz⟩ := h
    refine ⟨z, (mem_iInter.1 hz 0).1, ?_⟩
    rw [E.core_eq_iInter hι]
    refine mem_iInter.2 fun c => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (-c)
    refine union_subset_union_right _ (image_mono (Set.prod_mono Subset.rfl
      (Iic_subset_Iic.2 ?_))) (mem_iInter.1 hz n).2
    linarith
  have hdeep0 : E.deep 0 = E.core ∪ G '' (univ ×ˢ Iio 0) := by
    refine Subset.antisymm (fun x hx => ?_) (union_subset subset_union_left ?_)
    · rcases hdeepsplit 0 x hx with h | ⟨s, r, hr, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨(s, r), ⟨mem_univ _, hr⟩, rfl⟩
    · rintro _ ⟨⟨s, r⟩, ⟨-, hr⟩, rfl⟩
      exact (hGdeep s r 0).2 hr
  have hdeepc : IsPreconnected (E.deep 0) := by
    obtain ⟨z, hz, hzc⟩ := hmeets
    have h1 : IsPreconnected (G '' (univ ×ˢ Iio 0)) :=
      (isPreconnected_univ.prod isPreconnected_Iio).image _ hGoe.continuous.continuousOn
    have h2 : IsPreconnected (insert z (G '' (univ ×ˢ Iio 0))) :=
      h1.subset_closure (subset_insert _ _) (insert_subset hz subset_closure)
    have h3 := E.isPreconnected_core.union z hzc (mem_insert _ _) h2
    have e : E.core ∪ insert z (G '' (univ ×ˢ Iio 0)) = E.deep 0 := by
      rw [hdeep0, union_insert]
      exact insert_eq_of_mem (Or.inl hzc)
    rwa [e] at h3
  set σ' : UnitAddTorus (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun x => discCoords (m + 1) (σ x) with hσ'
  have hσ'c : ContinuousOn σ' E.region := (discCoords (m + 1)).continuous.comp_continuousOn hσ
  have hσ'inj : InjOn σ' E.region := fun a ha b hb h =>
    hσinj ha hb ((discCoords (m + 1)).injective h)
  have hdeepr : E.deep 0 ⊆ E.region := E.deep_subset_region 0
  have hhullr : E.hull 0 ⊆ E.region := E.hull_subset_region 0
  have hW : IsOpen (σ' '' E.deep 0) := by
    have hc : Continuous fun x : E.deep 0 => σ x :=
      (hσ.mono hdeepr).comp_continuous continuous_subtype_val fun x => x.2
    have hl : IsLocalHomeomorph fun x : E.deep 0 => σ x := by
      refine IsLocalHomeomorph.of_comp ?_ hq hc
      have e : torusProjection (m + 1) ∘ (fun x : E.deep 0 => σ x) = Subtype.val :=
        funext fun x => hσq _ (hdeepr x.2)
      rw [e]
      exact (E.isOpen_deep' 0).isOpenEmbedding_subtypeVal.isLocalHomeomorph
    have e : σ' '' E.deep 0 =
        discCoords (m + 1) '' range (fun x : E.deep 0 => σ x) := by
      change (discCoords (m + 1) ∘ σ) '' E.deep 0 = _
      rw [image_comp, (range_eq_iff _ _).2 ⟨fun x => mem_image_of_mem σ x.2,
        fun y hy => ?_⟩]
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨⟨x, hx⟩, rfl⟩
    rw [e]
    exact (discCoords (m + 1)).toHomeomorph.isOpenMap _ hl.isOpenMap.isOpen_range
  have hhullc : IsCompact (σ' '' E.hull 0) :=
    (E.isCompact_hull' 0).image_of_continuousOn (hσ'c.mono hhullr)
  have hsplit : E.hull 0 = E.deep 0 ∪ G '' (univ ×ˢ {0}) := by
    refine Subset.antisymm (fun x hx => ?_) (union_subset (E.deep_subset_hull 0) ?_)
    · rcases hhullsplit 0 x hx with h | ⟨s, r, hr, rfl⟩
      · exact Or.inl (Or.inl h)
      · rcases hr.lt_or_eq with h | h
        · exact Or.inl ((hGdeep s r 0).2 h)
        · exact Or.inr ⟨(s, r), ⟨mem_univ _, h⟩, rfl⟩
    · rintro _ ⟨⟨s, r⟩, ⟨-, hr⟩, rfl⟩
      exact (hGhull s r 0).2 (le_of_eq hr)
  have hWS : Disjoint (σ' '' E.deep 0) Sm := by
    rw [hmid]
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨_, ⟨⟨s, r⟩, ⟨-, hr⟩, rfl⟩, e⟩
    have h1 := hσ'inj (hGr _) (hdeepr hx) e
    rw [← h1, hGdeep] at hx
    have hr0 : r = 0 := hr
    linarith
  have hWD : σ' '' E.deep 0 = D := by
    set W := σ' '' E.deep 0 with hWd
    have hWne : W.Nonempty := by
      obtain ⟨x, hx⟩ := hcore0
      exact ⟨_, x, E.core_subset_deep 0 hx, rfl⟩
    have hWc : IsPreconnected W := hdeepc.image _ (hσ'c.mono hdeepr)
    have hclW : closure W ⊆ W ∪ Sm := by
      have h1 : closure W ⊆ σ' '' E.hull 0 :=
        closure_minimal (image_mono (E.deep_subset_hull 0)) hhullc.isClosed
      rw [hsplit, image_union] at h1
      refine h1.trans (union_subset_union_right _ ?_)
      rw [hmid]
    set O := (D ∪ Sm)ᶜ with hO
    have hDScl : IsClosed (D ∪ Sm) := by
      have h1 : IsCompact (range φ) := by
        have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
          isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
        exact isCompact_range hφ.continuous
      rw [hφr] at h1
      exact h1.isClosed
    have hOo : IsOpen O := hDScl.isOpen_compl
    have hcov : W ⊆ D ∪ O := by
      intro z hz
      by_cases h1 : z ∈ D
      · exact Or.inl h1
      · exact Or.inr fun h2 => h2.elim h1 fun h3 => disjoint_left.1 hWS hz h3
    have hDO : Disjoint D O := disjoint_left.2 fun z hz h => h (Or.inl hz)
    have hcomp : ∀ V : Set (EuclideanSpace ℝ (Fin (m + 1))), IsOpen V → IsConnected V →
        V ⊆ Smᶜ → (W ∩ V).Nonempty → V ⊆ W := by
      intro V hVo hVc hVS hne
      refine hVc.isPreconnected.subset_of_closure_inter_subset hW ?_ fun z hz => ?_
      · rwa [inter_comm]
      · rcases hclW hz.1 with h | h
        · exact h
        · exact absurd h (hVS hz.2)
    have hsub : ∀ V : Set (EuclideanSpace ℝ (Fin (m + 1))), IsOpen V → V ⊆ Smᶜ →
        W ⊆ D ∪ O → (W ∩ V).Nonempty → (V = D ∨ V = O) → W ⊆ V := by
      rintro V hVo hVS hWDO hne (rfl | rfl)
      · exact hWc.subset_left_of_subset_union hDo hOo hDO hWDO hne
      · exact hWc.subset_right_of_subset_union hDo hOo hDO hWDO hne
    have hOS : O ⊆ Smᶜ := fun z hz h => hz (Or.inr h)
    obtain ⟨z, hz⟩ := hWne
    rcases hcov hz with h | h
    · have h1 := hcomp D hDo hDc hDS ⟨z, hz, h⟩
      exact Subset.antisymm (hsub D hDo hDS hcov ⟨z, hz, h⟩ (Or.inl rfl)) h1
    · have h1 := hcomp O hOo hDSc hOS ⟨z, hz, h⟩
      exfalso
      have h2 : IsBounded O :=
        hhullc.isBounded.subset (h1.trans (image_mono (E.deep_subset_hull 0)))
      have h3 : IsBounded (D ∪ Sm) := hDb.union (isCompact_middleSphere hh0).isBounded
      have h4 := h3.union h2
      rw [hO, union_compl_self] at h4
      exact NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin (m + 1))) h4
  have hrange : range φ = σ' '' E.hull 0 := by
    rw [hφr, hsplit, image_union, hWD, hmid]
  set qe : EuclideanSpace ℝ (Fin (m + 1)) → UnitAddTorus (Fin (m + 1)) :=
    fun y => torusProjection (m + 1) ((discCoords (m + 1)).symm y) with hqe
  have hqec : Continuous qe := hq.continuous.comp (discCoords (m + 1)).symm.continuous
  have hqσ : ∀ x ∈ E.region, qe (σ' x) = x := fun x hx => by
    simp only [hqe, hσ', (discCoords (m + 1)).symm_apply_apply]
    exact hσq x hx
  set ψ : EuclideanSpace ℝ (Fin (m + 1)) → UnitAddTorus (Fin (m + 1)) := fun y =>
    if hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1
    then qe (φ ⟨y, hy⟩) else qe 0 with hψ
  have hψv : ∀ y (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1),
      ψ y = qe (φ ⟨y, hy⟩) := fun y hy => dite_eq_left hy
  have hψc : ContinuousOn ψ (closedBall 0 1) := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have e : (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1).domRestrict ψ = qe ∘ φ :=
      funext fun y => hψv y.1 y.2
    rw [e]
    exact hqec.comp hφ.continuous
  have hφm : ∀ y, ∃ x ∈ E.hull 0, σ' x = φ y := fun y => by
    have h1 : φ y ∈ range φ := mem_range_self y
    rw [hrange] at h1
    exact h1
  have hψmem : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      ψ y ∈ E.hull 0 ∧ ∃ hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        σ' (ψ y) = φ ⟨y, hy⟩ := by
    intro y hy
    obtain ⟨x, hx, e⟩ := hφm ⟨y, hy⟩
    have h1 : ψ y = x := by rw [hψv y hy, ← e, hqσ x (hhullr hx)]
    exact ⟨h1 ▸ hx, hy, h1 ▸ e⟩
  have hψinj : InjOn ψ (closedBall 0 1) := by
    intro a ha b hb e
    obtain ⟨-, ha', h1⟩ := hψmem a ha
    obtain ⟨-, hb', h2⟩ := hψmem b hb
    rw [e, h2] at h1
    exact (congrArg Subtype.val (hφ.injective h1)).symm
  have hψsurj : E.hull 0 ⊆ ψ '' closedBall 0 1 := by
    intro x hx
    have h1 : σ' x ∈ range φ := by
      rw [hrange]
      exact mem_image_of_mem _ hx
    obtain ⟨⟨y, hy⟩, e⟩ := h1
    exact ⟨y, hy, by rw [hψv y hy, e, hqσ x (hhullr hx)]⟩
  have hψS : ∀ s : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, ψ s.1 = G (s, 0) := by
    intro s
    have hs : s.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
      sphere_subset_closedBall s.2
    rw [hψv _ hs, hφh (s, ⟨0, by norm_num, one_pos⟩) ⟨s.1, hs⟩ rfl rfl]
    exact hqσ _ (hGr _)
  set unit : EuclideanSpace ℝ (Fin (m + 1)) → sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
    fun y => if hy : y = 0 then δ y₀ else
      ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hy)⟩ with hunit
  have hunitv : ∀ y, y ≠ 0 → (unit y).1 = ‖y‖⁻¹ • y := fun y hy => by
    simp only [hunit, dite_eq_right hy]
  have hunitsm : ∀ (s : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) (a : ℝ), 0 < a →
      unit (a • s.1) = s := by
    intro s a ha
    have hs : ‖s.1‖ = 1 := mem_sphere_zero_iff_norm.1 s.2
    have h0 : a • s.1 ≠ 0 := smul_ne_zero ha.ne' fun h => by
      rw [h, norm_zero] at hs
      exact zero_ne_one hs
    refine Subtype.ext ?_
    rw [hunitv _ h0, norm_smul, Real.norm_of_nonneg ha.le, hs, mul_one, inv_smul_smul₀ ha.ne']
  have hunitc : ContinuousOn unit {y | y ≠ 0} := by
    refine continuousOn_iff_continuous_domRestrict.2 (continuous_induced_rng.2 ?_)
    have e : Subtype.val ∘ {y : EuclideanSpace ℝ (Fin (m + 1)) | y ≠ 0}.domRestrict unit =
        fun y => ‖y.1‖⁻¹ • y.1 := funext fun y => hunitv y.1 y.2
    rw [e]
    exact ((continuous_subtype_val.norm).inv₀ fun y => norm_ne_zero_iff.2 y.2).smul
      continuous_subtype_val
  have hunitn : ∀ y, y ≠ 0 → ‖y‖ • (unit y).1 = y := fun y hy => by
    rw [hunitv y hy, smul_inv_smul₀ (norm_ne_zero_iff.2 hy)]
  set Θ : EuclideanSpace ℝ (Fin (m + 1)) → UnitAddTorus (Fin (m + 1)) := fun y =>
    if ‖y‖ ≤ 1 then ψ y else G (unit y, ‖y‖ - 1) with hΘ
  have hΘin : ∀ y, ‖y‖ ≤ 1 → Θ y = ψ y := fun y hy => ite_eq_left hy
  have hΘout : ∀ y, 1 < ‖y‖ → Θ y = G (unit y, ‖y‖ - 1) := fun y hy => ite_eq_right (not_le.2 hy)
  have hne0 : ∀ y : EuclideanSpace ℝ (Fin (m + 1)), 1 ≤ ‖y‖ → y ≠ 0 := fun y hy h => by
    rw [h, norm_zero] at hy
    linarith
  have hΘge : ∀ y, 1 ≤ ‖y‖ → Θ y = G (unit y, ‖y‖ - 1) := by
    intro y hy
    rcases hy.lt_or_eq with h | h
    · exact hΘout y h
    · have hs : y ∈ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
        mem_sphere_zero_iff_norm.2 h.symm
      have h1 : unit y = ⟨y, hs⟩ := by
        have := hunitsm ⟨y, hs⟩ 1 one_pos
        rwa [one_smul] at this
      rw [hΘin y h.symm.le, h1, ← h, sub_self]
      exact hψS ⟨y, hs⟩
  have hΘc : Continuous Θ := by
    have h1 : ContinuousOn Θ {y | ‖y‖ ≤ 1} := by
      have e : {y : EuclideanSpace ℝ (Fin (m + 1)) | ‖y‖ ≤ 1} = closedBall 0 1 := by
        ext y
        rw [mem_closedBall_zero_iff]
        rfl
      rw [e]
      exact hψc.congr fun y hy => hΘin y (mem_closedBall_zero_iff.1 hy)
    have h2 : ContinuousOn Θ {y | 1 ≤ ‖y‖} := by
      have h3 : ContinuousOn (fun y => G (unit y, ‖y‖ - 1)) {y | 1 ≤ ‖y‖} :=
        hGoe.continuous.comp_continuousOn ((hunitc.mono fun y hy => hne0 y hy).prodMk
          (continuous_norm.sub continuous_const).continuousOn)
      exact h3.congr fun y hy => hΘge y hy
    have h3 := h1.union_of_isClosed h2 (isClosed_le continuous_norm continuous_const)
      (isClosed_le continuous_const continuous_norm)
    have e : {y : EuclideanSpace ℝ (Fin (m + 1)) | ‖y‖ ≤ 1} ∪ {y | 1 ≤ ‖y‖} = univ :=
      eq_univ_of_forall fun y => le_total ‖y‖ 1
    rw [e] at h3
    exact continuousOn_univ.1 h3
  have hΘhull : ∀ y (c : ℝ), 0 ≤ c → ‖y‖ ≤ 1 + c → Θ y ∈ E.hull c := by
    intro y c hc hy
    rcases le_or_gt ‖y‖ 1 with h | h
    · rw [hΘin y h]
      have h1 := (hψmem y (mem_closedBall_zero_iff.2 h)).1
      exact union_subset_union_right _ (image_mono (Set.prod_mono Subset.rfl
        (Iic_subset_Iic.2 hc))) h1
    · rw [hΘout y h, hGhull]
      linarith
  have hΘdeep : ∀ y (c : ℝ), 0 < c → ‖y‖ < 1 + c → Θ y ∈ E.deep c := by
    intro y c hc hy
    rcases le_or_gt ‖y‖ 1 with h | h
    · rw [hΘin y h]
      exact E.hull_subset_deep hc (hψmem y (mem_closedBall_zero_iff.2 h)).1
    · rw [hΘout y h, hGdeep]
      linarith
  have hΘinj : Injective Θ := by
    have mixed : ∀ a b, ‖a‖ ≤ 1 → 1 < ‖b‖ → Θ a ≠ Θ b := by
      intro a b ha hb e
      have h1 := hΘhull a 0 le_rfl (by rwa [add_zero])
      rw [e, hΘout b hb, hGhull] at h1
      linarith
    intro a b e
    rcases le_or_gt ‖a‖ 1 with ha | ha <;> rcases le_or_gt ‖b‖ 1 with hb | hb
    · rw [hΘin a ha, hΘin b hb] at e
      exact hψinj (mem_closedBall_zero_iff.2 ha) (mem_closedBall_zero_iff.2 hb) e
    · exact absurd e (mixed a b ha hb)
    · exact absurd e.symm (mixed b a hb ha)
    · rw [hΘout a ha, hΘout b hb] at e
      obtain ⟨e1, e2⟩ := Prod.mk.inj (hGoe.injective e)
      rw [← hunitn a (hne0 a ha.le), ← hunitn b (hne0 b hb.le), e1,
        show ‖a‖ = ‖b‖ by linarith]
  have hΘimg : E.deep 1 ⊆ Θ '' ball 0 2 := by
    intro x hx
    rcases hdeepsplit 1 x hx with h | ⟨s, r, hr, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := hψsurj (Or.inl h)
      have hy1 := mem_closedBall_zero_iff.1 hy
      exact ⟨y, mem_ball_zero_iff.2 (by linarith), hΘin y hy1⟩
    rcases le_or_gt r 0 with h0 | h0
    · obtain ⟨y, hy, e⟩ := hψsurj ((hGhull s r 0).2 h0)
      have hy1 := mem_closedBall_zero_iff.1 hy
      exact ⟨y, mem_ball_zero_iff.2 (by linarith), (hΘin y hy1).trans e⟩
    · have hs : ‖s.1‖ = 1 := mem_sphere_zero_iff_norm.1 s.2
      have hn : ‖(1 + r) • s.1‖ = 1 + r := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), hs, mul_one]
      refine ⟨(1 + r) • s.1, mem_ball_zero_iff.2 (by linarith), ?_⟩
      rw [hΘout _ (by linarith), hunitsm s _ (by linarith), hn, add_sub_cancel_left]
  have hΘopen : ∀ U : Set (EuclideanSpace ℝ (Fin (m + 1))), IsOpen U → U ⊆ ball 0 2 →
      IsOpen (Θ '' U) := by
    intro U hU hUb
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    have hy2 := mem_ball_zero_iff.1 (hUb hy)
    obtain ⟨R, hR1, hR2⟩ := exists_between (show max ‖y‖ 1 < 2 from max_lt hy2 one_lt_two)
    have hyR : ‖y‖ < R := (le_max_left _ _).trans_lt hR1
    have hR : 1 < R := (le_max_right _ _).trans_lt hR1
    have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    set Θr : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R → UnitAddTorus (Fin (m + 1)) :=
      fun z => Θ z with hΘr
    have hemb : IsClosedEmbedding Θr :=
      (hΘc.comp continuous_subtype_val).isClosedEmbedding
        (hΘinj.comp Subtype.val_injective)
    set C := (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R) \ (U ∩ ball 0 R) with hC
    have hCc : IsCompact C := (isCompact_closedBall _ _).diff (hU.inter isOpen_ball)
    have hclosed : IsClosed (Θ '' C) := (hCc.image hΘc).isClosed
    have hopen : IsOpen (E.deep (R - 1) \ Θ '' C) := (E.isOpen_deep' _).sdiff hclosed
    have hsub : E.deep (R - 1) \ Θ '' C ⊆ Θ '' U := by
      rintro x ⟨hx, hxC⟩
      have h1 : x ∈ Θ '' closedBall 0 R := by
        rcases hdeepsplit _ x hx with h | ⟨s, r, hr, rfl⟩
        · obtain ⟨z, hz, rfl⟩ := hψsurj (Or.inl h)
          have hz1 := mem_closedBall_zero_iff.1 hz
          exact ⟨z, mem_closedBall_zero_iff.2 (by linarith), hΘin z hz1⟩
        rcases le_or_gt r 0 with h0 | h0
        · obtain ⟨z, hz, e⟩ := hψsurj ((hGhull s r 0).2 h0)
          have hz1 := mem_closedBall_zero_iff.1 hz
          exact ⟨z, mem_closedBall_zero_iff.2 (by linarith), (hΘin z hz1).trans e⟩
        · have hs : ‖s.1‖ = 1 := mem_sphere_zero_iff_norm.1 s.2
          have hn : ‖(1 + r) • s.1‖ = 1 + r := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith), hs, mul_one]
          refine ⟨(1 + r) • s.1, mem_closedBall_zero_iff.2 (by linarith), ?_⟩
          rw [hΘout _ (by linarith), hunitsm s _ (by linarith), hn, add_sub_cancel_left]
      obtain ⟨z, hz, rfl⟩ := h1
      by_cases hzU : z ∈ U ∩ ball 0 R
      · exact ⟨z, hzU.1, rfl⟩
      · exact absurd ⟨z, ⟨hz, hzU⟩, rfl⟩ hxC
    refine mem_of_superset (hopen.mem_nhds ⟨?_, ?_⟩) hsub
    · exact hΘdeep y _ (by linarith) (by linarith)
    · rintro ⟨z, hz, e⟩
      exact hz.2 (hΘinj e ▸ ⟨hy, mem_ball_zero_iff.2 hyR⟩)
  have hΘdeep1 : Θ '' ball 0 2 = E.deep 1 := by
    refine Subset.antisymm (image_subset_iff.2 fun y hy => ?_) hΘimg
    exact hΘdeep y 1 one_pos (by
      have := mem_ball_zero_iff.1 hy
      linarith)
  set Θo : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m + 1))) (UnitAddTorus (Fin (m + 1))) :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict
      ((hΘinj.injOn (s := ball 0 2)).toPartialEquiv Θ (ball 0 2)) hΘc.continuousOn
      (by
        intro U hU
        change IsOpen ((ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 2).domRestrict Θ '' U)
        have e : (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 2).domRestrict Θ '' U =
            Θ '' (Subtype.val '' U) := by
          rw [← image_comp]
          rfl
        rw [e]
        exact hΘopen _ (isOpen_ball.isOpenMap_subtype_val U hU) (by
          rintro _ ⟨z, -, rfl⟩
          exact z.2))
      isOpen_ball with hΘo
  have hΘoc : ⇑Θo = Θ := rfl
  have hΘos : Θo.source = ball 0 2 := rfl
  have hΘot : Θo.target = E.deep 1 := by
    rw [← Θo.image_source_eq_target, hΘoc, hΘos, hΘdeep1]
  set L : (Fin (m + 1) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) := discCoords (m + 1) with hL
  set B : OpenPartialHomeomorph (UnitAddTorus (Fin (m + 1))) (Fin (m + 1) → ℝ) :=
    Θo.symm.trans L.symm.toHomeomorph.toOpenPartialHomeomorph with hB
  have hBsrc : B.source = E.deep 1 := by
    rw [hB, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, hΘot]
    exact inter_eq_left.2 fun _ _ => mem_univ _
  have hBsymm : ∀ y, B.symm y = Θ (L y) := fun _ => rfl
  have hBtgt : ∀ y ∈ B.target, ‖L y‖ < 2 := by
    intro y hy
    have h1 : L y ∈ Θo.source := by
      have := hy.2
      exact this
    rw [hΘos] at h1
    exact mem_ball_zero_iff.1 h1
  set Rg : Set (Fin (m + 1) → ℝ) := {y | 1 < ‖L y‖ ∧ ‖L y‖ < 2} with hRg
  have hRgo : IsOpen Rg := (isOpen_lt continuous_const L.continuous.norm).inter
    (isOpen_lt L.continuous.norm continuous_const)
  have : Nonempty P := ⟨E.map (y₀, 0)⟩
  obtain ⟨g, hg, hgs⟩ : ∃ g : P → S.space × ℝ, (∀ a, g (E.map a) = a) ∧
      ∀ a, ContMDiffAt (closedModel (m + 1)) (endModel m) ∞ g (E.map a) := by
    have : Nonempty (S.space × ℝ) := ⟨(y₀, 0)⟩
    exact exists_smooth_inverse E.embedding
  set af : (Fin (m + 1) → ℝ) → P := fun y => E.map (δ.symm (unit (L y)), ‖L y‖ - 1) with haf
  set bf : P → Fin (m + 1) → ℝ := fun p => L.symm ((1 + (g p).2) • (δ (g p).1).1) with hbf
  have hunitm : ∀ y ∈ Rg, ContMDiffAt 𝓘(ℝ, Fin (m + 1) → ℝ) (𝓡 m) ∞
      (fun y => unit (L y)) y := by
    intro y hy
    set O : Set (Fin (m + 1) → ℝ) := {y | L y ≠ 0} with hO
    have hOo : IsOpen O := isOpen_ne.preimage L.continuous
    have hyO : y ∈ O := hne0 _ (le_of_lt hy.1)
    set U : Opens (Fin (m + 1) → ℝ) := ⟨O, hOo⟩ with hU
    set k : U → sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := fun z => unit (L z.1) with hk
    have hks : ContMDiff 𝓘(ℝ, Fin (m + 1) → ℝ) (𝓡 m) ∞ k := by
      have h1 : ContMDiff 𝓘(ℝ, Fin (m + 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞
          (fun z : U => ‖L z.1‖⁻¹ • L z.1) := by
        intro z
        have h2 : ContDiffAt ℝ ∞ (fun w => ‖L w‖⁻¹ • L w) z.1 :=
          (((contDiffAt_norm ℝ z.2).comp z.1 L.contDiff.contDiffAt).inv
            (norm_ne_zero_iff.2 z.2)).smul L.contDiff.contDiffAt
        exact h2.contMDiffAt.comp z contMDiff_subtype_val.contMDiffAt
      have h3 := h1.codRestrict_sphere (n := m) fun z =>
        mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) z.2)
      have e : k = codRestrict (fun z : U => ‖L z.1‖⁻¹ • L z.1) (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
          (fun z => mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) z.2)) := by
        funext z
        exact Subtype.ext (hunitv _ z.2)
      rw [e]
      exact h3
    exact (contMDiffAt_subtype_iff (U := U) (x := ⟨y, hyO⟩)).1 (hks ⟨y, hyO⟩)
  have hrad : ∀ y ∈ Rg, ContMDiffAt 𝓘(ℝ, Fin (m + 1) → ℝ) 𝓘(ℝ, ℝ) ∞
      (fun y => ‖L y‖ - 1) y := by
    intro y hy
    have h1 : ContDiffAt ℝ ∞ (fun y => ‖L y‖ - 1) y :=
      ((contDiffAt_norm ℝ (hne0 _ (le_of_lt hy.1))).comp y L.contDiff.contDiffAt).sub
        contDiffAt_const
    exact h1.contMDiffAt
  have hafs : ContMDiffOn (closedModel (m + 1)) (closedModel (m + 1)) ∞ af Rg := by
    intro y hy
    have h1 : ContMDiffAt 𝓘(ℝ, Fin (m + 1) → ℝ) (endModel m) ∞
        (fun y => (δ.symm (unit (L y)), ‖L y‖ - 1)) y :=
      (δ.symm.contMDiff.contMDiffAt.comp y (hunitm y hy)).prodMk (hrad y hy)
    exact (E.embedding.isLocalDiffeomorph.contMDiff.contMDiffAt.comp y h1).contMDiffWithinAt
  have hval : ∀ y ∈ Rg, (1 + (‖L y‖ - 1)) • (unit (L y)).1 = L y := by
    intro y hy
    rw [add_sub_cancel]
    exact hunitn _ (hne0 _ (le_of_lt hy.1))
  have hbfaf : ∀ y ∈ Rg, bf (af y) = y := by
    intro y hy
    simp only [hbf, haf, hg, δ.apply_symm_apply]
    rw [hval y hy, L.symm_apply_apply]
  have hafbf : ∀ y ∈ Rg, ∀ᶠ p in 𝓝 (af y), af (bf p) = p := by
    intro y hy
    have h1 : ∀ᶠ p in 𝓝 (af y), p ∈ range E.map ∧ (g p).2 ∈ Ioo (0 : ℝ) 1 := by
      refine Filter.Eventually.and (E.embedding.isOpenEmbedding.isOpen_range.mem_nhds
        (mem_range_self _)) ?_
      have h2 : ContinuousAt (fun p => (g p).2) (af y) :=
        continuous_snd.continuousAt.comp (hgs _).continuousAt
      refine h2.preimage_mem_nhds (isOpen_Ioo.mem_nhds ?_)
      simp only [haf, hg]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    filter_upwards [h1] with p hp
    obtain ⟨⟨a, rfl⟩, h2⟩ := hp
    rw [hg] at h2
    have hs : ‖(δ a.1).1‖ = 1 := mem_sphere_zero_iff_norm.1 (δ a.1).2
    have hLb : L (bf (E.map a)) = (1 + a.2) • (δ a.1).1 := by
      simp only [hbf, hg, L.apply_symm_apply]
    have hn : ‖L (bf (E.map a))‖ = 1 + a.2 := by
      rw [hLb, norm_smul, Real.norm_of_nonneg (by linarith [h2.1]), hs, mul_one]
    change E.map (δ.symm (unit (L (bf (E.map a)))), ‖L (bf (E.map a))‖ - 1) = E.map a
    rw [hn, hLb, hunitsm _ _ (by linarith [h2.1]), δ.symm_apply_apply, add_sub_cancel_left]
  have hbfs : ∀ y ∈ Rg,
      ContMDiffAt (closedModel (m + 1)) (closedModel (m + 1)) ∞ bf (af y) := by
    intro y hy
    have h1 := hgs (δ.symm (unit (L y)), ‖L y‖ - 1)
    have h2 : ContMDiffAt (closedModel (m + 1)) 𝓘(ℝ, ℝ) ∞ (fun p => 1 + (g p).2) (af y) :=
      (contDiff_const.add contDiff_id).contMDiff.contMDiffAt.comp _
        (contMDiffAt_snd.comp _ h1)
    have h3 : ContMDiffAt (closedModel (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞
        (fun p => (δ (g p).1).1) (af y) :=
      (contMDiff_coe_sphere.comp δ.contMDiff).contMDiffAt.comp _ (contMDiffAt_fst.comp _ h1)
    have h4 := h2.smul h3
    exact L.symm.contDiff.contMDiff.contMDiffAt.comp _ h4
  have : Nonempty (Fin (m + 1) → ℝ) := ⟨0⟩
  obtain ⟨A, hAs, hAsrc, hAc⟩ := exists_smoothChart_of_inverse (I := closedModel (m + 1))
    (J := closedModel (m + 1)) (a := af) (b := bf) hRgo hafs
    (fun y hy => ⟨hbfs y hy, hbfaf y hy, hafbf y hy⟩)
  set Ic := hι.toOpenPartialHomeomorph ι with hIc
  have hIcc : ⇑Ic = ι := by simp [hIc]
  have hIct : Ic.target = range ι := by simp [hIc]
  have hIcl : ∀ p, Ic.symm (ι p) = p := fun p => hι.toOpenPartialHomeomorph_left_inv ι
  have hHc : IsClosed (E.hull 0) := (E.isCompact_hull' 0).isClosed
  set out : OpenPartialHomeomorph P (Fin (m + 1) → ℝ) →
      OpenPartialHomeomorph (UnitAddTorus (Fin (m + 1))) (Fin (m + 1) → ℝ) :=
    fun c => (Ic.symm.trans c).restrOpen (E.hull 0)ᶜ hHc.isOpen_compl with hout
  have houtc : ∀ c t, out c t = c (Ic.symm t) := fun _ _ => rfl
  have houts : ∀ c t, t ∈ (out c).source ↔
      t ∈ range ι ∧ Ic.symm t ∈ c.source ∧ t ∉ E.hull 0 := by
    intro c t
    change (t ∈ Ic.target ∧ Ic.symm t ∈ c.source) ∧ t ∈ (E.hull 0)ᶜ ↔ _
    rw [hIct]
    exact and_assoc
  have houtsymm : ∀ c y, (out c).symm y = ι (c.symm y) := fun c y => by
    change Ic (c.symm y) = _
    rw [hIcc]
  have houtt : ∀ c y, y ∈ (out c).target → y ∈ c.target ∧ ι (c.symm y) ∉ E.hull 0 := by
    intro c y hy
    have h1 := (out c).map_target hy
    have h2 : y ∈ c.target := hy.1.1
    rw [houtsymm, houts] at h1
    exact ⟨h2, h1.2.2⟩
  have hoo : ∀ c c' : OpenPartialHomeomorph P (Fin (m + 1) → ℝ),
      IsSmoothChart (closedModel (m + 1)) (closedModel (m + 1)) c →
      IsSmoothChart (closedModel (m + 1)) (closedModel (m + 1)) c' →
      ContDiffOn ℝ ∞ ((out c).symm.trans (out c')) ((out c).symm.trans (out c')).source := by
    intro c c' hc hc'
    refine contMDiffOn_iff_contDiffOn.1 ?_
    have h := (hc.symm.trans hc').smooth
    have hsub : ((out c).symm.trans (out c')).source ⊆ (c.symm.trans c').source := by
      intro y hy
      have h1 := houtt c y hy.1
      have h2 : (out c).symm y ∈ (out c').source := hy.2
      rw [houtsymm, houts, hIcl] at h2
      exact ⟨h1.1, h2.2.1⟩
    refine (h.mono hsub).congr fun y _ => ?_
    change c' (Ic.symm ((out c).symm y)) = c' (c.symm y)
    rw [houtsymm, hIcl]
  have hAout : ∀ (p : P) (y : Fin (m + 1) → ℝ), y ∈ B.target → ι p = B.symm y →
      ι p ∉ E.hull 0 → y ∈ Rg ∧ A y = p := by
    intro p y hy e hp
    have h1 : 1 < ‖L y‖ := by
      by_contra h
      refine hp ?_
      rw [e, hBsymm]
      exact hΘhull _ 0 le_rfl (by
        rw [add_zero]
        exact not_lt.1 h)
    have hyR : y ∈ Rg := ⟨h1, hBtgt y hy⟩
    refine ⟨hyR, hι.injective ?_⟩
    rw [e, hBsymm, hΘout _ h1, hAc]
    rfl
  have hBA : ∀ y ∈ Rg, y ∈ B.target ∧ B.symm y = ι (A y) ∧ ι (A y) ∉ E.hull 0 := by
    intro y hy
    have h1 : B.symm y = ι (A y) := by
      rw [hBsymm, hΘout _ hy.1, hAc]
      rfl
    refine ⟨⟨mem_univ _, ?_⟩, h1, ?_⟩
    · change L y ∈ Θo.source
      rw [hΘos]
      exact mem_ball_zero_iff.2 hy.2
    · rw [← h1, hBsymm, hΘout _ hy.1, hGhull]
      linarith [hy.1]
  have hbo : ∀ c : OpenPartialHomeomorph P (Fin (m + 1) → ℝ),
      IsSmoothChart (closedModel (m + 1)) (closedModel (m + 1)) c →
      ContDiffOn ℝ ∞ (B.symm.trans (out c)) (B.symm.trans (out c)).source ∧
      ContDiffOn ℝ ∞ ((out c).symm.trans B) ((out c).symm.trans B).source := by
    intro c hc
    have hAc' := hAs.trans hc
    constructor
    · refine contMDiffOn_iff_contDiffOn.1 ?_
      have hsub : (B.symm.trans (out c)).source ⊆ (A.trans c).source := by
        intro y hy
        have h2 : B.symm y ∈ (out c).source := hy.2
        rw [houts] at h2
        obtain ⟨⟨p, hp⟩, h3, h4⟩ := h2
        rw [← hp, hIcl] at h3
        obtain ⟨h5, h6⟩ := hAout p y hy.1 hp (hp ▸ h4)
        refine ⟨show y ∈ A.source by
          rw [hAsrc]
          exact h5, ?_⟩
        change A y ∈ c.source
        rwa [h6]
      refine (hAc'.smooth.mono hsub).congr fun y hy => ?_
      have h2 : B.symm y ∈ (out c).source := hy.2
      rw [houts] at h2
      obtain ⟨⟨p, hp⟩, -, h4⟩ := h2
      obtain ⟨-, h6⟩ := hAout p y hy.1 hp (hp ▸ h4)
      change c (Ic.symm (B.symm y)) = c (A y)
      rw [← hp, hIcl, h6]
    · refine contMDiffOn_iff_contDiffOn.1 ?_
      have key : ∀ y ∈ ((out c).symm.trans B).source,
          y ∈ (c.symm.trans A.symm).source ∧ B (ι (c.symm y)) = A.symm (c.symm y) := by
        intro y hy
        have h1 := houtt c y hy.1
        have h2 : (out c).symm y ∈ B.source := hy.2
        rw [houtsymm, hBsrc] at h2
        set p := c.symm y with hp
        have h3 : B (ι p) ∈ B.target := B.map_source (by rwa [hBsrc])
        have h4 : ι p = B.symm (B (ι p)) := (B.left_inv (by rwa [hBsrc])).symm
        obtain ⟨h5, h6⟩ := hAout p _ h3 h4 h1.2
        have h7 : p ∈ A.target := by
          rw [← h6]
          exact A.map_source (by rw [hAsrc]; exact h5)
        refine ⟨⟨h1.1, h7⟩, ?_⟩
        conv_rhs => rw [← h6]
        exact (A.left_inv (show _ ∈ A.source by
          rw [hAsrc]
          exact h5)).symm
      refine ((hc.symm.trans hAs.symm).smooth.mono fun y hy => (key y hy).1).congr fun y hy => ?_
      change B ((out c).symm y) = A.symm (c.symm y)
      rw [houtsymm]
      exact (key y hy).2
  have hchart : ∀ p : P, IsSmoothChart (closedModel (m + 1)) (closedModel (m + 1))
      (chartAt (Fin (m + 1) → ℝ) p) := fun p =>
    ⟨contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p),
      contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p)⟩
  have hcov : ∀ t ∉ E.hull 0, t ∈ range ι := fun t ht => hcover fun h => ht (Or.inl h)
  have hcc : ∀ t, ∃ c ∈ insert B (range fun p : P => out (chartAt (Fin (m + 1) → ℝ) p)),
      t ∈ c.source := by
    intro t
    by_cases ht : t ∈ E.hull 0
    · exact ⟨B, mem_insert _ _, by
        rw [hBsrc]
        exact E.hull_subset_deep one_pos ht⟩
    · obtain ⟨p, rfl⟩ := hcov t ht
      refine ⟨_, mem_insert_of_mem _ (mem_range_self p), ?_⟩
      rw [houts, hIcl]
      exact ⟨mem_range_self p, mem_chart_source _ p, ht⟩
  choose ch hch hchs using hcc
  set cs : ChartedSpace (Fin (m + 1) → ℝ) (UnitAddTorus (Fin (m + 1))) :=
    { atlas := insert B (range fun p : P => out (chartAt (Fin (m + 1) → ℝ) p))
      chartAt := ch
      mem_chart_source := hchs
      chart_mem_atlas := hch } with hcs
  have hBB : ContDiffOn ℝ ∞ (B.symm.trans B) (B.symm.trans B).source := by
    refine contDiffOn_id.congr fun y hy => ?_
    exact B.right_inv hy.1
  have hcompat : ∀ a ∈ cs.atlas, ∀ b ∈ cs.atlas,
      ContDiffOn ℝ ∞ (a.symm.trans b) (a.symm.trans b).source := by
    rintro a (rfl | ⟨p, rfl⟩) b (rfl | ⟨p', rfl⟩)
    · exact hBB
    · exact (hbo _ (hchart p')).1
    · exact (hbo _ (hchart p)).2
    · exact hoo _ _ (hchart p) (hchart p')
  have hgr : ∀ e : OpenPartialHomeomorph (Fin (m + 1) → ℝ) (Fin (m + 1) → ℝ),
      ContDiffOn ℝ ∞ e e.source → ContDiffOn ℝ ∞ e.symm e.target →
      e ∈ contDiffGroupoid ∞ (closedModel (m + 1)) := by
    intro e h1 h2
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.id_comp, Function.comp_id, preimage_id_eq, id_eq, range_id, inter_univ]
    exact ⟨h1, h2⟩
  have hmf : letI := cs; IsManifold (closedModel (m + 1)) ∞ (UnitAddTorus (Fin (m + 1))) := by
    let := cs
    have : HasGroupoid (UnitAddTorus (Fin (m + 1)))
        (contDiffGroupoid ∞ (closedModel (m + 1))) := by
      refine ⟨fun {a b} ha hb => hgr _ (hcompat a ha b hb) ?_⟩
      have h := hcompat b hb a ha
      have e : (a.symm.trans b).symm = b.symm.trans a := by
        rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
      rw [e]
      have e2 : (a.symm.trans b).target = (b.symm.trans a).source := by
        rw [← e]
        rfl
      rwa [e2]
    exact IsManifold.mk' _ _ _
  set p₀ := E.map (y₀, 1) with hp₀
  obtain ⟨Φ, hΦp, hΦf⟩ := exists_partialDiffeomorph_of_isLocalDiffeomorphAt (hf p₀)
  set c₀ := Φ.toOpenPartialHomeomorph with hc₀
  have hc₀s : IsSmoothChart (closedModel (m + 1)) (closedModel (m + 1)) c₀ :=
    ⟨Φ.contMDiffOn_toFun, Φ.contMDiffOn_invFun⟩
  refine ⟨cs, hmf, out c₀, ?_, ?_, ?_⟩
  · let := cs
    refine mem_maximalAtlas_iff.2 fun a ha => ?_
    have h1 : ContDiffOn ℝ ∞ ((out c₀).symm.trans a) ((out c₀).symm.trans a).source ∧
        ContDiffOn ℝ ∞ (a.symm.trans (out c₀)) (a.symm.trans (out c₀)).source := by
      rcases ha with rfl | ⟨p, rfl⟩
      · exact ⟨(hbo _ hc₀s).2, (hbo _ hc₀s).1⟩
      · exact ⟨hoo _ _ hc₀s (hchart p), hoo _ _ (hchart p) hc₀s⟩
    have flip : ∀ u v : OpenPartialHomeomorph (UnitAddTorus (Fin (m + 1))) (Fin (m + 1) → ℝ),
        ContDiffOn ℝ ∞ (v.symm.trans u) (v.symm.trans u).source →
        ContDiffOn ℝ ∞ (u.symm.trans v).symm (u.symm.trans v).target := by
      intro u v h
      have e : (u.symm.trans v).symm = v.symm.trans u := by
        rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
      have e2 : (u.symm.trans v).target = (v.symm.trans u).source := by
        rw [← e]
        rfl
      rw [e, e2]
      exact h
    exact ⟨hgr _ h1.1 (flip _ _ h1.2), hgr _ h1.2 (flip _ _ h1.1)⟩
  · refine ⟨ι p₀, ?_⟩
    rw [houts, hIcl]
    exact ⟨mem_range_self _, hΦp, fun h => by
      have := (E.point_mem_hull_iff hι (p := (y₀, 1))).1 h
      norm_num at this⟩
  · intro t ht
    rw [houts] at ht
    obtain ⟨⟨p, rfl⟩, h2, -⟩ := ht
    rw [hIcl] at h2
    refine ⟨p, rfl, ?_⟩
    rw [houtc, hIcl]
    exact (hΦf h2).symm

end Novikov.Cap
