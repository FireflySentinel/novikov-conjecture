module

public import Novikov.LefschetzDuality.Collar
public import Novikov.WallSurgery.Tori.Signature.HalfStrip
public import Novikov.WallSurgery.Tori.Signature.Gluing
public import Novikov.WallSurgery.Tori.Signature.CompactQuotient

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace
open Novikov.LefschetzDuality
open scoped unitInterval NNReal

namespace Novikov.WallSurgery.Tori

structure FoldData where
  X : Type
  V : Type
  V' : Type
  B : Type
  W : Type
  [topologyX : TopologicalSpace X]
  [compactX : CompactSpace X]
  [hausdorffX : T2Space X]
  [secondCountableX : SecondCountableTopology X]
  [locallyConnectedX : LocallyConnectedSpace X]
  [topologyV : TopologicalSpace V]
  [compactV : CompactSpace V]
  [hausdorffV : T2Space V]
  [topologyV' : TopologicalSpace V']
  [compactV' : CompactSpace V']
  [hausdorffV' : T2Space V']
  [secondCountableV' : SecondCountableTopology V']
  [topologyB : TopologicalSpace B]
  [compactB : CompactSpace B]
  [hausdorffB : T2Space B]
  [topologyW : TopologicalSpace W]
  [compactW : CompactSpace W]
  [hausdorffW : T2Space W]
  lower : C(V, X)
  upper : C(V', X)
  side : C(B × I, X)
  base : C(B, V)
  base' : C(B, V')
  glue : C(V, W)
  injective_lower : Injective lower
  injective_upper : Injective upper
  injective_side : Injective side
  injective_base : Injective base
  injective_base' : Injective base'
  side_zero : ∀ b, side (b, 0) = lower (base b)
  side_one : ∀ b, side (b, 1) = upper (base' b)
  of_side_mem_lower : ∀ p, side p ∈ range lower → p.2 = 0
  of_side_mem_upper : ∀ p, side p ∈ range upper → p.2 = 1
  disjoint : Disjoint (range lower) (range upper)
  collar : Collar (range lower ∪ range side ∪ range upper)
  end₀ : B × ℝ≥0 → V
  isOpenEmbedding_end₀ : IsOpenEmbedding end₀
  end₀_zero : ∀ b, end₀ (b, 0) = base b
  end₁ : B × ℝ≥0 → V'
  isOpenEmbedding_end₁ : IsOpenEmbedding end₁
  end₁_zero : ∀ b, end₁ (b, 0) = base' b
  surjective_glue : Surjective glue
  of_glue_eq : ∀ p p', glue p = glue p' → p = p' ∨ p ∈ range base ∧ p' ∈ range base

attribute [instance] FoldData.topologyX FoldData.compactX FoldData.hausdorffX
  FoldData.secondCountableX FoldData.locallyConnectedX FoldData.topologyV FoldData.compactV
  FoldData.hausdorffV FoldData.topologyV' FoldData.compactV' FoldData.hausdorffV'
  FoldData.secondCountableV' FoldData.topologyB FoldData.compactB FoldData.hausdorffB
  FoldData.topologyW FoldData.compactW FoldData.hausdorffW

namespace FoldData

variable (D : FoldData)

abbrev bdry : Set D.X := range D.lower ∪ range D.side ∪ range D.upper

def seam (b : D.B) : D.W := D.glue (D.base b)

theorem continuous_seam : Continuous D.seam := D.glue.continuous.comp D.base.continuous

theorem lower_mem_bdry (v : D.V) : D.lower v ∈ D.bdry := Or.inl (Or.inl ⟨v, rfl⟩)

theorem side_mem_bdry (p : D.B × I) : D.side p ∈ D.bdry := Or.inl (Or.inr ⟨p, rfl⟩)

theorem upper_mem_bdry (v : D.V') : D.upper v ∈ D.bdry := Or.inr ⟨v, rfl⟩

def rim (p : D.B × ℝ) : D.X :=
  if p.2 ≤ 0 then D.lower (D.end₀ (p.1, Real.toNNReal (-p.2)))
  else if p.2 ≤ 1 then D.side (p.1, projIcc 0 1 zero_le_one p.2)
  else D.upper (D.end₁ (p.1, Real.toNNReal (p.2 - 1)))

theorem rim_of_nonpos (b : D.B) {j : ℝ} (hj : j ≤ 0) :
    D.rim (b, j) = D.lower (D.end₀ (b, Real.toNNReal (-j))) := ite_eq_left hj

theorem rim_of_mem (b : D.B) {j : ℝ} (hj : j ∈ Icc (0 : ℝ) 1) :
    D.rim (b, j) = D.side (b, ⟨j, hj⟩) := by
  unfold rim
  rcases le_or_gt j 0 with h | h
  · have hj0 : j = 0 := le_antisymm h hj.1
    subst hj0
    rw [ite_eq_left h, neg_zero, Real.toNNReal_zero, D.end₀_zero, ← D.side_zero]
    rfl
  · rw [ite_eq_right (not_le.2 h), ite_eq_left hj.2, projIcc_of_mem]

theorem rim_of_one_le (b : D.B) {j : ℝ} (hj : 1 ≤ j) :
    D.rim (b, j) = D.upper (D.end₁ (b, Real.toNNReal (j - 1))) := by
  rcases hj.lt_or_eq with h | h
  · exact (ite_eq_right (not_le.2 (one_pos.trans h))).trans (ite_eq_right (not_le.2 h))
  · subst h
    rw [D.rim_of_mem b ⟨zero_le_one, le_rfl⟩, sub_self, Real.toNNReal_zero, D.end₁_zero,
      ← D.side_one]
    rfl

theorem rim_cases (p : D.B × ℝ) :
    p.2 ≤ 0 ∨ p.2 ∈ Icc (0 : ℝ) 1 ∨ 1 ≤ p.2 := by
  rcases le_total p.2 0 with h | h
  · exact Or.inl h
  rcases le_total p.2 1 with h' | h'
  exacts [Or.inr (Or.inl ⟨h, h'⟩), Or.inr (Or.inr h')]

theorem rim_mem_bdry (p : D.B × ℝ) : D.rim p ∈ D.bdry := by
  obtain ⟨b, j⟩ := p
  rcases D.rim_cases (b, j) with h | h | h
  · rw [D.rim_of_nonpos b h]
    exact D.lower_mem_bdry _
  · rw [D.rim_of_mem b h]
    exact D.side_mem_bdry _
  · rw [D.rim_of_one_le b h]
    exact D.upper_mem_bdry _

theorem continuous_rim : Continuous D.rim := by
  have h₀ := D.isOpenEmbedding_end₀.continuous
  have h₁ := D.isOpenEmbedding_end₁.continuous
  refine continuous_if_le continuous_snd continuous_const (Continuous.continuousOn ?_) ?_ ?_
  · exact D.lower.continuous.comp (h₀.comp (continuous_fst.prodMk
      (continuous_real_toNNReal.comp continuous_snd.neg)))
  · refine Continuous.continuousOn (continuous_if_le continuous_snd continuous_const
      (Continuous.continuousOn ?_) (Continuous.continuousOn ?_) fun p hp => ?_)
    · exact D.side.continuous.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))
    · exact D.upper.continuous.comp (h₁.comp (continuous_fst.prodMk
        (continuous_real_toNNReal.comp (continuous_snd.sub continuous_const))))
    · rw [hp, sub_self, Real.toNNReal_zero, D.end₁_zero, ← D.side_one,
        projIcc_of_right_le _ le_rfl]
      rfl
  · intro p hp
    have h : ¬(1 : ℝ) < 0 := not_lt.2 zero_le_one
    rw [hp, neg_zero, Real.toNNReal_zero, D.end₀_zero, ← D.side_zero, ite_eq_left zero_le_one,
      projIcc_left]
    rfl

theorem injective_rim : Injective D.rim := by
  have low : ∀ b b' (j j' : ℝ), j ≤ 0 → j' ≤ 0 → D.rim (b, j) = D.rim (b', j') →
      (b, j) = (b', j') := by
    intro b b' j j' hj hj' h
    rw [D.rim_of_nonpos b hj, D.rim_of_nonpos b' hj'] at h
    have h' := D.isOpenEmbedding_end₀.injective (D.injective_lower h)
    refine Prod.ext (Prod.ext_iff.1 h').1 (neg_injective ?_)
    have := congrArg NNReal.toReal (Prod.ext_iff.1 h').2
    rwa [Real.coe_toNNReal _ (neg_nonneg.2 hj), Real.coe_toNNReal _ (neg_nonneg.2 hj')] at this
  have high : ∀ b b' (j j' : ℝ), 1 ≤ j → 1 ≤ j' → D.rim (b, j) = D.rim (b', j') →
      (b, j) = (b', j') := by
    intro b b' j j' hj hj' h
    rw [D.rim_of_one_le b hj, D.rim_of_one_le b' hj'] at h
    have h' := D.isOpenEmbedding_end₁.injective (D.injective_upper h)
    refine Prod.ext (Prod.ext_iff.1 h').1 ?_
    have := congrArg NNReal.toReal (Prod.ext_iff.1 h').2
    rw [Real.coe_toNNReal _ (sub_nonneg.2 hj), Real.coe_toNNReal _ (sub_nonneg.2 hj')] at this
    exact sub_left_injective this
  have mid : ∀ b b' (j j' : ℝ), j ∈ Icc (0 : ℝ) 1 → j' ∈ Icc (0 : ℝ) 1 →
      D.rim (b, j) = D.rim (b', j') → (b, j) = (b', j') := by
    intro b b' j j' hj hj' h
    rw [D.rim_of_mem b hj, D.rim_of_mem b' hj'] at h
    have h' := D.injective_side h
    exact Prod.ext (Prod.ext_iff.1 h').1 (congrArg Subtype.val (Prod.ext_iff.1 h').2)
  have lowmid : ∀ b b' (j j' : ℝ), j ≤ 0 → j' ∈ Icc (0 : ℝ) 1 →
      D.rim (b, j) = D.rim (b', j') → (b, j) = (b', j') := by
    intro b b' j j' hj hj' h
    have h' := h
    rw [D.rim_of_nonpos b hj, D.rim_of_mem b' hj'] at h'
    have e : j' = 0 := congrArg Subtype.val (D.of_side_mem_lower (b', ⟨j', hj'⟩) ⟨_, h'⟩)
    exact low b b' j j' hj e.le h
  have midhigh : ∀ b b' (j j' : ℝ), j ∈ Icc (0 : ℝ) 1 → 1 ≤ j' →
      D.rim (b, j) = D.rim (b', j') → (b, j) = (b', j') := by
    intro b b' j j' hj hj' h
    have h' := h
    rw [D.rim_of_mem b hj, D.rim_of_one_le b' hj'] at h'
    have e : j = 1 := congrArg Subtype.val (D.of_side_mem_upper (b, ⟨j, hj⟩) ⟨_, h'.symm⟩)
    exact high b b' j j' e.ge hj' h
  have lowhigh : ∀ b b' (j j' : ℝ), j ≤ 0 → 1 ≤ j' → D.rim (b, j) ≠ D.rim (b', j') := by
    intro b b' j j' hj hj' h
    rw [D.rim_of_nonpos b hj, D.rim_of_one_le b' hj'] at h
    exact Set.disjoint_left.1 D.disjoint ⟨_, rfl⟩ ⟨_, h.symm⟩
  rintro ⟨b, j⟩ ⟨b', j'⟩ h
  rcases D.rim_cases (b, j) with hj | hj | hj <;>
    rcases D.rim_cases (b', j') with hj' | hj' | hj'
  · exact low b b' j j' hj hj' h
  · exact lowmid b b' j j' hj hj' h
  · exact absurd h (lowhigh b b' j j' hj hj')
  · exact (lowmid b' b j' j hj' hj h.symm).symm
  · exact mid b b' j j' hj hj' h
  · exact midhigh b b' j j' hj hj' h
  · exact absurd h.symm (lowhigh b' b j' j hj' hj)
  · exact (midhigh b' b j' j hj' hj h.symm).symm
  · exact high b b' j j' hj hj' h

def rimPoint (p : D.B × ℝ) : D.bdry := ⟨D.rim p, D.rim_mem_bdry p⟩

theorem isOpenEmbedding_rimPoint : IsOpenEmbedding D.rimPoint := by
  have hc : Continuous D.rimPoint := D.continuous_rim.subtype_mk _
  have hi : Injective D.rimPoint := fun p q h => D.injective_rim (congrArg Subtype.val h)
  have h₀ := D.isOpenEmbedding_end₀
  have h₁ := D.isOpenEmbedding_end₁
  set out : Set D.X := D.lower '' (range D.end₀)ᶜ ∪ D.upper '' (range D.end₁)ᶜ with hout
  have hclosed : IsClosed out :=
    (D.lower.continuous.isClosedMap _ h₀.isOpen_range.isClosed_compl).union
      (D.upper.continuous.isClosedMap _ h₁.isOpen_range.isClosed_compl)
  have hrange : range D.rimPoint = (Subtype.val ⁻¹' out)ᶜ := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨b, j⟩, rfl⟩ h
      change D.rim (b, j) ∈ out at h
      rcases h with ⟨v, hv, e⟩ | ⟨v, hv, e⟩
      · rcases D.rim_cases (b, j) with hj | hj | hj
        · rw [D.rim_of_nonpos b hj] at e
          exact hv (D.injective_lower e ▸ mem_range_self _)
        · rw [D.rim_of_mem b hj] at e
          have ht := D.of_side_mem_lower (b, ⟨j, hj⟩) ⟨_, e⟩
          have e' : D.side (b, ⟨j, hj⟩) = D.lower (D.base b) := by
            rw [show (⟨j, hj⟩ : I) = 0 from ht, D.side_zero]
          exact hv (D.injective_lower (e.trans e') ▸ ⟨(b, 0), D.end₀_zero b⟩)
        · rw [D.rim_of_one_le b hj] at e
          exact Set.disjoint_left.1 D.disjoint ⟨v, rfl⟩ ⟨_, e.symm⟩
      · rcases D.rim_cases (b, j) with hj | hj | hj
        · rw [D.rim_of_nonpos b hj] at e
          exact Set.disjoint_left.1 D.disjoint ⟨_, e.symm⟩ ⟨v, rfl⟩
        · rw [D.rim_of_mem b hj] at e
          have ht := D.of_side_mem_upper (b, ⟨j, hj⟩) ⟨_, e⟩
          have e' : D.side (b, ⟨j, hj⟩) = D.upper (D.base' b) := by
            rw [show (⟨j, hj⟩ : I) = 1 from ht, D.side_one]
          exact hv (D.injective_upper (e.trans e') ▸ ⟨(b, 0), D.end₁_zero b⟩)
        · rw [D.rim_of_one_le b hj] at e
          exact hv (D.injective_upper e ▸ mem_range_self _)
    · rintro ⟨x, hx⟩ h
      rcases hx with (⟨v, rfl⟩ | ⟨⟨b, t⟩, rfl⟩) | ⟨v, rfl⟩
      · obtain ⟨⟨b, s⟩, rfl⟩ : v ∈ range D.end₀ := by_contra fun c => h (Or.inl ⟨v, c, rfl⟩)
        refine ⟨(b, -(s : ℝ)), Subtype.ext ?_⟩
        change D.rim (b, -(s : ℝ)) = _
        rw [D.rim_of_nonpos b (neg_nonpos.2 s.coe_nonneg), neg_neg, Real.toNNReal_coe]
      · exact ⟨(b, t), Subtype.ext (D.rim_of_mem b t.2)⟩
      · obtain ⟨⟨b, s⟩, rfl⟩ : v ∈ range D.end₁ := by_contra fun c => h (Or.inr ⟨v, c, rfl⟩)
        refine ⟨(b, 1 + (s : ℝ)), Subtype.ext ?_⟩
        change D.rim (b, 1 + (s : ℝ)) = _
        rw [D.rim_of_one_le b (le_add_of_nonneg_right s.coe_nonneg), add_sub_cancel_left,
          Real.toNNReal_coe]
  have hopen : IsOpen (range D.rimPoint) := by
    rw [hrange]
    exact (hclosed.preimage continuous_subtype_val).isOpen_compl
  have closedPart : ∀ (E : Type) [TopologicalSpace E] (e : D.B × ℝ≥0 → E),
      IsOpenEmbedding e → ∀ C : Set (D.B × ℝ≥0), IsClosed C →
        ∃ F : Set E, IsClosed F ∧ e '' C = range e ∩ F := by
    intro E _ e he C hC
    obtain ⟨F, hF, e'⟩ := he.isInducing.isClosed_iff.1 hC
    exact ⟨F, hF, by rw [← e', image_preimage_eq_range_inter]⟩
  have hclosedMap : IsClosedMap (rangeFactorization D.rimPoint) := by
    intro C hC
    have hC₀ : IsClosed ((fun p : D.B × ℝ≥0 => ((p.1, -(p.2 : ℝ)) : D.B × ℝ)) ⁻¹' C) :=
      hC.preimage (continuous_fst.prodMk (NNReal.continuous_coe.comp continuous_snd).neg)
    have hC₁ : IsClosed ((fun p : D.B × ℝ≥0 => ((p.1, 1 + (p.2 : ℝ)) : D.B × ℝ)) ⁻¹' C) :=
      hC.preimage (continuous_fst.prodMk
        (continuous_const.add (NNReal.continuous_coe.comp continuous_snd)))
    obtain ⟨F₀, hF₀, e₀⟩ := closedPart D.V D.end₀ h₀ _ hC₀
    obtain ⟨F₁, hF₁, e₁⟩ := closedPart D.V' D.end₁ h₁ _ hC₁
    set K : Set (D.B × ℝ) := C ∩ univ ×ˢ Icc (0 : ℝ) 1 with hK
    have hKc : IsCompact K := by
      rw [hK, inter_comm]
      exact (isCompact_univ.prod isCompact_Icc).inter_right hC
    set G : Set D.X := D.lower '' F₀ ∪ D.rim '' K ∪ D.upper '' F₁ with hG
    have hGc : IsClosed G :=
      ((D.lower.continuous.isClosedMap _ hF₀).union
        (hKc.image D.continuous_rim).isClosed).union (D.upper.continuous.isClosedMap _ hF₁)
    have key : ∀ p, D.rim p ∈ G ↔ p ∈ C := by
      rintro ⟨b, j⟩
      constructor
      · rintro ((⟨v, hv, e⟩ | ⟨q, hq, e⟩) | ⟨v, hv, e⟩)
        · have hm : D.lower v ∈ range D.lower := ⟨v, rfl⟩
          have : ∃ j' ≤ (0 : ℝ), ∃ b', v = D.end₀ (b', Real.toNNReal (-j')) ∧ (b', j') = (b, j) := by
            have hvr : v ∈ range D.end₀ := by
              rcases D.rim_cases (b, j) with hj | hj | hj
              · rw [D.rim_of_nonpos b hj] at e
                exact D.injective_lower e ▸ mem_range_self _
              · rw [D.rim_of_mem b hj] at e
                have ht := D.of_side_mem_lower (b, ⟨j, hj⟩) ⟨v, e⟩
                have e' : D.side (b, ⟨j, hj⟩) = D.lower (D.base b) := by
                  rw [show (⟨j, hj⟩ : I) = 0 from ht, D.side_zero]
                exact D.injective_lower (e.trans e') ▸ ⟨(b, 0), D.end₀_zero b⟩
              · rw [D.rim_of_one_le b hj] at e
                exact (Set.disjoint_left.1 D.disjoint hm ⟨_, e.symm⟩).elim
            obtain ⟨⟨b', s⟩, hs⟩ := hvr
            refine ⟨-(s : ℝ), neg_nonpos.2 s.2, b', by rw [neg_neg, Real.toNNReal_coe, hs], ?_⟩
            refine D.injective_rim ?_
            rw [D.rim_of_nonpos b' (neg_nonpos.2 s.coe_nonneg), neg_neg, Real.toNNReal_coe, hs, e]
          obtain ⟨j', hj', b', hv', hp⟩ := this
          have hmem : (b', Real.toNNReal (-j')) ∈
              (fun p : D.B × ℝ≥0 => ((p.1, -(p.2 : ℝ)) : D.B × ℝ)) ⁻¹' C := by
            have h : v ∈ D.end₀ ''
                ((fun p : D.B × ℝ≥0 => ((p.1, -(p.2 : ℝ)) : D.B × ℝ)) ⁻¹' C) := by
              rw [e₀]
              exact ⟨hv' ▸ mem_range_self _, hv⟩
            obtain ⟨q, hq, eq⟩ := h
            exact h₀.injective (eq.trans hv') ▸ hq
          change (b', -(Real.toNNReal (-j') : ℝ)) ∈ C at hmem
          rwa [Real.coe_toNNReal _ (neg_nonneg.2 hj'), neg_neg, hp] at hmem
        · exact D.injective_rim e ▸ hq.1
        · have hm : D.upper v ∈ range D.upper := ⟨v, rfl⟩
          have : ∃ j', (1 : ℝ) ≤ j' ∧ ∃ b', v = D.end₁ (b', Real.toNNReal (j' - 1)) ∧
              (b', j') = (b, j) := by
            have hvr : v ∈ range D.end₁ := by
              rcases D.rim_cases (b, j) with hj | hj | hj
              · rw [D.rim_of_nonpos b hj] at e
                exact (Set.disjoint_left.1 D.disjoint ⟨_, e.symm⟩ hm).elim
              · rw [D.rim_of_mem b hj] at e
                have ht := D.of_side_mem_upper (b, ⟨j, hj⟩) ⟨v, e⟩
                have e' : D.side (b, ⟨j, hj⟩) = D.upper (D.base' b) := by
                  rw [show (⟨j, hj⟩ : I) = 1 from ht, D.side_one]
                exact D.injective_upper (e.trans e') ▸ ⟨(b, 0), D.end₁_zero b⟩
              · rw [D.rim_of_one_le b hj] at e
                exact D.injective_upper e ▸ mem_range_self _
            obtain ⟨⟨b', s⟩, hs⟩ := hvr
            have h1 : (1 : ℝ) ≤ 1 + s := le_add_of_nonneg_right s.coe_nonneg
            refine ⟨1 + (s : ℝ), h1, b', by rw [add_sub_cancel_left, Real.toNNReal_coe, hs], ?_⟩
            refine D.injective_rim ?_
            rw [D.rim_of_one_le b' h1, add_sub_cancel_left, Real.toNNReal_coe, hs, e]
          obtain ⟨j', hj', b', hv', hp⟩ := this
          have hmem : (b', Real.toNNReal (j' - 1)) ∈
              (fun p : D.B × ℝ≥0 => ((p.1, 1 + (p.2 : ℝ)) : D.B × ℝ)) ⁻¹' C := by
            have h : v ∈ D.end₁ ''
                ((fun p : D.B × ℝ≥0 => ((p.1, 1 + (p.2 : ℝ)) : D.B × ℝ)) ⁻¹' C) := by
              rw [e₁]
              exact ⟨hv' ▸ mem_range_self _, hv⟩
            obtain ⟨q, hq, eq⟩ := h
            exact h₁.injective (eq.trans hv') ▸ hq
          change (b', 1 + (Real.toNNReal (j' - 1) : ℝ)) ∈ C at hmem
          rwa [Real.coe_toNNReal _ (sub_nonneg.2 hj'), add_sub_cancel, hp] at hmem
      · intro hp
        rcases D.rim_cases (b, j) with hj | hj | hj
        · have hmem : D.end₀ (b, Real.toNNReal (-j)) ∈ D.end₀ ''
              ((fun p : D.B × ℝ≥0 => ((p.1, -(p.2 : ℝ)) : D.B × ℝ)) ⁻¹' C) := by
            refine mem_image_of_mem _ ?_
            change (b, -(Real.toNNReal (-j) : ℝ)) ∈ C
            rwa [Real.coe_toNNReal _ (neg_nonneg.2 hj), neg_neg]
          rw [e₀] at hmem
          exact Or.inl (Or.inl ⟨_, hmem.2, (D.rim_of_nonpos b hj).symm⟩)
        · exact Or.inl (Or.inr ⟨(b, j), ⟨hp, mem_univ _, hj⟩, rfl⟩)
        · have hmem : D.end₁ (b, Real.toNNReal (j - 1)) ∈ D.end₁ ''
              ((fun p : D.B × ℝ≥0 => ((p.1, 1 + (p.2 : ℝ)) : D.B × ℝ)) ⁻¹' C) := by
            refine mem_image_of_mem _ ?_
            change (b, 1 + (Real.toNNReal (j - 1) : ℝ)) ∈ C
            rwa [Real.coe_toNNReal _ (sub_nonneg.2 hj), add_sub_cancel]
          rw [e₁] at hmem
          exact Or.inr ⟨_, hmem.2, (D.rim_of_one_le b hj).symm⟩
    have e : rangeFactorization D.rimPoint '' C =
        (fun x : range D.rimPoint => (x.1 : D.X)) ⁻¹' G := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨p, hp, rfl⟩
        exact (key p).2 hp
      · rintro ⟨_, p, rfl⟩ h
        exact ⟨p, (key p).1 h, rfl⟩
    rw [e]
    exact hGc.preimage (continuous_subtype_val.comp continuous_subtype_val)
  have hrf : IsHomeomorph (rangeFactorization D.rimPoint) :=
    isHomeomorph_iff_continuous_isClosedMap_bijective.2
      ⟨hc.rangeFactorization, hclosedMap, fun a b h => hi (congrArg Subtype.val h),
        rangeFactorization_surjective⟩
  exact hopen.isOpenEmbedding_subtypeVal.comp (hrf.homeomorph _).isOpenEmbedding

def box (p : D.B × (ℝ≥0 × I)) : D.X :=
  D.collar.map (D.rimPoint (p.1, (halfStrip p.2).1), (halfLineCollar (halfStrip p.2).2).1)

theorem isOpenEmbedding_box : IsOpenEmbedding D.box := by
  have h := isOpenEmbedding_collar D.collar.closedEmbedding D.collar.open_initial
    D.isOpenEmbedding_rimPoint
  let e : D.B × (ℝ≥0 × I) ≃ₜ (D.B × ℝ) × ℝ≥0 :=
    ((Homeomorph.refl D.B).prodCongr halfStrip).trans (Homeomorph.prodAssoc D.B ℝ ℝ≥0).symm
  exact h.comp e.isOpenEmbedding

theorem box_of_rim (b : D.B) {s : ℝ≥0} {t : I} {j : ℝ} (h : halfStrip (s, t) = (j, 0)) :
    D.box (b, s, t) = D.rim (b, j) := by
  have h0 : (halfLineCollar 0).1 = 0 := by
    refine Subtype.ext ?_
    change ((0 : ℝ≥0) : ℝ) / (1 + ((0 : ℝ≥0) : ℝ)) = 0
    rw [NNReal.coe_zero, zero_div]
  change D.collar.map (D.rimPoint (b, (halfStrip (s, t)).1),
    (halfLineCollar (halfStrip (s, t)).2).1) = _
  rw [h, h0, D.collar.zero]
  rfl

theorem box_zero (b : D.B) (t : I) : D.box (b, 0, t) = D.side (b, t) :=
  (D.box_of_rim b (halfStrip_zero t)).trans (D.rim_of_mem b t.2)

theorem box_lower (b : D.B) (s : ℝ≥0) : D.box (b, s, 0) = D.lower (D.end₀ (b, s)) := by
  rw [D.box_of_rim b (halfStrip_lower s), D.rim_of_nonpos b (neg_nonpos.2 s.coe_nonneg), neg_neg,
    Real.toNNReal_coe]

theorem box_upper (b : D.B) (s : ℝ≥0) : D.box (b, s, 1) = D.upper (D.end₁ (b, s)) := by
  rw [D.box_of_rim b (halfStrip_upper s), D.rim_of_one_le b (le_add_of_nonneg_right s.coe_nonneg),
    add_sub_cancel_left, Real.toNNReal_coe]

theorem box_mem_bdry_iff (b : D.B) (s : ℝ≥0) (t : I) :
    D.box (b, s, t) ∈ D.bdry ↔ s = 0 ∨ t = 0 ∨ t = 1 := by
  refine (D.collar.mem_iff _).trans (Iff.trans ?_ (halfStrip_snd_eq_zero_iff (s, t)))
  constructor
  · intro h
    have e := congrArg (fun u : I => (u : ℝ)) h
    change ((halfStrip (s, t)).2 : ℝ) / (1 + (halfStrip (s, t)).2) = 0 at e
    have hp : (0 : ℝ) < 1 + (halfStrip (s, t)).2 := add_pos_of_pos_of_nonneg one_pos (NNReal.coe_nonneg _)
    exact NNReal.coe_eq_zero.1 ((div_eq_zero_iff.1 e).resolve_right hp.ne')
  · intro h
    change (halfLineCollar (halfStrip (s, t)).2).1 = 0
    refine Subtype.ext ?_
    change ((halfStrip (s, t)).2 : ℝ) / (1 + (halfStrip (s, t)).2) = 0
    rw [h, NNReal.coe_zero, zero_div]

end FoldData

end Novikov.WallSurgery.Tori
