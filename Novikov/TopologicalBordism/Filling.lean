module

public import Novikov.ManifoldCollar
public import Mathlib.Geometry.Manifold.ChartedSpace

@[expose] public section

noncomputable section

open Set Topology CategoryTheory

namespace Novikov

structure CylinderZeroSet (S : Type) [TopologicalSpace S] where
  carrier : Set (S × ℝ)
  isClosed : IsClosed carrier
  bottom : Set S
  top : Set S
  mem_bottom : ∀ x t, t ≤ 1 / 8 → ((x, t) ∈ carrier ↔ x ∈ bottom)
  mem_top : ∀ x t, 7 / 8 ≤ t → ((x, t) ∈ carrier ↔ x ∈ top)

namespace CylinderZeroSet

variable {S : Type} [TopologicalSpace S] (Z : CylinderZeroSet S)

theorem isClosed_bottom : IsClosed Z.bottom := by
  have e : Z.bottom = (fun x => (x, (0 : ℝ))) ⁻¹' Z.carrier := by
    ext x
    exact (Z.mem_bottom x 0 (by norm_num)).symm
  rw [e]
  exact Z.isClosed.preimage (continuous_id.prodMk continuous_const)

theorem isClosed_top : IsClosed Z.top := by
  have e : Z.top = (fun x => (x, (1 : ℝ))) ⁻¹' Z.carrier := by
    ext x
    exact (Z.mem_top x 1 (by norm_num)).symm
  rw [e]
  exact Z.isClosed.preimage (continuous_id.prodMk continuous_const)

abbrev Total : Set (S × ℝ) := Z.carrier ∩ univ ×ˢ Icc 0 1

abbrev total : TopCat.{0} := TopCat.of Z.Total

def level : C(Z.total, ℝ) :=
  ⟨fun p => p.val.2, continuous_snd.comp continuous_subtype_val⟩

def boundary : Set Z.total := {p | Z.level p = 0 ∨ Z.level p = 1}

theorem isClosed_boundary : IsClosed Z.boundary :=
  (isClosed_eq Z.level.continuous continuous_const).union
    (isClosed_eq Z.level.continuous continuous_const)

theorem compactSpace_total [CompactSpace S] : CompactSpace Z.total := by
  have h : IsCompact Z.Total :=
    (isCompact_univ.prod isCompact_Icc).inter_left Z.isClosed
  exact isCompact_iff_compactSpace.mp h

def bottomPoint (x : Z.bottom) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 8) : Z.total :=
  ⟨(x.val, t), (Z.mem_bottom x.val t h1).mpr x.property, mem_univ _, h0, by linarith⟩

def topPoint (x : Z.top) (t : ℝ) (h0 : 7 / 8 ≤ t) (h1 : t ≤ 1) : Z.total :=
  ⟨(x.val, t), (Z.mem_top x.val t h0).mpr x.property, mem_univ _, by linarith, h1⟩

def boundaryMap : Z.bottom ⊕ Z.top → Z.boundary :=
  Sum.elim
    (fun x => ⟨Z.bottomPoint x 0 le_rfl (by norm_num), Or.inl rfl⟩)
    (fun x => ⟨Z.topPoint x 1 (by norm_num) le_rfl, Or.inr rfl⟩)

theorem continuous_boundaryMap : Continuous Z.boundaryMap := by
  refine continuous_sum_dom.mpr ⟨?_, ?_⟩
  · exact ((continuous_subtype_val.prodMk continuous_const).subtype_mk _).subtype_mk _
  · exact ((continuous_subtype_val.prodMk continuous_const).subtype_mk _).subtype_mk _

theorem bijective_boundaryMap : Function.Bijective Z.boundaryMap := by
  constructor
  · rintro (x | x) (y | y) h
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun p : Z.boundary => p.val.val.1) h))
    · exact (zero_ne_one (congrArg (fun p : Z.boundary => p.val.val.2) h)).elim
    · exact (one_ne_zero (congrArg (fun p : Z.boundary => p.val.val.2) h)).elim
    · exact congrArg Sum.inr (Subtype.ext (congrArg (fun p : Z.boundary => p.val.val.1) h))
  · rintro ⟨⟨⟨x, t⟩, hc, ht⟩, h | h⟩
    · change t = 0 at h
      subst h
      exact ⟨Sum.inl ⟨x, (Z.mem_bottom x 0 (by norm_num)).mp hc⟩, rfl⟩
    · change t = 1 at h
      subst h
      exact ⟨Sum.inr ⟨x, (Z.mem_top x 1 (by norm_num)).mp hc⟩, rfl⟩

def boundaryHomeomorph [CompactSpace S] [T2Space S] : Z.bottom ⊕ Z.top ≃ₜ Z.boundary :=
  have : CompactSpace Z.bottom := isCompact_iff_compactSpace.mp Z.isClosed_bottom.isCompact
  have : CompactSpace Z.top := isCompact_iff_compactSpace.mp Z.isClosed_top.isCompact
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective Z.boundaryMap Z.bijective_boundaryMap) Z.continuous_boundaryMap

def collarCarrier : Set Z.total := {p | Z.level p ≤ 1 / 16 ∨ 15 / 16 ≤ Z.level p}

def collarLevel (a : Z.boundary) (s : unitInterval) : ℝ :=
  Z.level a.val + (1 - 2 * Z.level a.val) * (s / 16)

theorem collarLevel_bottom {a : Z.boundary} (h : Z.level a.val = 0) (s : unitInterval) :
    Z.collarLevel a s = s / 16 := by
  unfold collarLevel
  rw [h]
  ring

theorem collarLevel_top {a : Z.boundary} (h : Z.level a.val = 1) (s : unitInterval) :
    Z.collarLevel a s = 1 - s / 16 := by
  unfold collarLevel
  rw [h]
  ring

theorem collarLevel_cases (a : Z.boundary) (s : unitInterval) :
    Z.level a.val = 0 ∧ Z.collarLevel a s ∈ Icc (0 : ℝ) (1 / 16) ∨
      Z.level a.val = 1 ∧ Z.collarLevel a s ∈ Icc (15 / 16 : ℝ) 1 := by
  have h0 : (0 : ℝ) ≤ s := s.2.1
  have h1 : (s : ℝ) ≤ 1 := s.2.2
  rcases a.property with h | h
  · exact Or.inl ⟨h, by rw [collarLevel_bottom Z h]; exact ⟨by linarith, by linarith⟩⟩
  · exact Or.inr ⟨h, by rw [collarLevel_top Z h]; exact ⟨by linarith, by linarith⟩⟩

theorem collarLevel_mem (a : Z.boundary) (s : unitInterval) :
    (a.val.val.1, Z.collarLevel a s) ∈ Z.Total := by
  have ha : (a.val.val.1, Z.level a.val) ∈ Z.carrier := a.val.property.1
  rcases Z.collarLevel_cases a s with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [h] at ha
    exact ⟨(Z.mem_bottom _ _ (h'.2.trans (by norm_num))).mpr
      ((Z.mem_bottom _ 0 (by norm_num)).mp ha), mem_univ _, h'.1, h'.2.trans (by norm_num)⟩
  · rw [h] at ha
    exact ⟨(Z.mem_top _ _ (le_trans (by norm_num) h'.1)).mpr
      ((Z.mem_top _ 1 (by norm_num)).mp ha), mem_univ _, le_trans (by norm_num) h'.1, h'.2⟩

def collarPoint (p : Z.boundary × unitInterval) : Z.collarCarrier :=
  ⟨⟨(p.1.val.val.1, Z.collarLevel p.1 p.2), Z.collarLevel_mem p.1 p.2⟩,
    (Z.collarLevel_cases p.1 p.2).elim (fun h => Or.inl h.2.2) fun h => Or.inr h.2.1⟩

theorem continuous_collarPoint : Continuous Z.collarPoint := by
  have hl : Continuous fun p : Z.boundary × unitInterval => Z.level p.1.val :=
    Z.level.continuous.comp (continuous_subtype_val.comp continuous_fst)
  refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) _
  · exact continuous_fst.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_fst))
  · exact hl.add ((continuous_const.sub (continuous_const.mul hl)).mul
      ((continuous_subtype_val.comp continuous_snd).div_const _))

theorem bijective_collarPoint : Function.Bijective Z.collarPoint := by
  constructor
  · rintro ⟨a, s⟩ ⟨b, u⟩ h
    have h1 : a.val.val.1 = b.val.val.1 :=
      congrArg (fun p : Z.collarCarrier => p.val.val.1) h
    have h2 : Z.collarLevel a s = Z.collarLevel b u :=
      congrArg (fun p : Z.collarCarrier => p.val.val.2) h
    have key : Z.level a.val = Z.level b.val ∧ s = u := by
      rcases Z.collarLevel_cases a s with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
        rcases Z.collarLevel_cases b u with ⟨hb, hb'⟩ | ⟨hb, hb'⟩
      · rw [collarLevel_bottom Z ha, collarLevel_bottom Z hb] at h2
        exact ⟨ha.trans hb.symm, Subtype.ext (by linarith)⟩
      · linarith [ha'.2, hb'.1]
      · linarith [ha'.1, hb'.2]
      · rw [collarLevel_top Z ha, collarLevel_top Z hb] at h2
        exact ⟨ha.trans hb.symm, Subtype.ext (by linarith)⟩
    exact Prod.ext (Subtype.ext (Subtype.ext (Prod.ext h1 key.1))) key.2
  · rintro ⟨⟨⟨x, t⟩, hc, -, ht0, ht1⟩, h | h⟩
    · change t ≤ 1 / 16 at h
      have hx : x ∈ Z.bottom := (Z.mem_bottom x t (h.trans (by norm_num))).mp hc
      let a : Z.boundary := Z.boundaryMap (Sum.inl ⟨x, hx⟩)
      let s : unitInterval := ⟨16 * t, by linarith, by linarith⟩
      refine ⟨(a, s), Subtype.ext (Subtype.ext (Prod.ext rfl ?_))⟩
      change Z.collarLevel a s = t
      rw [collarLevel_bottom Z (show Z.level a.val = 0 from rfl)]
      change 16 * t / 16 = t
      ring
    · change 15 / 16 ≤ t at h
      have hx : x ∈ Z.top := (Z.mem_top x t (le_trans (by norm_num) h)).mp hc
      let a : Z.boundary := Z.boundaryMap (Sum.inr ⟨x, hx⟩)
      let s : unitInterval := ⟨16 * (1 - t), by linarith, by linarith⟩
      refine ⟨(a, s), Subtype.ext (Subtype.ext (Prod.ext rfl ?_))⟩
      change Z.collarLevel a s = t
      rw [collarLevel_top Z (show Z.level a.val = 1 from rfl)]
      change 1 - 16 * (1 - t) / 16 = t
      ring

def collar [CompactSpace S] [T2Space S] : ManifoldCollar Z.total Z.boundary where
  carrier := Z.collarCarrier
  closed_carrier := (isClosed_le Z.level.continuous continuous_const).union
    (isClosed_le continuous_const Z.level.continuous)
  chart :=
    have : CompactSpace Z.total := Z.compactSpace_total
    have : CompactSpace Z.boundary :=
      isCompact_iff_compactSpace.mp Z.isClosed_boundary.isCompact
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective Z.collarPoint Z.bijective_collarPoint) Z.continuous_collarPoint
  zero_apply a := by
    refine Subtype.ext (Prod.ext rfl ?_)
    change Z.collarLevel a 0 = Z.level a.val
    unfold collarLevel
    rw [Set.Icc.coe_zero, zero_div, mul_zero, add_zero]
  open_initial := by
    have e : (Subtype.val ∘ Z.collarPoint) '' {p : Z.boundary × unitInterval | (p.2 : ℝ) < 1} =
        {p : Z.total | Z.level p < 1 / 16 ∨ 15 / 16 < Z.level p} := by
      ext q
      constructor
      · rintro ⟨⟨a, s⟩, hs, rfl⟩
        change (s : ℝ) < 1 at hs
        change Z.collarLevel a s < 1 / 16 ∨ 15 / 16 < Z.collarLevel a s
        rcases a.property with h | h
        · rw [collarLevel_bottom Z h]
          exact Or.inl (by linarith)
        · rw [collarLevel_top Z h]
          exact Or.inr (by linarith)
      · intro hq
        have hmem : q ∈ Z.collarCarrier := hq.imp le_of_lt le_of_lt
        obtain ⟨⟨a, s⟩, h⟩ := Z.bijective_collarPoint.surjective ⟨q, hmem⟩
        have hv : Z.collarLevel a s = Z.level q :=
          congrArg (fun p : Z.collarCarrier => Z.level p.val) h
        refine ⟨(a, s), ?_, congrArg Subtype.val h⟩
        change (s : ℝ) < 1
        rcases Z.collarLevel_cases a s with ⟨ha, ha'⟩ | ⟨ha, ha'⟩
        · rcases hq with hq | hq
          · rw [← hv, collarLevel_bottom Z ha] at hq
            linarith
          · rw [← hv] at hq
            linarith [ha'.2]
        · rcases hq with hq | hq
          · rw [← hv] at hq
            linarith [ha'.1]
          · rw [← hv, collarLevel_top Z ha] at hq
            linarith
    change IsOpen ((Subtype.val ∘ Z.collarPoint) ''
      {p : Z.boundary × unitInterval | (p.2 : ℝ) < 1})
    rw [e]
    exact (isOpen_lt Z.level.continuous continuous_const).union
      (isOpen_lt continuous_const Z.level.continuous)

theorem nonempty_chartedSpace_compl_boundary {H : Type*} [TopologicalSpace H]
    (hcharts : ∀ p : Z.carrier, p.val.2 ∈ Ioo (0 : ℝ) 1 →
      ∃ e : OpenPartialHomeomorph Z.carrier H, p ∈ e.source) :
    Nonempty (ChartedSpace H (↥(Z.boundaryᶜ))) := by
  let ι : ↥(Z.boundaryᶜ) → Z.carrier := fun p => ⟨p.val.val, p.val.property.1⟩
  have hmem (p : ↥(Z.boundaryᶜ)) : p.val.val.2 ∈ Ioo (0 : ℝ) 1 := by
    have h := p.property
    have hi := p.val.property.2.2
    exact ⟨lt_of_le_of_ne hi.1 fun e => h (Or.inl e.symm),
      lt_of_le_of_ne hi.2 fun e => h (Or.inr e)⟩
  have hι : IsOpenEmbedding ι := by
    refine ⟨IsEmbedding.of_comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
      continuous_subtype_val
      (show IsEmbedding (fun p : ↥(Z.boundaryᶜ) => p.val.val) from
        IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal), ?_⟩
    have e : range ι = {p : Z.carrier | p.val.2 ∈ Ioo (0 : ℝ) 1} := by
      ext q
      constructor
      · rintro ⟨p, rfl⟩
        exact hmem p
      · intro hq
        refine ⟨⟨⟨q.val, q.property, mem_univ _, Ioo_subset_Icc_self hq⟩, fun h => ?_⟩, rfl⟩
        rcases h with h | h
        · exact hq.1.ne' h
        · exact hq.2.ne h
    rw [e]
    exact isOpen_Ioo.preimage (continuous_snd.comp continuous_subtype_val)
  have key (p : ↥(Z.boundaryᶜ)) : ∃ e : OpenPartialHomeomorph (↥(Z.boundaryᶜ)) H, p ∈ e.source := by
    obtain ⟨e, he⟩ := hcharts (ι p) (hmem p)
    have : Nonempty ↥(Z.boundaryᶜ) := ⟨p⟩
    refine ⟨(hι.toOpenPartialHomeomorph ι).trans e, ?_⟩
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨by simp, he⟩
  choose e he using key
  exact ⟨⟨range e, e, he, fun p => mem_range_self p⟩⟩

end CylinderZeroSet

end Novikov
