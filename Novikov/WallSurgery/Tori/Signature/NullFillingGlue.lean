module

public import Novikov.WallSurgery.Tori.Signature.NullFillingSpace

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace
open Novikov.LefschetzDuality
open scoped unitInterval NNReal

namespace Novikov.WallSurgery.Tori

namespace FoldData

variable (D : FoldData)

def core : Set D.X := {x | ∃ y ∈ range D.lower ∪ range D.upper, y ∈ connectedComponent x}

theorem connectedComponent_subset_core {x : D.X} (hx : x ∈ D.core) :
    connectedComponent x ⊆ D.core := fun z hz => by
  obtain ⟨y, hy, hyx⟩ := hx
  exact ⟨y, hy, connectedComponent_eq hz ▸ hyx⟩

theorem isOpen_core : IsOpen D.core :=
  isOpen_iff_mem_nhds.2 fun _ hx => Filter.mem_of_superset
    (isOpen_connectedComponent.mem_nhds mem_connectedComponent) (D.connectedComponent_subset_core hx)

theorem isClosed_core : IsClosed D.core := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => Filter.mem_of_superset
    (isOpen_connectedComponent.mem_nhds mem_connectedComponent) fun z hz hc => hx ?_)
  refine D.connectedComponent_subset_core hc ?_
  rw [← connectedComponent_eq hz]
  exact mem_connectedComponent

theorem lower_mem_core (v : D.V) : D.lower v ∈ D.core :=
  ⟨_, Or.inl ⟨v, rfl⟩, mem_connectedComponent⟩

theorem upper_mem_core (v : D.V') : D.upper v ∈ D.core :=
  ⟨_, Or.inr ⟨v, rfl⟩, mem_connectedComponent⟩

theorem box_mem_core (b : D.B) (s : ℝ≥0) (t : I) : D.box (b, s, t) ∈ D.core := by
  have hc : IsPreconnected (range fun p : ℝ≥0 × I => D.box (b, p)) :=
    isPreconnected_range (D.isOpenEmbedding_box.continuous.comp
      (continuous_const.prodMk continuous_id))
  refine ⟨D.lower (D.base b), Or.inl ⟨_, rfl⟩, ?_⟩
  refine hc.subset_connectedComponent ⟨(s, t), rfl⟩ ⟨(0, 0), ?_⟩
  change D.box (b, 0, 0) = _
  rw [D.box_zero, D.side_zero]

theorem side_mem_core (b : D.B) (t : I) : D.side (b, t) ∈ D.core :=
  D.box_zero b t ▸ D.box_mem_core b 0 t

abbrev Total := {x : D.X // x ∈ D.core}

instance : CompactSpace D.Total := isCompact_iff_compactSpace.1 D.isClosed_core.isCompact

def glueSetoid : Setoid D.Total where
  r x x' := x = x' ∨ ∃ b b' t, x.1 = D.side (b, t) ∧ x'.1 = D.side (b', t) ∧ D.seam b = D.seam b'
  iseqv := by
    refine ⟨fun x => Or.inl rfl, ?_, ?_⟩
    · rintro x x' (rfl | ⟨b, b', t, h, h', e⟩)
      exacts [Or.inl rfl, Or.inr ⟨b', b, t, h', h, e.symm⟩]
    · rintro x x' x'' (rfl | ⟨b, b', t, h, h', e⟩) h₂
      · exact h₂
      rcases h₂ with rfl | ⟨c, c', u, k, k', f⟩
      · exact Or.inr ⟨b, b', t, h, h', e⟩
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (D.injective_side (h'.symm.trans k))
      change b' = c at h₁
      change t = u at h₂
      subst h₁ h₂
      exact Or.inr ⟨b, c', t, h, k', e.trans f⟩

abbrev Glued := Quotient D.glueSetoid

theorem isClosed_glueSetoid : IsClosed {p : D.Total × D.Total | D.glueSetoid p.1 p.2} := by
  set K : Set (D.B × D.B × I) := {q | D.seam q.1 = D.seam q.2.1} with hK
  have hKc : IsCompact K := (isClosed_eq (D.continuous_seam.comp continuous_fst)
    (D.continuous_seam.comp (continuous_fst.comp continuous_snd))).isCompact
  have hf : Continuous fun q : D.B × D.B × I => (D.side (q.1, q.2.2), D.side (q.2.1, q.2.2)) :=
    (D.side.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).prodMk
      (D.side.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
        (continuous_snd.comp continuous_snd)))
  have e : {p : D.Total × D.Total | D.glueSetoid p.1 p.2} = {p | p.1 = p.2} ∪
      (fun p : D.Total × D.Total => (p.1.1, p.2.1)) ⁻¹'
        ((fun q : D.B × D.B × I => (D.side (q.1, q.2.2), D.side (q.2.1, q.2.2))) '' K) := by
    ext p
    constructor
    · rintro (h | ⟨b, b', t, h, h', e⟩)
      · exact Or.inl h
      · exact Or.inr ⟨(b, b', t), e, Prod.ext h.symm h'.symm⟩
    · rintro (h | ⟨⟨b, b', t⟩, e, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨b, b', t, (congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm, e⟩
  rw [e]
  exact (isClosed_eq continuous_fst continuous_snd).union ((hKc.image hf).isClosed.preimage
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)))

instance : T2Space D.Glued := CollarPinch.t2Space_quotient _ D.isClosed_glueSetoid

instance : SecondCountableTopology D.Glued :=
  CollarPinch.secondCountableTopology_quotient _ D.isClosed_glueSetoid

def proj : C(D.Total, D.Glued) := ⟨Quotient.mk D.glueSetoid, continuous_quotient_mk'⟩

theorem mk_eq_mk {x x' : D.Total} : D.proj x = D.proj x' ↔ D.glueSetoid x x' := Quotient.eq

theorem isQuotientMap_mk : IsQuotientMap D.proj := isQuotientMap_quotient_mk'

theorem mk_side {b b' : D.B} (t : I) (h : D.seam b = D.seam b') :
    D.proj ⟨D.side (b, t), D.side_mem_core b t⟩ = D.proj ⟨D.side (b', t), D.side_mem_core b' t⟩ :=
  D.mk_eq_mk.2 (Or.inr ⟨b, b', t, rfl, rfl, h⟩)

theorem eq_of_mk_eq {x x' : D.Total} (hx : x.1 ∉ range D.side) (h : D.proj x = D.proj x') :
    x = x' := by
  rcases D.mk_eq_mk.1 h with h | ⟨b, b', t, h, -, -⟩
  · exact h
  · exact absurd ⟨_, h.symm⟩ hx

theorem isOpenEmbedding_mk_free :
    IsOpenEmbedding fun x : {x : D.X // x ∈ D.core ∧ x ∉ range D.side} =>
      D.proj ⟨x.1, x.2.1⟩ := by
  refine .of_continuous_injective_isOpenMap
    (D.proj.continuous.comp (continuous_subtype_val.subtype_mk _))
    (fun x y h => Subtype.ext (congrArg (fun z : D.Total => z.1) (D.eq_of_mk_eq x.2.2 h)))
    fun U hU => ?_
  refine D.isQuotientMap_mk.isOpen_preimage.1 ?_
  have hs : IsClosed (range D.side) := (isCompact_range D.side.continuous).isClosed
  have hF : IsOpen {x : D.X | x ∈ D.core ∧ x ∉ range D.side} :=
    D.isOpen_core.inter hs.isOpen_compl
  have e : D.proj ⁻¹' ((fun x : {x : D.X // x ∈ D.core ∧ x ∉ range D.side} =>
      D.proj ⟨x.1, x.2.1⟩) '' U) = Subtype.val ⁻¹' (Subtype.val '' U) := by
    ext z
    constructor
    · rintro ⟨x, hx, h⟩
      exact ⟨x, hx, congrArg Subtype.val (D.eq_of_mk_eq x.2.2 h)⟩
    · rintro ⟨x, hx, h⟩
      exact ⟨x, hx, congrArg D.proj (Subtype.ext h)⟩
  rw [e]
  exact (hF.isOpenMap_subtype_val U hU).preimage continuous_subtype_val

def endSetoid : Setoid D.V' where
  r v v' := v = v' ∨ ∃ b b', v = D.base' b ∧ v' = D.base' b' ∧ D.seam b = D.seam b'
  iseqv := by
    refine ⟨fun x => Or.inl rfl, ?_, ?_⟩
    · rintro x x' (rfl | ⟨b, b', h, h', e⟩)
      exacts [Or.inl rfl, Or.inr ⟨b', b, h', h, e.symm⟩]
    · rintro x x' x'' (rfl | ⟨b, b', h, h', e⟩) h₂
      · exact h₂
      rcases h₂ with rfl | ⟨c, c', k, k', f⟩
      · exact Or.inr ⟨b, b', h, h', e⟩
      obtain rfl := D.injective_base' (h'.symm.trans k)
      exact Or.inr ⟨b, c', h, k', e.trans f⟩

abbrev Upper := Quotient D.endSetoid

theorem isClosed_endSetoid : IsClosed {p : D.V' × D.V' | D.endSetoid p.1 p.2} := by
  set K : Set (D.B × D.B) := {q | D.seam q.1 = D.seam q.2} with hK
  have hKc : IsCompact K := (isClosed_eq (D.continuous_seam.comp continuous_fst)
    (D.continuous_seam.comp continuous_snd)).isCompact
  have e : {p : D.V' × D.V' | D.endSetoid p.1 p.2} = {p | p.1 = p.2} ∪
      Prod.map D.base' D.base' '' K := by
    ext p
    constructor
    · rintro (h | ⟨b, b', h, h', e⟩)
      · exact Or.inl h
      · exact Or.inr ⟨(b, b'), e, Prod.ext h.symm h'.symm⟩
    · rintro (h | ⟨⟨b, b'⟩, e, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨b, b', (congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm, e⟩
  rw [e]
  exact (isClosed_eq continuous_fst continuous_snd).union
    (hKc.image (D.base'.continuous.prodMap D.base'.continuous)).isClosed

instance : T2Space D.Upper := CollarPinch.t2Space_quotient _ D.isClosed_endSetoid

instance : SecondCountableTopology D.Upper :=
  CollarPinch.secondCountableTopology_quotient _ D.isClosed_endSetoid

def mkUpper : C(D.V', D.Upper) := ⟨Quotient.mk D.endSetoid, continuous_quotient_mk'⟩

theorem mkUpper_eq_mkUpper {v v' : D.V'} : D.mkUpper v = D.mkUpper v' ↔ D.endSetoid v v' :=
  Quotient.eq

theorem isQuotientMap_mkUpper : IsQuotientMap D.mkUpper := isQuotientMap_quotient_mk'

theorem eq_of_mkUpper_eq {v v' : D.V'} (hv : v ∉ range D.base') (h : D.mkUpper v = D.mkUpper v') :
    v = v' := by
  rcases D.mkUpper_eq_mkUpper.1 h with h | ⟨b, -, h, -⟩
  · exact h
  · exact absurd ⟨b, h.symm⟩ hv

theorem isOpenEmbedding_mkUpper_free :
    IsOpenEmbedding fun v : {v : D.V' // v ∉ range D.base'} => D.mkUpper v.1 := by
  refine .of_continuous_injective_isOpenMap (D.mkUpper.continuous.comp continuous_subtype_val)
    (fun x y h => Subtype.ext (D.eq_of_mkUpper_eq x.2 h)) fun U hU => ?_
  refine D.isQuotientMap_mkUpper.isOpen_preimage.1 ?_
  have e : D.mkUpper ⁻¹' ((fun v : {v : D.V' // v ∉ range D.base'} => D.mkUpper v.1) '' U) =
      Subtype.val '' U := by
    ext z
    constructor
    · rintro ⟨v, hv, h⟩
      exact ⟨v, hv, D.eq_of_mkUpper_eq v.2 h⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, rfl⟩
  rw [e]
  have ho : IsOpen {v : D.V' | v ∉ range D.base'} :=
    (isCompact_range D.base'.continuous).isClosed.isOpen_compl
  exact ho.isOpenMap_subtype_val U hU

theorem isQuotientMap_glue : IsQuotientMap D.glue :=
  D.glue.continuous.isClosedMap.isQuotientMap D.glue.continuous D.surjective_glue

def lowerTotal (v : D.V) : D.Total := ⟨D.lower v, D.lower_mem_core v⟩

def upperTotal (v : D.V') : D.Total := ⟨D.upper v, D.upper_mem_core v⟩

theorem lower_base_eq (b : D.B) : D.lowerTotal (D.base b) = ⟨D.side (b, 0), D.side_mem_core b 0⟩ :=
  Subtype.ext (D.side_zero b).symm

theorem mk_lower_factors : FactorsThrough (fun v => D.proj (D.lowerTotal v)) D.glue := by
  intro v v' h
  rcases D.of_glue_eq v v' h with rfl | ⟨⟨b, rfl⟩, b', rfl⟩
  · rfl
  change D.proj (D.lowerTotal (D.base b)) = D.proj (D.lowerTotal (D.base b'))
  rw [D.lower_base_eq, D.lower_base_eq]
  exact D.mk_side 0 h

def lowerMap : C(D.W, D.Glued) :=
  IsQuotientMap.lift (f := D.glue) D.isQuotientMap_glue
    ⟨fun v => D.proj (D.lowerTotal v), D.proj.continuous.comp (D.lower.continuous.subtype_mk _)⟩
    D.mk_lower_factors

theorem lowerMap_glue (v : D.V) : D.lowerMap (D.glue v) = D.proj (D.lowerTotal v) :=
  DFunLike.congr_fun (IsQuotientMap.lift_comp (f := D.glue) D.isQuotientMap_glue
    ⟨fun v => D.proj (D.lowerTotal v), D.proj.continuous.comp (D.lower.continuous.subtype_mk _)⟩
    D.mk_lower_factors) v

def upperMap : C(D.Upper, D.Glued) :=
  ⟨Quotient.lift (fun v => D.proj (D.upperTotal v)) fun v v' h => by
    rcases h with rfl | ⟨b, b', rfl, rfl, e⟩
    · rfl
    have h (b : D.B) : D.upperTotal (D.base' b) = ⟨D.side (b, 1), D.side_mem_core b 1⟩ :=
      Subtype.ext (D.side_one b).symm
    rw [h, h]
    exact D.mk_side 1 e,
    (D.proj.continuous.comp (D.upper.continuous.subtype_mk _)).quotient_lift _⟩

theorem upperMap_mkUpper (v : D.V') : D.upperMap (D.mkUpper v) = D.proj (D.upperTotal v) := rfl

theorem injective_lowerMap : Injective D.lowerMap := by
  intro w w' h
  obtain ⟨v, rfl⟩ := D.surjective_glue w
  obtain ⟨v', rfl⟩ := D.surjective_glue w'
  rw [D.lowerMap_glue, D.lowerMap_glue] at h
  rcases D.mk_eq_mk.1 h with h | ⟨b, b', t, h, h', e⟩
  · rw [D.injective_lower (congrArg (fun z : D.Total => z.1) h)]
  change D.lower v = D.side (b, t) at h
  change D.lower v' = D.side (b', t) at h'
  have ht : t = 0 := D.of_side_mem_lower (b, t) ⟨v, h⟩
  subst ht
  rw [D.side_zero] at h h'
  rw [D.injective_lower h, D.injective_lower h']
  exact e

theorem injective_upperMap : Injective D.upperMap := by
  intro z z' h
  obtain ⟨v, rfl⟩ := D.isQuotientMap_mkUpper.surjective z
  obtain ⟨v', rfl⟩ := D.isQuotientMap_mkUpper.surjective z'
  rw [D.upperMap_mkUpper, D.upperMap_mkUpper] at h
  rcases D.mk_eq_mk.1 h with h | ⟨b, b', t, h, h', e⟩
  · rw [D.injective_upper (congrArg (fun z : D.Total => z.1) h)]
  change D.upper v = D.side (b, t) at h
  change D.upper v' = D.side (b', t) at h'
  have ht : t = 1 := D.of_side_mem_upper (b, t) ⟨v, h⟩
  subst ht
  rw [D.side_one] at h h'
  exact D.mkUpper_eq_mkUpper.2 (Or.inr ⟨b, b', D.injective_upper h, D.injective_upper h', e⟩)

theorem lowerMap_ne_upperMap (w : D.W) (z : D.Upper) : D.lowerMap w ≠ D.upperMap z := by
  obtain ⟨v, rfl⟩ := D.surjective_glue w
  obtain ⟨v', rfl⟩ := D.isQuotientMap_mkUpper.surjective z
  intro h
  rw [D.lowerMap_glue, D.upperMap_mkUpper] at h
  rcases D.mk_eq_mk.1 h with h | ⟨b, b', t, h, h', -⟩
  · exact Set.disjoint_left.1 D.disjoint ⟨v, rfl⟩
      ⟨v', (congrArg (fun z : D.Total => z.1) h).symm⟩
  have ht : t = 0 := D.of_side_mem_lower (b, t) ⟨v, h⟩
  have ht' : t = 1 := D.of_side_mem_upper (b', t) ⟨v', h'⟩
  exact zero_ne_one (ht.symm.trans ht')

def ends : Set D.Glued := range D.lowerMap ∪ range D.upperMap

def neck : Set D.W := range fun p : D.B × ℝ≥0 => D.glue (D.end₀ p)

def neckPoint (p : D.B × ℝ≥0) : D.neck := ⟨D.glue (D.end₀ p), mem_range_self p⟩

theorem surjective_neckPoint : Surjective D.neckPoint := by
  rintro ⟨_, p, rfl⟩
  exact ⟨p, rfl⟩

theorem glue_preimage_neck : D.glue ⁻¹' D.neck = range D.end₀ := by
  refine Subset.antisymm (fun v hv => ?_) ?_
  · obtain ⟨p, hp⟩ := hv
    rcases D.of_glue_eq _ _ hp with h | ⟨-, b, hb⟩
    · exact ⟨p, h⟩
    · exact ⟨(b, 0), (D.end₀_zero b).trans hb⟩
  · rintro _ ⟨p, rfl⟩
    exact mem_range_self p

theorem isOpen_neck : IsOpen D.neck :=
  D.isQuotientMap_glue.isOpen_preimage.1
    (D.glue_preimage_neck ▸ D.isOpenEmbedding_end₀.isOpen_range)

theorem isProperMap_neckPoint : IsProperMap D.neckPoint := by
  have : LocallyCompactSpace D.neck := D.isOpen_neck.locallyCompactSpace
  have hc : Continuous D.neckPoint :=
    (D.glue.continuous.comp D.isOpenEmbedding_end₀.continuous).subtype_mk _
  refine isProperMap_iff_isCompact_preimage.2 ⟨hc, fun K hK => ?_⟩
  set L : Set D.W := Subtype.val '' K with hL
  have hLc : IsCompact L := hK.image continuous_subtype_val
  have hsub : D.glue ⁻¹' L ⊆ range D.end₀ := by
    rw [← D.glue_preimage_neck]
    refine preimage_mono ?_
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have h := D.isOpenEmbedding_end₀.isInducing.isCompact_preimage'
    (hLc.isClosed.preimage D.glue.continuous).isCompact hsub
  have e : D.neckPoint ⁻¹' K = D.end₀ ⁻¹' (D.glue ⁻¹' L) := by
    ext p
    constructor
    · intro hp
      exact ⟨_, hp, rfl⟩
    · rintro ⟨x, hx, e⟩
      have : D.neckPoint p = x := Subtype.ext e.symm
      change D.neckPoint p ∈ K
      rw [this]
      exact hx
  rw [e]
  exact h

theorem neckPoint_eq {p q : D.B × ℝ≥0} (h : D.neckPoint p = D.neckPoint q) :
    p = q ∨ p.2 = 0 ∧ q.2 = 0 ∧ D.seam p.1 = D.seam q.1 := by
  have h' : D.glue (D.end₀ p) = D.glue (D.end₀ q) := congrArg Subtype.val h
  rcases D.of_glue_eq _ _ h' with e | ⟨⟨b, hb⟩, c, hc⟩
  · exact Or.inl (D.isOpenEmbedding_end₀.injective e)
  have hp : (b, (0 : ℝ≥0)) = p := D.isOpenEmbedding_end₀.injective ((D.end₀_zero b).trans hb)
  have hq : (c, (0 : ℝ≥0)) = q := D.isOpenEmbedding_end₀.injective ((D.end₀_zero c).trans hc)
  subst hp hq
  refine Or.inr ⟨rfl, rfl, ?_⟩
  rwa [D.end₀_zero, D.end₀_zero] at h'

def boxTotal (p : D.B × (ℝ≥0 × I)) : D.Total := ⟨D.box p, D.box_mem_core p.1 p.2.1 p.2.2⟩

theorem continuous_boxTotal : Continuous D.boxTotal :=
  D.isOpenEmbedding_box.continuous.subtype_mk _

theorem mk_box_zero {b c : D.B} (t : I) (h : D.seam b = D.seam c) :
    D.proj (D.boxTotal (b, 0, t)) = D.proj (D.boxTotal (c, 0, t)) := by
  have e (b : D.B) : D.boxTotal (b, 0, t) = ⟨D.side (b, t), D.side_mem_core b t⟩ :=
    Subtype.ext (D.box_zero b t)
  rw [e, e]
  exact D.mk_side t h

def tubeSource : D.B × ℝ≥0 × I → D.neck × I := fun p => (D.neckPoint (p.1, p.2.1), p.2.2)

theorem isQuotientMap_tubeSource : IsQuotientMap D.tubeSource := by
  let e : D.B × ℝ≥0 × I ≃ₜ (D.B × ℝ≥0) × I := (Homeomorph.prodAssoc _ _ _).symm
  have h : IsProperMap (Prod.map D.neckPoint (id : I → I)) :=
    D.isProperMap_neckPoint.prodMap isProperMap_id
  have hs : Surjective (Prod.map D.neckPoint (id : I → I)) :=
    D.surjective_neckPoint.prodMap surjective_id
  exact (h.isClosedMap.isQuotientMap h.continuous hs).comp e.isQuotientMap

theorem mk_box_factors : FactorsThrough (fun p => D.proj (D.boxTotal p)) D.tubeSource := by
  rintro ⟨b, s, t⟩ ⟨c, u, v⟩ h
  obtain ⟨h₁, h₂ : t = v⟩ := Prod.ext_iff.1 h
  subst h₂
  rcases D.neckPoint_eq h₁ with e | ⟨hs, hu, e⟩
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    rfl
  · change s = 0 at hs
    change u = 0 at hu
    subst hs hu
    exact D.mk_box_zero t e

def tube : C(D.neck × I, D.Glued) :=
  IsQuotientMap.lift (f := ⟨D.tubeSource, D.isQuotientMap_tubeSource.continuous⟩)
    D.isQuotientMap_tubeSource
    ⟨fun p => D.proj (D.boxTotal p), D.proj.continuous.comp D.continuous_boxTotal⟩ D.mk_box_factors

theorem tube_apply (b : D.B) (s : ℝ≥0) (t : I) :
    D.tube (D.neckPoint (b, s), t) = D.proj (D.boxTotal (b, s, t)) :=
  DFunLike.congr_fun (IsQuotientMap.lift_comp
    (f := ⟨D.tubeSource, D.isQuotientMap_tubeSource.continuous⟩) D.isQuotientMap_tubeSource
    ⟨fun p => D.proj (D.boxTotal p), D.proj.continuous.comp D.continuous_boxTotal⟩
    D.mk_box_factors) (b, s, t)

theorem eq_of_mk_box_eq {p q : D.B × ℝ≥0 × I} (h : D.proj (D.boxTotal p) = D.proj (D.boxTotal q)) :
    D.tubeSource p = D.tubeSource q := by
  rcases D.mk_eq_mk.1 h with h | ⟨b, c, t, h, h', e⟩
  · rw [D.isOpenEmbedding_box.injective (congrArg (fun z : D.Total => z.1) h)]
  have hp : p = (b, 0, t) := D.isOpenEmbedding_box.injective (h.trans (D.box_zero b t).symm)
  have hq : q = (c, 0, t) := D.isOpenEmbedding_box.injective (h'.trans (D.box_zero c t).symm)
  subst hp hq
  refine Prod.ext (Subtype.ext ?_) rfl
  change D.glue (D.end₀ (b, 0)) = D.glue (D.end₀ (c, 0))
  rw [D.end₀_zero, D.end₀_zero]
  exact e

theorem isOpenEmbedding_tube : IsOpenEmbedding D.tube := by
  have hs := D.isQuotientMap_tubeSource.surjective
  refine .of_continuous_injective_isOpenMap D.tube.continuous (fun x y h => ?_) fun U hU => ?_
  · obtain ⟨⟨b, s, t⟩, rfl⟩ := hs x
    obtain ⟨⟨c, u, v⟩, rfl⟩ := hs y
    change D.tube (D.neckPoint (b, s), t) = D.tube (D.neckPoint (c, u), v) at h
    rw [D.tube_apply, D.tube_apply] at h
    exact D.eq_of_mk_box_eq h
  refine D.isQuotientMap_mk.isOpen_preimage.1 ?_
  have e : D.proj ⁻¹' (D.tube '' U) =
      Subtype.val ⁻¹' (D.box '' (D.tubeSource ⁻¹' U)) := by
    ext z
    constructor
    · rintro ⟨x, hx, h⟩
      obtain ⟨⟨b, s, t⟩, rfl⟩ := hs x
      change D.tube (D.neckPoint (b, s), t) = D.proj z at h
      rw [D.tube_apply] at h
      rcases D.mk_eq_mk.1 h with h | ⟨c, d, u, h₁, h₂, e⟩
      · exact ⟨_, hx, congrArg (fun z : D.Total => z.1) h⟩
      have hp : (b, s, t) = (c, 0, u) :=
        D.isOpenEmbedding_box.injective (h₁.trans (D.box_zero c u).symm)
      refine ⟨(d, 0, u), ?_, (D.box_zero d u).trans h₂.symm⟩
      have e' : D.tubeSource (d, 0, u) = D.tubeSource (b, s, t) := by
        rw [hp]
        refine Prod.ext (Subtype.ext ?_) rfl
        change D.glue (D.end₀ (d, 0)) = D.glue (D.end₀ (c, 0))
        rw [D.end₀_zero, D.end₀_zero]
        exact e.symm
      change D.tubeSource (d, 0, u) ∈ U
      rw [e']
      exact hx
    · rintro ⟨⟨b, s, t⟩, hp, h⟩
      refine ⟨_, hp, ?_⟩
      change D.tube (D.neckPoint (b, s), t) = D.proj z
      rw [D.tube_apply]
      exact congrArg D.proj (Subtype.ext h)
  rw [e]
  exact (D.isOpenEmbedding_box.isOpenMap _
    (hU.preimage D.isQuotientMap_tubeSource.continuous)).preimage continuous_subtype_val

theorem tube_zero (w : D.neck) : D.tube (w, 0) = D.lowerMap w.1 := by
  obtain ⟨⟨b, s⟩, rfl⟩ := D.surjective_neckPoint w
  rw [D.tube_apply]
  change _ = D.lowerMap (D.glue (D.end₀ (b, s)))
  rw [D.lowerMap_glue]
  exact congrArg D.proj (Subtype.ext (D.box_lower b s))

theorem tube_one (b : D.B) (s : ℝ≥0) :
    D.tube (D.neckPoint (b, s), 1) = D.upperMap (D.mkUpper (D.end₁ (b, s))) := by
  rw [D.tube_apply, D.upperMap_mkUpper]
  exact congrArg D.proj (Subtype.ext (D.box_upper b s))

theorem exists_neckUpper :
    ∃ ψ : C(D.neck, D.Upper), IsOpenEmbedding ψ ∧ (∀ w, D.upperMap (ψ w) = D.tube (w, 1)) ∧
      ∀ b s, ψ (D.neckPoint (b, s)) = D.mkUpper (D.end₁ (b, s)) := by
  have hup : IsClosedEmbedding D.upperMap :=
    D.upperMap.continuous.isClosedEmbedding D.injective_upperMap
  have h (w : D.neck) : ∃ z, D.upperMap z = D.tube (w, 1) := by
    obtain ⟨⟨b, s⟩, rfl⟩ := D.surjective_neckPoint w
    exact ⟨_, (D.tube_one b s).symm⟩
  choose ψ hψ using h
  have hc : Continuous ψ := by
    refine hup.isInducing.continuous_iff.2 ?_
    exact (D.tube.continuous.comp (continuous_id.prodMk continuous_const)).congr fun w => (hψ w).symm
  refine ⟨⟨ψ, hc⟩, .of_continuous_injective_isOpenMap hc (fun a b e => ?_) fun U hU => ?_, hψ,
    fun b s => D.injective_upperMap ((hψ _).trans (D.tube_one b s))⟩
  · exact (Prod.ext_iff.1 (D.isOpenEmbedding_tube.injective
      ((hψ a).symm.trans ((congrArg D.upperMap e).trans (hψ b))))).1
  have e : ψ '' U = D.upperMap ⁻¹' (D.tube '' (U ×ˢ univ)) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(w, 1), ⟨hw, mem_univ _⟩, (hψ w).symm⟩
    · rintro ⟨⟨w, t⟩, ⟨hw, -⟩, h⟩
      refine ⟨w, hw, D.injective_upperMap ((hψ w).trans ?_)⟩
      obtain ⟨v, rfl⟩ := D.isQuotientMap_mkUpper.surjective z
      obtain ⟨⟨b, s⟩, rfl⟩ := D.surjective_neckPoint w
      rw [D.upperMap_mkUpper, D.tube_apply] at h
      have ht : t = 1 := by
        rcases D.mk_eq_mk.1 h with h' | ⟨c, d, u, h₁, h₂, -⟩
        · have hb : D.box (b, s, t) = D.upper v := congrArg (fun z : D.Total => z.1) h'
          have hm : D.box (b, s, t) ∈ D.bdry := hb ▸ D.upper_mem_bdry v
          rcases (D.box_mem_bdry_iff b s t).1 hm with rfl | rfl | rfl
          · rw [D.box_zero] at hb
            exact D.of_side_mem_upper (b, t) ⟨v, hb.symm⟩
          · rw [D.box_lower] at hb
            exact (Set.disjoint_left.1 D.disjoint ⟨_, hb⟩ ⟨v, rfl⟩).elim
          · rfl
        · have hu : u = 1 := D.of_side_mem_upper (d, u) ⟨v, h₂⟩
          exact (Prod.ext_iff.1 (Prod.ext_iff.1 (D.isOpenEmbedding_box.injective
            (h₁.trans (D.box_zero c u).symm))).2).2.trans hu
      rw [D.tube_apply]
      rw [ht] at h
      exact h
  change IsOpen (ψ '' U)
  rw [e]
  exact (D.isOpenEmbedding_tube.isOpenMap _ (hU.prod isOpen_univ)).preimage D.upperMap.continuous

end FoldData

end Novikov.WallSurgery.Tori
