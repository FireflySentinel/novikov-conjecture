module

public import Novikov.WallSurgery.Tori.Signature.NullFillingGlue
public import Novikov.LefschetzDuality.Connelly

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace
open Novikov.LefschetzDuality
open scoped unitInterval NNReal

namespace Novikov.WallSurgery.Tori

def halfTime (r : ℝ≥0) : I :=
  ⟨(halfLineCollar r).1 / 2, div_nonneg (halfLineCollar r).1.2.1 zero_le_two,
    (div_le_one two_pos).2 ((halfLineCollar r).1.2.2.trans one_le_two)⟩

theorem continuous_halfTime : Continuous halfTime :=
  Continuous.subtype_mk ((continuous_subtype_val.comp (continuous_subtype_val.comp
    halfLineCollar.continuous)).div_const 2) _

theorem halfTime_zero : halfTime 0 = 0 := by
  refine Subtype.ext ?_
  change ((0 : ℝ≥0) : ℝ) / (1 + ((0 : ℝ≥0) : ℝ)) / 2 = 0
  rw [NNReal.coe_zero, zero_div, zero_div]

theorem halfTime_lt (r : ℝ≥0) : (halfTime r : ℝ) < 1 / 2 := by
  have h : ((halfLineCollar r).1 : ℝ) < 1 := (halfLineCollar r).2
  change ((halfLineCollar r).1 : ℝ) / 2 < 1 / 2
  linarith

theorem injective_halfTime : Injective halfTime := fun a b h => by
  have e : ((halfLineCollar a).1 : ℝ) / 2 = (halfLineCollar b).1 / 2 := congrArg Subtype.val h
  exact halfLineCollar.injective (Subtype.ext (Subtype.ext (by linarith)))

theorem isOpenEmbedding_halfTime : IsOpenEmbedding halfTime := by
  refine .of_continuous_injective_isOpenMap continuous_halfTime injective_halfTime fun U hU => ?_
  have hV : IsOpen (Subtype.val '' (halfLineCollar '' U) : Set I) :=
    (isOpen_lt continuous_subtype_val continuous_const).isOpenMap_subtype_val _
      (halfLineCollar.isOpenMap U hU)
  obtain ⟨O, hO, e⟩ := isOpen_induced_iff.1 hV
  have key : halfTime '' U = (fun t : I => 2 * (t : ℝ)) ⁻¹' O ∩ {t : I | (t : ℝ) < 1 / 2} := by
    ext t
    constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨?_, halfTime_lt r⟩
      have h : (halfLineCollar r).1 ∈ Subtype.val ⁻¹' O := by
        rw [e]
        exact ⟨halfLineCollar r, mem_image_of_mem _ hr, rfl⟩
      change 2 * (((halfLineCollar r).1 : ℝ) / 2) ∈ O
      rwa [mul_div_cancel₀ _ (two_ne_zero' ℝ)]
    · rintro ⟨hO', ht⟩
      change (t : ℝ) < 1 / 2 at ht
      have h2 : 2 * (t : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [t.2.1], by linarith⟩
      have h : (⟨2 * (t : ℝ), h2⟩ : I) ∈ Subtype.val ⁻¹' O := hO'
      rw [e] at h
      obtain ⟨_, ⟨r, hr, rfl⟩, h⟩ := h
      refine ⟨r, hr, Subtype.ext ?_⟩
      change ((halfLineCollar r).1 : ℝ) / 2 = t
      rw [h]
      exact mul_div_cancel_left₀ _ two_ne_zero
  rw [key]
  exact (hO.preimage (continuous_const.mul continuous_subtype_val)).inter
    (isOpen_lt continuous_subtype_val continuous_const)

def flipTime (r : ℝ≥0) : I := unitInterval.symm (halfTime r)

theorem isOpenEmbedding_flipTime : IsOpenEmbedding flipTime :=
  unitInterval.symmHomeomorph.isOpenEmbedding.comp isOpenEmbedding_halfTime

namespace FoldData

variable (D : FoldData)

theorem exists_localCollar {G P : Type} [TopologicalSpace G] [T2Space G] [TopologicalSpace P]
    [T2Space P] [LocallyCompactSpace P] (A : Set G) (T : P × ℝ≥0 → G) (hT : IsOpenEmbedding T)
    (hA : ∀ p r, T (p, r) ∈ A ↔ r = 0) (p₀ : P) (a : A) (ha : a.1 = T (p₀, 0)) :
    ∃ (U K : Set A), IsOpen U ∧ a ∈ U ∧ U ⊆ K ∧ IsCompact K ∧
      ∃ κ : C(K × I, G), Injective κ ∧ (∀ z : K, κ (z, 0) = z.1.1) ∧
        (∀ z : K × I, κ z ∈ A ↔ z.2 = 0) ∧
        IsOpen (κ '' {z | z.1.1 ∈ U ∧ (z.2 : ℝ) < 1}) ∧ range κ ⊆ univ := by
  obtain ⟨K₀, hK₀, hp₀⟩ := exists_compact_mem_nhds p₀
  have hmem (p : P) : T (p, 0) ∈ A := (hA p 0).2 rfl
  let e : P → A := fun p => ⟨T (p, 0), hmem p⟩
  have hec : Continuous e := (hT.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  have hei : Injective e := fun p q h =>
    (Prod.ext_iff.1 (hT.injective (congrArg Subtype.val h))).1
  set W : Set P := interior K₀ with hW
  refine ⟨e '' W, e '' K₀, ?_, ?_, image_mono interior_subset, hK₀.image hec, ?_⟩
  · have h : IsOpen (T '' (W ×ˢ univ)) := hT.isOpenMap _ (isOpen_interior.prod isOpen_univ)
    have e' : e '' W = Subtype.val ⁻¹' (T '' (W ×ˢ univ)) := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(p, 0), ⟨hp, mem_univ _⟩, rfl⟩
      · rintro ⟨⟨p, r⟩, ⟨hp, -⟩, h⟩
        have hr : r = 0 := (hA p r).1 (h ▸ x.2)
        subst hr
        exact ⟨p, hp, Subtype.ext h⟩
    rw [e']
    exact h.preimage continuous_subtype_val
  · exact ⟨p₀, mem_interior_iff_mem_nhds.2 hp₀, Subtype.ext ha.symm⟩
  have : CompactSpace K₀ := isCompact_iff_compactSpace.1 hK₀
  let f : K₀ → e '' K₀ := fun p => ⟨e p.1, mem_image_of_mem e p.2⟩
  have hf : Bijective f := by
    refine ⟨fun p q h => Subtype.ext (hei (congrArg Subtype.val h)), ?_⟩
    rintro ⟨_, p, hp, rfl⟩
    exact ⟨⟨p, hp⟩, rfl⟩
  let φ : K₀ ≃ₜ e '' K₀ := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    ((hec.comp continuous_subtype_val).subtype_mk _)
  have hφ (z : e '' K₀) : T ((φ.symm z).1, 0) = z.1.1 :=
    congrArg (fun w : e '' K₀ => w.1.1) (φ.apply_symm_apply z)
  have hsymm (p : P) (hp : p ∈ K₀) (z : e '' K₀) (h : z.1 = e p) : (φ.symm z).1 = p := by
    have e' : φ.symm z = ⟨p, hp⟩ := φ.symm_apply_eq.2 (Subtype.ext h)
    rw [e']
  let τ : I → ℝ≥0 := fun t => ⟨t, t.2.1⟩
  have hτc : Continuous τ := continuous_subtype_val.subtype_mk _
  refine ⟨⟨fun z => T ((φ.symm z.1).1, τ z.2), hT.continuous.comp
    ((continuous_subtype_val.comp (φ.symm.continuous.comp continuous_fst)).prodMk
      (hτc.comp continuous_snd))⟩, fun a b h => ?_, fun z => ?_, fun z => ?_, ?_, subset_univ _⟩
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hT.injective h)
    refine Prod.ext (φ.symm.injective (Subtype.ext h₁)) (Subtype.ext ?_)
    exact congrArg NNReal.toReal h₂
  · exact hφ z
  · change T ((φ.symm z.1).1, τ z.2) ∈ A ↔ z.2 = 0
    rw [hA]
    exact ⟨fun h => Subtype.ext (congrArg NNReal.toReal h), fun h => by
      rw [h]
      rfl⟩
  · have e' : (fun z : (e '' K₀) × I => T ((φ.symm z.1).1, τ z.2)) ''
        {z | z.1.1 ∈ e '' W ∧ (z.2 : ℝ) < 1} = T '' (W ×ˢ Iio 1) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨z, t⟩, ⟨⟨p, hp, h⟩, ht⟩, rfl⟩
        have h' := hsymm p (interior_subset hp) z h.symm
        refine ⟨((φ.symm z).1, τ t), ⟨h' ▸ hp, ?_⟩, rfl⟩
        change (τ t : ℝ≥0) < 1
        exact_mod_cast ht
      · rintro _ ⟨⟨p, r⟩, ⟨hp, hr⟩, rfl⟩
        change r < 1 at hr
        have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
        refine ⟨(⟨e p, mem_image_of_mem e (interior_subset hp)⟩, ⟨r, r.coe_nonneg, hr1.le⟩),
          ⟨mem_image_of_mem e hp, hr1⟩, ?_⟩
        change T ((φ.symm ⟨e p, _⟩).1, _) = T (p, r)
        rw [hsymm p (interior_subset hp) _ rfl]
        rfl
    exact e' ▸ hT.isOpenMap _ (isOpen_interior.prod isOpen_Iio)

abbrev Lower := {v : D.V // v ∉ range D.base}

abbrev Higher := {v : D.V' // v ∉ range D.base'}

instance : LocallyCompactSpace D.Lower :=
  (isCompact_range D.base.continuous).isClosed.isOpen_compl.locallyCompactSpace

instance : LocallyCompactSpace D.Higher :=
  (isCompact_range D.base'.continuous).isClosed.isOpen_compl.locallyCompactSpace

instance : LocallyCompactSpace D.neck := D.isOpen_neck.locallyCompactSpace

def lowerRim (v : D.Lower) : D.bdry := ⟨D.lower v.1, D.lower_mem_bdry v.1⟩

def higherRim (v : D.Higher) : D.bdry := ⟨D.upper v.1, D.upper_mem_bdry v.1⟩

theorem lower_image_eq (U : Set D.V) (hU : U ⊆ (range D.base)ᶜ) :
    D.lower '' U = D.bdry ∩ (range D.side ∪ range D.upper ∪ D.lower '' Uᶜ)ᶜ := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨D.lower_mem_bdry v, ?_⟩
    rintro ((⟨⟨b, t⟩, h⟩ | ⟨v', h⟩) | ⟨w, hw, h⟩)
    · have ht := D.of_side_mem_lower (b, t) ⟨v, h.symm⟩
      change t = 0 at ht
      subst ht
      rw [D.side_zero] at h
      exact hU hv ⟨b, D.injective_lower h⟩
    · exact Set.disjoint_left.1 D.disjoint ⟨v, rfl⟩ ⟨v', h⟩
    · exact hw (D.injective_lower h ▸ hv)
  · rintro x ⟨(⟨v, rfl⟩ | hs) | hu, h⟩
    · exact ⟨v, by_contra fun c => h (Or.inr ⟨v, c, rfl⟩), rfl⟩
    · exact absurd (Or.inl (Or.inl hs)) h
    · exact absurd (Or.inl (Or.inr hu)) h

theorem upper_image_eq (U : Set D.V') (hU : U ⊆ (range D.base')ᶜ) :
    D.upper '' U = D.bdry ∩ (range D.side ∪ range D.lower ∪ D.upper '' Uᶜ)ᶜ := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨D.upper_mem_bdry v, ?_⟩
    rintro ((⟨⟨b, t⟩, h⟩ | ⟨v', h⟩) | ⟨w, hw, h⟩)
    · have ht := D.of_side_mem_upper (b, t) ⟨v, h.symm⟩
      change t = 1 at ht
      subst ht
      rw [D.side_one] at h
      exact hU hv ⟨b, D.injective_upper h⟩
    · exact Set.disjoint_left.1 D.disjoint ⟨v', h⟩ ⟨v, rfl⟩
    · exact hw (D.injective_upper h ▸ hv)
  · rintro x ⟨(hl | hs) | ⟨v, rfl⟩, h⟩
    · exact absurd (Or.inl (Or.inr hl)) h
    · exact absurd (Or.inl (Or.inl hs)) h
    · exact ⟨v, by_contra fun c => h (Or.inr ⟨v, c, rfl⟩), rfl⟩

theorem isOpenEmbedding_lowerRim : IsOpenEmbedding D.lowerRim := by
  refine .of_continuous_injective_isOpenMap
    ((D.lower.continuous.comp continuous_subtype_val).subtype_mk _)
    (fun a b h => Subtype.ext (D.injective_lower (congrArg Subtype.val h))) fun U hU => ?_
  have hU' : IsOpen (Subtype.val '' U : Set D.V) :=
    (isCompact_range D.base.continuous).isClosed.isOpen_compl.isOpenMap_subtype_val U hU
  have hc : IsClosed (range D.side ∪ range D.upper ∪ D.lower '' (Subtype.val '' U)ᶜ) :=
    ((isCompact_range D.side.continuous).isClosed.union
      (isCompact_range D.upper.continuous).isClosed).union
      (D.lower.continuous.isClosedMap _ hU'.isClosed_compl)
  have e : D.lowerRim '' U = Subtype.val ⁻¹'
      (range D.side ∪ range D.upper ∪ D.lower '' (Subtype.val '' U)ᶜ)ᶜ := by
    have key := D.lower_image_eq (Subtype.val '' U) (by
      rintro _ ⟨v, -, rfl⟩
      exact v.2)
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (key.le ⟨v.1, mem_image_of_mem _ hv, rfl⟩).2
    · intro hx
      obtain ⟨_, ⟨v, hv, rfl⟩, h⟩ := key.ge ⟨x.2, hx⟩
      exact ⟨v, hv, Subtype.ext h⟩
  rw [e]
  exact hc.isOpen_compl.preimage continuous_subtype_val

theorem isOpenEmbedding_higherRim : IsOpenEmbedding D.higherRim := by
  refine .of_continuous_injective_isOpenMap
    ((D.upper.continuous.comp continuous_subtype_val).subtype_mk _)
    (fun a b h => Subtype.ext (D.injective_upper (congrArg Subtype.val h))) fun U hU => ?_
  have hU' : IsOpen (Subtype.val '' U : Set D.V') :=
    (isCompact_range D.base'.continuous).isClosed.isOpen_compl.isOpenMap_subtype_val U hU
  have hc : IsClosed (range D.side ∪ range D.lower ∪ D.upper '' (Subtype.val '' U)ᶜ) :=
    ((isCompact_range D.side.continuous).isClosed.union
      (isCompact_range D.lower.continuous).isClosed).union
      (D.upper.continuous.isClosedMap _ hU'.isClosed_compl)
  have e : D.higherRim '' U = Subtype.val ⁻¹'
      (range D.side ∪ range D.lower ∪ D.upper '' (Subtype.val '' U)ᶜ)ᶜ := by
    have key := D.upper_image_eq (Subtype.val '' U) (by
      rintro _ ⟨v, -, rfl⟩
      exact v.2)
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (key.le ⟨v.1, mem_image_of_mem _ hv, rfl⟩).2
    · intro hx
      obtain ⟨_, ⟨v, hv, rfl⟩, h⟩ := key.ge ⟨x.2, hx⟩
      exact ⟨v, hv, Subtype.ext h⟩
  rw [e]
  exact hc.isOpen_compl.preimage continuous_subtype_val

theorem coll_zero (a : D.bdry) : D.collar.map (a, (halfLineCollar 0).1) = a := by
  have h : (halfLineCollar 0).1 = 0 := by
    refine Subtype.ext ?_
    change ((0 : ℝ≥0) : ℝ) / (1 + ((0 : ℝ≥0) : ℝ)) = 0
    rw [NNReal.coe_zero, zero_div]
  rw [h]
  exact D.collar.zero a

theorem coll_mem_bdry_iff (a : D.bdry) (r : ℝ≥0) :
    D.collar.map (a, (halfLineCollar r).1) ∈ D.bdry ↔ r = 0 := by
  refine (D.collar.mem_iff _).trans ⟨fun h => ?_, fun h => ?_⟩
  · have e : (r : ℝ) / (1 + r) = 0 := congrArg (fun u : I => (u : ℝ)) h
    have hp : (0 : ℝ) < 1 + r := add_pos_of_pos_of_nonneg one_pos r.coe_nonneg
    exact NNReal.coe_eq_zero.1 ((div_eq_zero_iff.1 e).resolve_right hp.ne')
  · subst h
    refine Subtype.ext ?_
    change ((0 : ℝ≥0) : ℝ) / (1 + ((0 : ℝ≥0) : ℝ)) = 0
    rw [NNReal.coe_zero, zero_div]

theorem isOpenEmbedding_coll {P : Type} [TopologicalSpace P] {f : P → D.bdry}
    (hf : IsOpenEmbedding f) :
    IsOpenEmbedding fun x : P × ℝ≥0 => D.collar.map (f x.1, (halfLineCollar x.2).1) :=
  isOpenEmbedding_collar D.collar.closedEmbedding D.collar.open_initial hf

theorem coll_mem_core {f : D.bdry} (hf : f.1 ∈ D.core) (t : I) : D.collar.map (f, t) ∈ D.core := by
  have hc : IsPreconnected (range fun t : I => D.collar.map (f, t)) :=
    isPreconnected_range (D.collar.closedEmbedding.continuous.comp
      (continuous_const.prodMk continuous_id))
  refine D.connectedComponent_subset_core hf (hc.subset_connectedComponent ⟨0, ?_⟩ ⟨t, rfl⟩)
  exact D.collar.zero f

theorem collar_notMem_side (a : D.bdry) (ha : a.1 ∉ range D.side) (r : ℝ≥0) :
    D.collar.map (a, (halfLineCollar r).1) ∉ range D.side := by
  intro h
  obtain ⟨p, hp⟩ := h
  have hr : r = 0 := (D.coll_mem_bdry_iff a r).1 (hp ▸ D.side_mem_bdry p)
  subst hr
  rw [D.coll_zero] at hp
  exact ha ⟨p, hp⟩

theorem lower_notMem_side (v : D.Lower) : D.lower v.1 ∉ range D.side := by
  rintro ⟨⟨b, t⟩, h⟩
  have ht := D.of_side_mem_lower (b, t) ⟨v.1, h.symm⟩
  change t = 0 at ht
  subst ht
  rw [D.side_zero] at h
  exact v.2 ⟨b, D.injective_lower h⟩

theorem upper_notMem_side (v : D.Higher) : D.upper v.1 ∉ range D.side := by
  rintro ⟨⟨b, t⟩, h⟩
  have ht := D.of_side_mem_upper (b, t) ⟨v.1, h.symm⟩
  change t = 1 at ht
  subst ht
  rw [D.side_one] at h
  exact v.2 ⟨b, D.injective_upper h⟩

def lowerTube (p : D.Lower × ℝ≥0) : D.Glued :=
  D.proj ⟨D.collar.map (D.lowerRim p.1, (halfLineCollar p.2).1),
    D.coll_mem_core (D.lower_mem_core p.1.1) _⟩

def higherTube (p : D.Higher × ℝ≥0) : D.Glued :=
  D.proj ⟨D.collar.map (D.higherRim p.1, (halfLineCollar p.2).1),
    D.coll_mem_core (D.upper_mem_core p.1.1) _⟩

theorem isOpenEmbedding_freeCollar {P : Type} [TopologicalSpace P] {f : P → D.bdry}
    (hf : IsOpenEmbedding f) (hc : ∀ p, (f p).1 ∈ D.core) (hs : ∀ p, (f p).1 ∉ range D.side) :
    IsOpenEmbedding fun x : P × ℝ≥0 =>
      D.proj ⟨D.collar.map (f x.1, (halfLineCollar x.2).1), D.coll_mem_core (hc x.1) _⟩ := by
  set F : Set D.X := {x | x ∈ D.core ∧ x ∉ range D.side} with hF
  have hFo : IsOpen F :=
    D.isOpen_core.inter (isCompact_range D.side.continuous).isClosed.isOpen_compl
  let g : P × ℝ≥0 → F := fun x => ⟨D.collar.map (f x.1, (halfLineCollar x.2).1),
    D.coll_mem_core (hc x.1) _, D.collar_notMem_side _ (hs x.1) _⟩
  have hg : IsOpenEmbedding g := by
    have h := D.isOpenEmbedding_coll hf
    refine .of_continuous_injective_isOpenMap (h.continuous.subtype_mk _)
      (fun a b e => h.injective (congrArg Subtype.val e)) fun U hU => ?_
    have e : g '' U = Subtype.val ⁻¹'
        ((fun x : P × ℝ≥0 => D.collar.map (f x.1, (halfLineCollar x.2).1)) '' U) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, h⟩
        exact ⟨x, hx, Subtype.ext h⟩
    rw [e]
    exact (h.isOpenMap U hU).preimage continuous_subtype_val
  exact D.isOpenEmbedding_mk_free.comp hg

theorem isOpenEmbedding_lowerTube : IsOpenEmbedding D.lowerTube :=
  D.isOpenEmbedding_freeCollar D.isOpenEmbedding_lowerRim (fun p => D.lower_mem_core p.1)
    D.lower_notMem_side

theorem isOpenEmbedding_higherTube : IsOpenEmbedding D.higherTube :=
  D.isOpenEmbedding_freeCollar D.isOpenEmbedding_higherRim (fun p => D.upper_mem_core p.1)
    D.upper_notMem_side

theorem notMem_ends {x : D.Total} (hx : x.1 ∉ D.bdry) : D.proj x ∉ D.ends := by
  have hs : x.1 ∉ range D.side := fun ⟨p, hp⟩ => hx (hp ▸ D.side_mem_bdry p)
  rintro (⟨w, h⟩ | ⟨z, h⟩)
  · obtain ⟨v, rfl⟩ := D.surjective_glue w
    rw [D.lowerMap_glue] at h
    exact hx (D.eq_of_mk_eq hs h.symm ▸ D.lower_mem_bdry v)
  · obtain ⟨v, rfl⟩ := D.isQuotientMap_mkUpper.surjective z
    rw [D.upperMap_mkUpper] at h
    exact hx (D.eq_of_mk_eq hs h.symm ▸ D.upper_mem_bdry v)

theorem tube_mem_ends_iff (w : D.neck) (t : I) : D.tube (w, t) ∈ D.ends ↔ t = 0 ∨ t = 1 := by
  obtain ⟨⟨b, s⟩, rfl⟩ := D.surjective_neckPoint w
  constructor
  · intro h
    rcases h with ⟨w', h⟩ | ⟨z, h⟩
    · have hb : w' ∈ D.neck := by
        obtain ⟨v, rfl⟩ := D.surjective_glue w'
        rw [D.lowerMap_glue, D.tube_apply] at h
        rcases D.mk_eq_mk.1 h with h' | ⟨c, d, u, h₁, h₂, e⟩
        · have hv : D.lower v = D.box (b, s, t) := congrArg (fun z : D.Total => z.1) h'
          have hm : D.box (b, s, t) ∈ D.bdry := hv ▸ D.lower_mem_bdry v
          rcases (D.box_mem_bdry_iff b s t).1 hm with rfl | rfl | rfl
          · rw [D.box_zero] at hv
            have ht := D.of_side_mem_lower (b, t) ⟨v, hv⟩
            change t = 0 at ht
            subst ht
            rw [D.side_zero] at hv
            rw [D.injective_lower hv]
            exact ⟨(b, 0), congrArg D.glue (D.end₀_zero b)⟩
          · rw [D.box_lower] at hv
            rw [D.injective_lower hv]
            exact ⟨(b, s), rfl⟩
          · rw [D.box_upper] at hv
            exact (Set.disjoint_left.1 D.disjoint ⟨v, rfl⟩ ⟨_, hv.symm⟩).elim
        · have hu : u = 0 := D.of_side_mem_lower (c, u) ⟨v, h₁⟩
          subst hu
          change D.lower v = D.side (c, 0) at h₁
          rw [D.side_zero] at h₁
          rw [D.injective_lower h₁]
          exact ⟨(c, 0), congrArg D.glue (D.end₀_zero c)⟩
      have e : D.tube (⟨w', hb⟩, 0) = D.tube (D.neckPoint (b, s), t) := (D.tube_zero _).trans h
      exact Or.inl (Prod.ext_iff.1 (D.isOpenEmbedding_tube.injective e)).2.symm
    · obtain ⟨v, rfl⟩ := D.isQuotientMap_mkUpper.surjective z
      rw [D.upperMap_mkUpper, D.tube_apply] at h
      refine Or.inr ?_
      rcases D.mk_eq_mk.1 h with h' | ⟨c, d, u, h₁, h₂, -⟩
      · have hv : D.upper v = D.box (b, s, t) := congrArg (fun z : D.Total => z.1) h'
        have hm : D.box (b, s, t) ∈ D.bdry := hv ▸ D.upper_mem_bdry v
        rcases (D.box_mem_bdry_iff b s t).1 hm with rfl | rfl | rfl
        · rw [D.box_zero] at hv
          exact D.of_side_mem_upper (b, t) ⟨v, hv⟩
        · rw [D.box_lower] at hv
          exact (Set.disjoint_left.1 D.disjoint ⟨_, hv.symm⟩ ⟨v, rfl⟩).elim
        · rfl
      · have hu : u = 1 := D.of_side_mem_upper (c, u) ⟨v, h₁⟩
        exact (Prod.ext_iff.1 (Prod.ext_iff.1 (D.isOpenEmbedding_box.injective
          (h₂.trans (D.box_zero d u).symm))).2).2.trans hu
  · rintro (rfl | rfl)
    · exact Or.inl ⟨_, (D.tube_zero _).symm⟩
    · exact Or.inr ⟨_, (D.tube_one b s).symm⟩

theorem lowerTube_mem_ends_iff (v : D.Lower) (r : ℝ≥0) : D.lowerTube (v, r) ∈ D.ends ↔ r = 0 := by
  constructor
  · intro h
    by_contra hr
    exact D.notMem_ends (mt (D.coll_mem_bdry_iff _ r).1 hr) h
  · rintro rfl
    refine Or.inl ⟨D.glue v.1, ?_⟩
    rw [D.lowerMap_glue]
    exact congrArg D.proj (Subtype.ext (D.coll_zero (D.lowerRim v)).symm)

theorem higherTube_mem_ends_iff (v : D.Higher) (r : ℝ≥0) :
    D.higherTube (v, r) ∈ D.ends ↔ r = 0 := by
  constructor
  · intro h
    by_contra hr
    exact D.notMem_ends (mt (D.coll_mem_bdry_iff _ r).1 hr) h
  · rintro rfl
    refine Or.inr ⟨D.mkUpper v.1, ?_⟩
    rw [D.upperMap_mkUpper]
    exact congrArg D.proj (Subtype.ext (D.coll_zero (D.higherRim v)).symm)

def neckLow (p : D.neck × ℝ≥0) : D.Glued := D.tube (p.1, halfTime p.2)

def neckHigh (p : D.neck × ℝ≥0) : D.Glued := D.tube (p.1, flipTime p.2)

theorem isOpenEmbedding_neckLow : IsOpenEmbedding D.neckLow :=
  D.isOpenEmbedding_tube.comp (IsOpenEmbedding.id.prodMap isOpenEmbedding_halfTime)

theorem isOpenEmbedding_neckHigh : IsOpenEmbedding D.neckHigh :=
  D.isOpenEmbedding_tube.comp (IsOpenEmbedding.id.prodMap isOpenEmbedding_flipTime)

theorem neckLow_mem_ends_iff (w : D.neck) (r : ℝ≥0) : D.neckLow (w, r) ∈ D.ends ↔ r = 0 := by
  refine (D.tube_mem_ends_iff _ _).trans ⟨?_, fun h => Or.inl (h ▸ halfTime_zero)⟩
  rintro (h | h)
  · exact injective_halfTime (h.trans halfTime_zero.symm)
  · have := halfTime_lt r
    rw [show (halfTime r : ℝ) = 1 from congrArg Subtype.val h] at this
    norm_num at this

theorem neckHigh_mem_ends_iff (w : D.neck) (r : ℝ≥0) : D.neckHigh (w, r) ∈ D.ends ↔ r = 0 := by
  refine (D.tube_mem_ends_iff _ _).trans ⟨?_, fun h => Or.inr ?_⟩
  · rintro (h | h)
    · have := halfTime_lt r
      have h' : (halfTime r : ℝ) = 1 := by
        have e : 1 - (halfTime r : ℝ) = 0 := congrArg Subtype.val h
        linarith
      rw [h'] at this
      norm_num at this
    · have e : 1 - (halfTime r : ℝ) = 1 := congrArg Subtype.val h
      exact injective_halfTime (Subtype.ext (show (halfTime r : ℝ) = halfTime 0 by
        rw [halfTime_zero]
        change _ = (0 : ℝ)
        linarith))
  · subst h
    change unitInterval.symm (halfTime 0) = 1
    rw [halfTime_zero, unitInterval.symm_zero]

theorem neckLow_zero (w : D.neck) : D.neckLow (w, 0) = D.lowerMap w.1 := by
  change D.tube (w, halfTime 0) = _
  rw [halfTime_zero, D.tube_zero]

theorem neckHigh_zero {ψ : C(D.neck, D.Upper)}
    (hψ : ∀ w, D.upperMap (ψ w) = D.tube (w, 1)) (w : D.neck) :
    D.neckHigh (w, 0) = D.upperMap (ψ w) := by
  change D.tube (w, unitInterval.symm (halfTime 0)) = _
  rw [halfTime_zero, unitInterval.symm_zero, hψ]

theorem lowerTube_zero (v : D.Lower) : D.lowerTube (v, 0) = D.lowerMap (D.glue v.1) := by
  rw [D.lowerMap_glue]
  exact congrArg D.proj (Subtype.ext (D.coll_zero _))

theorem higherTube_zero (v : D.Higher) :
    D.higherTube (v, 0) = D.upperMap (D.mkUpper v.1) := by
  rw [D.upperMap_mkUpper]
  exact congrArg D.proj (Subtype.ext (D.coll_zero _))

end FoldData

end Novikov.WallSurgery.Tori
