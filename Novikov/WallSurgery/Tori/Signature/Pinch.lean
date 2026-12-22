module

public import Novikov.WallSurgery.Tori.Signature.Collared
public import Novikov.WallSurgery.Tori.Signature.CompactQuotient
public import Novikov.WallSurgery.Tori.Signature.ChainFilling

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace
open scoped unitInterval

namespace Novikov.CollarPinch

variable {A : Type} [TopologicalSpace A] [CompactSpace A] (S S' : Sheet A)

def Matched : Prop := ∀ a b, S.lam (a, 0) = S.lam (b, 0) ↔ S'.lam (a, 0) = S'.lam (b, 0)

omit [CompactSpace A] in
theorem Matched.symm {S S' : Sheet A} (h : Matched S S') : Matched S' S := fun a b => (h a b).symm

variable {S S'}

omit [CompactSpace A] in
theorem Matched.lam_eq_iff (h : Matched S S') (z w : A × I) :
    S.lam z = S.lam w ↔ S'.lam z = S'.lam w := by
  obtain ⟨a, s⟩ := z
  obtain ⟨b, u⟩ := w
  constructor <;> intro e
  · rcases S.lam_eq e with he | ⟨rfl, rfl⟩
    · rw [he]
    · exact (h a b).mp e
  · rcases S'.lam_eq e with he | ⟨rfl, rfl⟩
    · rw [he]
    · exact (h a b).mpr e

variable (S S')

abbrev Pieces := (S.M × I) ⊕ (S'.M × I)

def Link (p q : Pieces S S') : Prop :=
  ∃ z : A × I, (z.2 : ℝ) ≤ 1 / 2 ∧ p = Sum.inl (S.lam z, 1) ∧ q = Sum.inr (S'.lam z, 1)

variable {S S'}

def pinchSetoid (h : Matched S S') : Setoid (Pieces S S') where
  r p q := p = q ∨ Link S S' p q ∨ Link S S' q p
  iseqv := by
    refine ⟨fun _ => Or.inl rfl, fun {p q} hpq => ?_, fun {p q r} hpq hqr => ?_⟩
    · rcases hpq with e | e | e
      exacts [Or.inl e.symm, Or.inr (Or.inr e), Or.inr (Or.inl e)]
    · rcases hpq with rfl | hpq | hpq
      · exact hqr
      · rcases hqr with rfl | hqr | hqr
        · exact Or.inr (Or.inl hpq)
        · obtain ⟨z, -, -, rfl⟩ := hpq
          obtain ⟨w, -, hw, -⟩ := hqr
          exact (Sum.inr_ne_inl hw).elim
        · obtain ⟨z, hz, rfl, hq⟩ := hpq
          obtain ⟨w, -, rfl, hw⟩ := hqr
          have e := (Prod.ext_iff.mp (Sum.inr.inj (hq.symm.trans hw))).1
          exact Or.inl (by rw [(h.lam_eq_iff z w).mpr e])
      · rcases hqr with rfl | hqr | hqr
        · exact Or.inr (Or.inr hpq)
        · obtain ⟨z, hz, hq, rfl⟩ := hpq
          obtain ⟨w, -, hw, rfl⟩ := hqr
          have e := (Prod.ext_iff.mp (Sum.inl.inj (hq.symm.trans hw))).1
          exact Or.inl (by rw [(h.lam_eq_iff z w).mp e])
        · obtain ⟨z, -, hq, -⟩ := hpq
          obtain ⟨w, -, -, hw⟩ := hqr
          exact (Sum.inl_ne_inr (hq.symm.trans hw)).elim

abbrev Space (h : Matched S S') := Quotient (pinchSetoid h)

variable (h : Matched S S')

theorem isClosed_pinch : IsClosed {p : Pieces S S' × Pieces S S' | pinchSetoid h p.1 p.2} := by
  let K := {z : A × I // (z.2 : ℝ) ≤ 1 / 2}
  have : CompactSpace K := isCompact_iff_compactSpace.mp
    (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const).isCompact
  let f : K → Pieces S S' × Pieces S S' := fun z =>
    (Sum.inl (S.lam z.1, 1), Sum.inr (S'.lam z.1, 1))
  have hf : Continuous f :=
    (continuous_inl.comp ((S.lam.continuous.comp continuous_subtype_val).prodMk
      continuous_const)).prodMk (continuous_inr.comp
        ((S'.lam.continuous.comp continuous_subtype_val).prodMk continuous_const))
  have e : {p : Pieces S S' × Pieces S S' | pinchSetoid h p.1 p.2} =
      diagonal _ ∪ (range f ∪ range (Prod.swap ∘ f)) := by
    ext ⟨p, q⟩
    constructor
    · rintro (e | ⟨z, hz, hp, hq⟩ | ⟨z, hz, hq, hp⟩)
      · exact Or.inl e
      · exact Or.inr (Or.inl ⟨⟨z, hz⟩, Prod.ext hp.symm hq.symm⟩)
      · exact Or.inr (Or.inr ⟨⟨z, hz⟩, Prod.ext hp.symm hq.symm⟩)
    · rintro (e | ⟨z, hz⟩ | ⟨z, hz⟩)
      · exact Or.inl e
      · exact Or.inr (Or.inl ⟨z.1, z.2, (Prod.ext_iff.mp hz).1.symm, (Prod.ext_iff.mp hz).2.symm⟩)
      · exact Or.inr (Or.inr ⟨z.1, z.2, (Prod.ext_iff.mp hz).2.symm, (Prod.ext_iff.mp hz).1.symm⟩)
  rw [e]
  exact isClosed_diagonal.union
    ((isCompact_range hf).isClosed.union (isCompact_range (continuous_swap.comp hf)).isClosed)

instance : T2Space (Space h) := t2Space_quotient _ (isClosed_pinch h)

instance [SecondCountableTopology S.M] [SecondCountableTopology S'.M] :
    SecondCountableTopology (Space h) := secondCountableTopology_quotient _ (isClosed_pinch h)

def in0 : C(S.M × I, Space h) :=
  ⟨fun z => Quotient.mk _ (Sum.inl z), continuous_quotient_mk'.comp continuous_inl⟩

def in1 : C(S'.M × I, Space h) :=
  ⟨fun z => Quotient.mk _ (Sum.inr z), continuous_quotient_mk'.comp continuous_inr⟩

omit [CompactSpace A] in
theorem in0_injective : Injective (in0 h) := fun z w e => by
  rcases Quotient.exact e with e | ⟨c, -, -, hw⟩ | ⟨c, -, -, hz⟩
  exacts [Sum.inl.inj e, (Sum.inl_ne_inr hw).elim, (Sum.inl_ne_inr hz).elim]

omit [CompactSpace A] in
theorem in1_injective : Injective (in1 h) := fun z w e => by
  rcases Quotient.exact e with e | ⟨c, -, hz, -⟩ | ⟨c, -, hw, -⟩
  exacts [Sum.inr.inj e, (Sum.inr_ne_inl hz).elim, (Sum.inr_ne_inl hw).elim]

omit [CompactSpace A] in
theorem in0_eq_in1 (z : S.M × I) (w : S'.M × I) :
    in0 h z = in1 h w ↔
      ∃ c : A × I, (c.2 : ℝ) ≤ 1 / 2 ∧ z = (S.lam c, 1) ∧ w = (S'.lam c, 1) := by
  constructor
  · intro e
    rcases Quotient.exact e with e | ⟨c, hc, hz, hw⟩ | ⟨c, -, hw, -⟩
    · exact (Sum.inl_ne_inr e).elim
    · exact ⟨c, hc, Sum.inl.inj hz, Sum.inr.inj hw⟩
    · exact (Sum.inr_ne_inl hw).elim
  · rintro ⟨c, hc, rfl, rfl⟩
    exact Quotient.sound (Or.inr (Or.inl ⟨c, hc, rfl, rfl⟩))

omit [CompactSpace A] in
theorem mem_range_in (w : Space h) : (∃ z, in0 h z = w) ∨ ∃ z, in1 h z = w := by
  induction w using Quotient.inductionOn with
  | h p =>
    rcases p with z | z
    exacts [Or.inl ⟨z, rfl⟩, Or.inr ⟨z, rfl⟩]

omit [CompactSpace A] in
theorem isOpen_iff_in (O : Set (Space h)) :
    IsOpen O ↔ IsOpen (in0 h ⁻¹' O) ∧ IsOpen (in1 h ⁻¹' O) := by
  rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
  exact isOpen_sum_iff

def levelPiece (T : Sheet A) : C(T.M × I, ℝ) :=
  ⟨fun z => max (1 - (z.2 : ℝ)) (1 / 2 - (T.level z.1 : ℝ)),
    (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).max
      (continuous_const.sub (continuous_subtype_val.comp
        (T.level.continuous.comp continuous_fst)))⟩

def lev : C(Space h, ℝ) :=
  ⟨Quotient.lift (Sum.elim (levelPiece S) (levelPiece S')) fun p q e => by
      have key : ∀ p q, Link S S' p q →
          Sum.elim (levelPiece S) (levelPiece S') p =
            Sum.elim (levelPiece S) (levelPiece S') q := by
        rintro _ _ ⟨c, -, rfl, rfl⟩
        change max (1 - _) (1 / 2 - (S.level (S.lam c) : ℝ)) =
          max (1 - _) (1 / 2 - (S'.level (S'.lam c) : ℝ))
        rw [S.level_lam, S'.level_lam]
      rcases e with rfl | e | e
      exacts [rfl, key _ _ e, (key _ _ e).symm],
    Continuous.quotient_lift ((levelPiece S).continuous.sumElim (levelPiece S').continuous) _⟩

theorem lev_in0 (x : S.M) (u : I) :
    lev h (in0 h (x, u)) = max (1 - (u : ℝ)) (1 / 2 - (S.level x : ℝ)) := rfl

theorem lev_in1 (x : S'.M) (u : I) :
    lev h (in1 h (x, u)) = max (1 - (u : ℝ)) (1 / 2 - (S'.level x : ℝ)) := rfl

def rim : Set (Space h) := {w | lev h w = 0 ∨ lev h w = 1}

theorem isClosed_rim : IsClosed (rim h) :=
  (isClosed_eq (lev h).continuous continuous_const).union
    (isClosed_eq (lev h).continuous continuous_const)

omit [CompactSpace A] in
theorem isOpen_image_in0 {O : Set (S.M × I)} (hO : IsOpen O) (h1 : ∀ z ∈ O, z.2 ≠ 1) :
    IsOpen (in0 h '' O) := by
  refine (isOpen_iff_in h _).mpr ⟨?_, ?_⟩
  · rwa [preimage_image_eq O (in0_injective h)]
  · have e : in1 h ⁻¹' (in0 h '' O) = ∅ := by
      refine eq_empty_of_forall_notMem fun w ⟨z, hz, he⟩ => ?_
      obtain ⟨c, -, rfl, -⟩ := (in0_eq_in1 h z w).mp he
      exact h1 _ hz rfl
    rw [e]
    exact isOpen_empty

omit [CompactSpace A] in
theorem isOpen_image_in1 {O : Set (S'.M × I)} (hO : IsOpen O) (h1 : ∀ z ∈ O, z.2 ≠ 1) :
    IsOpen (in1 h '' O) := by
  refine (isOpen_iff_in h _).mpr ⟨?_, ?_⟩
  · have e : in0 h ⁻¹' (in1 h '' O) = ∅ := by
      refine eq_empty_of_forall_notMem fun w ⟨z, hz, he⟩ => ?_
      obtain ⟨c, -, -, rfl⟩ := (in0_eq_in1 h w z).mp he.symm
      exact h1 _ hz rfl
    rw [e]
    exact isOpen_empty
  · rwa [preimage_image_eq O (in1_injective h)]

end Novikov.CollarPinch
