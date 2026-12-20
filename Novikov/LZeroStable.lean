module

public import Novikov.LZeroGeometric

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint.StrictZeroComplex

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
variable [HasZeroObject (Karoubi C)] (d : AdditiveAdjoint C)

variable (H : ProjectiveHomUniqueHalf (C := C))

omit [HasZeroObject (Karoubi C)] in
theorem leadingSumComm (p q : StrictZeroComplex d) : LeadingEquivalent d (sum d p q) (sum d q p) :=
  leadingEquivalent_of_equivalent d (sum_comm_equivalent d p q)

omit [HasZeroObject (Karoubi C)] in
theorem leadingSumAssoc (p q r : StrictZeroComplex d) :
    LeadingEquivalent d (sum d (sum d p q) r) (sum d p (sum d q r)) :=
  leadingEquivalent_of_equivalent d (sum_assoc_equivalent d p q r)

theorem leadingSumZero (p : StrictZeroComplex d) : LeadingEquivalent d (sum d p (zero d)) p :=
  leadingEquivalent_of_equivalent d (sum_zero_equivalent d p)

omit [HasZeroObject (Karoubi C)] in
theorem leadingFourSum (p q r s : StrictZeroComplex d) :
    LeadingEquivalent d (sum d (sum d p q) (sum d r s)) (sum d (sum d p r) (sum d q s)) := by
  have h₁ := leadingSumAssoc d p q (sum d r s)
  have h₂ := LeadingEquivalent.add d (LeadingEquivalent.refl d p) (LeadingEquivalent.symm d (leadingSumAssoc d q r s))
  have h₃ := LeadingEquivalent.add d (LeadingEquivalent.refl d p)
    (LeadingEquivalent.add d (leadingSumComm d q r) (LeadingEquivalent.refl d s))
  have h₄ := LeadingEquivalent.add d (LeadingEquivalent.refl d p) (leadingSumAssoc d r q s)
  have h₅ := LeadingEquivalent.symm d (leadingSumAssoc d p r (sum d q s))
  exact LeadingEquivalent.trans d h₁ (LeadingEquivalent.trans d h₂
    (LeadingEquivalent.trans d h₃ (LeadingEquivalent.trans d h₄ h₅)))

def StableEquivalent (p q : StrictZeroComplex d) : Prop :=
  ∃ a b : StrictZeroComplex d, GeometricallyZero d a ∧ GeometricallyZero d b ∧
    LeadingEquivalent d (sum d p a) (sum d q b)

namespace StableEquivalent

variable {p q r : StrictZeroComplex d}

theorem ofLeading (h : LeadingEquivalent d p q) : StableEquivalent d p q :=
  ⟨zero d,zero d,geometricallyZero_zero d,geometricallyZero_zero d,
    LeadingEquivalent.add d h (LeadingEquivalent.refl d _)⟩

theorem refl (p : StrictZeroComplex d) : StableEquivalent d p p := ofLeading d (LeadingEquivalent.refl d p)

omit [HasZeroObject (Karoubi C)] in
theorem symm (h : StableEquivalent d p q) : StableEquivalent d q p := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  exact ⟨b,a,hb,ha,LeadingEquivalent.symm d h⟩

omit [HasZeroObject (Karoubi C)] in
include H in
theorem trans (h : StableEquivalent d p q) (g : StableEquivalent d q r) : StableEquivalent d p r := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  obtain ⟨c,e,hc,he,g⟩ := g
  refine ⟨sum d a c,sum d e b,GeometricallyZero.add d H ha hc,GeometricallyZero.add d H he hb,?_⟩
  have h₁ := LeadingEquivalent.symm d (leadingSumAssoc d p a c)
  have h₂ := LeadingEquivalent.add d h (LeadingEquivalent.refl d c)
  have h₃ := leadingSumAssoc d q b c
  have h₄ := LeadingEquivalent.add d (LeadingEquivalent.refl d q) (leadingSumComm d b c)
  have h₅ := LeadingEquivalent.symm d (leadingSumAssoc d q c b)
  have h₆ := LeadingEquivalent.add d g (LeadingEquivalent.refl d b)
  have h₇ := leadingSumAssoc d r e b
  exact LeadingEquivalent.trans d h₁ (LeadingEquivalent.trans d h₂ (LeadingEquivalent.trans d h₃
    (LeadingEquivalent.trans d h₄ (LeadingEquivalent.trans d h₅ (LeadingEquivalent.trans d h₆ h₇)))))

omit [HasZeroObject (Karoubi C)] in
include H in
theorem add {p' q' : StrictZeroComplex d} (h : StableEquivalent d p q) (g : StableEquivalent d p' q') :
    StableEquivalent d (sum d p p') (sum d q q') := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  obtain ⟨c,e,hc,he,g⟩ := g
  refine ⟨sum d a c,sum d b e,GeometricallyZero.add d H ha hc,GeometricallyZero.add d H hb he,?_⟩
  exact LeadingEquivalent.trans d (leadingFourSum d p p' a c)
    (LeadingEquivalent.trans d (LeadingEquivalent.add d h g) (leadingFourSum d q b q' e))

theorem ofGeometricallyZero (h : GeometricallyZero d p) : StableEquivalent d p (zero d) :=
  ⟨zero d,p,geometricallyZero_zero d,h,leadingSumComm d p (zero d)⟩

end StableEquivalent

def stableSetoid : Setoid (StrictZeroComplex d) where
  r := StableEquivalent d
  iseqv := ⟨StableEquivalent.refl d,StableEquivalent.symm d,StableEquivalent.trans d H⟩

abbrev StableLZero := Quotient (stableSetoid d H)

def geometricClass (p : StrictZeroComplex d) : StableLZero d H := Quotient.mk _ p

theorem geometricClass_eq_ofLeading {p q : StrictZeroComplex d} (h : LeadingEquivalent d p q) :
    geometricClass d H p=geometricClass d H q := Quotient.sound (StableEquivalent.ofLeading d h)

instance : Zero (StableLZero d H) := ⟨geometricClass d H (zero d)⟩

instance : Add (StableLZero d H) where
  add := Quotient.map₂ (sum d) (fun _ _ h _ _ g => StableEquivalent.add d H h g)

theorem geometricClass_sum (p q : StrictZeroComplex d) :
    geometricClass d H (sum d p q)=geometricClass d H p+geometricClass d H q := rfl

theorem geometricClass_zero (p : StrictZeroComplex d) (h : GeometricallyZero d p) :
    geometricClass d H p=0 := Quotient.sound (StableEquivalent.ofGeometricallyZero d h)

instance : AddCommMonoid (StableLZero d H) where
  add_assoc x y z := Quotient.inductionOn₃ x y z fun p q r =>
    geometricClass_eq_ofLeading d H (leadingSumAssoc d p q r)
  zero_add x := Quotient.inductionOn x fun p =>
    geometricClass_eq_ofLeading d H (LeadingEquivalent.trans d (leadingSumComm d (zero d) p) (leadingSumZero d p))
  add_zero x := Quotient.inductionOn x fun p => geometricClass_eq_ofLeading d H (leadingSumZero d p)
  add_comm x y := Quotient.inductionOn₂ x y fun p q => geometricClass_eq_ofLeading d H (leadingSumComm d p q)
  nsmul := nsmulRec

theorem geometricClass_exists_add_inv (x : StableLZero d H) : ∃ y, y+x=0 := Quotient.inductionOn x fun p => by
  refine ⟨geometricClass d H (dual d p),?_⟩
  change geometricClass d H (sum d (dual d p) p)=0
  exact geometricClass_zero d H _ (GeometricallyZero.leadingEquivalent d H
    (geometricallyZero_sum_dual d H p) (leadingSumComm d p (dual d p)))

instance : Neg (StableLZero d H) := ⟨fun x => (geometricClass_exists_add_inv d H x).choose⟩

instance : AddCommGroup (StableLZero d H) where
  neg := Neg.neg
  neg_add_cancel x := (geometricClass_exists_add_inv d H x).choose_spec
  zsmul := zsmulRec

end Novikov.AdditiveAdjoint.StrictZeroComplex
