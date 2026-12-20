module

public import Novikov.SurgeryGluingForm

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex HomologicalComplex.homotopyCofiber

namespace Novikov.AdditiveAdjoint.OddGluing

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {W Y A : ProjectiveChain (C:=C)} (f : gluingBoundary W Y ⟶ A)

def gluingBoundaryPairing (p : GradedPairing d W 1) (r : GradedPairing d Y 1) :
    GradedPairing d (gluingBoundary W Y) 1 :=
  pushPairing d (gluingBoundaryExternal W Y) 1 p+
    pushPairing d (gluingBoundaryPositive W Y) 1 r-pushPairing d (gluingBoundaryNegative W Y) 1 r

variable (H : ProjectiveHomUniqueHalf (C:=C))
  (s : RelativeSymmetricStructure d f 2) (p : SymmetricStructure d W 1) (r : SymmetricStructure d Y 1)

abbrev gluingCorrection : GradedPairing d (gluedInterior f) 2 :=
  symmetricPushPairingDifference d H 1 r.leading r.leadingCycle (gluingSharedHomotopy f)

def gluedRelativeLeading : GradedPairing d (gluedInterior f) 2 :=
  pushPairing d (inr (gluingArrow f)) 2 s.leading - gluingCorrection d f H r

theorem gluedRelativeLeading_symmetric
    (hs : gradedTranspose d A 2 s.leading=s.leading) :
    gradedTranspose d _ 2 (gluedRelativeLeading d f H s r)=gluedRelativeLeading d f H s r := by
  unfold gluedRelativeLeading
  rw [map_sub,pushPairing_transpose,hs]
  have hd := symmetricPushPairingDifference_transpose d H 1 r.leading r.leadingCycle (gluingSharedHomotopy f)
  exact congrArg (pushPairing d (inr (gluingArrow f)) 2 s.leading - ·) hd

set_option backward.isDefEq.respectTransparency false in
theorem gluedRelativeLeading_boundary
    (hs : s.boundaryStructure.leading=gluingBoundaryPairing d p.leading r.leading)
    (hr : gradedTranspose d Y 1 r.leading=r.leading) :
    pairingBoundary d _ 2 (gluedRelativeLeading d f H s r)=
      pushPairing d (gluedBoundaryInclusion f) 1 p.leading := by
  unfold gluedRelativeLeading
  have hd : pairingBoundary d _ 2 (gluingCorrection d f H r) =
      pushPairing d (gluingSharedPositive f) 1 r.leading-
        pushPairing d (gluingSharedNegative f) 1 r.leading :=
    symmetricPushPairingDifference_boundary d H 1 r.leading r.leadingCycle hr (gluingSharedHomotopy f)
  rw [map_sub,hd,pushPairing_boundary d _ 2,s.leadingBoundary]
  change pushPairing d (inr (gluingArrow f)) 1 (pushPairing d f 1 s.boundaryStructure.leading) -
    (pushPairing d (gluingSharedPositive f) 1 r.leading-
      pushPairing d (gluingSharedNegative f) 1 r.leading) = _
  rw [hs,← pushPairing_comp,gluingBoundaryPairing,map_sub,map_add,
    ← pushPairing_comp,← pushPairing_comp,← pushPairing_comp]
  change pushPairing d (gluedBoundaryInclusion f) 1 p.leading+
    pushPairing d (gluingSharedPositive f) 1 r.leading-pushPairing d (gluingSharedNegative f) 1 r.leading-
      (pushPairing d (gluingSharedPositive f) 1 r.leading-
        pushPairing d (gluingSharedNegative f) 1 r.leading) = _
  abel

def gluedRelativeStructure
    (hs : gradedTranspose d A 2 s.leading=s.leading)
    (hb : s.boundaryStructure.leading=gluingBoundaryPairing d p.leading r.leading)
    (hp : gradedTranspose d W 1 p.leading=p.leading)
    (hr : gradedTranspose d Y 1 r.leading=r.leading) :
    RelativeSymmetricStructure d (gluedBoundaryInclusion f) 2 :=
  relativeSymmetricPairingStructure d p.leading p.leadingCycle hp
    (gluedRelativeLeading d f H s r) (gluedRelativeLeading_boundary d f H s p r hb hr)
    (gluedRelativeLeading_symmetric d f H s r hs)

end Novikov.AdditiveAdjoint.OddGluing
