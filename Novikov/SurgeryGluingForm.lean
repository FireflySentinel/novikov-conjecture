module

public import Novikov.SurgeryGluingSplit
public import Novikov.SurgeryPairingHomotopy

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex HomologicalComplex.homotopyCofiber

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {W Y A : ProjectiveChain (C:=C)} (f : gluingBoundary W Y ⟶ A)

def gluingBoundaryPositive (W Y : ProjectiveChain (C:=C)) : Y ⟶ gluingBoundary W Y :=
  binaryChainInl Y Y≫binaryChainInr W (binaryChain Y Y)

abbrev gluingBoundaryNegative (W Y : ProjectiveChain (C:=C)) :=
  gluingBoundarySection W Y

theorem gluingBoundaryShared_difference (W Y : ProjectiveChain (C:=C)) :
    gluingBoundaryShared W Y=gluingBoundaryPositive W Y-gluingBoundaryNegative W Y := by
  unfold gluingBoundaryShared gluingBoundaryPositive gluingBoundaryNegative gluingBoundarySection
    cylinderAntiDiagonal
  rw [sub_comp]

abbrev gluingSharedPositive := gluingBoundaryPositive W Y≫f≫inr (gluingArrow f)

abbrev gluingSharedNegative := gluingBoundaryNegative W Y≫f≫inr (gluingArrow f)

def gluingSharedHomotopy : Homotopy (gluingSharedPositive f) (gluingSharedNegative f) := by
  let fPos := gluingSharedPositive f
  let fNeg := gluingSharedNegative f
  have hs : fPos-fNeg=gluingArrow f≫inr (gluingArrow f) := by
    have hc := congrArg (fun g : Y ⟶ gluingBoundary W Y => (g≫f)≫inr (gluingArrow f))
      (gluingBoundaryShared_difference W Y)
    rw [sub_comp,sub_comp] at hc
    simpa only [fPos,fNeg,Category.assoc] using hc.symm
  let H := (Homotopy.ofEq hs).trans (inrCompHomotopy (gluingArrow f) (fun j => ⟨j+1,rfl⟩))
  exact (Homotopy.ofEq (sub_add_cancel fPos fNeg).symm).trans
    ((H.add (Homotopy.ofEq (rfl : fNeg=fNeg))).trans (Homotopy.ofEq (zero_add _)))

set_option backward.isDefEq.respectTransparency false in
theorem gluingSharedHomotopy_component {i j : ℤ} (hij : (ComplexShape.down ℤ).Rel j i) :
    (gluingSharedHomotopy f).hom i j = inlX (gluingArrow f) i j hij := by
  unfold gluingSharedHomotopy
  simp only [Homotopy.trans,Homotopy.add,Homotopy.ofEq,zero_add,add_zero,
    inrCompHomotopy_hom _ _ _ _ hij]

def gluingBoundaryPairing (p : GradedPairing d W 0) (r : GradedPairing d Y 0) :
    GradedPairing d (gluingBoundary W Y) 0 :=
  pushPairing d (gluingBoundaryExternal W Y) 0 p+
    pushPairing d (gluingBoundaryPositive W Y) 0 r-pushPairing d (gluingBoundaryNegative W Y) 0 r

variable (H : ProjectiveHomUniqueHalf (C:=C))
  (s : RelativeSymmetricStructure d f 1) (p : SymmetricStructure d W 0) (r : SymmetricStructure d Y 0)

abbrev gluingCorrection : GradedPairing d (gluedInterior f) 1 :=
  symmetricPushPairingDifference d H 0 r.leading r.leadingCycle (gluingSharedHomotopy f)

def gluedRelativeLeading : GradedPairing d (gluedInterior f) 1 :=
  pushPairing d (inr (gluingArrow f)) 1 s.leading - gluingCorrection d f H r

theorem gluedRelativeLeading_symmetric
    (hs : gradedTranspose d A 1 s.leading=s.leading) :
    gradedTranspose d _ 1 (gluedRelativeLeading d f H s r)=gluedRelativeLeading d f H s r := by
  unfold gluedRelativeLeading
  rw [map_sub,pushPairing_transpose,hs]
  have hd := symmetricPushPairingDifference_transpose d H 0 r.leading r.leadingCycle (gluingSharedHomotopy f)
  exact congrArg (pushPairing d (inr (gluingArrow f)) 1 s.leading - ·) hd

set_option backward.isDefEq.respectTransparency false in
theorem gluedRelativeLeading_boundary
    (hs : s.boundaryStructure.leading=gluingBoundaryPairing d p.leading r.leading)
    (hr : gradedTranspose d Y 0 r.leading=r.leading) :
    pairingBoundary d _ 1 (gluedRelativeLeading d f H s r)=
      pushPairing d (gluedBoundaryInclusion f) 0 p.leading := by
  unfold gluedRelativeLeading
  have hd : pairingBoundary d _ 1 (gluingCorrection d f H r) =
      pushPairing d (gluingSharedPositive f) 0 r.leading-
        pushPairing d (gluingSharedNegative f) 0 r.leading :=
    symmetricPushPairingDifference_boundary d H 0 r.leading r.leadingCycle hr (gluingSharedHomotopy f)
  rw [map_sub,hd,pushPairing_boundary d _ 1,s.leadingBoundary]
  change pushPairing d (inr (gluingArrow f)) 0 (pushPairing d f 0 s.boundaryStructure.leading) -
    (pushPairing d (gluingSharedPositive f) 0 r.leading-
      pushPairing d (gluingSharedNegative f) 0 r.leading) = _
  rw [hs,← pushPairing_comp,gluingBoundaryPairing,map_sub,map_add,
    ← pushPairing_comp,← pushPairing_comp,← pushPairing_comp]
  change pushPairing d (gluedBoundaryInclusion f) 0 p.leading+
    pushPairing d (gluingSharedPositive f) 0 r.leading-pushPairing d (gluingSharedNegative f) 0 r.leading-
      (pushPairing d (gluingSharedPositive f) 0 r.leading-
        pushPairing d (gluingSharedNegative f) 0 r.leading) = _
  abel

def gluedRelativeStructure
    (hs : gradedTranspose d A 1 s.leading=s.leading)
    (hb : s.boundaryStructure.leading=gluingBoundaryPairing d p.leading r.leading)
    (hp : gradedTranspose d W 0 p.leading=p.leading)
    (hr : gradedTranspose d Y 0 r.leading=r.leading) :
    RelativeSymmetricStructure d (gluedBoundaryInclusion f) 1 :=
  relativeSymmetricPairingStructure d p.leading p.leadingCycle hp
    (gluedRelativeLeading d f H s r) (gluedRelativeLeading_boundary d f H s p r hb hr)
    (gluedRelativeLeading_symmetric d f H s r hs)

end Novikov.AdditiveAdjoint
