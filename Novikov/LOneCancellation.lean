module

public import Novikov.LOnePresentation
public import Novikov.SurgeryOddGluing

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint.StrictOddComplex

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
variable (d : AdditiveAdjoint C) (H : ProjectiveHomUniqueHalf (C := C))

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

set_option backward.isDefEq.respectTransparency false in
theorem tripleSum_gluingLeading (p q : StrictOddComplex d) :
    (sum d p (sum d q (dual d q))).complex.structureData.leading =
      OddGluing.gluingBoundaryPairing d p.complex.structureData.leading q.complex.structureData.leading := by
  let X := p.complex.chain
  let Y := q.complex.chain
  let a := p.complex.structureData.leading
  let b := q.complex.structureData.leading
  let i := binaryChainInl X (binaryChain Y Y)
  let j := binaryChainInr X (binaryChain Y Y)
  change pushPairing d i 1 a + pushPairing d j 1
    (pushPairing d (binaryChainInl Y Y) 1 b+pushPairing d (binaryChainInr Y Y) 1 (-b)) = _
  rw [map_add,← pushPairing_comp,← pushPairing_comp,map_neg]
  unfold OddGluing.gluingBoundaryPairing gluingBoundaryExternal gluingBoundaryPositive gluingBoundaryNegative gluingBoundarySection
  change pushPairing d i 1 a + (pushPairing d (binaryChainInl Y Y≫j) 1 b + -pushPairing d (binaryChainInr Y Y≫j) 1 b) =
    pushPairing d i 1 a + pushPairing d (binaryChainInl Y Y≫j) 1 b - pushPairing d (binaryChainInr Y Y≫j) 1 b
  abel

set_option backward.isDefEq.respectTransparency false in
include H in
theorem geometricallyZero_remove_dual (p q : StrictOddComplex d)
    (h : GeometricallyZero d (sum d p (sum d q (dual d q)))) : GeometricallyZero d p := by
  let B := sum d p (sum d q (dual d q))
  obtain ⟨P,hP⟩ := h
  let P₀ : StrictOddComplex d := ⟨P.boundary d,hP.symm ▸ B.transpose,hP.symm ▸ B.higher_zero⟩
  have hP₀ : P₀=B := eq_of_complex_eq d hP
  have he₀ : LeadingEquivalent d B P₀ := hP₀.symm ▸ LeadingEquivalent.refl d B
  obtain ⟨e,η,hη⟩ := he₀
  change HomotopyEquiv B.complex.chain P.boundaryChain at e
  change GradedPairing d P.boundaryChain 2 at η
  let b : GradedPairing d P.boundaryChain 1 := P.relativeStructure.boundaryStructure.leading
  change pairingBoundary d P.boundaryChain 2 η=b-pushPairing d e.hom 1 B.complex.structureData.leading at hη
  have hη' : pairingBoundary d P.boundaryChain 2 (-η) = pushPairing d e.hom 1 B.complex.structureData.leading-b := by
    rw [map_neg,hη]
    exact neg_sub _ _
  let T := relativeBoundaryTransport d H P B.complex e P₀.transpose P₀.higher_zero B.transpose B.higher_zero (-η) hη'
  let U := strictRelativePoincarePair d H T B.transpose B.higher_zero
  have hU := averagedRelativeLeading_transpose d H T.relativeStructure
  have hB : U.relativeStructure.boundaryStructure.leading=OddGluing.gluingBoundaryPairing d p.complex.structureData.leading q.complex.structureData.leading :=
    tripleSum_gluingLeading d p q
  let E : HomotopyEquiv (projectiveDualChain d 2 U.chain) (HomologicalComplex.homotopyCofiber U.inclusion) :=
    ⟨U.relativeForm,U.relativeInverse,U.relativeFormInv,U.relativeInvForm⟩
  have hE : E.hom=relativeStructureChainMap d U.relativeStructure := by
    apply HomologicalComplex.Hom.ext
    funext i
    exact U.relativeFormula i
  let V := OddGluing.gluedPoincarePair d p.complex q.complex U.inclusion U.relativeStructure H
    hU hB p.transpose q.transpose p.higher_zero E hE U.bounded
  exact ⟨V,OddGluing.gluedPoincarePair_boundary d p.complex q.complex U.inclusion U.relativeStructure H
    hU hB p.transpose q.transpose p.higher_zero E hE U.bounded⟩

include H in
theorem GeometricallyZero.cancel {p q : StrictOddComplex d} (hq : GeometricallyZero d q)
    (h : GeometricallyZero d (sum d p q)) : GeometricallyZero d p := by
  have h' := GeometricallyZero.add d H h (GeometricallyZero.neg d H hq)
  exact geometricallyZero_remove_dual d H p q (GeometricallyZero.leadingEquivalent d H h'
    (leadingSumAssoc d p q (dual d q)))

variable [HasZeroObject (Karoubi C)]

include H in
theorem actual_nullCobordant_of_symmetricLClass_zero (p : StrictOddComplex d) (h : symmetricLClass d p.complex=0) :
    GeometricallyZero d p := by
  obtain ⟨q,hq,h⟩ := exists_stableNullCobordism d H h
  have he : LeadingEquivalent d p (strictify d H p.complex) :=
    leadingEquivalent_of_equivalent d (strictifyPoincareComplex_equivalent d H p.complex)
  have hh := GeometricallyZero.leadingEquivalent d H h
    (LeadingEquivalent.add d (LeadingEquivalent.symm d he) (LeadingEquivalent.refl d q))
  exact GeometricallyZero.cancel d H hq hh

end Novikov.AdditiveAdjoint.StrictOddComplex
