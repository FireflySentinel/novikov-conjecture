module

public import Novikov.SurgeryCylinder
public import Novikov.SurgeryOrthogonalDegree
public import Novikov.SurgeryDualDegree

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex.homotopyCofiber

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
variable (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

def oddCylinderBoundaryPairing {X : ProjectiveChain (C := C)} (p : GradedPairing d X 1) :
    GradedPairing d (binaryChain X X) 1 :=
  pushPairing d (binaryChainInl X X) 1 p - pushPairing d (binaryChainInr X X) 1 p

def oddCylinderRelativeStructure {X : ProjectiveChain (C := C)} (p : GradedPairing d X 1)
    (hp : pairingBoundary d X 1 p = 0) (hs : gradedTranspose d X 1 p = p) :
    RelativeSymmetricStructure d (cylinderBoundaryInclusion X) 2 :=
  relativeSymmetricPairingStructure d (oddCylinderBoundaryPairing d p)
    (by
      change pairingBoundary d _ 1 (oddCylinderBoundaryPairing d p)=0
      rw [oddCylinderBoundaryPairing,map_sub,pushPairing_boundary,pushPairing_boundary,hp,map_zero,map_zero,sub_zero])
    (by
      change gradedTranspose d _ 1 (oddCylinderBoundaryPairing d p)=_
      rw [oddCylinderBoundaryPairing,map_sub,pushPairing_transpose,pushPairing_transpose,hs])
    0
    (by
      change pairingBoundary d _ 2 0 = pushPairing d (cylinderBoundaryInclusion X) 1 (oddCylinderBoundaryPairing d p)
      rw [map_zero,oddCylinderBoundaryPairing,map_sub,← pushPairing_comp,← pushPairing_comp,
        cylinderBoundaryInclusion,binaryChainInl_desc,binaryChainInr_desc]
      exact (sub_self (pushPairing d (𝟙 X) 1 p)).symm)
    (map_zero _)

variable [HasZeroObject (Karoubi C)]

set_option backward.isDefEq.respectTransparency false in
theorem oddCylinderRelativeMap_factor {X : ProjectiveChain (C := C)} (p : GradedPairing d X 1)
    (hp : pairingBoundary d X 1 p=0) (hs : gradedTranspose d X 1 p=p) :
    relativeStructureChainMap d (oddCylinderRelativeStructure d p hp hs) =
      (dualDegreeShiftIso d 1 X).hom ≫ degreeShiftUpMap (pairingChainMap d X 1 p hp) ≫
        (coneSplitEpiKernelEquiv (cylinderSplit X)).hom := by
  apply HomologicalComplex.Hom.ext
  funext i
  let j := i-1
  let a := 2-i
  have h : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
  have ha : a=1-j := by dsimp [a,j]; omega
  let f := cylinderBoundaryInclusion X
  change (oddCylinderRelativeStructure d p hp hs).relativeComponent d i =
    (dualDegreeShiftComponent d 1 X i).hom ≫ (pairingChainMap d X 1 p hp).f j ≫
        (coneSplitEpiKernelEquiv (cylinderSplit X)).hom.f i
  rw [coneSplitEpiKernelEquiv_component _ i j h]
  change (oddCylinderRelativeStructure d p hp hs).relativeComponent d i =
    (dualDegreeShiftComponent d 1 X i).hom ≫ (pairingChainMap d X 1 p hp).f j ≫
      eqToHom (rfl : X.X j=X.X j) ≫
        (cylinderAntiDiagonal X).f j ≫ inlX f j i h
  rw [eqToHom_refl,Category.id_comp]
  have hT : eqToHom (congrArg (fun q => projectiveDualObj d (X.X q)) ha) ≫
      (pairingChainMap d X 1 p hp).f j = p ⟨(a,j),by dsimp [a,j]; omega⟩ := by
    have hT' : ∀ (a j : ℤ) (ha : a=1-j), eqToHom (congrArg (fun q => projectiveDualObj d (X.X q)) ha) ≫
        (pairingChainMap d X 1 p hp).f j = p ⟨(a,j),by dsimp; omega⟩ := by
      intro a j ha
      subst a
      rw [eqToHom_refl,Category.id_comp]
      rfl
    exact hT' _ _ ha
  have hφ : projectiveAdjoint d (f.f a) ≫ oddCylinderBoundaryPairing d p ⟨(a,j),by dsimp [a,j]; omega⟩ =
      p ⟨(a,j),by dsimp [a,j]; omega⟩ ≫ (cylinderAntiDiagonal X).f j := by
    let l := binaryChainInl X X
    let r := binaryChainInr X X
    have hl : l.f a ≫ f.f a = 𝟙 _ := congrArg (fun k : X ⟶ X => k.f a) (binaryChainInl_desc (𝟙 X) (𝟙 X))
    have hr : r.f a ≫ f.f a = 𝟙 _ := congrArg (fun k : X ⟶ X => k.f a) (binaryChainInr_desc (𝟙 X) (𝟙 X))
    change projectiveAdjoint d (f.f a) ≫
      (projectiveAdjoint d (l.f a) ≫ p ⟨(a,j),by dsimp [a,j]; omega⟩ ≫ l.f j -
        projectiveAdjoint d (r.f a) ≫ p ⟨(a,j),by dsimp [a,j]; omega⟩ ≫ r.f j) =
      p ⟨(a,j),by dsimp [a,j]; omega⟩ ≫ (l.f j-r.f j)
    rw [comp_sub,← Category.assoc (projectiveAdjoint d (f.f a)) (projectiveAdjoint d (l.f a)),
      ← Category.assoc (projectiveAdjoint d (f.f a)) (projectiveAdjoint d (r.f a)),
      ← projectiveAdjoint_comp,← projectiveAdjoint_comp,hl,hr,projectiveAdjoint_id,
      Category.id_comp,Category.id_comp,comp_sub]
  change (orientationSign (2-i+1) •
      (projectiveAdjoint d (f.f a) ≫ oddCylinderBoundaryPairing d p ⟨(a,j),by dsimp [a,j]; omega⟩)) ≫
      inlX f j i h + (0 : projectiveDualObj d (X.X a) ⟶ X.X i) ≫ inrX f i =
    ((orientationSign (2-i+1) • 𝟙 (projectiveDualObj d (X.X a))) ≫
      eqToHom (congrArg (fun q => projectiveDualObj d (X.X q)) ha)) ≫
        (pairingChainMap d X 1 p hp).f j ≫ (cylinderAntiDiagonal X).f j ≫ inlX f j i h
  rw [zero_comp,add_zero,hφ]
  simp only [zsmul_comp,Category.assoc,Category.id_comp]
  exact congrArg (orientationSign (2-i+1) • ·)
    ((congrArg (fun m => m ≫ (cylinderAntiDiagonal X).f j ≫ inlX f j i h) hT.symm).trans
      (Category.assoc _ _ _))

set_option backward.isDefEq.respectTransparency false in
omit [HasZeroObject (Karoubi C)] in
theorem oddCylinderBoundaryStructure_eq (p : SymmetricPoincareComplex d 1)
    (hs : gradedTranspose d p.chain 1 p.structureData.leading=p.structureData.leading)
    (hz : ∀ j, p.structureData.higher j=0) :
    (oddCylinderRelativeStructure d p.structureData.leading p.structureData.leadingCycle hs).boundaryStructure =
      orthogonalSymmetricStructure d p.structureData (strictNegativeComplex d p hs).structureData := by
  apply symmetricStructure_eq_of_components d
  · change oddCylinderBoundaryPairing d p.structureData.leading = _
    unfold oddCylinderBoundaryPairing orthogonalSymmetricStructure
    change _ = pushPairing d (binaryChainInl p.chain p.chain) 1 p.structureData.leading +
      pushPairing d (binaryChainInr p.chain p.chain) 1 (-p.structureData.leading)
    rw [map_neg,sub_eq_add_neg]
  · intro s
    exact (orthogonalSymmetricStructure_higher d _ _ hz (fun _ => rfl) s).symm

set_option backward.isDefEq.respectTransparency false in
def strictOddCylinderPair (p : SymmetricPoincareComplex d 1)
    (hs : gradedTranspose d p.chain 1 p.structureData.leading=p.structureData.leading)
    (hz : ∀ j, p.structureData.higher j=0) : SymmetricPoincarePair d 2 := by
  let X := p.chain
  let E : HomotopyEquiv (projectiveDualChain d 1 X) X :=
    ⟨p.structureData.chainMap d,p.homotopyInverse,p.formInv,p.invForm⟩
  let s := oddCylinderRelativeStructure d p.structureData.leading p.structureData.leadingCycle hs
  let neg := strictNegativeComplex d p hs
  let e := (HomotopyEquiv.ofIso (dualDegreeShiftIso d 1 X)).trans
    ((degreeShiftUpHomotopyEquiv E).trans (coneSplitEpiKernelEquiv (cylinderSplit X)))
  have he : e.hom = relativeStructureChainMap d s :=
    (oddCylinderRelativeMap_factor d p.structureData.leading p.structureData.leadingCycle hs).symm
  let e' := e.copy (Homotopy.ofEq he)
  let F : HomotopyEquiv (projectiveDualChain d 1 neg.chain) neg.chain :=
    ⟨neg.structureData.chainMap d,neg.homotopyInverse,neg.formInv,neg.invForm⟩
  let b := orthogonalSymmetricStructure_equiv d p.structureData neg.structureData E F rfl rfl
  have hb : b.hom = s.boundaryStructure.chainMap d :=
    congrArg (fun φ : SymmetricStructure d (binaryChain X X) 1 => φ.chainMap d)
      (oddCylinderBoundaryStructure_eq d p hs hz).symm
  let b' := b.copy (Homotopy.ofEq hb)
  exact {
    boundaryChain := binaryChain X X
    chain := X
    boundaryBounded := binaryProjectiveChain_bounded p.bounded p.bounded
    bounded := p.bounded
    inclusion := cylinderBoundaryInclusion X
    relativeStructure := s
    boundaryInverse := b'.inv
    boundaryFormInv := b'.homotopyHomInvId
    boundaryInvForm := b'.homotopyInvHomId
    relativeForm := e'.hom
    relativeFormula _ := rfl
    relativeInverse := e'.inv
    relativeFormInv := e'.homotopyHomInvId
    relativeInvForm := e'.homotopyInvHomId }

set_option backward.isDefEq.respectTransparency false in
theorem strictOddNegativeComplex_class (p : SymmetricPoincareComplex d 1)
    (hs : gradedTranspose d p.chain 1 p.structureData.leading=p.structureData.leading)
    (hz : ∀ j, p.structureData.higher j=0) :
    symmetricLClass d (strictNegativeComplex d p hs) = -symmetricLClass d p := by
  let b := strictOddCylinderPair d p hs hz
  have hb := symmetricLClass_oddPoincarePair_zero d b
  have hsum := orthogonalSymmetricStructure_orthogonalSum d p (strictNegativeComplex d p hs) (b.boundary d)
    ⟨rfl,oddCylinderBoundaryStructure_eq d p hs hz⟩
  rw [symmetricLClass_sum d _ _ _ hsum] at hb
  exact eq_neg_of_add_eq_zero_right hb

end Novikov.AdditiveAdjoint
