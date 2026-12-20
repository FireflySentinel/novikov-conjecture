module

public import Novikov.SurgeryOrthogonal
public import Novikov.SurgerySplitConeMaps
public import Novikov.SurgeryRelative

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex.homotopyCofiber

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
variable (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

def cylinderBoundaryInclusion (X : ProjectiveChain (C := C)) : binaryChain X X ⟶ X :=
  binaryChainDesc (𝟙 X) (𝟙 X)

def cylinderAntiDiagonal (X : ProjectiveChain (C := C)) : X ⟶ binaryChain X X :=
  binaryChainInl X X - binaryChainInr X X

set_option backward.isDefEq.respectTransparency false in
def cylinderSplit (X : ProjectiveChain (C := C)) :
    DegreewiseSplit (cylinderAntiDiagonal X) (cylinderBoundaryInclusion X) where
  retract i := biprod.fst
  sectionHom i := biprod.inr
  inclusion_retract i := by
    change (biprod.inl-biprod.inr) ≫ biprod.fst = 𝟙 (X.X i)
    rw [sub_comp,biprod.inl_fst,biprod.inr_fst,sub_zero]
  section_projection i := by
    exact congrArg (fun f : X ⟶ X => f.f i) (binaryChainInr_desc (𝟙 X) (𝟙 X))
  inclusion_projection i := by
    change (biprod.inl-biprod.inr) ≫ (cylinderBoundaryInclusion X).f i = 0
    rw [sub_comp]
    have hl := congrArg (fun f : X ⟶ X => f.f i) (binaryChainInl_desc (𝟙 X) (𝟙 X))
    have hr := congrArg (fun f : X ⟶ X => f.f i) (binaryChainInr_desc (𝟙 X) (𝟙 X))
    change biprod.inl ≫ (cylinderBoundaryInclusion X).f i = 𝟙 _ at hl
    change biprod.inr ≫ (cylinderBoundaryInclusion X).f i = 𝟙 _ at hr
    rw [hl,hr,sub_self]
  section_retract i := biprod.inr_fst
  split_identity i := by
    change (biprod.fst ≫ (biprod.inl-biprod.inr) + ((biprod.fst ≫ 𝟙 _)+(biprod.snd ≫ 𝟙 _)) ≫ biprod.inr :
      (X.X i ⊞ X.X i) ⟶ _) = 𝟙 _
    rw [Category.comp_id,Category.comp_id,comp_sub,add_comp]
    have h := (binarySecondSplitting X X).split_identity i
    change (biprod.snd ≫ biprod.inr + biprod.fst ≫ biprod.inl : (X.X i ⊞ X.X i) ⟶ _) = 𝟙 _ at h
    rw [← h]
    abel

def cylinderBoundaryPairing {X : ProjectiveChain (C := C)} (p : GradedPairing d X 0) :
    GradedPairing d (binaryChain X X) 0 :=
  pushPairing d (binaryChainInl X X) 0 p - pushPairing d (binaryChainInr X X) 0 p

def cylinderRelativeStructure {X : ProjectiveChain (C := C)} (p : GradedPairing d X 0)
    (hp : pairingBoundary d X 0 p = 0) (hs : gradedTranspose d X 0 p = p) :
    RelativeSymmetricStructure d (cylinderBoundaryInclusion X) 1 :=
  relativeSymmetricPairingStructure d (cylinderBoundaryPairing d p)
    (by
      change pairingBoundary d _ 0 (cylinderBoundaryPairing d p)=0
      rw [cylinderBoundaryPairing,map_sub,pushPairing_boundary,pushPairing_boundary,hp,map_zero,map_zero,sub_zero])
    (by
      change gradedTranspose d _ 0 (cylinderBoundaryPairing d p)=_
      rw [cylinderBoundaryPairing,map_sub,pushPairing_transpose,pushPairing_transpose,hs])
    0
    (by
      change pairingBoundary d _ 1 0 = pushPairing d (cylinderBoundaryInclusion X) 0 (cylinderBoundaryPairing d p)
      rw [map_zero,cylinderBoundaryPairing,map_sub,← pushPairing_comp,← pushPairing_comp,
        cylinderBoundaryInclusion,binaryChainInl_desc,binaryChainInr_desc]
      exact (sub_self (pushPairing d (𝟙 X) 0 p)).symm)
    (map_zero _)

omit [HasFiniteBiproducts C] in
theorem pairingChainMap_neg (X : ProjectiveChain (C := C)) (n : ℤ) (p : GradedPairing d X n)
    (hp : pairingBoundary d X n p=0) :
    pairingChainMap d X n (-p) (by rw [map_neg,hp,neg_zero]) = -pairingChainMap d X n p hp := by
  apply HomologicalComplex.Hom.ext
  funext i
  rfl

variable [HasZeroObject (Karoubi C)]

set_option backward.isDefEq.respectTransparency false in
theorem cylinderRelativeMap_factor {X : ProjectiveChain (C := C)} (p : GradedPairing d X 0)
    (hp : pairingBoundary d X 0 p=0) (hs : gradedTranspose d X 0 p=p) :
    relativeStructureChainMap d (cylinderRelativeStructure d p hp hs) =
      (dualOneShiftIso d X).hom ≫ degreeShiftUpMap (pairingChainMap d X 0 p hp) ≫
        (coneSplitEpiKernelEquiv (cylinderSplit X)).hom := by
  apply HomologicalComplex.Hom.ext
  funext i
  let j := i-1
  let a := 1-i
  have h : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
  have ha : a=0-j := by dsimp [a,j]; omega
  let f := cylinderBoundaryInclusion X
  change (cylinderRelativeStructure d p hp hs).relativeComponent d i =
    (dualOneShiftComponent d X i).hom ≫ (pairingChainMap d X 0 p hp).f j ≫
        (coneSplitEpiKernelEquiv (cylinderSplit X)).hom.f i
  rw [coneSplitEpiKernelEquiv_component _ i j h]
  change (cylinderRelativeStructure d p hp hs).relativeComponent d i =
    (dualOneShiftComponent d X i).hom ≫ (pairingChainMap d X 0 p hp).f j ≫
      eqToHom (rfl : X.X j=X.X j) ≫
        (cylinderAntiDiagonal X).f j ≫ inlX f j i h
  rw [eqToHom_refl,Category.id_comp]
  have hT : eqToHom (congrArg (fun q => projectiveDualObj d (X.X q)) ha) ≫
      (pairingChainMap d X 0 p hp).f j = p ⟨(a,j),by dsimp [a,j]; omega⟩ := by
    have hT' : ∀ (a j : ℤ) (ha : a=0-j), eqToHom (congrArg (fun q => projectiveDualObj d (X.X q)) ha) ≫
        (pairingChainMap d X 0 p hp).f j = p ⟨(a,j),by dsimp; omega⟩ := by
      intro a j ha
      subst a
      rw [eqToHom_refl,Category.id_comp]
      rfl
    exact hT' _ _ ha
  have hφ : projectiveAdjoint d (f.f a) ≫ cylinderBoundaryPairing d p ⟨(a,j),by dsimp [a,j]; omega⟩ =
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
  change (orientationSign (1-i+1) •
      (projectiveAdjoint d (f.f a) ≫ cylinderBoundaryPairing d p ⟨(a,j),by dsimp [a,j]; omega⟩)) ≫
      inlX f j i h + (0 : projectiveDualObj d (X.X a) ⟶ X.X i) ≫ inrX f i =
    ((orientationSign (1-i+1) • 𝟙 (projectiveDualObj d (X.X a))) ≫
      eqToHom (congrArg (fun q => projectiveDualObj d (X.X q)) ha)) ≫
        (pairingChainMap d X 0 p hp).f j ≫ (cylinderAntiDiagonal X).f j ≫ inlX f j i h
  rw [zero_comp,add_zero,hφ]
  simp only [zsmul_comp,Category.assoc,Category.id_comp]
  exact congrArg (orientationSign (1-i+1) • ·)
    ((congrArg (fun m => m ≫ (cylinderAntiDiagonal X).f j ≫ inlX f j i h) hT.symm).trans
      (Category.assoc _ _ _))

omit [HasZeroObject (Karoubi C)] [HasFiniteBiproducts C] in
def strictNegativeStructure {X : ProjectiveChain (C := C)} {n : ℤ} (p : SymmetricStructure d X n)
    (hs : gradedTranspose d X n p.leading=p.leading) : SymmetricStructure d X n :=
  symmetricPairingStructure d (-p.leading) (by rw [map_neg,p.leadingCycle,neg_zero]) (by rw [map_neg,hs])

omit [HasZeroObject (Karoubi C)] [HasFiniteBiproducts C] in
theorem strictNegativeStructure_chainMap {X : ProjectiveChain (C := C)} {n : ℤ}
    (p : SymmetricStructure d X n) (hs : gradedTranspose d X n p.leading=p.leading) :
    (strictNegativeStructure d p hs).chainMap d = -p.chainMap d :=
  pairingChainMap_neg d X n p.leading p.leadingCycle

omit [HasZeroObject (Karoubi C)] [HasFiniteBiproducts C] in
def strictNegativeComplex {n : ℤ} (p : SymmetricPoincareComplex d n)
    (hs : gradedTranspose d p.chain n p.structureData.leading=p.structureData.leading) :
    SymmetricPoincareComplex d n where
  chain := p.chain
  bounded := p.bounded
  structureData := strictNegativeStructure d p.structureData hs
  homotopyInverse := -p.homotopyInverse
  formInv := by rw [strictNegativeStructure_chainMap,CategoryTheory.Preadditive.neg_comp_neg]; exact p.formInv
  invForm := by rw [strictNegativeStructure_chainMap,CategoryTheory.Preadditive.neg_comp_neg]; exact p.invForm

set_option backward.isDefEq.respectTransparency false in
omit [HasZeroObject (Karoubi C)] in
theorem cylinderBoundaryStructure_eq (p : SymmetricPoincareComplex d 0)
    (hs : gradedTranspose d p.chain 0 p.structureData.leading=p.structureData.leading)
    (hz : ∀ j, p.structureData.higher j=0) :
    (cylinderRelativeStructure d p.structureData.leading p.structureData.leadingCycle hs).boundaryStructure =
      zeroOrthogonalStructure d p.structureData (strictNegativeComplex d p hs).structureData := by
  apply symmetricStructure_eq_of_components d
  · change cylinderBoundaryPairing d p.structureData.leading = _
    unfold cylinderBoundaryPairing zeroOrthogonalStructure
    change _ = pushPairing d (binaryChainInl p.chain p.chain) 0 p.structureData.leading +
      pushPairing d (binaryChainInr p.chain p.chain) 0 (-p.structureData.leading)
    rw [map_neg,sub_eq_add_neg]
  · intro s
    exact (zeroOrthogonalStructure_higher d _ _ hz (fun _ => rfl) s).symm

set_option backward.isDefEq.respectTransparency false in
def strictCylinderPair (p : SymmetricPoincareComplex d 0)
    (hs : gradedTranspose d p.chain 0 p.structureData.leading=p.structureData.leading)
    (hz : ∀ j, p.structureData.higher j=0) : SymmetricPoincarePair d 1 := by
  let X := p.chain
  let E : HomotopyEquiv (projectiveDualChain d 0 X) X :=
    ⟨p.structureData.chainMap d,p.homotopyInverse,p.formInv,p.invForm⟩
  let s := cylinderRelativeStructure d p.structureData.leading p.structureData.leadingCycle hs
  let neg := strictNegativeComplex d p hs
  let e := (HomotopyEquiv.ofIso (dualOneShiftIso d X)).trans
    ((degreeShiftUpHomotopyEquiv E).trans (coneSplitEpiKernelEquiv (cylinderSplit X)))
  have he : e.hom = relativeStructureChainMap d s :=
    (cylinderRelativeMap_factor d p.structureData.leading p.structureData.leadingCycle hs).symm
  let e' := e.copy (Homotopy.ofEq he)
  let F : HomotopyEquiv (projectiveDualChain d 0 neg.chain) neg.chain :=
    ⟨neg.structureData.chainMap d,neg.homotopyInverse,neg.formInv,neg.invForm⟩
  let b := zeroOrthogonalStructure_equiv d p.structureData neg.structureData E F rfl rfl
  have hb : b.hom = s.boundaryStructure.chainMap d :=
    congrArg (fun φ : SymmetricStructure d (binaryChain X X) 0 => φ.chainMap d)
      (cylinderBoundaryStructure_eq d p hs hz).symm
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
theorem strictNegativeComplex_class (p : SymmetricPoincareComplex d 0)
    (hs : gradedTranspose d p.chain 0 p.structureData.leading=p.structureData.leading)
    (hz : ∀ j, p.structureData.higher j=0) :
    symmetricLClass d (strictNegativeComplex d p hs) = -symmetricLClass d p := by
  let b := strictCylinderPair d p hs hz
  have hb := symmetricLClass_poincarePair_zero d b
  have hsum := zeroOrthogonalStructure_orthogonalSum d p (strictNegativeComplex d p hs) (b.boundary d)
    ⟨rfl,cylinderBoundaryStructure_eq d p hs hz⟩
  rw [symmetricLClass_sum d _ _ _ hsum] at hb
  exact eq_neg_of_add_eq_zero_right hb

end Novikov.AdditiveAdjoint
