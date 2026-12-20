module

public import Novikov.ProjectiveVertexComparison
public import Novikov.SurgeryOddCylinder

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex.homotopyCofiber
open scoped Classical ZeroObject

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

def negativeSymmetricStructure {X : ProjectiveChain (C:=C)} {n : ℤ} (p : SymmetricStructure d X n) :
    SymmetricStructure d X n :=
  symmetricOfQuasi d (-quasiOfSymmetric d p) (by
    change quasiSymmetricDifferential d X n (-quasiOfSymmetric d p) = 0
    rw [map_neg]
    change -(quasiSymmetricBoundary d X n (quasiOfSymmetric d p)) = 0
    rw [quasiSymmetricBoundary_ofSymmetric,neg_zero])

theorem quasiOfSymmetric_negative {X : ProjectiveChain (C:=C)} {n : ℤ} (p : SymmetricStructure d X n) :
    quasiOfSymmetric d (negativeSymmetricStructure d p) = -quasiOfSymmetric d p := rfl

theorem negativeSymmetricStructure_chainMap {X : ProjectiveChain (C:=C)} {n : ℤ} (p : SymmetricStructure d X n) :
    (negativeSymmetricStructure d p).chainMap d = -p.chainMap d :=
  pairingChainMap_neg d X n p.leading p.leadingCycle

def negativeSymmetricComplex {n : ℤ} (P : SymmetricPoincareComplex d n) :
    SymmetricPoincareComplex d n where
  chain := P.chain
  bounded := P.bounded
  structureData := negativeSymmetricStructure d P.structureData
  homotopyInverse := -P.homotopyInverse
  formInv := by rw [negativeSymmetricStructure_chainMap,CategoryTheory.Preadditive.neg_comp_neg]; exact P.formInv
  invForm := by rw [negativeSymmetricStructure_chainMap,CategoryTheory.Preadditive.neg_comp_neg]; exact P.invForm

theorem castSymmetricStructure_quasi {X : ProjectiveChain (C:=C)} {n m : ℤ} (h : n=m)
    (p : SymmetricStructure d X n) :
    quasiOfSymmetric d (cast (congrArg (SymmetricStructure d X) h) p) =
      cast (congrArg (QuasiSymmetricStructure d X) h) (quasiOfSymmetric d p) := by
  subst m
  rfl

theorem castSymmetricStructure_leading {X : ProjectiveChain (C:=C)} {n m : ℤ} (h : n=m)
    (p : SymmetricStructure d X n) (t : GradingIndex m) :
    (cast (congrArg (SymmetricStructure d X) h) p).leading t = p.leading ⟨t.val,by rw [h]; exact t.property⟩ := by
  subst m
  rfl

section Cylinder

variable [HasFiniteBiproducts C]

def orthogonalPoincareComplex {n : ℤ} (P Q : SymmetricPoincareComplex d n) :
    SymmetricPoincareComplex d n := by
  let e : HomotopyEquiv (projectiveDualChain d n P.chain) P.chain :=
    ⟨P.structureData.chainMap d,P.homotopyInverse,P.formInv,P.invForm⟩
  let f : HomotopyEquiv (projectiveDualChain d n Q.chain) Q.chain :=
    ⟨Q.structureData.chainMap d,Q.homotopyInverse,Q.formInv,Q.invForm⟩
  let u := orthogonalSymmetricStructure_equiv d P.structureData Q.structureData e f rfl rfl
  exact ⟨binaryChain P.chain Q.chain,binaryProjectiveChain_bounded P.bounded Q.bounded,
    orthogonalSymmetricStructure d P.structureData Q.structureData,u.inv,u.homotopyHomInvId,u.homotopyInvHomId⟩

theorem orthogonalPoincareComplex_class {n : ℤ} (P Q : SymmetricPoincareComplex d n) :
    symmetricLClass d (orthogonalPoincareComplex d P Q) = symmetricLClass d P + symmetricLClass d Q :=
  symmetricLClass_sum d P Q _ (orthogonalSymmetricStructure_orthogonalSum d P Q _ ⟨rfl,rfl⟩)

def exactCylinderBoundaryStructure {X : ProjectiveChain (C:=C)} {n : ℤ} (p : SymmetricStructure d X n) :
    SymmetricStructure d (binaryChain X X) n :=
  orthogonalSymmetricStructure d p (negativeSymmetricStructure d p)

theorem exactCylinderBoundary_quasi {X : ProjectiveChain (C:=C)} {n : ℤ} (p : SymmetricStructure d X n) :
    quasiOfSymmetric d (exactCylinderBoundaryStructure d p) =
      quasiSymmetricPush d (binaryChainInl X X) n (quasiOfSymmetric d p) -
      quasiSymmetricPush d (binaryChainInr X X) n (quasiOfSymmetric d p) := by
  change quasiSymmetricPush d (binaryChainInl X X) n (quasiOfSymmetric d p) +
    quasiSymmetricPush d (binaryChainInr X X) n (quasiOfSymmetric d (negativeSymmetricStructure d p)) = _
  rw [quasiOfSymmetric_negative,map_neg,sub_eq_add_neg]

theorem exactCylinderBoundary_push {X : ProjectiveChain (C:=C)} {n : ℤ} (p : SymmetricStructure d X n) :
    quasiSymmetricPush d (cylinderBoundaryInclusion X) n (quasiOfSymmetric d (exactCylinderBoundaryStructure d p)) = 0 := by
  rw [exactCylinderBoundary_quasi,map_sub,← quasiSymmetricPush_comp,← quasiSymmetricPush_comp,
    cylinderBoundaryInclusion,binaryChainInl_desc,binaryChainInr_desc,sub_self]

def exactCylinderRelativeStructure {X : ProjectiveChain (C:=C)} {n : ℤ} (p : SymmetricStructure d X n) :
    RelativeSymmetricStructure d (cylinderBoundaryInclusion X) (n+1) :=
  relativeOfQuasi d (binaryChain X X) (cylinderBoundaryInclusion X) (n+1)
    (cast (congrArg (SymmetricStructure d (binaryChain X X)) (by omega : n=(n+1)-1)) (exactCylinderBoundaryStructure d p))
    0 (by
      rw [quasiSymmetricBoundary_zero,castSymmetricStructure_quasi,quasiSymmetricPush_cast,exactCylinderBoundary_push,quasiSymmetricCast_zero] <;> omega)

theorem exactCylinderRelative_leading {X : ProjectiveChain (C:=C)} {n : ℤ} (p : SymmetricStructure d X n) :
    (exactCylinderRelativeStructure d p).leading = 0 := rfl

theorem exactCylinderRelative_boundaryLeading {X : ProjectiveChain (C:=C)} {n : ℤ} (p : SymmetricStructure d X n)
    (t : GradingIndex ((n+1)-1)) :
    (exactCylinderRelativeStructure d p).boundaryStructure.leading t =
      (pushPairing d (binaryChainInl X X) n p.leading - pushPairing d (binaryChainInr X X) n p.leading)
        ⟨t.val,by have _ht := t.property; omega⟩ := by
  change (cast (congrArg (SymmetricStructure d (binaryChain X X)) (by omega : n=(n+1)-1))
    (exactCylinderBoundaryStructure d p)).leading t = _
  rw [castSymmetricStructure_leading d (show n=(n+1)-1 by omega)]
  change (pushPairing d (binaryChainInl X X) n p.leading + pushPairing d (binaryChainInr X X) n (-p.leading)) _ = _
  rw [map_neg]
  let t' : GradingIndex n := ⟨t.val,by have _ht := t.property; omega⟩
  exact congrArg (fun a : GradedPairing d (binaryChain X X) n => a t') (sub_eq_add_neg
    (pushPairing d (binaryChainInl X X) n p.leading) (pushPairing d (binaryChainInr X X) n p.leading)).symm

variable [HasZeroObject (Karoubi C)]
theorem exactCylinderRelativeMap_factor {X : ProjectiveChain (C := C)} {n : ℤ} (p : SymmetricStructure d X n) :
    relativeStructureChainMap d (exactCylinderRelativeStructure d p) =
      (dualDegreeShiftIso d n X).hom ≫ degreeShiftUpMap (p.chainMap d) ≫
        (coneSplitEpiKernelEquiv (cylinderSplit X)).hom := by
  apply HomologicalComplex.Hom.ext
  funext i
  let j := i-1
  let a := n+1-i
  have h : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
  have ha : a=n-j := by dsimp [a,j]; omega
  let f := cylinderBoundaryInclusion X
  change (exactCylinderRelativeStructure d p).relativeComponent d i =
    (dualDegreeShiftComponent d n X i).hom ≫ (p.chainMap d).f j ≫
        (coneSplitEpiKernelEquiv (cylinderSplit X)).hom.f i
  rw [coneSplitEpiKernelEquiv_component _ i j h]
  change (exactCylinderRelativeStructure d p).relativeComponent d i =
    (dualDegreeShiftComponent d n X i).hom ≫ (p.chainMap d).f j ≫
      eqToHom (rfl : X.X j=X.X j) ≫
        (cylinderAntiDiagonal X).f j ≫ inlX f j i h
  rw [eqToHom_refl,Category.id_comp]
  have hT : eqToHom (congrArg (fun q => projectiveDualObj d (X.X q)) ha) ≫
      (p.chainMap d).f j = p.leading ⟨(a,j),by dsimp [a,j]; omega⟩ := by
    have hT' : ∀ (a j : ℤ) (ha : a=n-j), eqToHom (congrArg (fun q => projectiveDualObj d (X.X q)) ha) ≫
        (p.chainMap d).f j = p.leading ⟨(a,j),by dsimp; omega⟩ := by
      intro a j ha
      subst a
      rw [eqToHom_refl]
      let t : GradingIndex n := ⟨(n-j,j),by omega⟩
      change (𝟙 (projectiveDualObj d (X.X (n-j)))) ≫ p.leading t = p.leading t
      exact Category.id_comp _
    exact hT' _ _ ha
  have hφ : projectiveAdjoint d (f.f a) ≫ (pushPairing d (binaryChainInl X X) n p.leading - pushPairing d (binaryChainInr X X) n p.leading) ⟨(a,j),by dsimp [a,j]; omega⟩ =
      p.leading ⟨(a,j),by dsimp [a,j]; omega⟩ ≫ (cylinderAntiDiagonal X).f j := by
    let l := binaryChainInl X X
    let r := binaryChainInr X X
    have hl : l.f a ≫ f.f a = 𝟙 _ := congrArg (fun k : X ⟶ X => k.f a) (binaryChainInl_desc (𝟙 X) (𝟙 X))
    have hr : r.f a ≫ f.f a = 𝟙 _ := congrArg (fun k : X ⟶ X => k.f a) (binaryChainInr_desc (𝟙 X) (𝟙 X))
    change projectiveAdjoint d (f.f a) ≫
      (projectiveAdjoint d (l.f a) ≫ p.leading ⟨(a,j),by dsimp [a,j]; omega⟩ ≫ l.f j -
        projectiveAdjoint d (r.f a) ≫ p.leading ⟨(a,j),by dsimp [a,j]; omega⟩ ≫ r.f j) =
      p.leading ⟨(a,j),by dsimp [a,j]; omega⟩ ≫ (l.f j-r.f j)
    rw [comp_sub,← Category.assoc (projectiveAdjoint d (f.f a)) (projectiveAdjoint d (l.f a)),
      ← Category.assoc (projectiveAdjoint d (f.f a)) (projectiveAdjoint d (r.f a)),
      ← projectiveAdjoint_comp,← projectiveAdjoint_comp,hl,hr,projectiveAdjoint_id,
      Category.id_comp,Category.id_comp,comp_sub]
  unfold RelativeSymmetricStructure.relativeComponent
  rw [exactCylinderRelative_leading,exactCylinderRelative_boundaryLeading]
  change (orientationSign (n+1-i+1) •
      (projectiveAdjoint d (f.f a) ≫ (pushPairing d (binaryChainInl X X) n p.leading - pushPairing d (binaryChainInr X X) n p.leading) ⟨(a,j),by dsimp [a,j]; omega⟩)) ≫
      inlX f j i h + (0 : projectiveDualObj d (X.X a) ⟶ X.X i) ≫ inrX f i =
    ((orientationSign (n+1-i+1) • 𝟙 (projectiveDualObj d (X.X a))) ≫
      eqToHom (congrArg (fun q => projectiveDualObj d (X.X q)) ha)) ≫
        (p.chainMap d).f j ≫ (cylinderAntiDiagonal X).f j ≫ inlX f j i h
  rw [zero_comp,add_zero,hφ]
  simp only [zsmul_comp,Category.assoc,Category.id_comp]
  exact congrArg (orientationSign (n+1-i+1) • ·)
    ((congrArg (fun m => m ≫ (cylinderAntiDiagonal X).f j ≫ inlX f j i h) hT.symm).trans
      (Category.assoc _ _ _))

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
def regradedHomotopyEquiv {X : ProjectiveChain (C:=C)} {n m : ℤ} (h : n=m)
    (e : HomotopyEquiv (projectiveDualChain d n X) X) : HomotopyEquiv (projectiveDualChain d m X) X := by
  subst m
  exact e

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem regradedHomotopyEquiv_structure {X : ProjectiveChain (C:=C)} {n m : ℤ} (h : n=m)
    (p : SymmetricStructure d X n) (e : HomotopyEquiv (projectiveDualChain d n X) X)
    (he : e.hom = p.chainMap d) :
    (regradedHomotopyEquiv d h e).hom = (cast (congrArg (SymmetricStructure d X) h) p).chainMap d := by
  subst m
  exact he

def exactCylinderPair {n : ℤ} (P : SymmetricPoincareComplex d n) : SymmetricPoincarePair d (n+1) := by
  let X := P.chain
  let E : HomotopyEquiv (projectiveDualChain d n X) X :=
    ⟨P.structureData.chainMap d,P.homotopyInverse,P.formInv,P.invForm⟩
  let s := exactCylinderRelativeStructure d P.structureData
  let neg := negativeSymmetricComplex d P
  let e := (HomotopyEquiv.ofIso (dualDegreeShiftIso d n X)).trans
    ((degreeShiftUpHomotopyEquiv E).trans (coneSplitEpiKernelEquiv (cylinderSplit X)))
  have he : e.hom = relativeStructureChainMap d s := (exactCylinderRelativeMap_factor d P.structureData).symm
  let e' := e.copy (Homotopy.ofEq he)
  let F : HomotopyEquiv (projectiveDualChain d n neg.chain) neg.chain :=
    ⟨neg.structureData.chainMap d,neg.homotopyInverse,neg.formInv,neg.invForm⟩
  let b := orthogonalSymmetricStructure_equiv d P.structureData neg.structureData E F rfl rfl
  let b' := regradedHomotopyEquiv d (show n=(n+1)-1 by omega) b
  have hb : b'.hom = s.boundaryStructure.chainMap d :=
    regradedHomotopyEquiv_structure d _ (exactCylinderBoundaryStructure d P.structureData) b rfl
  let b'' := b'.copy (Homotopy.ofEq hb)
  exact {
    boundaryChain := binaryChain X X
    chain := X
    boundaryBounded := binaryProjectiveChain_bounded P.bounded P.bounded
    bounded := P.bounded
    inclusion := cylinderBoundaryInclusion X
    relativeStructure := s
    boundaryInverse := b''.inv
    boundaryFormInv := b''.homotopyHomInvId
    boundaryInvForm := b''.homotopyInvHomId
    relativeForm := e'.hom
    relativeFormula _ := rfl
    relativeInverse := e'.inv
    relativeFormInv := e'.homotopyHomInvId
    relativeInvForm := e'.homotopyInvHomId }

omit [HasZeroObject (Karoubi C)] in
theorem symmetricLClass_regraded_boundary_zero {n : ℤ} (Q : SymmetricPoincarePair d (n+1)) :
    symmetricLClass d (cast (congrArg (SymmetricPoincareComplex d) (by omega : (n+1)-1=n)) (Q.boundary d)) = 0 := by
  let P := cast (congrArg (SymmetricPoincareComplex d) (by omega : (n+1)-1=n)) (Q.boundary d)
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  apply AddSubgroup.subset_closure
  refine SymmetricLRelation.boundary P ⟨Q,?_⟩
  change Q.boundary d = cast (congrArg (SymmetricPoincareComplex d) (by omega : n=(n+1)-1)) P
  change Q.boundary d = cast _ (cast _ (Q.boundary d))
  rw [cast_cast]
  rfl

theorem negativeSymmetricComplex_class {n : ℤ} (P : SymmetricPoincareComplex d n) :
    symmetricLClass d (negativeSymmetricComplex d P) = -symmetricLClass d P := by
  let Q := exactCylinderPair d P
  let P' := cast (congrArg (SymmetricPoincareComplex d) (by omega : (n+1)-1=n)) (Q.boundary d)
  have hzero : symmetricLClass d P' = 0 := symmetricLClass_regraded_boundary_zero d Q
  have he : symmetricLClass d P' = symmetricLClass d (orthogonalPoincareComplex d P (negativeSymmetricComplex d P)) := by
    apply symmetricLClass_of_same_pairing
    · exact castPoincareComplex_chain d (show (n+1)-1=n by omega) (Q.boundary d)
    · refine (castPoincareComplex_pairing d (show (n+1)-1=n by omega) (Q.boundary d)).trans ?_
      change HEq (quasiOfSymmetric d (cast (congrArg (SymmetricStructure d (binaryChain P.chain P.chain))
        (by omega : n=(n+1)-1)) (exactCylinderBoundaryStructure d P.structureData))) _
      let hdeg : n=(n+1)-1 := by omega
      exact (heq_of_eq (castSymmetricStructure_quasi d hdeg (exactCylinderBoundaryStructure d P.structureData))).trans
        (cast_heq (congrArg (QuasiSymmetricStructure d (binaryChain P.chain P.chain)) hdeg)
          (quasiOfSymmetric d (exactCylinderBoundaryStructure d P.structureData)))
  rw [he,orthogonalPoincareComplex_class] at hzero
  exact eq_neg_of_add_eq_zero_right hzero

end Cylinder

end Novikov.AdditiveAdjoint
