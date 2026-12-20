module

public import Novikov.SurgeryOddLefschetz
public import Novikov.SurgeryLefschetzEquivalence
public import Novikov.SurgerySplitConeMaps

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex.homotopyCofiber

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
variable [HasZeroObject (Karoubi C)] (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

set_option backward.isDefEq.respectTransparency false in
def oddRelativeLefschetzSourceEquiv {X Y : ProjectiveChain (C := C)} (f : X ⟶ Y) :
    HomotopyEquiv (degreeShiftUp (projectiveDualChain d 1 X))
      (HomologicalComplex.homotopyCofiber (projectiveDualChainMap d 2 (inr f))) :=
  (HomotopyEquiv.ofIso (dualDegreeOfShiftIso d 1 X).symm |> degreeShiftUpHomotopyEquiv).trans
    (coneSplitEpiKernelEquiv (dualDegreewiseSplit d (coneShiftSplitting f) 2))

omit [HasZeroObject (Karoubi C)] in
set_option backward.isDefEq.respectTransparency false in
theorem dualDegreeOneOfShiftComponent_fst_retract {X Y : ProjectiveChain (C := C)} (f : X ⟶ Y) (i : ℤ) :
    (dualDegreeOfShiftComponent d 1 X i).inv ≫ (projectiveDualChainMap d 2 (coneShiftProjection f)).f i ≫
        oddConeDualRetract d f i = 𝟙 ((projectiveDualChain d 1 X).X i) := by
  let a := 2-i
  let b := a-1
  have h : (ComplexShape.down ℤ).Rel a b := by change (2-i-1)+1=2-i; omega
  let t := dualDegreeOfShiftComponent d 1 X i
  change t.inv ≫ projectiveAdjoint d (fstX f a b h) ≫ projectiveAdjoint d (inlX f b a h) ≫ t.hom = _
  rw [← Category.assoc (projectiveAdjoint d (fstX f a b h)),← projectiveAdjoint_comp,inlX_fstX,
    projectiveAdjoint_id,Category.id_comp,Iso.inv_hom_id]

set_option backward.isDefEq.respectTransparency false in
theorem oddRelativeLefschetzSourceEquiv_component {X Y : ProjectiveChain (C := C)} (f : X ⟶ Y) (i : ℤ) :
    (oddRelativeLefschetzSourceEquiv d f).hom.f i =
      (dualDegreeOfShiftComponent d 1 X (i-1)).inv ≫
        (projectiveDualChainMap d 2 (coneShiftProjection f)).f (i-1) ≫
          inlX (projectiveDualChainMap d 2 (inr f)) (i-1) i
            (by change i-1+1=i; omega) := by
  let h : (ComplexShape.down ℤ).Rel i (i-1) := by change i-1+1=i; omega
  let s := dualDegreewiseSplit d (coneShiftSplitting f) 2
  change (dualDegreeOfShiftComponent d 1 X (i-1)).inv ≫ (coneSplitEpiKernelEquiv s).hom.f i = _
  rw [coneSplitEpiKernelEquiv_component s i (i-1) h,eqToHom_refl,Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
theorem oddRelativeLefschetzCofibers_hom {X Y : ProjectiveChain (C := C)} {f : X ⟶ Y}
    (s : RelativeSymmetricStructure d f 2)
    (hs : gradedTranspose d X 1 s.boundaryStructure.leading=s.boundaryStructure.leading)
    (ht : gradedTranspose d Y 2 s.leading=s.leading) :
    (oddRelativeLefschetzSourceEquiv d f).hom ≫
      chainConeMapOfHomotopy (oddRelativeLefschetzHomotopy d s hs ht) ≫ (relativeLefschetzTargetEquiv f).hom =
        degreeShiftUpMap (s.boundaryStructure.chainMap d) := by
  let p := coneShiftProjection f
  let q := coneSplitMonoQuotientMap (coneShiftSplitting f)
  let H := oddRelativeLefschetzHomotopy d s hs ht
  rw [relativeLefschetzTargetEquiv_hom]
  apply HomologicalComplex.Hom.ext
  funext i
  let j := i-1
  have hij : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
  change (oddRelativeLefschetzSourceEquiv d f).hom.f i ≫ (chainConeMapOfHomotopy H).f i ≫ q.f i =
    (s.boundaryStructure.chainMap d).f j
  rw [oddRelativeLefschetzSourceEquiv_component,Category.assoc,Category.assoc,
    chainConeMapOfHomotopy_inl_assoc H hij,add_comp,Category.assoc,Category.assoc,
    coneSplitMonoQuotientMap_inl,comp_zero,zero_add,coneSplitMonoQuotientMap_inr]
  change (dualDegreeOfShiftComponent d 1 X j).inv ≫ (projectiveDualChainMap d 2 p).f j ≫
      oddRelativeLefschetzHomotopyComponent d s j i ≫ p.f i = _
  rw [oddRelativeLefschetzHomotopyComponent_rel d s j i hij]
  simp only [Category.assoc]
  change (dualDegreeOfShiftComponent d 1 X j).inv ≫ (projectiveDualChainMap d 2 p).f j ≫
      oddConeDualRetract d f j ≫ (s.boundaryStructure.chainMap d).f j ≫
        inlX f j i hij ≫ fstX f i j hij = _
  rw [inlX_fstX,Category.comp_id]
  calc
    _ = ((dualDegreeOfShiftComponent d 1 X j).inv ≫ (projectiveDualChainMap d 2 p).f j ≫
        oddConeDualRetract d f j) ≫ (s.boundaryStructure.chainMap d).f j := by simp only [Category.assoc]
    _ = _ := by rw [dualDegreeOneOfShiftComponent_fst_retract d f j,Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
def oddRelativeLefschetzBoundaryEquiv {X Y : ProjectiveChain (C := C)} {f : X ⟶ Y}
    (s : RelativeSymmetricStructure d f 2)
    (hs : gradedTranspose d X 1 s.boundaryStructure.leading=s.boundaryStructure.leading)
    (ht : gradedTranspose d Y 2 s.leading=s.leading)
    (e : HomotopyEquiv (projectiveDualChain d 2 Y) (HomologicalComplex.homotopyCofiber f))
    (he : e.hom = relativeStructureChainMap d s) : HomotopyEquiv (projectiveDualChain d 1 X) X := by
  let a := (projectiveDualChainHomotopyEquiv d 2 e).trans
    (HomotopyEquiv.ofIso (projectiveDoubleDualTwoIso d Y))
  let H := oddRelativeLefschetzHomotopy d s hs ht
  have ha : a.hom = oddRelativeLefschetzTranspose d s := by
    change projectiveDualChainMap d 2 e.hom ≫ (projectiveDoubleDualTwoIso d Y).hom = _
    rw [he]
    rfl
  let e' := e.copy (Homotopy.ofEq he)
  let a' := a.copy (Homotopy.ofEq ha)
  let w := chainConeMapOfHomotopyEquiv a' e' H
  let r := (oddRelativeLefschetzSourceEquiv d f).trans (w.trans (relativeLefschetzTargetEquiv f))
  exact degreeShiftUp_reflectHomotopyEquiv (s.boundaryStructure.chainMap d) r
    (oddRelativeLefschetzCofibers_hom d s hs ht)

end Novikov.AdditiveAdjoint
