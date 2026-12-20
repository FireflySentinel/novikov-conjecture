module

public import Novikov.SurgeryLefschetz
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
def relativeLefschetzTargetEquiv {X Y : ProjectiveChain (C := C)} (f : X ⟶ Y) :
    HomotopyEquiv (HomologicalComplex.homotopyCofiber (inr f)) (degreeShiftUp X) :=
  let s := coneShiftSplitting f
  let h := coneSplitMonoQuotientMap_equiv s
  Classical.choose h

set_option backward.isDefEq.respectTransparency false in
omit [HasZeroObject (Karoubi C)] in
theorem relativeLefschetzTargetEquiv_hom {X Y : ProjectiveChain (C := C)} (f : X ⟶ Y) :
    (relativeLefschetzTargetEquiv f).hom = coneSplitMonoQuotientMap (coneShiftSplitting f) :=
  Classical.choose_spec (coneSplitMonoQuotientMap_equiv (coneShiftSplitting f))

set_option backward.isDefEq.respectTransparency false in
def relativeLefschetzSourceEquiv {X Y : ProjectiveChain (C := C)} (f : X ⟶ Y) :
    HomotopyEquiv (degreeShiftUp (projectiveDualChain d 0 X))
      (HomologicalComplex.homotopyCofiber (projectiveDualChainMap d 1 (inr f))) :=
  (HomotopyEquiv.ofIso (dualOneOfShiftIso d X).symm |> degreeShiftUpHomotopyEquiv).trans
    (coneSplitEpiKernelEquiv (dualDegreewiseSplit d (coneShiftSplitting f) 1))

omit [HasZeroObject (Karoubi C)] in
set_option backward.isDefEq.respectTransparency false in
theorem dualOneOfShiftComponent_fst_retract {X Y : ProjectiveChain (C := C)} (f : X ⟶ Y) (i : ℤ) :
    (dualOneOfShiftComponent d X i).inv ≫ (projectiveDualChainMap d 1 (coneShiftProjection f)).f i ≫
        coneDualRetract d f i = 𝟙 ((projectiveDualChain d 0 X).X i) := by
  let a := 1-i
  let b := a-1
  have h : (ComplexShape.down ℤ).Rel a b := by change (1-i-1)+1=1-i; omega
  let t := dualOneOfShiftComponent d X i
  change t.inv ≫ projectiveAdjoint d (fstX f a b h) ≫ projectiveAdjoint d (inlX f b a h) ≫ t.hom = _
  rw [← Category.assoc (projectiveAdjoint d (fstX f a b h)),← projectiveAdjoint_comp,inlX_fstX,
    projectiveAdjoint_id,Category.id_comp,Iso.inv_hom_id]

set_option backward.isDefEq.respectTransparency false in
theorem relativeLefschetzSourceEquiv_component {X Y : ProjectiveChain (C := C)} (f : X ⟶ Y) (i : ℤ) :
    (relativeLefschetzSourceEquiv d f).hom.f i =
      (dualOneOfShiftComponent d X (i-1)).inv ≫
        (projectiveDualChainMap d 1 (coneShiftProjection f)).f (i-1) ≫
          inlX (projectiveDualChainMap d 1 (inr f)) (i-1) i
            (by change i-1+1=i; omega) := by
  let h : (ComplexShape.down ℤ).Rel i (i-1) := by change i-1+1=i; omega
  let s := dualDegreewiseSplit d (coneShiftSplitting f) 1
  change (dualOneOfShiftComponent d X (i-1)).inv ≫ (coneSplitEpiKernelEquiv s).hom.f i = _
  rw [coneSplitEpiKernelEquiv_component s i (i-1) h,eqToHom_refl,Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
theorem relativeLefschetzCofibers_hom {X Y : ProjectiveChain (C := C)} {f : X ⟶ Y}
    (s : RelativeSymmetricStructure d f 1)
    (hs : gradedTranspose d X 0 s.boundaryStructure.leading=s.boundaryStructure.leading)
    (ht : gradedTranspose d Y 1 s.leading=s.leading) :
    (relativeLefschetzSourceEquiv d f).hom ≫
      chainConeMapOfHomotopy (relativeLefschetzHomotopy d s hs ht) ≫ (relativeLefschetzTargetEquiv f).hom =
        degreeShiftUpMap (s.boundaryStructure.chainMap d) := by
  let p := coneShiftProjection f
  let q := coneSplitMonoQuotientMap (coneShiftSplitting f)
  let H := relativeLefschetzHomotopy d s hs ht
  rw [relativeLefschetzTargetEquiv_hom]
  apply HomologicalComplex.Hom.ext
  funext i
  let j := i-1
  have hij : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
  change (relativeLefschetzSourceEquiv d f).hom.f i ≫ (chainConeMapOfHomotopy H).f i ≫ q.f i =
    (s.boundaryStructure.chainMap d).f j
  rw [relativeLefschetzSourceEquiv_component,Category.assoc,Category.assoc,
    chainConeMapOfHomotopy_inl_assoc H hij,add_comp,Category.assoc,Category.assoc,
    coneSplitMonoQuotientMap_inl,comp_zero,zero_add,coneSplitMonoQuotientMap_inr]
  change (dualOneOfShiftComponent d X j).inv ≫ (projectiveDualChainMap d 1 p).f j ≫
      relativeLefschetzHomotopyComponent d s j i ≫ p.f i = _
  rw [relativeLefschetzHomotopyComponent_rel d s j i hij]
  simp only [Category.assoc]
  change (dualOneOfShiftComponent d X j).inv ≫ (projectiveDualChainMap d 1 p).f j ≫
      coneDualRetract d f j ≫ (s.boundaryStructure.chainMap d).f j ≫
        inlX f j i hij ≫ fstX f i j hij = _
  rw [inlX_fstX,Category.comp_id]
  calc
    _ = ((dualOneOfShiftComponent d X j).inv ≫ (projectiveDualChainMap d 1 p).f j ≫
        coneDualRetract d f j) ≫ (s.boundaryStructure.chainMap d).f j := by simp only [Category.assoc]
    _ = _ := by rw [dualOneOfShiftComponent_fst_retract d f j,Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
def relativeLefschetzBoundaryEquiv {X Y : ProjectiveChain (C := C)} {f : X ⟶ Y}
    (s : RelativeSymmetricStructure d f 1)
    (hs : gradedTranspose d X 0 s.boundaryStructure.leading=s.boundaryStructure.leading)
    (ht : gradedTranspose d Y 1 s.leading=s.leading)
    (e : HomotopyEquiv (projectiveDualChain d 1 Y) (HomologicalComplex.homotopyCofiber f))
    (he : e.hom = relativeStructureChainMap d s) : HomotopyEquiv (projectiveDualChain d 0 X) X := by
  let a := (projectiveDualChainHomotopyEquiv d 1 e).trans
    (HomotopyEquiv.ofIso (projectiveDoubleDualOneIso d Y))
  let H := relativeLefschetzHomotopy d s hs ht
  have ha : a.hom = relativeLefschetzTranspose d s := by
    change projectiveDualChainMap d 1 e.hom ≫ (projectiveDoubleDualOneIso d Y).hom = _
    rw [he]
    rfl
  let e' := e.copy (Homotopy.ofEq he)
  let a' := a.copy (Homotopy.ofEq ha)
  let w := chainConeMapOfHomotopyEquiv a' e' H
  let r := (relativeLefschetzSourceEquiv d f).trans (w.trans (relativeLefschetzTargetEquiv f))
  exact degreeShiftUp_reflectHomotopyEquiv (s.boundaryStructure.chainMap d) r
    (relativeLefschetzCofibers_hom d s hs ht)

end Novikov.AdditiveAdjoint
