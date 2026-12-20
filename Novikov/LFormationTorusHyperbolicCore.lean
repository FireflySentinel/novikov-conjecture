module

public import Novikov.SurgeryOddCylinder
public import Novikov.SurgeryPairingHomotopy
public import Novikov.SurgerySplitConeMaps

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex.homotopyCofiber

namespace Novikov.AdditiveAdjoint

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  [HasZeroObject (Karoubi C)] (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

section Cross

variable {X A B : ProjectiveChain (C:=C)} (a : A ⟶ X) (b : B ⟶ X) (r : X ⟶ A) (s : X ⟶ B)
  (har : a≫r=𝟙 A) (hbs : b≫s=𝟙 B) (has : a≫s=0) (hbr : b≫r=0)
  (ht : r≫a+s≫b=𝟙 X)

include har hbs has hbr ht in
def hyperbolicOddSplitting : DegreewiseSplit b r where
  retract i := s.f i
  sectionHom i := a.f i
  inclusion_retract i := congrArg (fun z : B ⟶ B => z.f i) hbs
  section_projection i := congrArg (fun z : A ⟶ A => z.f i) har
  inclusion_projection i := congrArg (fun z : B ⟶ A => z.f i) hbr
  section_retract i := congrArg (fun z : A ⟶ B => z.f i) has
  split_identity i := by
    have h := congrArg (fun z : X ⟶ X => z.f i) ht
    change r.f i≫a.f i+s.f i≫b.f i=𝟙 _ at h
    exact (add_comm _ _).trans h

variable (e : HomotopyEquiv (projectiveDualChain d 1 X) X)
  (hA : projectiveDualChainMap d 1 r≫e.hom≫r=0) (hB : projectiveDualChainMap d 1 s≫e.hom≫s=0)

def hyperbolicOddCross : projectiveDualChain d 1 A ⟶ B := projectiveDualChainMap d 1 r≫e.hom≫s

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
include hA ht in
set_option backward.isDefEq.respectTransparency false in
theorem hyperbolicOddCross_left : hyperbolicOddCross d r s e≫b=projectiveDualChainMap d 1 r≫e.hom := by
  let u := projectiveDualChainMap d 1 r≫e.hom
  unfold hyperbolicOddCross
  rw [← Category.assoc (projectiveDualChainMap d 1 r) e.hom s]
  change (u≫s)≫b=u
  have h : u≫(r≫a+s≫b)=u := by rw [ht,Category.comp_id]
  rw [comp_add,← Category.assoc u r,← Category.assoc u s] at h
  have hA' : u≫r=0 := by
    dsimp only [u]
    rw [Category.assoc]
    exact hA
  rw [hA',zero_comp,zero_add] at h
  exact h

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
include hB ht in
set_option backward.isDefEq.respectTransparency false in
theorem hyperbolicOddCross_right : projectiveDualChainMap d 1 a≫hyperbolicOddCross d r s e=e.hom≫s := by
  let u := e.hom≫s
  have hsum : projectiveDualChainMap d 1 a≫projectiveDualChainMap d 1 r+
      projectiveDualChainMap d 1 b≫projectiveDualChainMap d 1 s=𝟙 _ := by
    rw [← projectiveDualChainMap_comp,← projectiveDualChainMap_comp,← projectiveDualChainMap_add,ht,projectiveDualChainMap_id]
  have h : (projectiveDualChainMap d 1 a≫projectiveDualChainMap d 1 r+
      projectiveDualChainMap d 1 b≫projectiveDualChainMap d 1 s)≫u=u := by rw [hsum,Category.id_comp]
  rw [add_comp,Category.assoc,Category.assoc] at h
  change projectiveDualChainMap d 1 s≫u=0 at hB
  rw [hB,comp_zero,add_zero] at h
  exact h

include har hbs ht hA hB in
set_option backward.isDefEq.respectTransparency false in
def hyperbolicOddCrossEquiv : HomotopyEquiv (projectiveDualChain d 1 A) B where
  hom := hyperbolicOddCross d r s e
  inv := b≫e.inv≫projectiveDualChainMap d 1 a
  homotopyHomInvId := by
    rw [← Category.assoc,← Category.assoc,hyperbolicOddCross_left d a b r s ht e hA]
    let H := (e.homotopyHomInvId.compLeft (projectiveDualChainMap d 1 r)).compRight (projectiveDualChainMap d 1 a)
    simpa only [Category.assoc,Category.comp_id,← projectiveDualChainMap_comp,har,projectiveDualChainMap_id] using H
  homotopyInvHomId := by
    rw [Category.assoc,Category.assoc,hyperbolicOddCross_right d a b r s ht e hB]
    let H := (e.homotopyInvHomId.compLeft b).compRight s
    simpa only [Category.assoc,Category.comp_id,hbs] using H

end Cross

variable (p : SymmetricPoincareComplex d 1)
  (hs : gradedTranspose d p.chain 1 p.structureData.leading=p.structureData.leading)
  (hz : ∀ j, p.structureData.higher j=0)

section Pair

variable {A B : ProjectiveChain (C:=C)} (a : A ⟶ p.chain) (b : B ⟶ p.chain)
  (r : p.chain ⟶ A) (s : p.chain ⟶ B)
  (har : a≫r=𝟙 A) (hbs : b≫s=𝟙 B) (has : a≫s=0) (hbr : b≫r=0) (ht : r≫a+s≫b=𝟙 p.chain)
  (hA : pushPairing d r 1 p.structureData.leading=0) (hB : pushPairing d s 1 p.structureData.leading=0)

def hyperbolicOddRelativeStructure : RelativeSymmetricStructure d r 2 :=
  relativeSymmetricPairingStructure d p.structureData.leading p.structureData.leadingCycle hs 0
    (by change pairingBoundary d A 2 0=pushPairing d r 1 p.structureData.leading; rw [map_zero,hA]) (map_zero _)

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
include hA in
theorem hyperbolicOddDiagLeft : projectiveDualChainMap d 1 r≫p.structureData.chainMap d≫r=0 := by
  apply HomologicalComplex.Hom.ext
  funext i
  have h := congrFun hA ⟨(1-i,i),by omega⟩
  exact h

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
include hB in
theorem hyperbolicOddDiagRight : projectiveDualChainMap d 1 s≫p.structureData.chainMap d≫s=0 := by
  apply HomologicalComplex.Hom.ext
  funext i
  have h := congrFun hB ⟨(1-i,i),by omega⟩
  exact h

include hs har hbs has hbr ht hA in
set_option backward.isDefEq.respectTransparency false in
theorem hyperbolicOddRelativeMap_factor :
    let E : HomotopyEquiv (projectiveDualChain d 1 p.chain) p.chain :=
      ⟨p.structureData.chainMap d,p.homotopyInverse,p.formInv,p.invForm⟩
    relativeStructureChainMap d (hyperbolicOddRelativeStructure d p hs r hA)=
      (dualDegreeShiftIso d 1 A).hom≫degreeShiftUpMap (hyperbolicOddCross d r s E)≫
        (coneSplitEpiKernelEquiv (hyperbolicOddSplitting a b r s har hbs has hbr ht)).hom := by
  dsimp only
  apply HomologicalComplex.Hom.ext
  funext i
  let j := i-1
  let z := 2-i
  have hij : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
  have hzj : z=1-j := by dsimp [z,j]; omega
  let D := hyperbolicOddSplitting a b r s har hbs has hbr ht
  let E : HomotopyEquiv (projectiveDualChain d 1 p.chain) p.chain :=
    ⟨p.structureData.chainMap d,p.homotopyInverse,p.formInv,p.invForm⟩
  change (hyperbolicOddRelativeStructure d p hs r hA).relativeComponent d i=
    (dualDegreeShiftComponent d 1 A i).hom≫(hyperbolicOddCross d r s E).f j≫(coneSplitEpiKernelEquiv D).hom.f i
  rw [coneSplitEpiKernelEquiv_component D i j hij,eqToHom_refl,Category.id_comp]
  have hcross := congrArg (fun k : projectiveDualChain d 1 A ⟶ p.chain => k.f j)
    (hyperbolicOddCross_left d a b r s ht E (hyperbolicOddDiagLeft d p r hA))
  change (hyperbolicOddCross d r s E).f j≫b.f j=((projectiveDualChainMap d 1 r)≫p.structureData.chainMap d).f j at hcross
  have hT (z j : ℤ) (he : z=1-j) :
      eqToHom (congrArg (fun q=>projectiveDualObj d (A.X q)) he)≫
        ((projectiveDualChainMap d 1 r)≫p.structureData.chainMap d).f j=
      projectiveAdjoint d (r.f z)≫p.structureData.leading ⟨(z,j),by omega⟩ := by
    subst z
    rw [eqToHom_refl,Category.id_comp]
    rfl
  change (orientationSign (2-i+1) • (projectiveAdjoint d (r.f z)≫p.structureData.leading ⟨(z,j),by dsimp [z,j]; omega⟩))≫
      inlX r j i hij+(0 : projectiveDualObj d (A.X z) ⟶ A.X i)≫inrX r i=
    ((orientationSign (2-i+1) • 𝟙 (projectiveDualObj d (A.X z)))≫
      eqToHom (congrArg (fun q=>projectiveDualObj d (A.X q)) hzj))≫
      (hyperbolicOddCross d r s E).f j≫b.f j≫inlX r j i hij
  rw [zero_comp,add_zero]
  simp only [zsmul_comp,Category.assoc,Category.id_comp]
  have hT' : eqToHom (congrArg (fun q=>projectiveDualObj d (A.X q)) hzj)≫
      ((hyperbolicOddCross d r s E).f j≫b.f j)=
      projectiveAdjoint d (r.f z)≫p.structureData.leading ⟨(z,j),by dsimp [z,j]; omega⟩ := by
    rw [hcross]
    exact hT z j hzj
  exact congrArg (orientationSign (2-i+1) • ·)
    (by simpa only [Category.assoc] using congrArg (fun q=>q≫inlX r j i hij) hT'.symm)

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
include hs hz in
theorem hyperbolicOddRelativeBoundary_eq :
    (hyperbolicOddRelativeStructure d p hs r hA).boundaryStructure=p.structureData := by
  apply symmetricStructure_eq_of_components d
  · rfl
  · intro n
    exact (hz n).symm

set_option backward.isDefEq.respectTransparency false in
include hs hz har hbs has hbr ht hA hB in
def hyperbolicOddPair (hBound : boundedProjectiveChain A) : SymmetricPoincarePair d 2 := by
  let E : HomotopyEquiv (projectiveDualChain d 1 p.chain) p.chain :=
    ⟨p.structureData.chainMap d,p.homotopyInverse,p.formInv,p.invForm⟩
  let Bcross := hyperbolicOddCrossEquiv d a b r s har hbs ht E
    (hyperbolicOddDiagLeft d p r hA) (hyperbolicOddDiagRight d p s hB)
  let D := hyperbolicOddSplitting a b r s har hbs has hbr ht
  let S := hyperbolicOddRelativeStructure d p hs r hA
  let α := (HomotopyEquiv.ofIso (dualDegreeShiftIso d 1 A)).trans
    ((degreeShiftUpHomotopyEquiv Bcross).trans (coneSplitEpiKernelEquiv D))
  have hα : α.hom=relativeStructureChainMap d S :=
    (hyperbolicOddRelativeMap_factor d p hs a b r s har hbs has hbr ht hA).symm
  let α' := α.copy (Homotopy.ofEq hα)
  have hE : E.hom=S.boundaryStructure.chainMap d :=
    congrArg (fun q : SymmetricStructure d p.chain 1=>q.chainMap d) (hyperbolicOddRelativeBoundary_eq d p hs hz r hA).symm
  let E' := E.copy (Homotopy.ofEq hE)
  exact {
    boundaryChain := p.chain
    chain := A
    boundaryBounded := p.bounded
    bounded := hBound
    inclusion := r
    relativeStructure := S
    boundaryInverse := E'.inv
    boundaryFormInv := E'.homotopyHomInvId
    boundaryInvForm := E'.homotopyInvHomId
    relativeForm := α'.hom
    relativeFormula _ := rfl
    relativeInverse := α'.inv
    relativeFormInv := α'.homotopyHomInvId
    relativeInvForm := α'.homotopyInvHomId }

include hs hz har hbs has hbr ht hA hB in
set_option backward.isDefEq.respectTransparency false in
theorem hyperbolicOddClass_zero (hBound : boundedProjectiveChain A) : symmetricLClass d p=0 := by
  let q := hyperbolicOddPair d p hs hz a b r s har hbs has hbr ht hA hB hBound
  have hq : (q.boundary d).equivalent d p := by
    refine ⟨HomotopyEquiv.refl _,?_⟩
    change structureHomotopic d (pushSymmetricStructure d (𝟙 p.chain) q.relativeStructure.boundaryStructure) p.structureData
    rw [pushSymmetricStructure_id]
    change structureHomotopic d (hyperbolicOddRelativeStructure d p hs r hA).boundaryStructure p.structureData
    rw [hyperbolicOddRelativeBoundary_eq d p hs hz r hA]
    exact structureHomotopic_refl d _
  exact (symmetricLClass_equivalent d _ _ hq).symm.trans (symmetricLClass_oddPoincarePair_zero d q)

end Pair

end Novikov.AdditiveAdjoint
