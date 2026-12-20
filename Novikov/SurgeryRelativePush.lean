module

public import Novikov.SurgeryRelative
public import Novikov.SurgeryCone
public import Novikov.SurgeryDualHomotopy

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex HomologicalComplex.homotopyCofiber

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)

set_option backward.isDefEq.respectTransparency false in
def pushRelativeRight {X Y Z : ProjectiveChain (C:=C)}
    {f : X ⟶ Y} {n : ℤ} (g : Y ⟶ Z) (s : RelativeSymmetricStructure d f n) :
    RelativeSymmetricStructure d (f≫g) n where
  boundaryStructure := s.boundaryStructure
  leading := pushPairing d g n s.leading
  higher k := pushPairing d g _ (s.higher k)
  leadingBoundary := by rw [pushPairing_boundary,s.leadingBoundary,pushPairing_comp]
  firstBoundary q := by
    let b : GradedPairing d Y (n+1) := s.higher 0
    change pairingBoundary d Z (n+1) (pushPairing d g (n+1) b) ⟨q.val,by have := q.property; omega⟩ = _
    rw [pushPairing_boundary,pushPairing_comp,pushPairing_transpose]
    have h := s.firstBoundary q
    let i := q.val.1
    let j := q.val.2
    have H := congrArg (fun z : projectiveDualObj d (Y.X i) ⟶ Y.X j =>
      (projectiveAdjoint d (g.f i))≫z≫g.f j) h
    simpa only [pushPairing,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
      comp_add,add_comp,comp_neg,neg_comp,Preadditive.comp_sub,Preadditive.sub_comp] using H
  higherBoundary k q := by
    rw [pushPairing_boundary,pushPairing_comp,pushPairing_transpose]
    have h := s.higherBoundary k q
    let i := q.val.1
    let j := q.val.2
    have H := congrArg (fun z : projectiveDualObj d (Y.X i) ⟶ Y.X j =>
      (projectiveAdjoint d (g.f i))≫z≫g.f j) h
    simpa only [pushPairing,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
      comp_add,add_comp,comp_neg,neg_comp,comp_zsmul,zsmul_comp] using H

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable [HasFiniteBiproducts C]

def pushRelativeConeRight {X Y Z : ProjectiveChain (C:=C)}
    (f : X ⟶ Y) (g : Y ⟶ Z) : homotopyCofiber f ⟶ homotopyCofiber (f≫g) :=
  chainConeMap (𝟙 X) g (by rw [Category.id_comp])

set_option backward.isDefEq.respectTransparency false in
theorem pushRelativeRight_component {X Y Z : ProjectiveChain (C:=C)}
    {f : X ⟶ Y} {n : ℤ} (g : Y ⟶ Z) (s : RelativeSymmetricStructure d f n) (i : ℤ) :
    (pushRelativeRight d g s).relativeComponent d i =
      (projectiveDualChainMap d n g).f i ≫ s.relativeComponent d i ≫ (pushRelativeConeRight f g).f i := by
  let h : (ComplexShape.down ℤ).Rel i (i-1) := by change i-1+1=i; omega
  change (orientationSign (n-i+1) •
      (projectiveAdjoint d (f.f (n-i)≫g.f (n-i))≫
        s.boundaryStructure.leading ⟨(n-i,i-1),by dsimp; omega⟩))≫inlX (f≫g) (i-1) i h+
      (projectiveAdjoint d (g.f (n-i))≫s.leading ⟨(n-i,i),by dsimp; omega⟩≫g.f i)≫
        inrX (f≫g) i =
    projectiveAdjoint d (g.f (n-i))≫s.relativeComponent d i≫(pushRelativeConeRight f g).f i
  rw [projectiveAdjoint_comp]
  unfold RelativeSymmetricStructure.relativeComponent pushRelativeConeRight
  simp only [add_comp,comp_add,Category.assoc,chainConeMap_inr]
  have hl := chainConeMap_inl (𝟙 X) g (f:=f) (f':=f≫g) (by rw [Category.id_comp]) h
  simp only [id_f,Category.id_comp] at hl
  rw [hl]
  simp only [zsmul_comp,comp_zsmul,Category.assoc]

set_option backward.isDefEq.respectTransparency false in
def pushPoincarePairRight {n : ℤ} (p : SymmetricPoincarePair d n)
    {Z : ProjectiveChain (C:=C)} (e : HomotopyEquiv p.chain Z)
    (hZ : boundedProjectiveChain Z) : SymmetricPoincarePair d n := by
  let eU : HomotopyEquiv (projectiveDualChain d n p.chain) (homotopyCofiber p.inclusion) :=
    ⟨p.relativeForm,p.relativeInverse,p.relativeFormInv,p.relativeInvForm⟩
  let eC : HomotopyEquiv (homotopyCofiber p.inclusion) (homotopyCofiber (p.inclusion≫e.hom)) :=
    chainConeMapHomotopyEquiv (HomotopyEquiv.refl p.boundaryChain) e (by rw [HomotopyEquiv.refl_hom,Category.id_comp])
  let E := (projectiveDualChainHomotopyEquiv d n e).trans (eU.trans eC)
  refine
    { boundaryChain := p.boundaryChain
      chain := Z
      boundaryBounded := p.boundaryBounded
      bounded := hZ
      inclusion := p.inclusion≫e.hom
      relativeStructure := pushRelativeRight d e.hom p.relativeStructure
      boundaryInverse := p.boundaryInverse
      boundaryFormInv := p.boundaryFormInv
      boundaryInvForm := p.boundaryInvForm
      relativeForm := E.hom
      relativeFormula := ?_
      relativeInverse := E.inv
      relativeFormInv := E.homotopyHomInvId
      relativeInvForm := E.homotopyInvHomId }
  intro i
  have hE : eC.hom=pushRelativeConeRight p.inclusion e.hom := rfl
  change (projectiveDualChainMap d n e.hom).f i ≫ p.relativeForm.f i ≫ eC.hom.f i=_
  rw [p.relativeFormula i,hE]
  exact (pushRelativeRight_component d e.hom p.relativeStructure i).symm

@[simp] theorem pushPoincarePairRight_boundary {n : ℤ} (p : SymmetricPoincarePair d n)
    {Z : ProjectiveChain (C:=C)} (e : HomotopyEquiv p.chain Z)
    (hZ : boundedProjectiveChain Z) :
    (pushPoincarePairRight d p e hZ).boundary d=p.boundary d := rfl

end Novikov.AdditiveAdjoint
