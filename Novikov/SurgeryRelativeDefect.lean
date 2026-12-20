module

public import Novikov.SurgeryRelativeSeed

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex HomologicalComplex.homotopyCofiber
open scoped ZeroObject

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C) (p : SymmetricPoincarePair d 1)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {t : ℤ} (ht : 1 < t) (hTop : ∀ j, t < j → IsZero (p.chain.X j))
  (hX : ∀ j : ℤ, j ≠ 0 → IsZero (p.boundaryChain.X j))
  (hs : gradedTranspose d p.chain 1 p.relativeStructure.leading=p.relativeStructure.leading)
  (hb : gradedTranspose d p.boundaryChain 0 p.relativeStructure.boundaryStructure.leading=
    p.relativeStructure.boundaryStructure.leading)
  (hh : ∀ k, p.relativeStructure.boundaryStructure.higher k=0)

abbrev relativeSurgeryHighMap :
    relativeSurgeryTopDefect d p (t:=t) ⟶ relativeSurgeryTopQuotient d p (t:=t) :=
  (relativeSurgeryOldDefectEquiv d p ht hTop hX).hom≫
    (relativeSurgeryDefectOldSplitting d p ht hTop hX hs hb hh).left≫
    (relativeSurgeryDefectNewSplitting d p ht hTop hX hs hb).right

abbrev relativeSurgeryLowMap :
    relativeSurgeryLowDefect d p (t:=t) ⟶ degreeShiftUp (relativeTopDual d p t) :=
  (relativeSurgeryLowSplitting d p ht hTop hX hs hb).left≫
    (relativeSurgeryDefectNewSplitting d p ht hTop hX hs hb).left≫
    (relativeSurgeryDefectOldSplitting d p ht hTop hX hs hb hh).right

set_option backward.isDefEq.respectTransparency false in
theorem relativeSurgeryOldDefectEquiv_component (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel i j) :
    (relativeSurgeryOldDefectEquiv d p ht hTop hX).hom.f i =
      eqToHom (congrArg (projectiveDualChain d 1 (degreeShiftUp (relativeTopDual d p t))).X
        (show i-1=j by have h : j+1=i := hij; omega))≫
      (projectiveDualChainMap d 1 (coneShiftProjection (relativeTopInteriorMap d p ht hTop hX))).f j≫
      inlX (relativeSurgeryOldDefectMap d p ht hTop hX) j i hij := by
  unfold relativeSurgeryOldDefectEquiv
  change (coneSplitEpiKernelEquiv (dualDegreewiseSplit d
    (coneShiftSplitting (relativeTopInteriorMap d p ht hTop hX)) 1)).hom.f i≫
      (chainConeMap (𝟙 _) p.relativeForm _).f i = _
  rw [coneSplitEpiKernelEquiv_component _ i j hij,Category.assoc,Category.assoc,
    chainConeMap_inl,HomologicalComplex.id_f,Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
theorem relativeSurgeryHighMap_component (i : ℤ) :
    (relativeSurgeryHighMap d p ht hTop hX hs hb hh).f i =
      (projectiveDualChainMap d 1 (coneShiftProjection (relativeTopInteriorMap d p ht hTop hX))).f (i-1)≫
      pairingHomotopyComponent d _ 1 (relativeSurgeryCorrection d p ht hTop hX) (i-1) i≫
      (relativeSurgeryQuotient d p ht hTop hX).f i := by
  let hij : (ComplexShape.down ℤ).Rel i (i-1) := by change i-1+1=i; omega
  change (relativeSurgeryOldDefectEquiv d p ht hTop hX).hom.f i≫
    ((relativeSurgeryOldDefectSplitting d p ht hTop hX).left.f i≫
      (relativeSurgeryDefectIso d p ht hTop hX hs hb hh).hom.f i)≫
    (relativeSurgeryDefectNewSplitting d p ht hTop hX hs hb).right.f i = _
  rw [relativeSurgeryOldDefectEquiv_component d p ht hTop hX i (i-1) hij,
    eqToHom_refl,Category.id_comp,Category.assoc,← Category.assoc (inlX _ _ _ _)]
  unfold relativeSurgeryOldDefectSplitting relativeSurgeryDefectNewSplitting
    DegreewiseSplit.left DegreewiseSplit.right
  rw [chainConeMap_inl_assoc,HomologicalComplex.id_f,Category.id_comp]
  unfold relativeSurgeryDefectIso
  rw [Category.assoc,chainConeHomotopyIso_hom_inl_assoc,add_comp,coneRightProjection_inl,zero_add,
    relativeSurgeryCompareHomotopy_hom]
  simp only [Category.assoc,coneRightProjection_inr]

set_option backward.isDefEq.respectTransparency false in
theorem relativeSurgeryLowMap_component (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel i j) :
    inlX (0 : relativeTopDual d p t ⟶ 0) j i hij≫
      (relativeSurgeryLowMap d p ht hTop hX hs hb hh).f i =
      (projectiveDualChainMap d 1 (relativeSurgeryQuotient d p ht hTop hX)).f j≫
        (-(pairingHomotopyComponent d _ 1 (relativeSurgeryCorrection d p ht hTop hX) j i))≫
        (coneShiftProjection (relativeTopInteriorMap d p ht hTop hX)).f i := by
  change _≫(relativeSurgeryLowSplitting d p ht hTop hX hs hb).left.f i≫
    (relativeSurgeryDefectNewSplitting d p ht hTop hX hs hb).left.f i≫
    (relativeSurgeryDefectIso d p ht hTop hX hs hb hh).inv.f i≫
    (relativeSurgeryOldDefectSplitting d p ht hTop hX).right.f i = _
  unfold relativeSurgeryLowSplitting relativeSurgeryDefectNewSplitting relativeSurgeryOldDefectSplitting
    relativeSurgeryNewDualSplitting DegreewiseSplit.left DegreewiseSplit.right
  rw [chainConeMap_inl_assoc,chainConeMap_inl_assoc,HomologicalComplex.id_f,Category.id_comp]
  unfold relativeSurgeryDefectIso
  rw [chainConeHomotopyIso_inv_inl_assoc,add_comp,coneRightProjection_inl,zero_add,
    relativeSurgeryCompareHomotopy_hom]
  simp only [← neg_comp,Category.assoc,coneRightProjection_inr]

end Novikov.AdditiveAdjoint
