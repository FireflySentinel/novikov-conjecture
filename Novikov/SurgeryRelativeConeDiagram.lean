module

public import Novikov.SurgeryRelativeComparison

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

theorem relativeSurgeryCompareInclusion_oldProjection :
    relativeSurgeryCompareInclusion d p ht hTop hX≫
      coneShiftProjection (relativeTopInteriorMap d p ht hTop hX) = 0 := by
  rw [relativeSurgeryCompareInclusion,Category.assoc,
    (coneShiftSplitting (relativeTopInteriorMap d p ht hTop hX)).chain_comp_zero,comp_zero]

theorem relativeSurgeryCompareInclusion_newProjection :
    relativeSurgeryCompareInclusion d p ht hTop hX≫relativeSurgeryQuotient d p ht hTop hX = 0 := by
  unfold relativeSurgeryCompareInclusion
  rw [← relativeSurgeryInclusion_compare, Category.assoc,
    (relativeSurgeryQuotientSplitting d p ht hTop hX).chain_comp_zero,comp_zero]

abbrev relativeSurgeryOldConeProjection :=
  coneRightProjection (relativeSurgeryCompareInclusion d p ht hTop hX)
    (coneShiftProjection (relativeTopInteriorMap d p ht hTop hX))
    (relativeSurgeryCompareInclusion_oldProjection d p ht hTop hX)

abbrev relativeSurgeryNewConeProjection :=
  coneRightProjection (relativeSurgeryCompareInclusion d p ht hTop hX)
    (relativeSurgeryQuotient d p ht hTop hX)
    (relativeSurgeryCompareInclusion_newProjection d p ht hTop hX)

def relativeSurgeryOldConeSplitting :
    DegreewiseSplit (relativeSurgeryOldToCompare d p ht hTop hX) (relativeSurgeryOldConeProjection d p ht hTop hX) :=
  coneRightSplitting (coneShiftSplitting (relativeTopInteriorMap d p ht hTop hX)) rfl

def relativeSurgeryNewConeSplitting :
    DegreewiseSplit (relativeSurgeryNewToCompare d p ht hTop hX) (relativeSurgeryNewConeProjection d p ht hTop hX) :=
  coneRightSplitting (relativeSurgeryQuotientSplitting d p ht hTop hX)
    (relativeSurgeryInclusion_compare d p ht hTop hX)

abbrev relativeSurgeryDualOld :=
  projectiveDualChainMap d 1 (inr (relativeTopInteriorMap d p ht hTop hX))

abbrev relativeSurgeryDualNew :=
  projectiveDualChainMap d 1 (relativeSurgeryCompare d p ht hTop hX)

abbrev relativeSurgeryOldDefectMap :=
  relativeSurgeryDualOld d p ht hTop hX≫p.relativeForm

def relativeSurgeryOldDefectSplitting :=
  coneRightSplitting (relativeSurgeryOldConeSplitting d p ht hTop hX)
    (show relativeSurgeryOldDefectMap d p ht hTop hX≫relativeSurgeryOldToCompare d p ht hTop hX =
       relativeSurgeryOldLefschetz d p ht hTop hX from
      (Category.assoc _ _ _).trans (relativeSurgeryOldToCompare_lefschetz d p ht hTop hX))

abbrev relativeSurgeryTopDefect :=
  degreeShiftUp (projectiveDualChain d 1 (degreeShiftUp (relativeTopDual d p t)))

def relativeSurgeryOldDefectEquiv :
    HomotopyEquiv (relativeSurgeryTopDefect d p (t:=t))
      (homotopyCofiber (relativeSurgeryOldDefectMap d p ht hTop hX)) := by
  let s := dualDegreewiseSplit d (coneShiftSplitting (relativeTopInteriorMap d p ht hTop hX)) 1
  let e : HomotopyEquiv (projectiveDualChain d 1 p.chain) (homotopyCofiber p.inclusion) :=
    ⟨p.relativeForm,p.relativeInverse,p.relativeFormInv,p.relativeInvForm⟩
  exact (coneSplitEpiKernelEquiv s).trans (chainConeMapHomotopyEquiv
    (HomotopyEquiv.refl _) e (Category.id_comp _).symm)

variable
  (hs : gradedTranspose d p.chain 1 p.relativeStructure.leading=p.relativeStructure.leading)
  (hb : gradedTranspose d p.boundaryChain 0 p.relativeStructure.boundaryStructure.leading=
    p.relativeStructure.boundaryStructure.leading)
  (hh : ∀ k, p.relativeStructure.boundaryStructure.higher k=0)

def relativeSurgeryDefectIso :
    homotopyCofiber (relativeSurgeryOldLefschetz d p ht hTop hX) ≅
      homotopyCofiber (relativeSurgeryCorrectedLefschetz d p ht hTop hX hs hb) :=
  chainConeHomotopyIso (relativeSurgeryCompareHomotopy d p ht hTop hX hs hb hh)

def relativeSurgeryDefectOldSplitting :=
  (relativeSurgeryOldDefectSplitting d p ht hTop hX).changeMiddle
    (relativeSurgeryDefectIso d p ht hTop hX hs hb hh)

abbrev relativeSurgeryNewDefectMap :=
  relativeSurgeryDualNew d p ht hTop hX≫relativeSurgeryNewLefschetz d p ht hTop hX hs hb

def relativeSurgeryDefectNewSplitting :=
  coneRightSplitting (relativeSurgeryNewConeSplitting d p ht hTop hX)
    (show relativeSurgeryNewDefectMap d p ht hTop hX hs hb≫relativeSurgeryNewToCompare d p ht hTop hX =
       relativeSurgeryCorrectedLefschetz d p ht hTop hX hs hb from
      (Category.assoc _ _ _).trans (relativeSurgeryNewToCompare_lefschetz d p ht hTop hX hs hb))

abbrev relativeSurgeryLowDefect :=
  homotopyCofiber (0 : relativeTopDual d p t ⟶ 0)

def relativeSurgeryNewDualSplitting :=
  dualDegreewiseSplit d (relativeSurgeryQuotientSplitting d p ht hTop hX) 1

def relativeSurgeryLowSplitting :=
  coneDegreewiseSplit (relativeSurgeryNewDualSplitting d p ht hTop hX)
    (trivialHeadSplitting (homotopyCofiber (relativeSurgeryInclusion d p ht hTop hX)))
    (f₁:=0) (f₂:=relativeSurgeryNewDefectMap d p ht hTop hX hs hb)
    (f₃:=relativeSurgeryNewLefschetz d p ht hTop hX hs hb)
    (by rw [zero_comp,relativeSurgeryNewDefectMap,← Category.assoc,
      (relativeSurgeryNewDualSplitting d p ht hTop hX).chain_comp_zero,zero_comp])
    (by rw [Category.comp_id,relativeSurgeryNewDefectMap])

end Novikov.AdditiveAdjoint
