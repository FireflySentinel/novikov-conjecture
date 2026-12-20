module

public import Novikov.SurgeryRelativeForm
public import Novikov.SurgeryRelativeQuotient
public import Novikov.SurgeryRelativeChange
public import Novikov.SurgeryConeChange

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

abbrev relativeSurgeryCompareInclusion : p.boundaryChain ⟶ relativeSurgeryCompareChain d p ht hTop hX :=
  p.inclusion≫inr (relativeTopInteriorMap d p ht hTop hX)

abbrev relativeSurgeryOldToCompare :
    homotopyCofiber p.inclusion ⟶ homotopyCofiber (relativeSurgeryCompareInclusion d p ht hTop hX) :=
  pushRelativeConeRight p.inclusion (inr (relativeTopInteriorMap d p ht hTop hX))

def relativeSurgeryNewToCompare :
    homotopyCofiber (relativeSurgeryInclusion d p ht hTop hX) ⟶
      homotopyCofiber (relativeSurgeryCompareInclusion d p ht hTop hX) :=
  chainConeMap (𝟙 p.boundaryChain) (relativeSurgeryCompare d p ht hTop hX)
    ((relativeSurgeryInclusion_compare d p ht hTop hX).trans (Category.id_comp _).symm)

variable
  (hs : gradedTranspose d p.chain 1 p.relativeStructure.leading=p.relativeStructure.leading)
  (hb : gradedTranspose d p.boundaryChain 0 p.relativeStructure.boundaryStructure.leading=
    p.relativeStructure.boundaryStructure.leading)

def relativeSurgeryCorrectedStructure :
    RelativeSymmetricStructure d (relativeSurgeryCompareInclusion d p ht hTop hX) 1 :=
  relativeSymmetricPairingStructure d _ p.relativeStructure.boundaryStructure.leadingCycle hb
    (relativeSurgeryCorrectedPairing d p ht hTop hX)
    (relativeSurgeryCorrectedPairing_boundary d p ht hTop hX)
    (relativeSurgeryCorrectedPairing_symmetric d p ht hTop hX hs)

abbrev relativeSurgeryCorrectedLefschetz :=
  relativeStructureChainMap d (relativeSurgeryCorrectedStructure d p ht hTop hX hs hb)

abbrev relativeSurgeryNewLefschetz :=
  relativeStructureChainMap d (relativeSurgeryStructure d p ht hTop hX hs hb)

abbrev relativeSurgeryOldLefschetz :=
  relativeStructureChainMap d (pushRelativeRight d (inr (relativeTopInteriorMap d p ht hTop hX)) p.relativeStructure)

omit [HasFiniteBiproducts C] in
theorem symmetric_structure_eq_strict {X : ProjectiveChain (C:=C)} {n : ℤ}
    (s : SymmetricStructure d X n) (hs₀ : gradedTranspose d X n s.leading=s.leading)
    (hs₁ : ∀ k, s.higher k=0) :
    symmetricPairingStructure d s.leading s.leadingCycle hs₀ = s := by
  cases s with
  | mk leading higher hc h₁ h₂ =>
    have e : higher=(fun _ => 0) := funext hs₁
    subst higher
    rfl

theorem relativeSurgeryNewToCompare_lefschetz :
    projectiveDualChainMap d 1 (relativeSurgeryCompare d p ht hTop hX)≫
      relativeSurgeryNewLefschetz d p ht hTop hX hs hb≫relativeSurgeryNewToCompare d p ht hTop hX =
        relativeSurgeryCorrectedLefschetz d p ht hTop hX hs hb :=
  relativeStructureChainMap_push_eq d _ (relativeSurgeryInclusion_compare d p ht hTop hX) _ _ rfl
    (relativeSurgeryPairing_push d p ht hTop hX hs)

theorem relativeSurgeryOldToCompare_lefschetz :
    projectiveDualChainMap d 1 (inr (relativeTopInteriorMap d p ht hTop hX))≫p.relativeForm≫
      relativeSurgeryOldToCompare d p ht hTop hX = relativeSurgeryOldLefschetz d p ht hTop hX := by
  have h : p.relativeForm = relativeStructureChainMap d p.relativeStructure := by
    apply HomologicalComplex.Hom.ext
    funext i
    exact p.relativeFormula i
  rw [h]
  exact relativeStructureChainMap_push_eq d _ rfl _ _ rfl rfl

variable (hh : ∀ k, p.relativeStructure.boundaryStructure.higher k=0)

def relativeSurgeryCompareHomotopy :
    Homotopy (relativeSurgeryOldLefschetz d p ht hTop hX) (relativeSurgeryCorrectedLefschetz d p ht hTop hX hs hb) :=
  changeRelativeLeadingHomotopy d (relativeSurgeryCorrectedStructure d p ht hTop hX hs hb)
    (pushRelativeRight d (inr (relativeTopInteriorMap d p ht hTop hX)) p.relativeStructure)
    (symmetric_structure_eq_strict d p.relativeStructure.boundaryStructure hb hh)
    (relativeSurgeryCorrection d p ht hTop hX) (by
      intro r
      change pairingBoundaryTwo d _ (relativeSurgeryCorrection d p ht hTop hX) r =
        pushPairing d _ 1 p.relativeStructure.leading r -
          (relativeSurgeryCorrectedPairing d p ht hTop hX) r
      unfold relativeSurgeryCorrectedPairing
      exact (sub_sub_cancel _ _).symm)

theorem relativeSurgeryCompareHomotopy_hom (i j : ℤ) :
    (relativeSurgeryCompareHomotopy d p ht hTop hX hs hb hh).hom i j =
      pairingHomotopyComponent d _ 1 (relativeSurgeryCorrection d p ht hTop hX) i j≫
        inrX (relativeSurgeryCompareInclusion d p ht hTop hX) j :=
  changeRelativeLeadingHomotopy_hom d _ _ _ _ _ i j

end Novikov.AdditiveAdjoint
