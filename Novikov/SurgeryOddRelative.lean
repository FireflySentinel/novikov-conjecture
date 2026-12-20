module

public import Novikov.SurgeryTopDegreeSplit

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex.homotopyCofiber

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject (Karoubi C)]
  [HasFiniteBiproducts C] (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

def surgeryOddPairing (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 2 < 2*t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 1) :
    GradedPairing d (surgeryTruncatedCone d X ht hb (p.chainMap d)) 1 :=
  gradedPullPairing d (surgeryConeRetract d X ht hb (p.chainMap d)) 1 (surgeryCorrectedPairing d X hb p)

theorem surgeryOddPairing_push (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 2 < 2*t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 1)
    (hs : gradedTranspose d X 1 p.leading=p.leading) :
    pushPairing d (surgeryConeInclusion d X ht hb (p.chainMap d)) 1 (surgeryOddPairing d X ht hb p) =
      surgeryCorrectedPairing d X hb p :=
  surgeryPairing_restrict d X ht hb (p.chainMap d) 1 _
    (surgeryCorrectedPairing_degreeOne_support d X (by omega) hb p hs)

theorem surgeryOddPairing_cycle (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 2 < 2*t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 1)
    (hs : gradedTranspose d X 1 p.leading=p.leading) :
    pairingBoundary d _ 1 (surgeryOddPairing d X ht hb p) = 0 := by
  let f := surgeryConeInclusion d X ht hb (p.chainMap d)
  apply gradedPullPairing_cycle d f _ (surgeryConeInclusion_retract d X ht hb (p.chainMap d)) 1 _
    (surgeryOddPairing_push d X ht hb p hs)
  let j := inr (projectiveDualChainMap d 1 (chainTopProjection X t hb) ≫ p.chainMap d)
  let c : GradedPairing d (surgeryFullCone d X hb (p.chainMap d)) 1 :=
    pairingBoundary d _ 2 (surgeryLeadingCorrection d X hb p)
  change pairingBoundary d _ 1 (pushPairing d j 1 p.leading - c) = 0
  apply correctedPairing_cycle d (n := 2)
  exact (pushPairing_boundary d j 1 p.leading).trans
    ((congrArg (pushPairing d j (1-1)) p.leadingCycle).trans (map_zero _))

theorem surgeryOddPairing_symmetric (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 2 < 2*t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 1)
    (hs : gradedTranspose d X 1 p.leading=p.leading) :
    gradedTranspose d _ 1 (surgeryOddPairing d X ht hb p) = surgeryOddPairing d X ht hb p := by
  let f := surgeryConeInclusion d X ht hb (p.chainMap d)
  apply gradedPullPairing_symmetric d f _ (surgeryConeInclusion_retract d X ht hb (p.chainMap d)) 1 _
    (surgeryOddPairing_push d X ht hb p hs)
  let j := inr (projectiveDualChainMap d 1 (chainTopProjection X t hb) ≫ p.chainMap d)
  let c : GradedPairing d (surgeryFullCone d X hb (p.chainMap d)) 1 :=
    pairingBoundary d _ 2 (surgeryLeadingCorrection d X hb p)
  change gradedTranspose d _ 1 (pushPairing d j 1 p.leading - c) = pushPairing d j 1 p.leading - c
  apply correctedPairing_symmetric d (n := 2)
  exact (pushPairing_transpose d j 1 p.leading).trans (congrArg (pushPairing d j 1) hs)

def surgeryOddStructure (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 2 < 2*t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 1)
    (hs : gradedTranspose d X 1 p.leading=p.leading) :
    SymmetricStructure d (surgeryTruncatedCone d X ht hb (p.chainMap d)) 1 :=
  symmetricPairingStructure d (surgeryOddPairing d X ht hb p)
    (surgeryOddPairing_cycle d X ht hb p hs) (surgeryOddPairing_symmetric d X ht hb p hs)

def surgeryOddBoundaryMap (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 2 < 2*t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 1) :
    binaryChain X (surgeryTruncatedCone d X ht hb (p.chainMap d)) ⟶ surgeryFullCone d X hb (p.chainMap d) :=
  binaryChainDesc (inr _) (surgeryConeInclusion d X ht hb (p.chainMap d))

def surgeryOddBoundaryPairing (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 2 < 2*t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 1) :
    GradedPairing d (binaryChain X (surgeryTruncatedCone d X ht hb (p.chainMap d))) 1 :=
  pushPairing d (binaryChainInl _ _) 1 p.leading -
    pushPairing d (binaryChainInr _ _) 1 (surgeryOddPairing d X ht hb p)

theorem surgeryOddBoundaryPairing_cycle (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 2 < 2*t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 1)
    (hs : gradedTranspose d X 1 p.leading=p.leading) :
    pairingBoundary d _ 1 (surgeryOddBoundaryPairing d X ht hb p)=0 := by
  unfold surgeryOddBoundaryPairing
  rw [map_sub, pushPairing_boundary, pushPairing_boundary, p.leadingCycle,
    surgeryOddPairing_cycle d X ht hb p hs, map_zero, map_zero, sub_zero]

theorem surgeryOddBoundaryPairing_symm (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 2 < 2*t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 1)
    (hs : gradedTranspose d X 1 p.leading=p.leading) :
    gradedTranspose d _ 1 (surgeryOddBoundaryPairing d X ht hb p) =
      surgeryOddBoundaryPairing d X ht hb p := by
  unfold surgeryOddBoundaryPairing
  rw [map_sub, pushPairing_transpose, pushPairing_transpose, hs, surgeryOddPairing_symmetric d X ht hb p hs]

set_option backward.isDefEq.respectTransparency false in
theorem surgeryOddCorrection_boundary (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 2 < 2*t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 1)
    (hs : gradedTranspose d X 1 p.leading=p.leading) :
    pairingBoundary d _ 2 (surgeryLeadingCorrection d X hb p) =
      pushPairing d (surgeryOddBoundaryMap d X ht hb p) 1 (surgeryOddBoundaryPairing d X ht hb p) := by
  unfold surgeryOddBoundaryPairing surgeryOddBoundaryMap
  rw [map_sub, ← pushPairing_comp, ← pushPairing_comp, binaryChainInl_desc, binaryChainInr_desc,
    surgeryOddPairing_push d X ht hb p hs]
  let j := inr (projectiveDualChainMap d 1 (chainTopProjection X t hb) ≫ p.chainMap d)
  let c : GradedPairing d (surgeryFullCone d X hb (p.chainMap d)) 1 :=
    pairingBoundary d _ 2 (surgeryLeadingCorrection d X hb p)
  change c = pushPairing d j 1 p.leading - (pushPairing d j 1 p.leading - c)
  exact (sub_sub_cancel _ _).symm

def surgeryOddRelativeStructure (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 2 < 2*t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 1)
    (hs : gradedTranspose d X 1 p.leading=p.leading) :
    RelativeSymmetricStructure d (surgeryOddBoundaryMap d X ht hb p) 2 :=
  relativeSymmetricPairingStructure d (surgeryOddBoundaryPairing d X ht hb p)
    (surgeryOddBoundaryPairing_cycle d X ht hb p hs)
    (surgeryOddBoundaryPairing_symm d X ht hb p hs)
    (surgeryLeadingCorrection d X hb p) (surgeryOddCorrection_boundary d X ht hb p hs)
    (symmetrizePairing_symmetric d _)

set_option backward.isDefEq.respectTransparency false in
theorem surgeryOddBoundary_quotient (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 2 < 2*t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 1) :
    surgeryOddBoundaryMap d X ht hb p ≫ surgeryConeProjection d X ht hb (p.chainMap d) =
      binaryChainFst X _ ≫ chainTopProjection X t hb := by
  unfold surgeryOddBoundaryMap binaryChainDesc
  rw [add_comp,Category.assoc,Category.assoc,surgeryConeInclusion_projection,comp_zero,add_zero]
  congr 1
  apply HomologicalComplex.Hom.ext
  funext i
  exact surgeryConeProjection_inr d X ht hb (p.chainMap d) i

def surgeryOddBoundaryCofiberProjection (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 2 < 2*t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 1) :
    HomologicalComplex.homotopyCofiber (surgeryOddBoundaryMap d X ht hb p) ⟶
      HomologicalComplex.homotopyCofiber (chainTopProjection X t hb) :=
  chainConeMap (binaryChainFst X _) (surgeryConeProjection d X ht hb (p.chainMap d))
    (surgeryOddBoundary_quotient d X ht hb p)

set_option backward.isDefEq.respectTransparency false in
def surgeryOddBoundaryCofiberProjectionEquiv (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 2 < 2*t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 1) :
    HomotopyEquiv (HomologicalComplex.homotopyCofiber (surgeryOddBoundaryMap d X ht hb p))
      (HomologicalComplex.homotopyCofiber (chainTopProjection X t hb)) := by
  let Y := surgeryTruncatedCone d X ht hb (p.chainMap d)
  let f := surgeryOddBoundaryMap d X ht hb p
  let j := surgeryConeInclusion d X ht hb (p.chainMap d)
  have h₁ : 𝟙 Y ≫ j = binaryChainInr X Y ≫ f := by
    rw [Category.id_comp]
    exact (binaryChainInr_desc _ _).symm
  have hs := coneDegreewiseSplit (binarySecondSplitting X Y) (surgeryConeSplitting d X ht hb (p.chainMap d))
    h₁ (surgeryOddBoundary_quotient d X ht hb p)
  have hc := (chainCone_contractible_iff (𝟙 Y)).mpr ⟨HomotopyEquiv.refl Y,rfl⟩
  exact hs.projectionHomotopyEquiv (Classical.choice hc)

theorem surgeryOddBoundaryCofiberProjectionEquiv_hom (X : ProjectiveChain (C := C)) {t : ℤ}
    (ht : 2 < 2*t) (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 1) :
    (surgeryOddBoundaryCofiberProjectionEquiv d X ht hb p).hom =
      surgeryOddBoundaryCofiberProjection d X ht hb p := rfl

end Novikov.AdditiveAdjoint
