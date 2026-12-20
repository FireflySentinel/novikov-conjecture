module

public import Novikov.SurgeryExtension
public import Novikov.SurgeryForm

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex.homotopyCofiber

namespace Novikov

universe u v

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

def splitExtensionDatum (X Y : ChainComplex V ℤ) : ExtensionDatum X Y where
  off _ _ := 0
  shape _ _ _ := rfl
  cycle _ _ _ := by simp

abbrev binaryChain (X Y : ChainComplex V ℤ) : ChainComplex V ℤ :=
  extensionChain (splitExtensionDatum X Y)

def binaryChainInl (X Y : ChainComplex V ℤ) : X ⟶ binaryChain X Y :=
  extensionInclusion (splitExtensionDatum X Y)

def binaryChainInr (X Y : ChainComplex V ℤ) : Y ⟶ binaryChain X Y where
  f _ := biprod.inr
  comm' i j _ := by
    change biprod.inr ≫ extensionDifferential (splitExtensionDatum X Y) i j = Y.d i j ≫ biprod.inr
    rw [extensionInr_d]
    change (0 : Y.X i ⟶ X.X j) ≫ biprod.inl + Y.d i j ≫ biprod.inr = _
    rw [zero_comp,zero_add]

def binaryChainFst (X Y : ChainComplex V ℤ) : binaryChain X Y ⟶ X where
  f _ := biprod.fst
  comm' i j _ := by
    change biprod.fst ≫ X.d i j = extensionDifferential (splitExtensionDatum X Y) i j ≫ biprod.fst
    rw [extensionDifferential_fst]
    change _ = _ + biprod.snd ≫ (0 : Y.X i ⟶ X.X j)
    rw [comp_zero,add_zero]

def binaryChainSnd (X Y : ChainComplex V ℤ) : binaryChain X Y ⟶ Y :=
  extensionProjection (splitExtensionDatum X Y)

def binaryChainDesc {X Y Z : ChainComplex V ℤ} (f : X ⟶ Z) (g : Y ⟶ Z) : binaryChain X Y ⟶ Z :=
  binaryChainFst X Y ≫ f + binaryChainSnd X Y ≫ g

theorem binaryChainInl_desc {X Y Z : ChainComplex V ℤ} (f : X ⟶ Z) (g : Y ⟶ Z) :
    binaryChainInl X Y ≫ binaryChainDesc f g = f := by
  apply HomologicalComplex.Hom.ext
  funext i
  change biprod.inl ≫ (biprod.fst ≫ f.f i + biprod.snd ≫ g.f i) = f.f i
  simp

theorem binaryChainInr_desc {X Y Z : ChainComplex V ℤ} (f : X ⟶ Z) (g : Y ⟶ Z) :
    binaryChainInr X Y ≫ binaryChainDesc f g = g := by
  apply HomologicalComplex.Hom.ext
  funext i
  change biprod.inr ≫ (biprod.fst ≫ f.f i + biprod.snd ≫ g.f i) = g.f i
  simp

namespace AdditiveAdjoint

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)
    [HasZeroObject (Karoubi C)] [HasFiniteBiproducts C]

def projectiveSurgeryBoundaryMap (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 0) :
    binaryChain X (projectiveSurgeryChain d X ht hb (p.chainMap d)) ⟶
      projectiveSurgeryPairChain d X ht hb (p.chainMap d) :=
  binaryChainDesc (inr _) (projectiveSurgeryPairMap d X ht hb (p.chainMap d))

def projectiveSurgeryBoundaryPairing (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 0) :
    GradedPairing d (binaryChain X (projectiveSurgeryChain d X ht hb (p.chainMap d))) 0 :=
  pushPairing d (binaryChainInl _ _) 0 p.leading -
    pushPairing d (binaryChainInr _ _) 0 (projectiveSurgeryPairing d X ht hb p)

theorem projectiveSurgeryBoundaryPairing_cycle (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 0)
    (hs : gradedTranspose d X 0 p.leading=p.leading) :
    pairingBoundary d _ 0 (projectiveSurgeryBoundaryPairing d X ht hb p)=0 := by
  unfold projectiveSurgeryBoundaryPairing
  rw [map_sub,pushPairing_boundary,pushPairing_boundary,p.leadingCycle,
    projectiveSurgeryPairing_cycle d X ht hb p hs,map_zero,map_zero,sub_zero]

theorem projectiveSurgeryBoundaryPairing_symm (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 0)
    (hs : gradedTranspose d X 0 p.leading=p.leading) :
    gradedTranspose d _ 0 (projectiveSurgeryBoundaryPairing d X ht hb p) =
      projectiveSurgeryBoundaryPairing d X ht hb p := by
  unfold projectiveSurgeryBoundaryPairing
  rw [map_sub,pushPairing_transpose,pushPairing_transpose,hs,
    projectiveSurgeryPairing_symmetric d X ht hb p hs]

set_option backward.isDefEq.respectTransparency false in
theorem projectiveSurgeryCorrection_boundary (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 0)
    (hs : gradedTranspose d X 0 p.leading=p.leading) :
    pairingBoundaryOne d _ (projectiveSurgeryCorrection d X ht hb p) =
      pushPairing d (projectiveSurgeryBoundaryMap d X ht hb p) 0
        (projectiveSurgeryBoundaryPairing d X ht hb p) := by
  unfold projectiveSurgeryBoundaryPairing projectiveSurgeryBoundaryMap
  rw [map_sub,← pushPairing_comp,← pushPairing_comp,binaryChainInl_desc,binaryChainInr_desc,
    projectiveSurgeryPairing_push d X ht hb p hs]
  unfold projectiveSurgeryCorrectedPairing
  abel

def projectiveSurgeryRelativeStructure (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 0)
    (hs : gradedTranspose d X 0 p.leading=p.leading) :
    RelativeSymmetricStructure d (projectiveSurgeryBoundaryMap d X ht hb p) 1 :=
  relativeSymmetricPairingStructure d (projectiveSurgeryBoundaryPairing d X ht hb p)
    (projectiveSurgeryBoundaryPairing_cycle d X ht hb p hs)
    (projectiveSurgeryBoundaryPairing_symm d X ht hb p hs)
    (projectiveSurgeryCorrection d X ht hb p) (projectiveSurgeryCorrection_boundary d X ht hb p hs)
    (symmetrizePairing_symmetric d _)

end AdditiveAdjoint

end Novikov
