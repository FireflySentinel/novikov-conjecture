module

public import Novikov.SurgeryCorrection

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex.homotopyCofiber

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)
    [HasFiniteBiproducts C]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

def surgeryConeSeed {X Z : ProjectiveChain (C := C)} (f : X ⟶ Z)
    (p : SymmetricStructure d X 0) (j : ℤ) (g : Z.X (0-j) ⟶ X.X (0-j)) :
    let a := projectiveDualChainMap d 0 f ≫ p.chainMap d
    projectiveDualObj d ((HomologicalComplex.homotopyCofiber a).X (0-j)) ⟶
      (HomologicalComplex.homotopyCofiber a).X (j+1) :=
  let a := projectiveDualChainMap d 0 f ≫ p.chainMap d
  orientationSign (0-j) • (projectiveAdjoint d (inrX a (0-j)) ≫
    projectiveAdjoint d g ≫ inlX a j (j+1) rfl)

omit [HasFiniteBiproducts C] in
theorem dualAllDifferentialsZero {Z : ProjectiveChain (C := C)}
    (hz : ∀ i j, Z.d i j=0) (n i j : ℤ) :
    (projectiveDualChain d n Z).d i j = 0 := by
  change orientationSign (n-i+1) • projectiveAdjoint d (Z.d (n-j) (n-i)) = 0
  rw [hz,projectiveAdjoint_zero,smul_zero]

set_option backward.isDefEq.respectTransparency false in
theorem surgeryConeSeed_d {X Z : ProjectiveChain (C := C)} (f : X ⟶ Z)
    (p : SymmetricStructure d X 0) (hz : ∀ i j, Z.d i j=0) (j : ℤ)
    (g : Z.X (0-j) ⟶ X.X (0-j)) (hg : f.f (0-j) ≫ g = 𝟙 _) :
    let a := projectiveDualChainMap d 0 f ≫ p.chainMap d
    orientationSign (0-j) • (surgeryConeSeed d f p j g ≫ (HomologicalComplex.homotopyCofiber a).d (j+1) j) =
      pushPairing d (inr a) 0 p.leading ⟨(0-j,j),by dsimp; omega⟩ := by
  let a := projectiveDualChainMap d 0 f ≫ p.chainMap d
  let l : (projectiveDualChain d 0 Z).X j ⟶ (HomologicalComplex.homotopyCofiber a).X (j+1) :=
    inlX a j (j+1) rfl
  let k := j-1
  have hjk : (ComplexShape.down ℤ).Rel j k := by change j-1+1=j; omega
  have hr : l ≫ (HomologicalComplex.homotopyCofiber a).d (j+1) j = a.f j ≫ inrX a j := by
    change inlX a j (j+1) rfl ≫ HomologicalComplex.homotopyCofiber.d a (j+1) j = _
    rw [inlX_d a (j+1) j k rfl hjk,dualAllDifferentialsZero d hz,zero_comp,neg_zero,zero_add]
  change orientationSign (0-j) • ((orientationSign (0-j) •
    (projectiveAdjoint d (inrX a (0-j)) ≫ projectiveAdjoint d g ≫ l)) ≫
      (HomologicalComplex.homotopyCofiber a).d (j+1) j) =
      projectiveAdjoint d (inrX a (0-j)) ≫ p.leading ⟨(0-j,j),by dsimp; omega⟩ ≫ inrX a j
  rw [zsmul_comp,smul_smul,orientationSign_sq,one_smul,Category.assoc,Category.assoc,hr]
  change projectiveAdjoint d (inrX a (0-j)) ≫
    projectiveAdjoint d g ≫
      ((projectiveAdjoint d (f.f (0-j)) ≫ p.leading ⟨(0-j,j),by dsimp; omega⟩) ≫ inrX a j) = _
  rw [Category.assoc,← Category.assoc (projectiveAdjoint d g),← projectiveAdjoint_comp,hg,
    projectiveAdjoint_id,Category.id_comp]

section TopForm

variable [HasZeroObject (Karoubi C)]

def projectiveSurgeryCorrection (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 0) :
    GradedPairing d (projectiveSurgeryPairChain d X ht hb (p.chainMap d)) 1 :=
  symmetrizePairing d (sparsePairing d _ (show (0-(-t))+(-t+1)=1 by omega)
    (surgeryConeSeed d (chainTopProjection X t hb) p (-t)
      (chainTopSection X (show 0-(-t)=t by omega))))

def projectiveSurgeryCorrectedPairing (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 0) :
    GradedPairing d (projectiveSurgeryPairChain d X ht hb (p.chainMap d)) 0 :=
  pushPairing d (inr (projectiveDualChainMap d 0 (chainTopProjection X t hb) ≫ p.chainMap d)) 0 p.leading -
    pairingBoundaryOne d _ (projectiveSurgeryCorrection d X ht hb p)

set_option backward.isDefEq.respectTransparency false in
theorem projectiveSurgeryCorrectedPairing_support (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 0)
    (hs : gradedTranspose d X 0 p.leading=p.leading) (q : GradingIndex 0) (hq : q.val.1=t ∨ q.val.2=t) :
    projectiveSurgeryCorrectedPairing d X ht hb p q = 0 := by
  let f := chainTopProjection X t hb
  let a := projectiveDualChainMap d 0 f ≫ p.chainMap d
  let g := chainTopSection X (show 0-(-t)=t by omega)
  let q₀ := pushPairing d (inr a) 0 p.leading
  have hg : f.f (0-(-t)) ≫ g = 𝟙 _ := chainTopProjection_section X hb _
  have hf := (surgeryConeSeed_d d f p (fun _ _ => rfl) (-t) g hg).symm
  have hq₀ : gradedTranspose d (HomologicalComplex.homotopyCofiber a) 0 q₀ = q₀ := by
    dsimp only [q₀]
    rw [pushPairing_transpose,hs]
  have hh := correction_cancels_top_transport d (t := 0-(-t)) (j := -t) (k := -t+1)
    (by omega) (by omega) (by omega) q₀ hq₀ (surgeryConeSeed d f p (-t) g) hf
  exact hh q (by simpa only [sub_neg_eq_add,zero_add] using hq)

def projectiveSurgeryPairing (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 0) :
    GradedPairing d (projectiveSurgeryChain d X ht hb (p.chainMap d)) 0 :=
  gradedPullPairing d (projectiveSurgeryGradedRetract d X ht hb (p.chainMap d)) 0
    (projectiveSurgeryCorrectedPairing d X ht hb p)

theorem projectiveSurgeryPairing_push (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 0)
    (hs : gradedTranspose d X 0 p.leading=p.leading) :
    pushPairing d (projectiveSurgeryPairMap d X ht hb (p.chainMap d)) 0 (projectiveSurgeryPairing d X ht hb p) =
      projectiveSurgeryCorrectedPairing d X ht hb p :=
  projectiveSurgeryPairing_restrict d X ht hb (p.chainMap d) 0 _ (projectiveSurgeryCorrectedPairing_support d X ht hb p hs)

theorem projectiveSurgeryPairing_cycle (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 0)
    (hs : gradedTranspose d X 0 p.leading=p.leading) :
    pairingBoundary d _ 0 (projectiveSurgeryPairing d X ht hb p) = 0 := by
  let f := projectiveSurgeryPairMap d X ht hb (p.chainMap d)
  apply gradedPullPairing_cycle d f _ (projectiveSurgeryPairMap_retract d X ht hb (p.chainMap d)) 0 _
    (projectiveSurgeryPairing_push d X ht hb p hs)
  unfold projectiveSurgeryCorrectedPairing projectiveSurgeryCorrection
  apply correctedPairing_cycle d (n := 1)
  let j := inr (projectiveDualChainMap d 0 (chainTopProjection X t hb) ≫ p.chainMap d)
  exact (pushPairing_boundary d j 0 p.leading).trans
    ((congrArg (pushPairing d j (0-1)) p.leadingCycle).trans (map_zero _))

theorem projectiveSurgeryPairing_symmetric (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 0)
    (hs : gradedTranspose d X 0 p.leading=p.leading) :
    gradedTranspose d _ 0 (projectiveSurgeryPairing d X ht hb p) = projectiveSurgeryPairing d X ht hb p := by
  let f := projectiveSurgeryPairMap d X ht hb (p.chainMap d)
  apply gradedPullPairing_symmetric d f _ (projectiveSurgeryPairMap_retract d X ht hb (p.chainMap d)) 0 _
    (projectiveSurgeryPairing_push d X ht hb p hs)
  unfold projectiveSurgeryCorrectedPairing projectiveSurgeryCorrection
  apply correctedPairing_symmetric d (n := 1)
  let j := inr (projectiveDualChainMap d 0 (chainTopProjection X t hb) ≫ p.chainMap d)
  exact (pushPairing_transpose d j 0 p.leading).trans (congrArg (pushPairing d j 0) hs)

def projectiveSurgeryStructure (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 0)
    (hs : gradedTranspose d X 0 p.leading=p.leading) :
    SymmetricStructure d (projectiveSurgeryChain d X ht hb (p.chainMap d)) 0 :=
  symmetricPairingStructure d (projectiveSurgeryPairing d X ht hb p)
    (projectiveSurgeryPairing_cycle d X ht hb p hs) (projectiveSurgeryPairing_symmetric d X ht hb p hs)

end TopForm

end Novikov.AdditiveAdjoint
