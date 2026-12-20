module

public import Novikov.SurgeryTruncation
public import Novikov.SurgeryRelative

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)

def gradedPullPairing {X Y : ProjectiveChain (C := C)} (g : ∀ i, Y.X i ⟶ X.X i) (n : ℤ)
    (p : GradedPairing d Y n) : GradedPairing d X n :=
  fun q => projectiveAdjoint d (g q.val.1) ≫ p q ≫ g q.val.2

theorem gradedPullPairing_push {X Y : ProjectiveChain (C := C)} (f : X ⟶ Y)
    (g : ∀ i, Y.X i ⟶ X.X i) (h : ∀ i, f.f i ≫ g i = 𝟙 _) (n : ℤ) (p : GradedPairing d X n) :
    gradedPullPairing d g n (pushPairing d f n p) = p := by
  funext q
  change projectiveAdjoint d (g q.val.1) ≫
    (projectiveAdjoint d (f.f q.val.1) ≫ p q ≫ f.f q.val.2) ≫ g q.val.2 = p q
  simp only [Category.assoc]
  rw [← Category.assoc (projectiveAdjoint d _),← projectiveAdjoint_comp,h,projectiveAdjoint_id,Category.id_comp,
    h,Category.comp_id]

theorem pushPairing_injective_of_gradedRetract {X Y : ProjectiveChain (C := C)} (f : X ⟶ Y)
    (g : ∀ i, Y.X i ⟶ X.X i) (h : ∀ i, f.f i ≫ g i = 𝟙 _) (n : ℤ) :
    Function.Injective (pushPairing d f n) :=
  Function.LeftInverse.injective (gradedPullPairing_push d f g h n)

theorem pushPairing_gradedPull {X Y : ProjectiveChain (C := C)} (f : X ⟶ Y)
    (g : ∀ i, Y.X i ⟶ X.X i) (n : ℤ) (p : GradedPairing d Y n)
    (hp : ∀ q, projectiveAdjoint d (g q.val.1 ≫ f.f q.val.1) ≫ p q ≫
      (g q.val.2 ≫ f.f q.val.2) = p q) :
    pushPairing d f n (gradedPullPairing d g n p) = p := by
  funext q
  change projectiveAdjoint d (f.f q.val.1) ≫
    (projectiveAdjoint d (g q.val.1) ≫ p q ≫ g q.val.2) ≫ f.f q.val.2 = p q
  simp only [Category.assoc]
  rw [← Category.assoc (projectiveAdjoint d _),← projectiveAdjoint_comp]
  exact hp q

theorem gradedPullPairing_cycle {X Y : ProjectiveChain (C := C)} (f : X ⟶ Y)
    (g : ∀ i, Y.X i ⟶ X.X i) (h : ∀ i, f.f i ≫ g i = 𝟙 _) (n : ℤ) (p : GradedPairing d Y n)
    (hp : pushPairing d f n (gradedPullPairing d g n p) = p)
    (hc : pairingBoundary d Y n p = 0) :
    pairingBoundary d X n (gradedPullPairing d g n p) = 0 := by
  apply pushPairing_injective_of_gradedRetract d f g h (n-1)
  rw [← pushPairing_boundary, hp, hc, map_zero]

theorem gradedPullPairing_symmetric {X Y : ProjectiveChain (C := C)} (f : X ⟶ Y)
    (g : ∀ i, Y.X i ⟶ X.X i) (h : ∀ i, f.f i ≫ g i = 𝟙 _) (n : ℤ) (p : GradedPairing d Y n)
    (hp : pushPairing d f n (gradedPullPairing d g n p) = p)
    (hs : gradedTranspose d Y n p = p) :
    gradedTranspose d X n (gradedPullPairing d g n p) = gradedPullPairing d g n p := by
  apply pushPairing_injective_of_gradedRetract d f g h n
  rw [← pushPairing_transpose, hp, hs]

abbrev symmetricPairingStructure {X : ProjectiveChain (C := C)} {n : ℤ}
    (p : GradedPairing d X n) (hc : pairingBoundary d X n p=0) (hs : gradedTranspose d X n p=p) :
    SymmetricStructure d X n where
  leading := p
  higher _ := 0
  leadingCycle := hc
  firstBoundary q := by
    rw [map_zero,hs]
    exact (sub_self _).symm
  higherBoundary s q := by
    rw [map_zero,map_zero]
    change (0 : projectiveDualObj d (X.X q.val.1) ⟶ X.X q.val.2) =
      0 + orientationSign ((s+2 : ℕ) : ℤ) • (0 : projectiveDualObj d (X.X q.val.1) ⟶ X.X q.val.2)
    rw [smul_zero,add_zero]

def relativeSymmetricPairingStructure {X Y : ProjectiveChain (C := C)} {f : X ⟶ Y} {n : ℤ}
    (p : GradedPairing d X (n-1)) (hc : pairingBoundary d X (n-1) p=0)
    (hs : gradedTranspose d X (n-1) p=p)
    (a : GradedPairing d Y n) (ha : pairingBoundary d Y n a = pushPairing d f (n-1) p)
    (hasymm : gradedTranspose d Y n a=a) :
    RelativeSymmetricStructure d f n where
  boundaryStructure := symmetricPairingStructure d p hc hs
  leading := a
  higher _ := 0
  leadingBoundary := ha
  firstBoundary q := by
    change pairingBoundary d Y (n+1) 0 _ =
      pushPairing d f _ 0 _ + -(a q - gradedTranspose d Y n a q)
    rw [map_zero,map_zero,hasymm]
    change (0 : _ ⟶ _) = 0 + -(a q-a q)
    rw [sub_self,neg_zero,add_zero]
  higherBoundary s q := by
    change pairingBoundary d Y (n+(s+2 : ℕ)) 0 _ = pushPairing d f _ 0 _ +
      -((0 : GradedPairing d Y (n+(s+1 : ℕ))) q +
        orientationSign ((s+2 : ℕ) : ℤ) • gradedTranspose d Y _ 0 q)
    rw [map_zero,map_zero,map_zero]
    change (0 : projectiveDualObj d (Y.X q.val.1) ⟶ Y.X q.val.2) =
      0 + -(0+orientationSign ((s+2 : ℕ) : ℤ) • (0 : projectiveDualObj d (Y.X q.val.1) ⟶ Y.X q.val.2))
    rw [smul_zero,add_zero,neg_zero,add_zero]

end Novikov.AdditiveAdjoint
