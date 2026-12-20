module

public import Novikov.SurgeryRelative
public import Novikov.SurgeryPairing
public import Novikov.SymmetricStrictification

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex HomologicalComplex.homotopyCofiber

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
    (d : AdditiveAdjoint C) (H : ProjectiveHomUniqueHalf (C:=C))

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

def averagedRelativeLeading {X Y : ProjectiveChain (C:=C)} {f : X ⟶ Y} {n : ℤ}
    (s : RelativeSymmetricStructure d f n) : GradedPairing d Y n :=
  halfPairing d H Y n (s.leading+gradedTranspose d Y n s.leading)

omit [HasFiniteBiproducts C] in
theorem averagedRelativeLeading_boundary {X Y : ProjectiveChain (C:=C)} {f : X ⟶ Y} {n : ℤ}
    (s : RelativeSymmetricStructure d f n)
    (hs : gradedTranspose d X (n-1) s.boundaryStructure.leading=s.boundaryStructure.leading) :
    pairingBoundary d Y n (averagedRelativeLeading d H s)=
      pushPairing d f (n-1) s.boundaryStructure.leading := by
  rw [averagedRelativeLeading,pairingBoundary_half,map_add,pairingBoundary_transpose,s.leadingBoundary,
    pushPairing_transpose,hs]
  apply (gradedPairingUniqueHalf d H Y (n-1)).injective
  exact halfPairing_double d H Y (n-1) _

omit [HasFiniteBiproducts C] in
theorem averagedRelativeLeading_transpose {X Y : ProjectiveChain (C:=C)} {f : X ⟶ Y} {n : ℤ}
    (s : RelativeSymmetricStructure d f n) :
    gradedTranspose d Y n (averagedRelativeLeading d H s)=averagedRelativeLeading d H s := by
  rw [averagedRelativeLeading,gradedTranspose_half,map_add,gradedTranspose_sq,add_comm]

def strictRelativeStructure {X Y : ProjectiveChain (C:=C)} {f : X ⟶ Y} {n : ℤ}
    (s : RelativeSymmetricStructure d f n)
    (hs : gradedTranspose d X (n-1) s.boundaryStructure.leading=s.boundaryStructure.leading)
    (hh : ∀ k, s.boundaryStructure.higher k=0) : RelativeSymmetricStructure d f n where
  boundaryStructure := s.boundaryStructure
  leading := averagedRelativeLeading d H s
  higher _ := 0
  leadingBoundary := averagedRelativeLeading_boundary d H s hs
  firstBoundary q := by
    rw [map_zero,hh 0,map_zero,averagedRelativeLeading_transpose]
    change (0 : _ ⟶ _) = 0 + -(averagedRelativeLeading d H s q - averagedRelativeLeading d H s q)
    rw [sub_self,neg_zero,add_zero]
  higherBoundary k q := by
    rw [map_zero,hh (k+1),map_zero,map_zero]
    change (0 : projectiveDualObj d (Y.X q.val.1) ⟶ Y.X q.val.2)=
      0+-(0+orientationSign ((k+2 : ℕ) : ℤ) •
        (0 : projectiveDualObj d (Y.X q.val.1) ⟶ Y.X q.val.2))
    rw [smul_zero,add_zero,neg_zero,add_zero]

omit [HasFiniteBiproducts C] in
theorem strictRelativeStructure_boundary {X Y : ProjectiveChain (C:=C)} {f : X ⟶ Y} {n : ℤ}
    (s : RelativeSymmetricStructure d f n)
    (hs : gradedTranspose d X (n-1) s.boundaryStructure.leading=s.boundaryStructure.leading)
    (hh : ∀ k, s.boundaryStructure.higher k=0) :
    (strictRelativeStructure d H s hs hh).boundaryStructure=s.boundaryStructure := rfl

set_option backward.isDefEq.respectTransparency false in
omit [HasFiniteBiproducts C] in
theorem strictRelativeStructure_change {X Y : ProjectiveChain (C:=C)} {f : X ⟶ Y} {n : ℤ}
    (s : RelativeSymmetricStructure d f n) (hh : ∀ k, s.boundaryStructure.higher k=0)
    (q : GradingIndex n) :
    pairingBoundary d Y (n+1) (halfPairing d H Y (n+1) (s.higher 0))
      ⟨q.val,by have := q.property; omega⟩ =
      averagedRelativeLeading d H s q - s.leading q := by
  rw [pairingBoundary_half,halfPairing_apply]
  have hq := s.firstBoundary q
  rw [hh 0,map_zero] at hq
  change pairingBoundary d Y (n+1) (s.higher 0) ⟨q.val,by have := q.property; omega⟩ =
    0 + -(s.leading q - gradedTranspose d Y n s.leading q) at hq
  rw [zero_add] at hq
  rw [hq,map_neg,averagedRelativeLeading,halfPairing_apply]
  exact half_sub_average (H _ _) (s.leading q) (gradedTranspose d Y n s.leading q)

set_option backward.isDefEq.respectTransparency false in
def strictRelativeChainHomotopy {X Y : ProjectiveChain (C:=C)}
    {f : X ⟶ Y} {n : ℤ} (s : RelativeSymmetricStructure d f n)
    (hs : gradedTranspose d X (n-1) s.boundaryStructure.leading=s.boundaryStructure.leading)
    (hh : ∀ k, s.boundaryStructure.higher k=0) :
    Homotopy (relativeStructureChainMap d (strictRelativeStructure d H s hs hh))
      (relativeStructureChainMap d s) := by
  let q := strictRelativeStructure d H s hs hh
  let ω := q.leading-s.leading
  have hω : pairingBoundary d Y n ω=0 := by
    change pairingBoundary d Y n (q.leading-s.leading)=0
    rw [map_sub,q.leadingBoundary,s.leadingBoundary,strictRelativeStructure_boundary d H s hs hh,sub_self]
  let B := pairingChainMap d Y n ω hω
  let B₀ := pairingChainMap d Y n 0 (map_zero _)
  have hB₀ : B₀=0 := by
    apply HomologicalComplex.Hom.ext
    funext i
    rfl
  have hω' (i : GradingIndex n) :
      pairingBoundary d Y (n+1) (halfPairing d H Y (n+1) (s.higher 0))
        ⟨i.val,by have := i.property; omega⟩=ω i-0 :=
    (strictRelativeStructure_change d H s hh i).trans (sub_zero _).symm
  let H₀ := pairingChainMapHomotopy d Y n 0 ω (map_zero _) hω _ hω'
  have H₁ : Homotopy B 0 := by
    rw [← hB₀]
    exact H₀
  have H₂ := (H₁.compRight (inr f)).add (Homotopy.ofEq (rfl :
    relativeStructureChainMap d s=relativeStructureChainMap d s))
  have hsum : B≫inr f+relativeStructureChainMap d s=relativeStructureChainMap d q := by
    apply HomologicalComplex.Hom.ext
    funext i
    let I : GradingIndex n := ⟨(n-i,i),by dsimp; omega⟩
    let first := (orientationSign (n-i+1) • (projectiveAdjoint d (f.f (n-i))≫
        s.boundaryStructure.leading ⟨(n-i,i-1),by dsimp; omega⟩))≫
      inlX f (i-1) i (by change i-1+1=i; omega)
    change (ω I≫inrX f i)+(first+s.leading I≫inrX f i)=first+q.leading I≫inrX f i
    change (q.leading I-s.leading I)≫inrX f i+(first+s.leading I≫inrX f i)=_
    rw [sub_comp]
    abel
  simpa only [zero_comp,zero_add,hsum] using H₂

set_option backward.isDefEq.respectTransparency false in
def strictRelativePoincarePair {n : ℤ} (p : SymmetricPoincarePair d n)
    (hs : gradedTranspose d p.boundaryChain (n-1) p.relativeStructure.boundaryStructure.leading =
      p.relativeStructure.boundaryStructure.leading)
    (hh : ∀ k, p.relativeStructure.boundaryStructure.higher k=0) :
    SymmetricPoincarePair d n := by
  let s := strictRelativeStructure d H p.relativeStructure hs hh
  let F := relativeStructureChainMap d s
  have hf : relativeStructureChainMap d p.relativeStructure=p.relativeForm := by
    apply HomologicalComplex.Hom.ext
    funext i
    exact (p.relativeFormula i).symm
  have h : Homotopy F p.relativeForm := (strictRelativeChainHomotopy d H p.relativeStructure hs hh).trans
    (Homotopy.ofEq hf)
  exact
    { p with
      relativeStructure := s
      relativeForm := F
      relativeFormula := fun _ => rfl
      relativeFormInv := (h.compRight p.relativeInverse).trans p.relativeFormInv
      relativeInvForm := (h.compLeft p.relativeInverse).trans p.relativeInvForm }

@[simp] theorem strictRelativePoincarePair_boundary {n : ℤ} (p : SymmetricPoincarePair d n)
    (hs : gradedTranspose d p.boundaryChain (n-1) p.relativeStructure.boundaryStructure.leading =
      p.relativeStructure.boundaryStructure.leading)
    (hh : ∀ k, p.relativeStructure.boundaryStructure.higher k=0) :
    (strictRelativePoincarePair d H p hs hh).boundary d=p.boundary d := rfl

end Novikov.AdditiveAdjoint
