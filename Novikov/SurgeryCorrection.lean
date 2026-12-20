module

public import Novikov.SurgeryRetract

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex.homotopyCofiber

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)

def sparsePairing (X : ProjectiveChain (C := C)) {n a b : ℤ} (h : a+b=n)
    (f : projectiveDualObj d (X.X a) ⟶ X.X b) : GradedPairing d X n :=
  fun q => if ha : q.val.1=a then
    eqToHom (congrArg (fun i => projectiveDualObj d (X.X i)) ha) ≫ f ≫
      eqToHom (congrArg X.X (show b=q.val.2 by have hh := q.property; omega))
    else 0

theorem sparsePairing_entry (X : ProjectiveChain (C := C)) {n a b : ℤ} (h : a+b=n)
    (f : projectiveDualObj d (X.X a) ⟶ X.X b) :
    sparsePairing d X h f ⟨(a,b),h⟩ = f := by
  unfold sparsePairing
  rw [dite_eq_left (show a=a from rfl)]
  change 𝟙 _ ≫ f ≫ 𝟙 _ = f
  simp

theorem sparsePairing_entry_transport (X : ProjectiveChain (C := C)) {n a b a' b' : ℤ}
    (h : a+b=n) (h' : a'+b'=n) (ha : a'=a) (hb : b=b')
    (f : projectiveDualObj d (X.X a) ⟶ X.X b) :
    sparsePairing d X h f ⟨(a',b'),h'⟩ =
      eqToHom (congrArg (fun i => projectiveDualObj d (X.X i)) ha) ≫ f ≫
        eqToHom (congrArg X.X hb) := by
  subst a'
  subst b'
  rw [sparsePairing_entry]
  simp

theorem sparsePairing_off {X : ProjectiveChain (C := C)} {n a b : ℤ} (h : a+b=n)
    (f : projectiveDualObj d (X.X a) ⟶ X.X b) (q : GradingIndex n) (hq : q.val.1≠a) :
    sparsePairing d X h f q = 0 := dite_eq_right hq

theorem sparsePairing_boundary_horizontal {X : ProjectiveChain (C := C)} {n a b : ℤ} (h : a+b=n)
    (f : projectiveDualObj d (X.X a) ⟶ X.X b) :
    pairingBoundary d X n (sparsePairing d X h f) ⟨(a,b-1),by dsimp; omega⟩ =
      orientationSign a • (f ≫ X.d b (b-1)) := by
  change projectiveAdjoint d (X.d (a+1) a) ≫
      sparsePairing d X h f ⟨(a+1,b-1),by dsimp; omega⟩ +
      orientationSign a • (sparsePairing d X h f ⟨(a,b-1+1),by dsimp; omega⟩ ≫ X.d (b-1+1) (b-1)) = _
  rw [sparsePairing_off d h f _ (by dsimp; omega),comp_zero,zero_add]
  have hh : ∀ c : ℤ, ∀ hc : a+c=n, c=b →
      sparsePairing d X h f ⟨(a,c),hc⟩ ≫ X.d c (b-1) = f ≫ X.d b (b-1) := by
    intro c hc hcb
    subst c
    rw [sparsePairing_entry]
  rw [hh _ _ (by omega)]

theorem sparsePairing_boundary_zero {X : ProjectiveChain (C := C)} {n a b : ℤ} (h : a+b=n)
    (f : projectiveDualObj d (X.X a) ⟶ X.X b) (q : GradingIndex (n-1))
    (h₁ : q.val.1+1≠a) (h₂ : q.val.1≠a) :
    pairingBoundary d X n (sparsePairing d X h f) q = 0 := by
  change projectiveAdjoint d (X.d (q.val.1+1) q.val.1) ≫
      sparsePairing d X h f ⟨(q.val.1+1,q.val.2),by have hh:=q.property; dsimp at hh ⊢; omega⟩ +
      orientationSign q.val.1 • (sparsePairing d X h f
        ⟨(q.val.1,q.val.2+1),by have hh:=q.property; dsimp at hh ⊢; omega⟩ ≫
          X.d (q.val.2+1) q.val.2) = _
  rw [sparsePairing_off d h f _ h₁,sparsePairing_off d h f _ h₂,comp_zero,zero_comp,smul_zero,add_zero]

def symmetrizePairing {X : ProjectiveChain (C := C)} {n : ℤ} (v : GradedPairing d X n) :
    GradedPairing d X n :=
  v+gradedTranspose d X n v

set_option backward.isDefEq.respectTransparency false in
theorem symmetrizeSparsePairing_at_swap (X : ProjectiveChain (C := C)) {n a b : ℤ} (h : a+b=n)
    (ha : b≠a) (f : projectiveDualObj d (X.X a) ⟶ X.X b) :
    symmetrizePairing d (sparsePairing d X h f) ⟨(b,a),by dsimp; omega⟩ =
      orientationSign (b*a) • pairingTranspose d f := by
  let p := sparsePairing d X h f
  change p ⟨(b,a),by dsimp; omega⟩ +
    orientationSign (b*a) • pairingTranspose d (p ⟨(a,b),h⟩) = _
  change sparsePairing d X h f _ + orientationSign (b*a) •
    pairingTranspose d (sparsePairing d X h f ⟨(a,b),h⟩) = _
  rw [sparsePairing_off d h f _ ha,sparsePairing_entry,zero_add]

theorem symmetrizeSparsePairing_at_swap_transport (X : ProjectiveChain (C := C)) {n a b b' : ℤ}
    (h : a+b=n) (h' : b'+a=n) (ha : b≠a) (hb : b'=b)
    (f : projectiveDualObj d (X.X a) ⟶ X.X b) :
    symmetrizePairing d (sparsePairing d X h f) ⟨(b',a),h'⟩ =
      eqToHom (congrArg (fun i => projectiveDualObj d (X.X i)) hb) ≫
        (orientationSign (b*a) • pairingTranspose d f) := by
  subst b'
  rw [symmetrizeSparsePairing_at_swap d X h ha f]
  simp

theorem symmetrizePairing_symmetric {X : ProjectiveChain (C := C)} {n : ℤ} (v : GradedPairing d X n) :
    gradedTranspose d X n (symmetrizePairing d v) = symmetrizePairing d v := by
  unfold symmetrizePairing
  rw [map_add,gradedTranspose_sq,add_comm]

theorem correctedPairing_symmetric {X : ProjectiveChain (C := C)} {n : ℤ}
    (p : GradedPairing d X (n-1)) (hp : gradedTranspose d X (n-1) p=p) (v : GradedPairing d X n) :
    gradedTranspose d X (n-1) (p-pairingBoundary d X n (symmetrizePairing d v)) =
      p-pairingBoundary d X n (symmetrizePairing d v) := by
  rw [map_sub,hp,← pairingBoundary_transpose,symmetrizePairing_symmetric]

theorem correctedPairing_cycle {X : ProjectiveChain (C := C)} {n : ℤ}
    (p : GradedPairing d X (n-1)) (hp : pairingBoundary d X (n-1) p=0) (v : GradedPairing d X n) :
    pairingBoundary d X (n-1) (p-pairingBoundary d X n (symmetrizePairing d v)) = 0 := by
  rw [map_sub,hp,pairingBoundary_sq,sub_zero]

abbrev pairingBoundaryOne (X : ProjectiveChain (C := C)) :
    GradedPairing d X 1 →+ GradedPairing d X 0 :=
  pairingBoundary d X 1

theorem sparsePairing_boundary_at {X : ProjectiveChain (C := C)} {t : ℤ}
    (f : projectiveDualObj d (X.X t) ⟶ X.X (1-t)) {j : ℤ} (hj : j=(1-t)-1) :
    pairingBoundaryOne d X (sparsePairing d X (show t+(1-t)=1 by omega) f)
      ⟨(t,j),by dsimp; omega⟩ = orientationSign t • (f ≫ X.d (1-t) j) := by
  subst j
  exact sparsePairing_boundary_horizontal d (show t+(1-t)=1 by omega) f

set_option backward.isDefEq.respectTransparency false in
theorem correction_cancels_top {X : ProjectiveChain (C := C)} {t : ℤ} (ht : 0 < t)
    (p : GradedPairing d X 0)
    (f : projectiveDualObj d (X.X t) ⟶ X.X (1-t))
    (hf : p ⟨(t,-t),by dsimp; omega⟩ = orientationSign t • (f ≫ X.d (1-t) (-t))) :
    (p-pairingBoundaryOne d X (symmetrizePairing d
      (sparsePairing d X (show t+(1-t)=1 by omega) f))) ⟨(t,-t),by dsimp; omega⟩ = 0 := by
  let u := sparsePairing d X (show t+(1-t)=1 by omega) f
  have h₁ : pairingBoundaryOne d X u ⟨(t,-t),by dsimp; omega⟩ =
      orientationSign t • (f ≫ X.d (1-t) (-t)) :=
    sparsePairing_boundary_at d f (show -t=(1-t)-1 by omega)
  have h₂ : pairingBoundaryOne d X u ⟨(-t,t),by dsimp; omega⟩ = 0 :=
    sparsePairing_boundary_zero d (show t+(1-t)=1 by omega) f _ (by dsimp; omega) (by dsimp; omega)
  have hh : pairingBoundaryOne d X (gradedTranspose d X 1 u) ⟨(t,-t),by dsimp; omega⟩ = 0 := by
    change pairingBoundary d X 1 (gradedTranspose d X 1 u) _ = _
    rw [pairingBoundary_transpose]
    change orientationSign (t*(-t)) • pairingTranspose d (pairingBoundaryOne d X u
      ⟨(-t,t),by dsimp; omega⟩) = _
    rw [h₂,pairingTranspose_zero,smul_zero]
  let q : GradingIndex 0 := ⟨(t,-t),by dsimp; omega⟩
  change (p - pairingBoundaryOne d X (u+gradedTranspose d X 1 u)) q = 0
  rw [map_add]
  change p q - (pairingBoundaryOne d X u q +
    pairingBoundaryOne d X (gradedTranspose d X 1 u) q) = 0
  dsimp only [q]
  rw [h₁,hh,hf,add_zero,sub_self]

set_option backward.isDefEq.respectTransparency false in
theorem correction_cancels_top_transpose {X : ProjectiveChain (C := C)} {t : ℤ} (ht : 0 < t)
    (p : GradedPairing d X 0) (hp : gradedTranspose d X 0 p=p)
    (f : projectiveDualObj d (X.X t) ⟶ X.X (1-t))
    (hf : p ⟨(t,-t),by dsimp; omega⟩ = orientationSign t • (f ≫ X.d (1-t) (-t))) :
    ∀ q : GradingIndex 0, q.val.1 = t ∨ q.val.2 = t →
      (p-pairingBoundaryOne d X (symmetrizePairing d
        (sparsePairing d X (show t+(1-t)=1 by omega) f))) q = 0 := by
  let p' := p - pairingBoundaryOne d X (symmetrizePairing d
    (sparsePairing d X (show t+(1-t)=1 by omega) f))
  have hp' : gradedTranspose d X 0 p' = p' := correctedPairing_symmetric d (n := 1) p hp _
  have hzero : p' ⟨(t,-t),by dsimp; omega⟩ = 0 := correction_cancels_top d ht p f hf
  have hzero' : p' ⟨(-t,t),by dsimp; omega⟩ = 0 := by
    have hh := congrFun hp' ⟨(-t,t),by dsimp; omega⟩
    change orientationSign ((-t)*t) • pairingTranspose d (p' ⟨(t,-t),by dsimp; omega⟩) =
      p' ⟨(-t,t),by dsimp; omega⟩ at hh
    rw [hzero,pairingTranspose_zero,smul_zero] at hh
    exact hh.symm
  rintro ⟨⟨i,j⟩,h⟩ hh
  dsimp at h hh
  rcases hh with hi | hj
  · subst i
    have hj : j = -t := by omega
    subst j
    exact hzero
  · subst j
    have hi : i = -t := by omega
    subst i
    exact hzero'

set_option backward.isDefEq.respectTransparency false in
theorem correction_cancels_top_transport {X : ProjectiveChain (C := C)}
    {t j k : ℤ} (ht : 0 < t) (h₁ : t+j=0) (h₂ : t+k=1)
    (p : GradedPairing d X 0) (hp : gradedTranspose d X 0 p=p)
    (f : projectiveDualObj d (X.X t) ⟶ X.X k)
    (hf : p ⟨(t,j),h₁⟩ = orientationSign t • (f ≫ X.d k j)) :
    ∀ q : GradingIndex 0, q.val.1=t ∨ q.val.2=t →
      (p-pairingBoundaryOne d X (symmetrizePairing d (sparsePairing d X h₂ f))) q = 0 := by
  have hj : j = -t := by omega
  have hk : k = 1-t := by omega
  subst j
  subst k
  exact correction_cancels_top_transpose d ht p hp f hf

end Novikov.AdditiveAdjoint
