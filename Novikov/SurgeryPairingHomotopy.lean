module

public import Novikov.SurgeryDualShift
public import Novikov.SurgeryDualHomotopy
public import Novikov.SymmetricStrictification

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)

set_option backward.isDefEq.respectTransparency false in
def pairingFromHomotopy (X : ProjectiveChain (C:=C)) (n : ℤ)
    {f g : projectiveDualChain d n X ⟶ X} (h : Homotopy f g) :
    GradedPairing d X (n+1) :=
  fun q => orientationSign q.val.1 •
    (eqToHom (congrArg (fun i => projectiveDualObj d (X.X i))
      (show q.val.1=n-(q.val.2-1) by have := q.property; omega))≫h.hom (q.val.2-1) q.val.2)

set_option backward.isDefEq.respectTransparency false in
theorem pairingFromHomotopy_boundary (X : ProjectiveChain (C:=C)) (n : ℤ)
    {f g : projectiveDualChain d n X ⟶ X} (h : Homotopy f g) (q : GradingIndex n) :
    pairingBoundary d X (n+1) (pairingFromHomotopy d X n h) ⟨q.val,by have := q.property; omega⟩ =
      eqToHom (congrArg (fun i => projectiveDualObj d (X.X i)) (show q.val.1=n-q.val.2 by
        have := q.property
        omega))≫(f.f q.val.2-g.f q.val.2) := by
  obtain ⟨⟨i,j⟩,hij⟩ := q
  change i+j=n at hij
  have e : i=n-j := by omega
  subst i
  let D := fun i => projectiveDualObj d (X.X i)
  let a := n-j
  let b := n-(j-1)
  have h₁ : (ComplexShape.down ℤ).Rel j (j-1) := by change j-1+1=j; omega
  have h₂ : (ComplexShape.down ℤ).Rel (j+1) j := rfl
  have E : a+1=b := by dsimp [a,b]; omega
  have H := h.comm j
  rw [dNext_eq _ h₁,prevD_eq _ h₂] at H
  let f₀ : D a ⟶ X.X j := f.f j
  let g₀ : D a ⟶ X.X j := g.f j
  let u₀ : D b ⟶ X.X j := h.hom (j-1) j
  let v₀ : D a ⟶ X.X (j+1) := h.hom j (j+1)
  change f₀ = ((orientationSign (a+1) • projectiveAdjoint d (X.d b a))≫u₀) +
    (v₀≫X.d (j+1) j)+g₀ at H
  have Hd : projectiveAdjoint d (X.d (a+1) a)≫eqToHom (congrArg D E) =
      projectiveAdjoint d (X.d b a) := by
    have hh := adjointDifferential_transport d X (a:=a) (a':=a) (b:=a+1) (b':=b) rfl E
    rw [eqToHom_refl,Category.id_comp] at hh
    exact hh.symm
  have Hv : eqToHom (congrArg D (show a=n-((j+1)-1) by dsimp [a]; omega))≫
      h.hom ((j+1)-1) (j+1)=h.hom j (j+1) := by
    have haux (u : ℤ) (e : j=u) :
        eqToHom (congrArg (projectiveDualChain d n X).X e)≫h.hom u (j+1)=h.hom j (j+1) := by
      subst u
      rw [eqToHom_refl,Category.id_comp]
    exact haux _ (by omega)
  change projectiveAdjoint d (X.d (a+1) a)≫
      (orientationSign (a+1) • (eqToHom (congrArg D E)≫h.hom (j-1) j)) +
      orientationSign a • ((orientationSign a • (eqToHom (congrArg D
        (show a=n-((j+1)-1) by dsimp [a]; omega))≫h.hom ((j+1)-1) (j+1)))≫X.d (j+1) j) =
          𝟙 _≫(f₀-g₀)
  rw [Category.id_comp,Hv,comp_zsmul,zsmul_comp,smul_smul,orientationSign_sq,one_smul,
    ← Category.assoc (projectiveAdjoint d (X.d (a+1) a)),Hd,← zsmul_comp]
  exact (eq_sub_iff_add_eq.mpr H.symm)

set_option backward.isDefEq.respectTransparency false in
theorem pairingChainMap_push {X Y : ProjectiveChain (C:=C)} (f : X ⟶ Y) (n : ℤ)
    (p : GradedPairing d X n) (hp : pairingBoundary d X n p=0)
    (hq : pairingBoundary d Y n (pushPairing d f n p)=0) :
    pairingChainMap d Y n (pushPairing d f n p) hq =
      projectiveDualChainMap d n f≫pairingChainMap d X n p hp≫f := by
  apply HomologicalComplex.Hom.ext
  funext i
  rfl

theorem pushPairing_cycle_of_cycle {X Y : ProjectiveChain (C:=C)} (f : X ⟶ Y) (n : ℤ)
    (p : GradedPairing d X n) (hp : pairingBoundary d X n p=0) :
    pairingBoundary d Y n (pushPairing d f n p)=0 := by rw [pushPairing_boundary,hp,map_zero]

set_option backward.isDefEq.respectTransparency false in
def pushPairingMapHomotopy {X Y : ProjectiveChain (C:=C)} {f g : X ⟶ Y}
    (n : ℤ) (p : GradedPairing d X n) (hp : pairingBoundary d X n p=0) (h : Homotopy f g) :
    Homotopy (pairingChainMap d Y n (pushPairing d f n p) (pushPairing_cycle_of_cycle d f n p hp))
      (pairingChainMap d Y n (pushPairing d g n p) (pushPairing_cycle_of_cycle d g n p hp)) := by
  let P := pairingChainMap d X n p hp
  let K := ((projectiveDualChainHomotopy d n h).compRight (P≫f)).trans
    ((h.compLeft P).compLeft (projectiveDualChainMap d n g))
  exact (Homotopy.ofEq (pairingChainMap_push d f n p hp _)).trans
    (K.trans (Homotopy.ofEq (pairingChainMap_push d g n p hp _).symm))

set_option backward.isDefEq.respectTransparency false in
theorem pushPairingMapHomotopy_hom {X Y : ProjectiveChain (C:=C)} {f g : X ⟶ Y}
    (n : ℤ) (p : GradedPairing d X n) (hp : pairingBoundary d X n p=0) (h : Homotopy f g) (i j : ℤ) :
    (pushPairingMapHomotopy d n p hp h).hom i j =
      (orientationSign (n-i) • projectiveAdjoint d (h.hom (n-j) (n-i)))≫
        p ⟨(n-j,j),by dsimp; omega⟩≫f.f j+
      projectiveAdjoint d (g.f (n-i))≫p ⟨(n-i,i),by dsimp; omega⟩≫h.hom i j := by
  unfold pushPairingMapHomotopy
  simp only [Homotopy.trans,Homotopy.ofEq,zero_add,add_zero,Homotopy.compLeft,
    Homotopy.compRight,HomologicalComplex.comp_f]
  rfl

set_option backward.isDefEq.respectTransparency false in
def pushPairingDifference {X Y : ProjectiveChain (C:=C)} {f g : X ⟶ Y}
    (n : ℤ) (p : GradedPairing d X n) (hp : pairingBoundary d X n p=0) (h : Homotopy f g) :
    GradedPairing d Y (n+1) :=
  pairingFromHomotopy d Y n (pushPairingMapHomotopy d n p hp h)

def pairingBoundaryNext (X : ProjectiveChain (C:=C)) (n : ℤ) :
    GradedPairing d X (n+1) →+ GradedPairing d X n where
  toFun p q := pairingBoundary d X (n+1) p ⟨q.val,by have := q.property; omega⟩
  map_zero' := by funext q; exact congrFun (map_zero (pairingBoundary d X (n+1))) _
  map_add' p r := by funext q; exact congrFun (map_add (pairingBoundary d X (n+1)) p r) _

theorem pairingBoundaryNext_transpose (X : ProjectiveChain (C:=C)) (n : ℤ)
    (v : GradedPairing d X (n+1)) :
    pairingBoundaryNext d X n (gradedTranspose d X (n+1) v) =
      gradedTranspose d X n (pairingBoundaryNext d X n v) := by
  funext q
  exact congrFun (pairingBoundary_transpose d X (n+1) v) ⟨q.val,by have := q.property; omega⟩

theorem pairingBoundaryNext_half (H : ProjectiveHomUniqueHalf (C:=C))
    (X : ProjectiveChain (C:=C)) (n : ℤ) (v : GradedPairing d X (n+1)) :
    pairingBoundaryNext d X n (halfPairing d H X (n+1) v) =
      halfPairing d H X n (pairingBoundaryNext d X n v) := by
  funext q
  let q' : GradingIndex (n+1-1) := ⟨q.val,by have := q.property; omega⟩
  have h := congrFun (pairingBoundary_half d H X (n+1) v) q'
  rw [halfPairing_apply] at h
  rw [halfPairing_apply]
  exact h

set_option backward.isDefEq.respectTransparency false in
theorem pushPairingDifference_boundary {X Y : ProjectiveChain (C:=C)} {f g : X ⟶ Y}
    (n : ℤ) (p : GradedPairing d X n) (hp : pairingBoundary d X n p=0) (h : Homotopy f g) :
    pairingBoundaryNext d Y n (pushPairingDifference d n p hp h) =
      pushPairing d f n p - pushPairing d g n p := by
  funext q
  obtain ⟨⟨a,b⟩,e⟩ := q
  change a+b=n at e
  have hc : a=n-b := by omega
  subst a
  have H := pairingFromHomotopy_boundary d Y n (pushPairingMapHomotopy d n p hp h)
    ⟨(n-b,b),e⟩
  change _ = 𝟙 _≫_ at H
  rw [Category.id_comp] at H
  exact H

def symmetricPushPairingDifference {X Y : ProjectiveChain (C:=C)} {f g : X ⟶ Y}
    (H : ProjectiveHomUniqueHalf (C:=C)) (n : ℤ)
    (p : GradedPairing d X n) (hp : pairingBoundary d X n p=0) (h : Homotopy f g) :
    GradedPairing d Y (n+1) :=
  let b := pushPairingDifference d n p hp h
  halfPairing d H Y (n+1) (b+gradedTranspose d Y (n+1) b)

theorem symmetricPushPairingDifference_transpose {X Y : ProjectiveChain (C:=C)} {f g : X ⟶ Y}
    (H : ProjectiveHomUniqueHalf (C:=C)) (n : ℤ)
    (p : GradedPairing d X n) (hp : pairingBoundary d X n p=0) (h : Homotopy f g) :
    gradedTranspose d Y (n+1) (symmetricPushPairingDifference d H n p hp h) =
      symmetricPushPairingDifference d H n p hp h := by
  unfold symmetricPushPairingDifference
  rw [gradedTranspose_half,map_add,gradedTranspose_sq]
  exact congrArg (halfPairing d H Y (n+1)) (add_comm _ _)

theorem symmetricPushPairingDifference_boundary {X Y : ProjectiveChain (C:=C)} {f g : X ⟶ Y}
    (H : ProjectiveHomUniqueHalf (C:=C)) (n : ℤ)
    (p : GradedPairing d X n) (hp : pairingBoundary d X n p=0)
    (hs : gradedTranspose d X n p=p) (h : Homotopy f g) :
    pairingBoundaryNext d Y n (symmetricPushPairingDifference d H n p hp h) =
      pushPairing d f n p-pushPairing d g n p := by
  unfold symmetricPushPairingDifference
  rw [pairingBoundaryNext_half,map_add,pairingBoundaryNext_transpose]
  have e := pushPairingDifference_boundary d n p hp h
  rw [e]
  have ht : gradedTranspose d Y n (pushPairing d f n p-pushPairing d g n p) =
      pushPairing d f n p-pushPairing d g n p := by
    rw [map_sub,pushPairing_transpose,pushPairing_transpose,hs]
  rw [ht]
  apply (gradedPairingUniqueHalf d H Y n).injective
  exact halfPairing_double d H Y _ _

end Novikov.AdditiveAdjoint
