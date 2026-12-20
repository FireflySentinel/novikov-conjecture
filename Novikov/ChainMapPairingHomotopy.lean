module

public import Novikov.ProjectiveLSpectrum

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)
    (X : ProjectiveChain (C := C)) (n : ℤ)

def pairingFromChainHomotopy {f g : projectiveDualChain d n X ⟶ X} (h : Homotopy f g) :
    GradedPairing d X (n+1) := fun t =>
  let a := t.val.1
  let b := t.val.2
  have he : a=n-(b-1) := by have ht:=t.property; dsimp [a,b] at *; omega
  orientationSign a • (eqToHom (congrArg (fun i=>projectiveDualObj d (X.X i)) he) ≫ h.hom (b-1) b)

set_option backward.isDefEq.respectTransparency false in
theorem pairingFromChainHomotopy_at {f g : projectiveDualChain d n X ⟶ X} (h : Homotopy f g)
    (i j : ℤ) (hj : j=i+1) :
    pairingFromChainHomotopy d X n h ⟨(n-i,j),by dsimp; omega⟩ =
      orientationSign (n-i) • h.hom i j := by
  let a := n-i
  let k := j-1
  have hk : k=i := by dsimp [k]; omega
  have he : a=n-k := by dsimp [a,k]; omega
  change orientationSign a • (eqToHom (congrArg (fun m=>projectiveDualObj d (X.X m)) he) ≫ h.hom k j)=_
  have hh : ∀ k' (hk' : k'=i),
      eqToHom (congrArg (fun k=> (projectiveDualChain d n X).X k) hk'.symm) ≫ h.hom k' j=h.hom i j := by
    intro k' hk'
    subst k'
    simp
  have heq : congrArg (fun m=>projectiveDualObj d (X.X m)) he =
      congrArg (fun k=> (projectiveDualChain d n X).X k) hk.symm := Subsingleton.elim _ _
  rw [heq,hh k hk]

set_option backward.isDefEq.respectTransparency false in
theorem pairingFromChainHomotopy_boundary
    (p q : GradedPairing d X n) (hp : pairingBoundary d X n p=0) (hq : pairingBoundary d X n q=0)
    (h : Homotopy (pairingChainMap d X n q hq) (pairingChainMap d X n p hp)) (t : GradingIndex n) :
    pairingBoundary d X (n+1) (pairingFromChainHomotopy d X n h) ⟨t.val,by have _ht:=t.property; omega⟩=
      q t-p t := by
  obtain ⟨⟨a,i⟩,ht⟩ := t
  change a+i=n at ht
  have ha : a=n-i := by omega
  subst a
  change projectiveAdjoint d (X.d (n-i+1) (n-i)) ≫
      pairingFromChainHomotopy d X n h ⟨(n-i+1,i),by dsimp; omega⟩ +
      orientationSign (n-i) • (pairingFromChainHomotopy d X n h ⟨(n-i,i+1),by dsimp; omega⟩ ≫ X.d (i+1) i) = _
  have hh := h.comm i
  rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel i (i-1) by change i-1+1=i; omega),
    prevD_eq _ (show (ComplexShape.down ℤ).Rel (i+1) i by rfl)] at hh
  have h₁ : pairingFromChainHomotopy d X n h ⟨(n-i+1,i),by dsimp; omega⟩ =
      orientationSign (n-i+1) •
        (eqToHom (congrArg (fun j=>projectiveDualObj d (X.X j)) (show n-i+1=n-(i-1) by omega)) ≫
          h.hom (i-1) i) := rfl
  rw [h₁,pairingFromChainHomotopy_at d X n h i (i+1) rfl]
  rw [comp_zsmul,zsmul_comp,smul_smul,orientationSign_sq,one_smul]
  let u : projectiveDualObj d (X.X (n-i)) ⟶ X.X (i+1) := h.hom i (i+1)
  let v : projectiveDualObj d (X.X (n-(i-1))) ⟶ X.X i := h.hom (i-1) i
  change q ⟨(n-i,i),by dsimp; omega⟩ =
    (orientationSign (n-i+1) • projectiveAdjoint d (X.d (n-(i-1)) (n-i))) ≫ v +
      u ≫ X.d (i+1) i + p ⟨(n-i,i),by dsimp; omega⟩ at hh
  have he : projectiveAdjoint d (X.d (n-i+1) (n-i)) ≫
      eqToHom (congrArg (fun j=>projectiveDualObj d (X.X j)) (show n-i+1=n-(i-1) by omega)) =
      projectiveAdjoint d (X.d (n-(i-1)) (n-i)) := by
    have aux : ∀ a b (he : a=b),
        projectiveAdjoint d (X.d a (n-i)) ≫ eqToHom (congrArg (fun j=>projectiveDualObj d (X.X j)) he)=
          projectiveAdjoint d (X.d b (n-i)) := by
      intro a b h
      subst b
      simp
    exact aux _ _ (by omega)
  rw [←Category.assoc,he,←zsmul_comp]
  exact (eq_sub_iff_add_eq.mpr hh.symm)

end Novikov.AdditiveAdjoint
