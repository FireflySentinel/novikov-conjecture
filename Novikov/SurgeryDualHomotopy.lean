module

public import Novikov.ProjectiveLSpectrum

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)

theorem projectiveDualChainMap_zero (n : ℤ) (X Y : ProjectiveChain (C := C)) :
    projectiveDualChainMap d n (0 : X ⟶ Y) = 0 := by
  apply HomologicalComplex.Hom.ext
  funext i
  exact projectiveAdjoint_zero d _ _

set_option backward.isDefEq.respectTransparency false in
def projectiveDualChainHomotopy {X Y : ProjectiveChain (C := C)} {f g : X ⟶ Y}
    (n : ℤ) (h : Homotopy f g) :
    Homotopy (projectiveDualChainMap d n f) (projectiveDualChainMap d n g) where
  hom i j := orientationSign (n-i) • projectiveAdjoint d (h.hom (n-j) (n-i))
  zero i j hij := by
    have hf : ¬(ComplexShape.down ℤ).Rel (n-i) (n-j) := by
      intro hh
      apply hij
      change (n-j)+1=n-i at hh
      change i+1=j
      omega
    rw [h.zero _ _ hf,projectiveAdjoint_zero,smul_zero]
  comm i := by
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel i (i-1) by change i-1+1=i; omega),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (i+1) i by rfl)]
    let a := n-i
    let b := n-(i-1)
    let c := n-(i+1)
    have hab : (ComplexShape.down ℤ).Rel b a := by
      change a+1=b
      dsimp [a,b]
      omega
    have hac : (ComplexShape.down ℤ).Rel a c := by
      change c+1=a
      dsimp [a,c]
      omega
    change projectiveAdjoint d (f.f a) =
      (orientationSign (a+1) • projectiveAdjoint d (Y.d b a)) ≫
          (orientationSign b • projectiveAdjoint d (h.hom a b)) +
      (orientationSign a • projectiveAdjoint d (h.hom c a)) ≫
          (orientationSign (c+1) • projectiveAdjoint d (X.d a c)) +
      projectiveAdjoint d (g.f a)
    have hb : orientationSign b=orientationSign (a+1) := congrArg orientationSign (show b=a+1 by
      dsimp [a,b]; omega)
    have hc : orientationSign (c+1)=orientationSign a := congrArg orientationSign (show c+1=a by
      dsimp [a,c]; omega)
    rw [hb,hc,zsmul_comp,comp_zsmul,smul_smul,orientationSign_sq,one_smul,
      zsmul_comp,comp_zsmul,smul_smul,orientationSign_sq,one_smul,
      ← projectiveAdjoint_comp,← projectiveAdjoint_comp,← projectiveAdjoint_add,← projectiveAdjoint_add]
    congr 1
    have hh := h.comm a
    rw [dNext_eq _ hac, prevD_eq _ hab] at hh
    exact hh.trans (congrArg (·+g.f a) (add_comm _ _))

def projectiveDualChainHomotopyEquiv {X Y : ProjectiveChain (C := C)} (n : ℤ)
    (e : HomotopyEquiv X Y) : HomotopyEquiv (projectiveDualChain d n Y) (projectiveDualChain d n X) where
  hom := projectiveDualChainMap d n e.hom
  inv := projectiveDualChainMap d n e.inv
  homotopyHomInvId := by
    rw [← projectiveDualChainMap_comp,← projectiveDualChainMap_id]
    exact projectiveDualChainHomotopy d n e.homotopyInvHomId
  homotopyInvHomId := by
    rw [← projectiveDualChainMap_comp,← projectiveDualChainMap_id]
    exact projectiveDualChainHomotopy d n e.homotopyHomInvId

set_option backward.isDefEq.respectTransparency false in
theorem projectiveAdjoint_involutive {P Q : Karoubi C} (f : P ⟶ Q) :
    eqToHom (projectiveDualObj_dual d P).symm ≫ projectiveAdjoint d (projectiveAdjoint d f) ≫
      eqToHom (projectiveDualObj_dual d Q) = f := by
  apply Karoubi.hom_ext
  rw [Karoubi.comp_f,Karoubi.comp_f,Karoubi.eqToHom_f,Karoubi.eqToHom_f]
  change (P.p ≫ 𝟙 _) ≫ d.adj _ _ (d.adj _ _ f.f) ≫
    (d.adj _ _ (d.adj _ _ Q.p) ≫ 𝟙 _) = f.f
  rw [d.adj_adj,d.adj_adj,Category.comp_id,Category.comp_id,Karoubi.comp_p,Karoubi.p_comp]

theorem projectiveAdjoint_involutive_transport {P Q : Karoubi C} (f : P ⟶ Q) :
    projectiveAdjoint d (projectiveAdjoint d f) ≫ eqToHom (projectiveDualObj_dual d Q) =
      eqToHom (projectiveDualObj_dual d P) ≫ f := by
  let a : projectiveDualObj d (projectiveDualObj d P) ⟶ P :=
    eqToHom (projectiveDualObj_dual d P)
  let b : P ⟶ projectiveDualObj d (projectiveDualObj d P) :=
    eqToHom (projectiveDualObj_dual d P).symm
  let v := projectiveAdjoint d (projectiveAdjoint d f) ≫ eqToHom (projectiveDualObj_dual d Q)
  have h : b ≫ v=f := projectiveAdjoint_involutive d f
  have hh : a≫b=𝟙 (projectiveDualObj d (projectiveDualObj d P)) := by
    change eqToHom _ ≫ eqToHom _ = _
    rw [eqToHom_trans,eqToHom_refl]
  change v = a≫f
  rw [← h,← Category.assoc,hh,Category.id_comp]

def projectiveDoubleDualOneComponent (X : ProjectiveChain (C := C)) (i : ℤ) :
    (projectiveDualChain d 1 (projectiveDualChain d 1 X)).X i ≅ X.X i :=
  eqToIso (doubleDualObjectEq d 1 i X)

set_option backward.isDefEq.respectTransparency false in
theorem projectiveDoubleDualOneComponent_comm (X : ProjectiveChain (C := C)) (i j : ℤ)
    (h : (ComplexShape.down ℤ).Rel i j) :
    (projectiveDoubleDualOneComponent d X i).hom ≫ X.d i j =
      (projectiveDualChain d 1 (projectiveDualChain d 1 X)).d i j ≫
        (projectiveDoubleDualOneComponent d X j).hom := by
  let a := 1-(1-i)
  let b := 1-(1-j)
  have ha : a=i := by dsimp [a]; omega
  have hb : b=j := by dsimp [b]; omega
  have hh : j+1=i := h
  have hsg : 1-(1-j)+1=1-i+1+2*(i-1) := by omega
  have heven : orientationSign (2*(i-1))=1 := ite_eq_left ⟨i-1,by omega⟩
  have hs : orientationSign (1-(1-j)+1)=orientationSign (1-i+1) := by
    rw [hsg,orientationSign_add,heven,mul_one]
  change eqToHom (doubleDualObjectEq d 1 i X) ≫ X.d i j =
    (orientationSign (1-i+1) • projectiveAdjoint d
      (orientationSign (1-(1-j)+1) • projectiveAdjoint d (X.d a b))) ≫
        eqToHom (doubleDualObjectEq d 1 j X)
  rw [projectiveAdjoint_zsmul,hs,smul_smul,orientationSign_sq,one_smul]
  have h₀ : doubleDualObjectEq d 1 i X =
      (projectiveDualObj_dual d (X.X a)).trans (congrArg X.X ha) := Subsingleton.elim _ _
  have h₁ : doubleDualObjectEq d 1 j X =
      (projectiveDualObj_dual d (X.X b)).trans (congrArg X.X hb) := Subsingleton.elim _ _
  let p₀ := eqToHom (projectiveDualObj_dual d (X.X a))
  let p₁ := eqToHom (congrArg X.X ha)
  let q₀ := eqToHom (projectiveDualObj_dual d (X.X b))
  let q₁ := eqToHom (congrArg X.X hb)
  have hi₀ : eqToHom (doubleDualObjectEq d 1 i X) = p₀≫p₁ := by
    exact (congrArg eqToHom h₀).trans (eqToHom_trans _ _).symm
  have hi₁ : eqToHom (doubleDualObjectEq d 1 j X) = q₀≫q₁ := by
    exact (congrArg eqToHom h₁).trans (eqToHom_trans _ _).symm
  rw [hi₀,hi₁]
  have hd : eqToHom (congrArg X.X ha) ≫ X.d i j = X.d a b ≫ eqToHom (congrArg X.X hb) := by
    have hm : ∀ (a b i j : ℤ) (ha : a=i) (hb : b=j),
        eqToHom (congrArg X.X ha) ≫ X.d i j = X.d a b ≫ eqToHom (congrArg X.X hb) := by
      intro a b i j ha hb
      subst i
      subst j
      simp
    exact hm a b i j ha hb
  calc
    _ = p₀≫(p₁≫X.d i j) := Category.assoc _ _ _
    _ = p₀≫(X.d a b≫q₁) := congrArg (fun q => p₀≫q) hd
    _ = (p₀≫X.d a b)≫q₁ := (Category.assoc _ _ _).symm
    _ = (projectiveAdjoint d (projectiveAdjoint d (X.d a b))≫q₀)≫q₁ :=
      congrArg (fun q => q≫q₁) (projectiveAdjoint_involutive_transport d (X.d a b)).symm
    _ = _ := Category.assoc _ _ _

def projectiveDoubleDualOneIso (X : ProjectiveChain (C := C)) :
    projectiveDualChain d 1 (projectiveDualChain d 1 X) ≅ X :=
  HomologicalComplex.Hom.isoOfComponents (projectiveDoubleDualOneComponent d X) (projectiveDoubleDualOneComponent_comm d X)

end Novikov.AdditiveAdjoint
