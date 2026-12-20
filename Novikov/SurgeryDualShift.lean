module

public import Novikov.SurgeryBoundary
public import Novikov.SurgeryTopSplit

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov

universe u v

variable {V : Type u} [Category.{v} V] [Preadditive V]

abbrev degreeShiftUp (Y : ChainComplex V ℤ) : ChainComplex V ℤ where
  X i := Y.X (i-1)
  d i j := -Y.d (i-1) (j-1)
  shape i j h := by
    rw [Y.shape,neg_zero]
    intro hh
    apply h
    change j+1=i
    change (j-1)+1=i-1 at hh
    omega
  d_comp_d' i j k _ _ := by rw [CategoryTheory.Preadditive.neg_comp_neg,HomologicalComplex.d_comp_d]

abbrev degreeShiftUpMap {X Y : ChainComplex V ℤ} (f : X ⟶ Y) : degreeShiftUp X ⟶ degreeShiftUp Y where
  f i := f.f (i-1)
  comm' i j _ := by
    change f.f (i-1) ≫ (-Y.d (i-1) (j-1)) = (-X.d (i-1) (j-1)) ≫ f.f (j-1)
    rw [comp_neg,neg_comp,f.comm]

set_option backward.isDefEq.respectTransparency false in
def degreeShiftUpHomotopy {X Y : ChainComplex V ℤ} {f g : X ⟶ Y} (h : Homotopy f g) :
    Homotopy (degreeShiftUpMap f) (degreeShiftUpMap g) where
  hom i j := -h.hom (i-1) (j-1)
  zero i j hij := by
    rw [h.zero,neg_zero]
    intro hh
    apply hij
    change i+1=j
    change (i-1)+1=j-1 at hh
    omega
  comm i := by
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel i (i-1) by change (i-1)+1=i; omega),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (i+1) i by rfl)]
    change f.f (i-1) = (-X.d (i-1) (i-1-1)) ≫ (-h.hom (i-1-1) (i-1)) +
      (-h.hom (i-1) (i+1-1)) ≫ (-Y.d (i+1-1) (i-1)) + g.f (i-1)
    rw [CategoryTheory.Preadditive.neg_comp_neg,CategoryTheory.Preadditive.neg_comp_neg]
    have hh := h.comm (i-1)
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel (i-1) (i-1-1) by change (i-1-1)+1=i-1; omega),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (i+1-1) (i-1) by change (i-1)+1=i+1-1; omega)] at hh
    exact hh

def degreeShiftUpHomotopyEquiv {X Y : ChainComplex V ℤ} (e : HomotopyEquiv X Y) :
    HomotopyEquiv (degreeShiftUp X) (degreeShiftUp Y) where
  hom := degreeShiftUpMap e.hom
  inv := degreeShiftUpMap e.inv
  homotopyHomInvId := degreeShiftUpHomotopy e.homotopyHomInvId
  homotopyInvHomId := degreeShiftUpHomotopy e.homotopyInvHomId

set_option backward.isDefEq.respectTransparency false in
def degreeShiftUpDownIso (X : ChainComplex V ℤ) : degreeShiftOne (degreeShiftUp X) ≅ X :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => eqToIso (congrArg X.X (show i+1-1=i by omega))) (by
      intro i j _
      change eqToHom (congrArg X.X (show i+1-1=i by omega)) ≫ X.d i j =
        (-(-X.d (i+1-1) (j+1-1))) ≫ eqToHom (congrArg X.X (show j+1-1=j by omega))
      rw [neg_neg]
      exact complex_d_transport X (show i+1-1=i by omega) (show j+1-1=j by omega))

set_option backward.isDefEq.respectTransparency false in
theorem degreeShiftUpDownIso_natural {X Y : ChainComplex V ℤ} (f : X ⟶ Y) :
    (degreeShiftUpDownIso X).hom ≫ f =
      degreeShiftOneMap (degreeShiftUpMap f) ≫ (degreeShiftUpDownIso Y).hom := by
  apply HomologicalComplex.Hom.ext
  funext i
  exact complex_map_transport f (show i+1-1=i by omega)

set_option backward.isDefEq.respectTransparency false in
def degreeShiftUp_reflectHomotopyEquiv {X Y : ChainComplex V ℤ} (f : X ⟶ Y)
    (e : HomotopyEquiv (degreeShiftUp X) (degreeShiftUp Y))
    (he : e.hom = degreeShiftUpMap f) : HomotopyEquiv X Y := by
  let e' := (HomotopyEquiv.ofIso (degreeShiftUpDownIso X).symm).trans
    ((degreeShiftOneHomotopyEquiv e).trans (HomotopyEquiv.ofIso (degreeShiftUpDownIso Y)))
  have hh : e'.hom = f := by
    change (degreeShiftUpDownIso X).inv ≫ degreeShiftOneMap e.hom ≫ (degreeShiftUpDownIso Y).hom = f
    rw [he,← degreeShiftUpDownIso_natural,Iso.inv_hom_id_assoc]
  exact { hom := f
          inv := e'.inv
          homotopyHomInvId := by rw [← hh]; exact e'.homotopyHomInvId
          homotopyInvHomId := by rw [← hh]; exact e'.homotopyInvHomId }

namespace AdditiveAdjoint

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)

def signedIdentityIso (P : Karoubi C) (i : ℤ) : P ≅ P where
  hom := orientationSign i • 𝟙 P
  inv := orientationSign i • 𝟙 P
  hom_inv_id := by rw [zsmul_comp,comp_zsmul,Category.id_comp,smul_smul,orientationSign_sq,one_smul]
  inv_hom_id := by rw [zsmul_comp,comp_zsmul,Category.id_comp,smul_smul,orientationSign_sq,one_smul]

def dualOneShiftComponent (X : ProjectiveChain (C := C)) (i : ℤ) :
    (projectiveDualChain d 1 X).X i ≅ (degreeShiftUp (projectiveDualChain d 0 X)).X i :=
  signedIdentityIso _ (1-i+1) ≪≫
    eqToIso (congrArg (fun j => projectiveDualObj d (X.X j)) (show 1-i=0-(i-1) by omega))

theorem orientationSign_down_neg {i j : ℤ} (h : j+1=i) :
    orientationSign (1-j+1) = -orientationSign (1-i+1) := by
  have hh : 1-j+1=1-i+1+1 := by omega
  rw [hh,orientationSign_succ]

theorem adjointDifferential_transport (X : ProjectiveChain (C := C)) {a a' b b' : ℤ}
    (ha : a=a') (hb : b=b') :
    eqToHom (congrArg (fun i => projectiveDualObj d (X.X i)) ha) ≫ projectiveAdjoint d (X.d b' a') =
      projectiveAdjoint d (X.d b a) ≫ eqToHom (congrArg (fun i => projectiveDualObj d (X.X i)) hb) := by
  subst a'
  subst b'
  simp

set_option backward.isDefEq.respectTransparency false in
theorem dualOneShiftComponent_comm {X : ProjectiveChain (C := C)} (i j : ℤ)
    (h : (ComplexShape.down ℤ).Rel i j) :
    (dualOneShiftComponent d X i).hom ≫ (degreeShiftUp (projectiveDualChain d 0 X)).d i j =
      (projectiveDualChain d 1 X).d i j ≫ (dualOneShiftComponent d X j).hom := by
  let a := 1-i
  let b := 1-j
  let a' := 0-(i-1)
  let b' := 0-(j-1)
  have ha : a=a' := by dsimp [a,a']; omega
  have hb : b=b' := by dsimp [b,b']; omega
  have hi : 0-(i-1)+1=1-i+1 := by omega
  have hs := orientationSign_down_neg (show j+1=i from h)
  let D := fun q => projectiveDualObj d (X.X q)
  have he : eqToHom (congrArg D ha) ≫ projectiveAdjoint d (X.d b' a') =
      projectiveAdjoint d (X.d b a) ≫ eqToHom (congrArg D hb) :=
    adjointDifferential_transport d X ha hb
  change ((orientationSign (1-i+1) • 𝟙 (D a)) ≫ eqToHom (congrArg D ha)) ≫
    (-(orientationSign (0-(i-1)+1) • projectiveAdjoint d (X.d b' a'))) =
    (orientationSign (1-i+1) • projectiveAdjoint d (X.d b a)) ≫
      ((orientationSign (1-j+1) • 𝟙 (D b)) ≫ eqToHom (congrArg D hb))
  rw [hi,hs]
  simp only [zsmul_comp,comp_neg,comp_zsmul,Category.id_comp,neg_smul]
  rw [he]
  simp only [comp_neg,neg_comp,comp_zsmul,zsmul_comp,smul_neg,smul_smul,orientationSign_sq,one_smul]
  let e : D b ⟶ D b' := eqToHom (congrArg D hb)
  exact congrArg (fun m => -(projectiveAdjoint d (X.d b a) ≫ m)) (Category.id_comp e).symm

def dualOneShiftIso (X : ProjectiveChain (C := C)) :
    projectiveDualChain d 1 X ≅ degreeShiftUp (projectiveDualChain d 0 X) :=
  HomologicalComplex.Hom.isoOfComponents (dualOneShiftComponent d X) (dualOneShiftComponent_comm d)

def dualOneOfShiftComponent (X : ProjectiveChain (C := C)) (i : ℤ) :
    (projectiveDualChain d 1 (degreeShiftUp X)).X i ≅ (projectiveDualChain d 0 X).X i :=
  eqToIso (congrArg (fun k => projectiveDualObj d (X.X k)) (show 1-i-1=0-i by omega))

set_option backward.isDefEq.respectTransparency false in
theorem dualOneOfShiftComponent_comm (X : ProjectiveChain (C := C)) (i j : ℤ) :
    (dualOneOfShiftComponent d X i).hom ≫ (projectiveDualChain d 0 X).d i j =
      (projectiveDualChain d 1 (degreeShiftUp X)).d i j ≫ (dualOneOfShiftComponent d X j).hom := by
  let a := 1-i-1
  let a' := 0-i
  let b := 1-j-1
  let b' := 0-j
  have ha : a=a' := by dsimp [a,a']; omega
  have hb : b=b' := by dsimp [b,b']; omega
  have hs : orientationSign (1-i+1) = -orientationSign (0-i+1) := by
    rw [show 1-i+1=0-i+1+1 by omega,orientationSign_succ]
  let D := fun q => projectiveDualObj d (X.X q)
  let e : D a ⟶ D a' := eqToHom (congrArg D ha)
  let f : D b ⟶ D b' := eqToHom (congrArg D hb)
  change e ≫ (orientationSign (0-i+1) • projectiveAdjoint d (X.d b' a')) =
    (orientationSign (1-i+1) • projectiveAdjoint d (-X.d b a)) ≫ f
  have hn : projectiveAdjoint d (-X.d b a) = - projectiveAdjoint d (X.d b a) :=
    (projectiveAdjointHom d _ _).map_neg (X.d b a)
  rw [hs,hn,neg_smul,smul_neg,neg_neg,comp_zsmul,zsmul_comp]
  exact congrArg (orientationSign (0-i+1) • ·) (adjointDifferential_transport d X ha hb)

def dualOneOfShiftIso (X : ProjectiveChain (C := C)) :
    projectiveDualChain d 1 (degreeShiftUp X) ≅ projectiveDualChain d 0 X :=
  HomologicalComplex.Hom.isoOfComponents (dualOneOfShiftComponent d X) (fun i j _ => dualOneOfShiftComponent_comm d X i j)

end AdditiveAdjoint

end Novikov
