module

public import Novikov.SurgeryDualShift
public import Novikov.SurgeryDualHomotopy

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)

def dualDegreeShiftComponent (n : ℤ) (X : ProjectiveChain (C := C)) (i : ℤ) :
    (projectiveDualChain d (n+1) X).X i ≅ (degreeShiftUp (projectiveDualChain d n X)).X i :=
  signedIdentityIso _ ((n+1)-i+1) ≪≫
    eqToIso (congrArg (fun j => projectiveDualObj d (X.X j)) (show (n+1)-i=n-(i-1) by omega))

theorem orientationSign_degree_down_neg (n : ℤ) {i j : ℤ} (h : j+1=i) :
    orientationSign ((n+1)-j+1) = -orientationSign ((n+1)-i+1) := by
  have hh : (n+1)-j+1=(n+1)-i+1+1 := by omega
  rw [hh,orientationSign_succ]

set_option backward.isDefEq.respectTransparency false in
theorem dualDegreeShiftComponent_comm (n : ℤ) {X : ProjectiveChain (C := C)} (i j : ℤ)
    (h : (ComplexShape.down ℤ).Rel i j) :
    (dualDegreeShiftComponent d n X i).hom ≫ (degreeShiftUp (projectiveDualChain d n X)).d i j =
      (projectiveDualChain d (n+1) X).d i j ≫ (dualDegreeShiftComponent d n X j).hom := by
  let a := (n+1)-i
  let b := (n+1)-j
  let a' := n-(i-1)
  let b' := n-(j-1)
  have ha : a=a' := by dsimp [a,a']; omega
  have hb : b=b' := by dsimp [b,b']; omega
  have hi : n-(i-1)+1=(n+1)-i+1 := by omega
  have hs := orientationSign_degree_down_neg n (show j+1=i from h)
  let D := fun q => projectiveDualObj d (X.X q)
  have he : eqToHom (congrArg D ha) ≫ projectiveAdjoint d (X.d b' a') =
      projectiveAdjoint d (X.d b a) ≫ eqToHom (congrArg D hb) :=
    adjointDifferential_transport d X ha hb
  change ((orientationSign ((n+1)-i+1) • 𝟙 (D a)) ≫ eqToHom (congrArg D ha)) ≫
    (-(orientationSign (n-(i-1)+1) • projectiveAdjoint d (X.d b' a'))) =
    (orientationSign ((n+1)-i+1) • projectiveAdjoint d (X.d b a)) ≫
      ((orientationSign ((n+1)-j+1) • 𝟙 (D b)) ≫ eqToHom (congrArg D hb))
  rw [hi,hs]
  simp only [zsmul_comp,comp_neg,comp_zsmul,Category.id_comp,neg_smul]
  rw [he]
  simp only [comp_neg,neg_comp,comp_zsmul,zsmul_comp,smul_neg,smul_smul,orientationSign_sq,one_smul]
  let e : D b ⟶ D b' := eqToHom (congrArg D hb)
  exact congrArg (fun m => -(projectiveAdjoint d (X.d b a) ≫ m)) (Category.id_comp e).symm

def dualDegreeShiftIso (n : ℤ) (X : ProjectiveChain (C := C)) :
    projectiveDualChain d (n+1) X ≅ degreeShiftUp (projectiveDualChain d n X) :=
  HomologicalComplex.Hom.isoOfComponents (dualDegreeShiftComponent d n X) (dualDegreeShiftComponent_comm d n)

def dualDegreeOfShiftComponent (n : ℤ) (X : ProjectiveChain (C := C)) (i : ℤ) :
    (projectiveDualChain d (n+1) (degreeShiftUp X)).X i ≅ (projectiveDualChain d n X).X i :=
  eqToIso (congrArg (fun k => projectiveDualObj d (X.X k)) (show (n+1)-i-1=n-i by omega))

set_option backward.isDefEq.respectTransparency false in
theorem dualDegreeOfShiftComponent_comm (n : ℤ) (X : ProjectiveChain (C := C)) (i j : ℤ) :
    (dualDegreeOfShiftComponent d n X i).hom ≫ (projectiveDualChain d n X).d i j =
      (projectiveDualChain d (n+1) (degreeShiftUp X)).d i j ≫ (dualDegreeOfShiftComponent d n X j).hom := by
  let a := (n+1)-i-1
  let a' := n-i
  let b := (n+1)-j-1
  let b' := n-j
  have ha : a=a' := by dsimp [a,a']; omega
  have hb : b=b' := by dsimp [b,b']; omega
  have hs : orientationSign ((n+1)-i+1) = -orientationSign (n-i+1) := by
    rw [show (n+1)-i+1=n-i+1+1 by omega,orientationSign_succ]
  let D := fun q => projectiveDualObj d (X.X q)
  let e : D a ⟶ D a' := eqToHom (congrArg D ha)
  let f : D b ⟶ D b' := eqToHom (congrArg D hb)
  change e ≫ (orientationSign (n-i+1) • projectiveAdjoint d (X.d b' a')) =
    (orientationSign ((n+1)-i+1) • projectiveAdjoint d (-X.d b a)) ≫ f
  have hn : projectiveAdjoint d (-X.d b a) = - projectiveAdjoint d (X.d b a) :=
    (projectiveAdjointHom d _ _).map_neg (X.d b a)
  rw [hs,hn,neg_smul,smul_neg,neg_neg,comp_zsmul,zsmul_comp]
  exact congrArg (orientationSign (n-i+1) • ·) (adjointDifferential_transport d X ha hb)

def dualDegreeOfShiftIso (n : ℤ) (X : ProjectiveChain (C := C)) :
    projectiveDualChain d (n+1) (degreeShiftUp X) ≅ projectiveDualChain d n X :=
  HomologicalComplex.Hom.isoOfComponents (dualDegreeOfShiftComponent d n X) (fun i j _ => dualDegreeOfShiftComponent_comm d n X i j)

def projectiveDoubleDualTwoComponent (X : ProjectiveChain (C := C)) (i : ℤ) :
    (projectiveDualChain d 2 (projectiveDualChain d 2 X)).X i ≅ X.X i :=
  eqToIso (doubleDualObjectEq d 2 i X) ≪≫ signedIdentityIso _ i

set_option backward.isDefEq.respectTransparency false in
theorem projectiveDoubleDualTwoComponent_comm (X : ProjectiveChain (C := C)) (i j : ℤ)
    (h : (ComplexShape.down ℤ).Rel i j) :
    (projectiveDoubleDualTwoComponent d X i).hom ≫ X.d i j =
      (projectiveDualChain d 2 (projectiveDualChain d 2 X)).d i j ≫
        (projectiveDoubleDualTwoComponent d X j).hom := by
  let a := 2-(2-i)
  let b := 2-(2-j)
  have ha : a=i := by dsimp [a]; omega
  have hb : b=j := by dsimp [b]; omega
  have hij : j+1=i := h
  have hs : orientationSign (2-i+1)*orientationSign (2-(2-j)+1) = -1 := by
    rw [← orientationSign_add, show 2-i+1+(2-(2-j)+1)=3 by omega]
    norm_num [orientationSign]
  have hsj : orientationSign i = -orientationSign j := by rw [← hij, orientationSign_succ]
  change (eqToHom (doubleDualObjectEq d 2 i X) ≫ (orientationSign i • 𝟙 _)) ≫ X.d i j =
    (orientationSign (2-i+1) • projectiveAdjoint d
      (orientationSign (2-(2-j)+1) • projectiveAdjoint d (X.d a b))) ≫
        eqToHom (doubleDualObjectEq d 2 j X) ≫ (orientationSign j • 𝟙 _)
  rw [projectiveAdjoint_zsmul, smul_smul, hs, neg_one_zsmul]
  simp only [zsmul_comp, comp_zsmul, Category.comp_id, neg_comp, comp_neg,
    smul_neg, hsj, neg_smul]
  apply congrArg (fun q => -(orientationSign j • q))
  let p₀ := eqToHom (projectiveDualObj_dual d (X.X a))
  let p₁ := eqToHom (congrArg X.X ha)
  let q₀ := eqToHom (projectiveDualObj_dual d (X.X b))
  let q₁ := eqToHom (congrArg X.X hb)
  have hi₀ : eqToHom (doubleDualObjectEq d 2 i X) = p₀≫p₁ := by
    exact (congrArg eqToHom (Subsingleton.elim _ _)).trans (eqToHom_trans _ _).symm
  have hi₁ : eqToHom (doubleDualObjectEq d 2 j X) = q₀≫q₁ := by
    exact (congrArg eqToHom (Subsingleton.elim _ _)).trans (eqToHom_trans _ _).symm
  rw [hi₀,hi₁]
  have hd : p₁ ≫ X.d i j = X.d a b ≫ q₁ := by
    have h' : ∀ {a b i j : ℤ} (ha : a=i) (hb : b=j),
        eqToHom (congrArg X.X ha) ≫ X.d i j = X.d a b ≫ eqToHom (congrArg X.X hb) := by
      intro a b i j ha hb
      subst i
      subst j
      simp
    exact h' ha hb
  calc
    _ = p₀≫(p₁≫X.d i j) := Category.assoc _ _ _
    _ = p₀≫(X.d a b≫q₁) := congrArg (fun r => p₀≫r) hd
    _ = (p₀≫X.d a b)≫q₁ := (Category.assoc _ _ _).symm
    _ = (projectiveAdjoint d (projectiveAdjoint d (X.d a b))≫q₀)≫q₁ :=
      congrArg (fun q => q≫q₁) (projectiveAdjoint_involutive_transport d (X.d a b)).symm
    _ = _ := Category.assoc _ _ _

def projectiveDoubleDualTwoIso (X : ProjectiveChain (C := C)) :
    projectiveDualChain d 2 (projectiveDualChain d 2 X) ≅ X :=
  HomologicalComplex.Hom.isoOfComponents (projectiveDoubleDualTwoComponent d X)
    (projectiveDoubleDualTwoComponent_comm d X)

end Novikov.AdditiveAdjoint
