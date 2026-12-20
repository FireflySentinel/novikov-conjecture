module

public import Novikov.LFormationElementary
public import Novikov.LFormationGaussFactor
public import Novikov.SurgeryDualHomotopy

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C)

variable {P Q R S : Karoubi C}

omit [HasFiniteBiproducts C] in
def lowerTranspose (a : P ⟶ projectiveDualObj d Q) : Q ⟶ projectiveDualObj d P :=
  eqToHom (projectiveDualObj_dual d Q).symm≫projectiveAdjoint d a

omit [HasFiniteBiproducts C] in
theorem lowerTranspose_add (a b : P⟶projectiveDualObj d Q) :
    lowerTranspose d (a+b)=lowerTranspose d a+lowerTranspose d b := by
  unfold lowerTranspose
  rw [projectiveAdjoint_add,comp_add]

omit [HasFiniteBiproducts C] in
theorem lowerTranspose_neg (a : P⟶projectiveDualObj d Q) :
    lowerTranspose d (-a)=-lowerTranspose d a := by
  unfold lowerTranspose
  rw [show projectiveAdjoint d (-a)= -projectiveAdjoint d a from map_neg (projectiveAdjointHom d _ _) a,comp_neg]

omit [HasFiniteBiproducts C] in
theorem lowerTranspose_sub (a b : P⟶projectiveDualObj d Q) :
    lowerTranspose d (a-b)=lowerTranspose d a-lowerTranspose d b := by
  rw [sub_eq_add_neg,lowerTranspose_add,lowerTranspose_neg,sub_eq_add_neg]

omit [HasFiniteBiproducts C] in
set_option backward.isDefEq.respectTransparency false in
theorem lowerTranspose_double (a : P⟶projectiveDualObj d Q) :
    lowerTranspose d (lowerTranspose d a)=a := by
  unfold lowerTranspose
  rw [projectiveAdjoint_comp,projectiveAdjoint_eqToHom]
  exact projectiveAdjoint_involutive d a

omit [HasFiniteBiproducts C] in
set_option backward.isDefEq.respectTransparency false in
theorem lowerTranspose_push (l : R⟶P) (m : S⟶Q) (a : P⟶projectiveDualObj d Q) :
    lowerTranspose d (l≫a≫projectiveAdjoint d m)=m≫lowerTranspose d a≫projectiveAdjoint d l := by
  unfold lowerTranspose
  rw [projectiveAdjoint_comp,projectiveAdjoint_comp]
  have h : eqToHom (projectiveDualObj_dual d S).symm≫projectiveAdjoint d (projectiveAdjoint d m)=
      m≫eqToHom (projectiveDualObj_dual d Q).symm := by
    apply (cancel_mono (eqToHom (projectiveDualObj_dual d Q))).mp
    rw [Category.assoc,projectiveAdjoint_involutive,Category.assoc,eqToHom_trans,eqToHom_refl,Category.comp_id]
  simp only [Category.assoc]
  rw [← Category.assoc (eqToHom (projectiveDualObj_dual d S).symm),h]
  simp only [Category.assoc]

omit [HasFiniteBiproducts C] in
set_option backward.isDefEq.respectTransparency false in
theorem lowerTranspose_toDoubleDual (a : P⟶Q) :
    lowerTranspose d (a≫eqToHom (projectiveDualObj_dual d Q).symm)=projectiveAdjoint d a := by
  unfold lowerTranspose
  rw [projectiveAdjoint_comp,projectiveAdjoint_eqToHom,← Category.assoc,eqToHom_trans,eqToHom_refl,Category.id_comp]

omit [HasFiniteBiproducts C] in
set_option backward.isDefEq.respectTransparency false in
theorem lowerTranspose_of_skew (J : projectiveDualObj d P⟶P) (hJ : pairingTranspose d J=-J) :
    lowerTranspose d (J≫eqToHom (projectiveDualObj_dual d P).symm)=
      -(J≫eqToHom (projectiveDualObj_dual d P).symm) := by
  rw [lowerTranspose_toDoubleDual]
  have h : projectiveAdjoint d J≫eqToHom (projectiveDualObj_dual d P)=-J :=
    (projectiveAdjoint_doubleDual_eq_transpose d J).trans hJ
  apply (cancel_mono (eqToHom (projectiveDualObj_dual d P))).mp
  rw [neg_comp,Category.assoc,eqToHom_trans,eqToHom_refl,Category.comp_id,h]

omit [HasFiniteBiproducts C] in
theorem lowerTranspose_skew (a : P⟶projectiveDualObj d P) (h : lowerTranspose d a=-a) :
    pairingTranspose d (formationSwappedPairing d a)=-formationSwappedPairing d a := by
  have h₀ : pairingTranspose d (formationSwappedPairing d a)=projectiveAdjoint d a := by
    change pairingTranspose d (eqToHom (projectiveDualObj_dual d P)≫a)=_
    rw [← pairingTranspose_projectiveAdjoint,pairingTranspose_transpose]
  rw [h₀]
  have h₁ : projectiveAdjoint d a=eqToHom (projectiveDualObj_dual d P)≫lowerTranspose d a := by
    unfold lowerTranspose
    rw [← Category.assoc,eqToHom_trans,eqToHom_refl,Category.id_comp]
  rw [h₁,h,comp_neg]
  rfl

end Novikov.AdditiveAdjoint
