module

public import Novikov.LFormationAmbientMoves

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

omit [HasFiniteBiproducts C] in
def nilpotentShearIso {E : Karoubi C} (n : E ⟶ E) (hn : n≫n=0) : E≅E where
  hom := 𝟙 E+n
  inv := 𝟙 E-n
  hom_inv_id := by
    simp only [add_comp,comp_sub,Category.id_comp,Category.comp_id,hn]
    abel
  inv_hom_id := by
    simp only [sub_comp,comp_add,Category.id_comp,Category.comp_id,hn]
    abel

omit [HasFiniteBiproducts C] in
theorem nilpotentShear_isometry {E : Karoubi C} (J : projectiveDualObj d E⟶E)
    (n : E⟶E) (hn : n≫n=0) (h : projectiveAdjoint d n≫J=-(J≫n)) :
    projectiveAdjoint d (nilpotentShearIso n hn).hom≫J≫(nilpotentShearIso n hn).hom=J := by
  change projectiveAdjoint d (𝟙 E+n)≫J≫(𝟙 E+n)=J
  rw [projectiveAdjoint_add,projectiveAdjoint_id,add_comp,Category.id_comp,← Category.assoc (projectiveAdjoint d n),h]
  simp only [comp_add,Category.comp_id,neg_comp,Category.assoc,hn,comp_zero]
  abel

variable {P : Karoubi C}

def formationUpperNilpotent (c : projectiveDualObj d P ⟶ P) :
    formationHyperbolicObject d P ⟶ formationHyperbolicObject d P :=
  biprod.fst≫c≫biprod.inr

theorem formationUpperNilpotent_sq (c : projectiveDualObj d P ⟶ P) :
    formationUpperNilpotent d c≫formationUpperNilpotent d c=0 := by
  unfold formationUpperNilpotent
  simp only [Category.assoc,biprod.inr_fst_assoc,zero_comp,comp_zero]

def formationUpperIso (c : projectiveDualObj d P ⟶ P) :
    formationHyperbolicObject d P ≅ formationHyperbolicObject d P :=
  nilpotentShearIso (formationUpperNilpotent d c) (formationUpperNilpotent_sq d c)

set_option backward.isDefEq.respectTransparency false in
theorem formationUpperIso_left (c : projectiveDualObj d P ⟶ P) :
    biprod.inl≫(formationUpperIso d c).hom=biprod.inl+c≫biprod.inr := by
  change biprod.inl≫(𝟙 (formationHyperbolicObject d P)+formationUpperNilpotent d c)=_
  rw [comp_add,Category.comp_id]
  unfold formationUpperNilpotent
  rw [biprod.inl_fst_assoc]

set_option backward.isDefEq.respectTransparency false in
theorem formationUpperIso_right (c : projectiveDualObj d P ⟶ P) :
    biprod.inr≫(formationUpperIso d c).hom=biprod.inr := by
  change biprod.inr≫(𝟙 (formationHyperbolicObject d P)+formationUpperNilpotent d c)=_
  rw [comp_add,Category.comp_id]
  unfold formationUpperNilpotent
  rw [biprod.inr_fst_assoc,zero_comp,add_zero]

set_option backward.isDefEq.respectTransparency false in
theorem formationUpperIso_isometry (c : projectiveDualObj d P ⟶ P) (hc : pairingTranspose d c=-c) :
    IsFormationIsometry d (formationUpperIso d c) := by
  apply nilpotentShear_isometry d
  let E := formationHyperbolicObject d P
  let J := formationHyperbolicPairing d P
  let r : P ⟶ E := biprod.inr
  have hJn : J≫formationUpperNilpotent d c=projectiveAdjoint d r≫c≫r := by
    unfold J formationHyperbolicPairing formationUpperNilpotent
    rw [add_comp]
    simp only [Category.assoc,biprod.inl_fst_assoc,biprod.inr_fst_assoc,
      zero_comp,comp_zero,add_zero]
    rfl
  have hnJ : projectiveAdjoint d (formationUpperNilpotent d c)≫J=projectiveAdjoint d r≫pairingTranspose d c≫r := by
    unfold formationUpperNilpotent
    rw [projectiveAdjoint_comp,projectiveAdjoint_comp]
    change ((projectiveAdjoint d r≫projectiveAdjoint d c)≫
      projectiveAdjoint d (biprod.fst : E ⟶ projectiveDualObj d P))≫J=_
    rw [Category.assoc,Category.assoc,formationHyperbolic_fst,← Category.assoc (projectiveAdjoint d c),
      projectiveAdjoint_doubleDual_eq_transpose]
  change projectiveAdjoint d (formationUpperNilpotent d c)≫J=-(J≫formationUpperNilpotent d c)
  rw [hJn,hnJ,hc,neg_comp,comp_neg]

def formationLowerNilpotent (c : P ⟶ projectiveDualObj d P) :
    formationHyperbolicObject d P ⟶ formationHyperbolicObject d P :=
  biprod.snd≫c≫biprod.inl

theorem formationLowerNilpotent_sq (c : P ⟶ projectiveDualObj d P) :
    formationLowerNilpotent d c≫formationLowerNilpotent d c=0 := by
  unfold formationLowerNilpotent
  simp only [Category.assoc,biprod.inl_snd_assoc,zero_comp,comp_zero]

def formationLowerIso (c : P ⟶ projectiveDualObj d P) :
    formationHyperbolicObject d P ≅ formationHyperbolicObject d P :=
  nilpotentShearIso (formationLowerNilpotent d c) (formationLowerNilpotent_sq d c)

set_option backward.isDefEq.respectTransparency false in
theorem formationLowerIso_left (c : P ⟶ projectiveDualObj d P) :
    biprod.inl≫(formationLowerIso d c).hom=biprod.inl := by
  change biprod.inl≫(𝟙 (formationHyperbolicObject d P)+formationLowerNilpotent d c)=_
  rw [comp_add,Category.comp_id]
  unfold formationLowerNilpotent
  rw [biprod.inl_snd_assoc,zero_comp,add_zero]

set_option backward.isDefEq.respectTransparency false in
theorem formationLowerIso_right (c : P ⟶ projectiveDualObj d P) :
    biprod.inr≫(formationLowerIso d c).hom=biprod.inr+c≫biprod.inl := by
  change biprod.inr≫(𝟙 (formationHyperbolicObject d P)+formationLowerNilpotent d c)=_
  rw [comp_add,Category.comp_id]
  unfold formationLowerNilpotent
  rw [biprod.inr_snd_assoc]

theorem formationHyperbolic_snd (P : Karoubi C) :
    projectiveAdjoint d (biprod.snd : formationHyperbolicObject d P ⟶ P)≫
      formationHyperbolicPairing d P=biprod.inl := by
  unfold formationHyperbolicPairing
  rw [comp_add,← Category.assoc,← Category.assoc,← projectiveAdjoint_comp,← projectiveAdjoint_comp,
    biprod.inr_snd,biprod.inl_snd,projectiveAdjoint_zero,projectiveAdjoint_id,zero_comp,add_zero,Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
theorem formationLowerIso_isometry (c : P ⟶ projectiveDualObj d P)
    (hc : pairingTranspose d (formationSwappedPairing d c)=-formationSwappedPairing d c) :
    IsFormationIsometry d (formationLowerIso d c) := by
  apply nilpotentShear_isometry d
  let E := formationHyperbolicObject d P
  let J := formationHyperbolicPairing d P
  let l : projectiveDualObj d P ⟶ E := biprod.inl
  have hc' : projectiveAdjoint d c=-(eqToHom (projectiveDualObj_dual d P)≫c) := by
    have h : pairingTranspose d (formationSwappedPairing d c)=projectiveAdjoint d c := by
      change pairingTranspose d (eqToHom (projectiveDualObj_dual d P)≫c)=_
      rw [← pairingTranspose_projectiveAdjoint,pairingTranspose_transpose]
    rw [← h,hc]
    rfl
  have hJn : J≫formationLowerNilpotent d c=
      projectiveAdjoint d l≫eqToHom (projectiveDualObj_dual d P)≫c≫l := by
    unfold J formationHyperbolicPairing formationLowerNilpotent
    rw [add_comp]
    simp only [Category.assoc,biprod.inl_snd_assoc,biprod.inr_snd_assoc,
      zero_comp,comp_zero,zero_add]
    rfl
  have hnJ : projectiveAdjoint d (formationLowerNilpotent d c)≫J=projectiveAdjoint d l≫projectiveAdjoint d c≫l := by
    unfold formationLowerNilpotent
    rw [projectiveAdjoint_comp,projectiveAdjoint_comp]
    change ((projectiveAdjoint d l≫projectiveAdjoint d c)≫projectiveAdjoint d (biprod.snd : E⟶P))≫J=_
    rw [Category.assoc,Category.assoc,formationHyperbolic_snd]
  change projectiveAdjoint d (formationLowerNilpotent d c)≫J=-(J≫formationLowerNilpotent d c)
  rw [hJn,hnJ,hc',neg_comp,comp_neg,Category.assoc]

end Novikov.AdditiveAdjoint
