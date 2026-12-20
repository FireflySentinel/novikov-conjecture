module

public import Novikov.LFormationModel
public import Novikov.LFormationSwap

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

abbrev formationHyperbolicObject (P : Karoubi C) := projectiveDualObj d P ⊞ P

def formationHyperbolicPairing (P : Karoubi C) :
    projectiveDualObj d (formationHyperbolicObject d P) ⟶ formationHyperbolicObject d P :=
  projectiveAdjoint d (biprod.inr : P ⟶ formationHyperbolicObject d P)≫biprod.inl+
    projectiveAdjoint d (biprod.inl : projectiveDualObj d P ⟶ formationHyperbolicObject d P)≫
      eqToHom (projectiveDualObj_dual d P)≫biprod.inr

theorem formationHyperbolicPairing_symmetric (P : Karoubi C) :
    pairingTranspose d (formationHyperbolicPairing d P)=formationHyperbolicPairing d P := by
  let E := formationHyperbolicObject d P
  let l : projectiveDualObj d P ⟶ E := biprod.inl
  let r : P ⟶ E := biprod.inr
  let a := projectiveAdjoint d r≫l
  let b := projectiveAdjoint d l≫eqToHom (projectiveDualObj_dual d P)≫r
  have h₁ : pairingTranspose d a=b := by
    change pairingTranspose d (projectiveAdjoint d r≫l)=_
    rw [pairingTranspose_comp,pairingTranspose_projectiveAdjoint]
  have h₂ : pairingTranspose d b=a := by rw [← h₁,pairingTranspose_transpose]
  change pairingTranspose d (a+b)=a+b
  rw [pairingTranspose_add,h₁,h₂,add_comm]

variable {P Q : Karoubi C}

theorem formationRow_adjoint_hyperbolic (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q) :
    projectiveAdjoint d (formationProjection d f b)≫formationHyperbolicPairing d P =
      formationInclusion d f b := by
  let E := formationHyperbolicObject d P
  let l : projectiveDualObj d P ⟶ E := biprod.inl
  let r : P ⟶ E := biprod.inr
  let F := formationProjection d f b
  change projectiveAdjoint d F≫(projectiveAdjoint d r≫l+
    projectiveAdjoint d l≫eqToHom (projectiveDualObj_dual d P)≫r)=_
  rw [comp_add,← Category.assoc (projectiveAdjoint d F),← Category.assoc (projectiveAdjoint d F),
    ← projectiveAdjoint_comp,← projectiveAdjoint_comp]
  have hr : r≫F=f := biprod.inr_desc _ _
  have hl : l≫F=b := biprod.inl_desc _ _
  rw [hr,hl,← Category.assoc (projectiveAdjoint d b),projectiveAdjoint_doubleDual_eq_transpose]
  exact biprod.lift_eq.symm

variable (P : Karoubi C)
  (U : formationHyperbolicObject d P ≅ formationHyperbolicObject d P)

abbrev formationUnitaryRow : formationHyperbolicObject d P ⟶ projectiveDualObj d P :=
  U.hom≫biprod.fst

abbrev formationUnitaryF : P ⟶ projectiveDualObj d P := biprod.inr≫formationUnitaryRow d P U

abbrev formationUnitaryB : projectiveDualObj d P ⟶ projectiveDualObj d P :=
  biprod.inl≫formationUnitaryRow d P U

theorem formationUnitary_projection :
    formationProjection d (formationUnitaryF d P U) (formationUnitaryB d P U)=formationUnitaryRow d P U := by
  apply biprod.hom_ext'
  · exact biprod.inl_desc _ _
  · exact biprod.inr_desc _ _

theorem formationHyperbolic_fst (P : Karoubi C) :
    projectiveAdjoint d (biprod.fst : formationHyperbolicObject d P ⟶ projectiveDualObj d P)≫
      formationHyperbolicPairing d P =
        eqToHom (projectiveDualObj_dual d P)≫biprod.inr := by
  unfold formationHyperbolicPairing
  rw [comp_add,← Category.assoc,← Category.assoc,← projectiveAdjoint_comp,← projectiveAdjoint_comp,
    biprod.inr_fst,biprod.inl_fst,projectiveAdjoint_zero,projectiveAdjoint_id,zero_comp,zero_add,Category.id_comp]

variable (hU : projectiveAdjoint d U.hom≫formationHyperbolicPairing d P≫U.hom=formationHyperbolicPairing d P)

include hU in
theorem formationUnitary_inclusion :
    formationInclusion d (formationUnitaryF d P U) (formationUnitaryB d P U)=
      eqToHom (projectiveDualObj_dual d P)≫biprod.inr≫U.inv := by
  have h := congrArg (fun z => z≫U.inv) hU
  simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id] at h
  rw [← formationRow_adjoint_hyperbolic,formationUnitary_projection,projectiveAdjoint_comp,
    Category.assoc,h,← Category.assoc,formationHyperbolic_fst,Category.assoc]

def formationUnitarySection : projectiveDualObj d P ⟶ formationHyperbolicObject d P :=
  biprod.inl≫U.inv

def formationUnitaryRetract : formationHyperbolicObject d P ⟶ projectiveDualObj d (projectiveDualObj d P) :=
  U.hom≫biprod.snd≫eqToHom (projectiveDualObj_dual d P).symm

theorem formationUnitary_section :
    formationUnitarySection d P U≫formationProjection d (formationUnitaryF d P U) (formationUnitaryB d P U)=𝟙 _ := by
  rw [formationUnitary_projection]
  unfold formationUnitarySection formationUnitaryRow
  simp only [Category.assoc,Iso.inv_hom_id_assoc,biprod.inl_fst]

include hU in
theorem formationUnitary_retract :
    formationInclusion d (formationUnitaryF d P U) (formationUnitaryB d P U)≫formationUnitaryRetract d P U=𝟙 _ := by
  rw [formationUnitary_inclusion d P U hU]
  unfold formationUnitaryRetract
  simp only [Category.assoc,Iso.inv_hom_id_assoc,biprod.inr_snd_assoc,eqToHom_trans,eqToHom_refl]

include hU in
theorem formationUnitary_exact :
    formationInclusion d (formationUnitaryF d P U) (formationUnitaryB d P U)≫
      formationProjection d (formationUnitaryF d P U) (formationUnitaryB d P U)=0 := by
  rw [formationUnitary_inclusion d P U hU,formationUnitary_projection]
  unfold formationUnitaryRow
  simp only [Category.assoc,Iso.inv_hom_id_assoc,biprod.inr_fst,comp_zero]

include hU in
theorem formationUnitary_split :
    formationProjection d (formationUnitaryF d P U) (formationUnitaryB d P U)≫formationUnitarySection d P U+
      formationUnitaryRetract d P U≫formationInclusion d (formationUnitaryF d P U) (formationUnitaryB d P U)=𝟙 _ := by
  rw [formationUnitary_projection,formationUnitary_inclusion d P U hU]
  unfold formationUnitarySection formationUnitaryRetract formationUnitaryRow
  simp only [Category.assoc,eqToHom_trans_assoc,eqToHom_refl,Category.id_comp]
  rw [← comp_add,← Category.assoc biprod.fst,← Category.assoc biprod.snd,← add_comp,biprod.total,Category.id_comp,Iso.hom_inv_id]

def unitaryFormationComplex : SymmetricPoincareComplex d 1 :=
  formationPoincareComplex d (formationUnitaryF d P U) (formationUnitaryB d P U)
    (formationUnitarySection d P U) (formationUnitaryRetract d P U)
    (formationUnitary_section d P U) (formationUnitary_retract d P U hU)
    (formationUnitary_exact d P U hU) (formationUnitary_split d P U hU)

end Novikov.AdditiveAdjoint
