module

public import Novikov.LFormationAmbient

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint.SplitFormation

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  {d : AdditiveAdjoint C} {P Q : Karoubi C}

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

set_option backward.isDefEq.respectTransparency false in
theorem changeAmbient_upper_class (a : SplitFormation d P Q)
    (u : formationHyperbolicObject d P ≅ formationHyperbolicObject d P)
    (hu : IsFormationIsometry d u) (c : projectiveDualObj d P ⟶ P) (hc : pairingTranspose d c=-c)
    (hl : biprod.inl≫u.hom=biprod.inl+c≫biprod.inr)
    (hr : biprod.inr≫u.hom=biprod.inr) : a.lClass=(a.changeAmbient u hu).lClass := by
  apply upper_class a (a.changeAmbient u hu) c hc
  · rw [changeAmbient_f,← Category.assoc,hr]
    exact biprod.inr_desc _ _
  · rw [changeAmbient_b,← Category.assoc,hl,add_comp,Category.assoc]
    change biprod.inl≫formationProjection d a.differential a.pairing+c≫biprod.inr≫
      formationProjection d a.differential a.pairing=_
    unfold formationProjection
    rw [biprod.inl_desc,biprod.inr_desc]

set_option backward.isDefEq.respectTransparency false in
theorem changeAmbient_lower_class (a : SplitFormation d P Q)
    (u : formationHyperbolicObject d P ≅ formationHyperbolicObject d P)
    (hu : IsFormationIsometry d u) (c : P ⟶ projectiveDualObj d P)
    (hc : pairingTranspose d (formationSwappedPairing d c)=-formationSwappedPairing d c)
    (hl : biprod.inl≫u.hom=biprod.inl)
    (hr : biprod.inr≫u.hom=biprod.inr+c≫biprod.inl) : a.lClass=(a.changeAmbient u hu).lClass := by
  apply lower_class a (a.changeAmbient u hu) c hc
  · rw [changeAmbient_f,← Category.assoc,hr,add_comp,Category.assoc]
    change biprod.inr≫formationProjection d a.differential a.pairing+c≫biprod.inl≫
      formationProjection d a.differential a.pairing=_
    unfold formationProjection
    rw [biprod.inl_desc,biprod.inr_desc]
  · rw [changeAmbient_b,← Category.assoc,hl]
    exact biprod.inl_desc _ _

set_option backward.isDefEq.respectTransparency false in
theorem changeAmbient_diagonal_class (a : SplitFormation d P Q)
    (u : formationHyperbolicObject d P ≅ formationHyperbolicObject d P)
    (hu : IsFormationIsometry d u) (e : P≅P)
    (hl : biprod.inl≫u.hom=projectiveAdjoint d e.hom≫biprod.inl)
    (hr : biprod.inr≫u.hom=e.inv≫biprod.inr) : a.lClass=(a.changeAmbient u hu).lClass := by
  apply basis_class a (a.changeAmbient u hu) e (Iso.refl Q)
  · rw [changeAmbient_f,← Category.assoc biprod.inr,hr,Category.assoc e.inv,
      Iso.hom_inv_id_assoc]
    change biprod.inr≫formationProjection d a.differential a.pairing=a.differential≫𝟙 Q
    unfold formationProjection
    rw [biprod.inr_desc,Category.comp_id]
  · rw [changeAmbient_b]
    change projectiveAdjoint d e.hom≫a.pairing≫𝟙 Q=
      biprod.inl≫u.hom≫a.projection
    rw [Category.comp_id,← Category.assoc biprod.inl,hl,Category.assoc]
    change projectiveAdjoint d e.hom≫a.pairing=
      projectiveAdjoint d e.hom≫biprod.inl≫formationProjection d a.differential a.pairing
    unfold formationProjection
    rw [biprod.inl_desc]

set_option backward.isDefEq.respectTransparency false in
theorem changeAmbient_class_comp (a : SplitFormation d P Q)
    (u v : formationHyperbolicObject d P ≅ formationHyperbolicObject d P)
    (hu : IsFormationIsometry d u) (hv : IsFormationIsometry d v)
    (huv : IsFormationIsometry d (u≪≫v)) :
    (a.changeAmbient (u≪≫v) huv).lClass=((a.changeAmbient v hv).changeAmbient u hu).lClass := by
  apply class_congr
  · rw [changeAmbient_f,changeAmbient_f,changeAmbient_projection]
    change biprod.inr≫(u.hom≫v.hom)≫a.projection=biprod.inr≫u.hom≫v.hom≫a.projection
    rw [Category.assoc u.hom]
  · rw [changeAmbient_b,changeAmbient_b,changeAmbient_projection]
    change biprod.inl≫(u.hom≫v.hom)≫a.projection=biprod.inl≫u.hom≫v.hom≫a.projection
    rw [Category.assoc u.hom]

end Novikov.AdditiveAdjoint.SplitFormation
