module

public import Novikov.LFormationGaussClass
public import Novikov.LFormationCompletion

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint.SplitFormation

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  {d : AdditiveAdjoint C} {P Q : Karoubi C}

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

def completion (x : SplitFormation d P Q) (H : ProjectiveHomUniqueHalf (C := C)) :
    formationHyperbolicObject d Q≅formationHyperbolicObject d P :=
  formationCompletionIso d x.differential x.pairing x.sectionHom x.retract
    x.section_projection x.inclusion_retract x.inclusion_projection x.split_identity H

theorem completion_pairing (x : SplitFormation d P Q) (H : ProjectiveHomUniqueHalf (C := C)) :
    projectiveAdjoint d (x.completion H).hom≫formationHyperbolicPairing d Q≫(x.completion H).hom=
      formationHyperbolicPairing d P :=
  formationCompletionIso_pairing d x.differential x.pairing x.sectionHom x.retract
    x.section_projection x.inclusion_retract x.inclusion_projection x.split_identity H

theorem completion_projection (x : SplitFormation d P Q) (H : ProjectiveHomUniqueHalf (C := C)) :
    (x.completion H).inv≫biprod.snd=x.projection := biprod.lift_snd _ _

def relativeIso (x y : SplitFormation d P Q) (H : ProjectiveHomUniqueHalf (C := C)) :
    formationHyperbolicObject d P≅formationHyperbolicObject d P :=
  (y.completion H).symm≪≫x.completion H

set_option backward.isDefEq.respectTransparency false in
theorem relativeIso_isometry (x y : SplitFormation d P Q) (H : ProjectiveHomUniqueHalf (C := C)) :
    IsFormationIsometry d (x.relativeIso y H) := by
  let X := x.completion H
  let Y := y.completion H
  let J := formationHyperbolicPairing d Q
  let K := formationHyperbolicPairing d P
  have hX : projectiveAdjoint d X.hom≫J≫X.hom=K := x.completion_pairing H
  have hY : projectiveAdjoint d Y.hom≫J≫Y.hom=K := y.completion_pairing H
  have hY' : projectiveAdjoint d Y.inv≫K≫Y.inv=J := by
    have h : projectiveAdjoint d Y.inv≫projectiveAdjoint d Y.hom=𝟙 _ := by
      rw [← projectiveAdjoint_comp,Iso.hom_inv_id,projectiveAdjoint_id]
    calc
      _ = projectiveAdjoint d Y.inv≫(projectiveAdjoint d Y.hom≫J≫Y.hom)≫Y.inv := by rw [hY]
      _ = (projectiveAdjoint d Y.inv≫projectiveAdjoint d Y.hom)≫J≫(Y.hom≫Y.inv) := by simp only [Category.assoc]
      _ = _ := by rw [h,Iso.hom_inv_id,Category.id_comp,Category.comp_id]
  change projectiveAdjoint d (Y.inv≫X.hom)≫K≫Y.inv≫X.hom=K
  rw [projectiveAdjoint_comp]
  calc
    _ = projectiveAdjoint d X.hom≫(projectiveAdjoint d Y.inv≫K≫Y.inv)≫X.hom := by simp only [Category.assoc]
    _ = _ := by rw [hY',hX]

theorem relativeIso_projection (x y : SplitFormation d P Q) (H : ProjectiveHomUniqueHalf (C := C)) :
    (x.relativeIso y H).hom≫x.projection=y.projection := by
  change ((y.completion H).inv≫(x.completion H).hom)≫x.projection=y.projection
  rw [← completion_projection x H,Category.assoc,Iso.hom_inv_id_assoc,completion_projection]

set_option backward.isDefEq.respectTransparency false in
theorem relativeIso_class (x y : SplitFormation d P Q) (H : ProjectiveHomUniqueHalf (C := C))
    (a : projectiveDualObj d P≅projectiveDualObj d P)
    (ha : biprod.inl≫(x.relativeIso y H).hom≫biprod.fst=a.hom) : x.lClass=y.lClass := by
  let U := x.relativeIso y H
  have hU := x.relativeIso_isometry y H
  refine (x.changeAmbient_gauss_class U hU a ha).trans ?_
  apply class_congr
  · rw [changeAmbient_f,relativeIso_projection]
    exact biprod.inr_desc _ _
  · rw [changeAmbient_b,relativeIso_projection]
    exact biprod.inl_desc _ _

end Novikov.AdditiveAdjoint.SplitFormation
