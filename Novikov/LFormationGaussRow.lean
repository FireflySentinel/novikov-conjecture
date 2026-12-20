module

public import Novikov.LFormationAmbient

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

set_option backward.isDefEq.respectTransparency false in
theorem formationIsometry_row_equation {P Q : Karoubi C}
    (U : formationHyperbolicObject d P ≅ formationHyperbolicObject d P)
    (hU : IsFormationIsometry d U)
    (r : formationHyperbolicObject d P ⟶ Q)
    (hr : projectiveAdjoint d r≫formationHyperbolicPairing d P≫r=0) :
    let f := (biprod.inr : P ⟶ _)≫U.hom≫r
    let b := (biprod.inl : projectiveDualObj d P ⟶ _)≫U.hom≫r
    projectiveAdjoint d f≫b+pairingTranspose d b≫f=0 := by
  dsimp only
  let F := U.hom≫r
  let f := (biprod.inr : P ⟶ formationHyperbolicObject d P)≫F
  let b := (biprod.inl : projectiveDualObj d P ⟶ formationHyperbolicObject d P)≫F
  have hF : formationProjection d f b=F := by
    apply biprod.hom_ext'
    · exact biprod.inl_desc _ _
    · exact biprod.inr_desc _ _
  have h : projectiveAdjoint d F≫formationHyperbolicPairing d P≫F=0 := by
    unfold F
    rw [projectiveAdjoint_comp]
    change projectiveAdjoint d U.hom≫formationHyperbolicPairing d P≫U.hom=_ at hU
    calc
      _ = projectiveAdjoint d r≫(projectiveAdjoint d U.hom≫formationHyperbolicPairing d P≫U.hom)≫r := by
        simp only [Category.assoc]
      _ = 0 := by rw [hU,hr]
  rw [← hF,← Category.assoc,formationRow_adjoint_hyperbolic] at h
  unfold formationInclusion formationProjection at h
  rw [biprod.lift_desc] at h
  exact h

theorem formationIsometry_firstColumn {P : Karoubi C}
    (U : formationHyperbolicObject d P ≅ formationHyperbolicObject d P)
    (hU : IsFormationIsometry d U) :
    let a := (biprod.inl : projectiveDualObj d P ⟶ _)≫U.hom≫biprod.fst
    let c := (biprod.inr : P ⟶ _)≫U.hom≫biprod.fst
    projectiveAdjoint d c≫a+pairingTranspose d a≫c=0 :=
  formationIsometry_row_equation d U hU biprod.fst (by
    rw [← Category.assoc,formationHyperbolic_fst,Category.assoc,biprod.inr_fst,comp_zero])

set_option backward.isDefEq.respectTransparency false in
omit [HasFiniteBiproducts C] in
theorem formationGaussLower_skew {P : Karoubi C} (a : projectiveDualObj d P ≅ projectiveDualObj d P)
    (c : P ⟶ projectiveDualObj d P)
    (h : projectiveAdjoint d c≫a.hom+pairingTranspose d a.hom≫c=0) :
    pairingTranspose d (formationSwappedPairing d (c≫a.inv)) =
      -formationSwappedPairing d (c≫a.inv) := by
  have H := congrArg (fun x => projectiveAdjoint d a.inv≫x≫a.inv) h
  have ht : pairingTranspose d a.hom = projectiveAdjoint d a.hom≫eqToHom (projectiveDualObj_dual d P) :=
    (projectiveAdjoint_doubleDual_eq_transpose d a.hom).symm
  rw [ht] at H
  simp only [comp_add,add_comp,Category.assoc,comp_zero,zero_comp,Iso.hom_inv_id,Category.comp_id] at H
  have ha : projectiveAdjoint d a.inv≫projectiveAdjoint d a.hom=𝟙 _ := by
    rw [← projectiveAdjoint_comp,Iso.hom_inv_id,projectiveAdjoint_id]
  have H' : projectiveAdjoint d (c≫a.inv)+eqToHom (projectiveDualObj_dual d P)≫c≫a.inv=0 := by
    rw [projectiveAdjoint_comp]
    have h₁ : projectiveAdjoint d a.inv≫projectiveAdjoint d c+
        (projectiveAdjoint d a.inv≫projectiveAdjoint d a.hom)≫
          eqToHom (projectiveDualObj_dual d P)≫c≫a.inv=0 := by
      simpa only [Category.assoc] using H
    rw [ha,Category.id_comp] at h₁
    exact h₁
  have hT : pairingTranspose d (formationSwappedPairing d (c≫a.inv))=projectiveAdjoint d (c≫a.inv) := by
    change pairingTranspose d (eqToHom (projectiveDualObj_dual d P)≫(c≫a.inv))=_
    rw [← pairingTranspose_projectiveAdjoint,pairingTranspose_transpose]
  rw [hT]
  exact eq_neg_of_add_eq_zero_left H'

end Novikov.AdditiveAdjoint
