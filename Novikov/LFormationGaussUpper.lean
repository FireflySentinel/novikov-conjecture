module

public import Novikov.LFormationGaussRow
public import Novikov.LFormationElementary

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

set_option backward.isDefEq.respectTransparency false in
theorem formationIsometry_inv {P : Karoubi C}
    (U : formationHyperbolicObject d P ≅ formationHyperbolicObject d P)
    (hU : IsFormationIsometry d U) : IsFormationIsometry d U.symm := by
  change projectiveAdjoint d U.inv≫formationHyperbolicPairing d P≫U.inv=_
  change projectiveAdjoint d U.hom≫formationHyperbolicPairing d P≫U.hom=_ at hU
  have h : projectiveAdjoint d U.inv≫projectiveAdjoint d U.hom=𝟙 _ := by
    rw [← projectiveAdjoint_comp,Iso.hom_inv_id,projectiveAdjoint_id]
  calc
    _ = projectiveAdjoint d U.inv≫(projectiveAdjoint d U.hom≫formationHyperbolicPairing d P≫U.hom)≫U.inv := by rw [hU]
    _ = (projectiveAdjoint d U.inv≫projectiveAdjoint d U.hom)≫formationHyperbolicPairing d P≫(U.hom≫U.inv) := by
      simp only [Category.assoc]
    _ = _ := by rw [h,Iso.hom_inv_id,Category.id_comp,Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
theorem formationIsometry_preservesInr_of_fst {P : Karoubi C}
    (U : formationHyperbolicObject d P ≅ formationHyperbolicObject d P)
    (hU : IsFormationIsometry d U)
    (hf : U.hom≫biprod.fst=biprod.fst) :
    biprod.inr≫U.hom=(biprod.inr : P ⟶ formationHyperbolicObject d P) := by
  let E := formationHyperbolicObject d P
  let π : E⟶projectiveDualObj d P := biprod.fst
  let J := formationHyperbolicPairing d P
  have hπ : projectiveAdjoint d π≫projectiveAdjoint d U.hom=projectiveAdjoint d π := by
    rw [← projectiveAdjoint_comp]
    exact congrArg (projectiveAdjoint d) hf
  have h : (projectiveAdjoint d π≫J)≫U.hom=projectiveAdjoint d π≫J := by
    change projectiveAdjoint d U.hom≫J≫U.hom=J at hU
    calc
      _ = (projectiveAdjoint d π≫projectiveAdjoint d U.hom)≫J≫U.hom := by rw [hπ,Category.assoc]
      _ = projectiveAdjoint d π≫(projectiveAdjoint d U.hom≫J≫U.hom) := by simp only [Category.assoc]
      _ = _ := by rw [hU]
  rw [formationHyperbolic_fst] at h
  have h' := congrArg (fun x => eqToHom (projectiveDualObj_dual d P).symm≫x) h
  simpa only [Category.assoc,eqToHom_trans_assoc,eqToHom_refl,Category.id_comp] using h'

set_option backward.isDefEq.respectTransparency false in
theorem formationIsometry_upper_of_fst {P : Karoubi C}
    (U : formationHyperbolicObject d P ≅ formationHyperbolicObject d P)
    (hU : IsFormationIsometry d U)
    (hf : U.hom≫biprod.fst=biprod.fst) :
    ∃ c : projectiveDualObj d P ⟶ P, pairingTranspose d c=-c ∧ U=formationUpperIso d c := by
  let E := formationHyperbolicObject d P
  let l : projectiveDualObj d P ⟶ E := biprod.inl
  let r : P ⟶ E := biprod.inr
  let π : E ⟶ projectiveDualObj d P := biprod.fst
  let σ : E ⟶ P := biprod.snd
  let c := l≫U.hom≫σ
  have hr : r≫U.hom=r := formationIsometry_preservesInr_of_fst d U hU hf
  have hl : l≫U.hom=l+c≫r := by
    apply biprod.hom_ext
    · change (l≫U.hom)≫π=(l+c≫r)≫π
      rw [Category.assoc,hf,add_comp,Category.assoc,biprod.inr_fst,comp_zero,add_zero]
    · change (l≫U.hom)≫σ=(l+c≫r)≫σ
      rw [add_comp,Category.assoc c]
      have h₁ : r≫σ=𝟙 P := biprod.inr_snd
      have h₂ : l≫σ=0 := biprod.inl_snd
      rw [h₁,Category.comp_id,h₂,zero_add]
      exact Category.assoc _ _ _
  have h := formationIsometry_row_equation d U hU σ (by
    rw [← Category.assoc,formationHyperbolic_snd, biprod.inl_snd])
  dsimp only at h
  change projectiveAdjoint d (r≫U.hom≫σ)≫c+pairingTranspose d c≫(r≫U.hom≫σ)=0 at h
  rw [← Category.assoc r,hr,biprod.inr_snd,projectiveAdjoint_id,Category.id_comp,Category.comp_id] at h
  refine ⟨c,eq_neg_of_add_eq_zero_right h,?_⟩
  apply Iso.ext
  apply biprod.hom_ext'
  · exact hl.trans (formationUpperIso_left d c).symm
  · exact hr.trans (formationUpperIso_right d c).symm

end Novikov.AdditiveAdjoint
