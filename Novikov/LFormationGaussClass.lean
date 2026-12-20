module

public import Novikov.LFormationGaussFactor

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint.SplitFormation

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  {d : AdditiveAdjoint C} {P Q : Karoubi C}

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

set_option backward.isDefEq.respectTransparency false in
theorem changeAmbient_gauss_class (x : SplitFormation d P Q)
    (U : formationHyperbolicObject d P ≅ formationHyperbolicObject d P)
    (hU : IsFormationIsometry d U)
    (a : projectiveDualObj d P ≅ projectiveDualObj d P)
    (ha : biprod.inl≫U.hom≫biprod.fst=a.hom) :
    x.lClass=(x.changeAmbient U hU).lClass := by
  obtain ⟨c,b,hc,hb,hfactor⟩ := formationGaussFactor d U hU a ha
  let e := formationDiagonalFromCorner d a
  let L := formationLowerIso d c
  let D := formationDiagonalIso d e
  let B := formationUpperIso d b
  have hL := formationLowerIso_isometry d c hc
  have hD := formationDiagonalIso_isometry d e
  have hB := formationUpperIso_isometry d b hb
  have hLD := formationIsometry_comp d L D hL hD
  have H : U=(L≪≫D)≪≫B := by
    rw [hfactor]
    apply Iso.ext
    exact (Category.assoc _ _ _).symm
  have hULDB : (x.changeAmbient U hU).lClass=
      (x.changeAmbient ((L≪≫D)≪≫B) (formationIsometry_comp d (L≪≫D) B hLD hB)).lClass := by
    apply class_congr
    · rw [changeAmbient_f,changeAmbient_f,H]
    · rw [changeAmbient_b,changeAmbient_b,H]
  rw [hULDB,changeAmbient_class_comp x (L≪≫D) B hLD hB,
    changeAmbient_class_comp (x.changeAmbient B hB) L D hL hD]
  exact (changeAmbient_upper_class x B hB b hb (formationUpperIso_left d b) (formationUpperIso_right d b)).trans
    ((changeAmbient_diagonal_class (x.changeAmbient B hB) D hD e
      (formationDiagonalIso_left d e) (formationDiagonalIso_right d e)).trans
      (changeAmbient_lower_class ((x.changeAmbient B hB).changeAmbient D hD)
        L hL c hc (formationLowerIso_left d c) (formationLowerIso_right d c)))

end Novikov.AdditiveAdjoint.SplitFormation
