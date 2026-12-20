module

public import Novikov.LFormationBalanced
public import Novikov.LFormationSwapIsometry

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint.SplitFormation

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  {d : AdditiveAdjoint C}

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {P : Karoubi C} (a : SplitFormation d P (projectiveDualObj d P))
  (H : ProjectiveHomUniqueHalf (C:=C))

abbrev balancedCompletion := formationCompletionIso d a.differential a.pairing a.sectionHom a.retract
  a.section_projection a.inclusion_retract a.inclusion_projection a.split_identity H

def unitaryIso : formationHyperbolicObject d P ≅ formationHyperbolicObject d P :=
  (formationSwapIso d P ≪≫ a.balancedCompletion H).symm

theorem unitaryIso_pairing : IsFormationIsometry d (a.unitaryIso H) := by
  let V := formationSwapIso d P ≪≫ a.balancedCompletion H
  have hV : IsFormationIsometry d V := by
    change projectiveAdjoint d ((formationSwapIso d P).hom≫(a.balancedCompletion H).hom)≫
      formationHyperbolicPairing d P≫(formationSwapIso d P).hom≫(a.balancedCompletion H).hom=_
    rw [projectiveAdjoint_comp]
    calc
      _ = projectiveAdjoint d (a.balancedCompletion H).hom≫
        (projectiveAdjoint d (formationSwapIso d P).hom≫formationHyperbolicPairing d P≫
          (formationSwapIso d P).hom)≫(a.balancedCompletion H).hom := by simp only [Category.assoc]
      _ = _ := by
        rw [formationSwapIso_pairing]
        exact formationCompletionIso_pairing d a.differential a.pairing a.sectionHom a.retract
          a.section_projection a.inclusion_retract a.inclusion_projection a.split_identity H
  exact formationIsometry_inv d V hV

theorem unitaryIso_row : formationUnitaryRow d P (a.unitaryIso H)=a.projection := by
  change ((a.balancedCompletion H).inv≫(formationSwapIso d P).inv)≫biprod.fst=_
  rw [Category.assoc,formationSwapIso_inverse_fst]
  exact biprod.lift_snd _ _

theorem unitaryIso_f : formationUnitaryF d P (a.unitaryIso H)=a.differential := by
  change biprod.inr≫formationUnitaryRow d P (a.unitaryIso H)=_
  rw [unitaryIso_row]
  exact biprod.inr_desc _ _

theorem unitaryIso_b : formationUnitaryB d P (a.unitaryIso H)=a.pairing := by
  change biprod.inl≫formationUnitaryRow d P (a.unitaryIso H)=_
  rw [unitaryIso_row]
  exact biprod.inl_desc _ _

def ofUnitary (U : formationHyperbolicObject d P ≅ formationHyperbolicObject d P)
    (hU : IsFormationIsometry d U) : SplitFormation d P (projectiveDualObj d P) :=
  ⟨formationUnitaryF d P U,formationUnitaryB d P U,
    formationUnitarySection d P U,formationUnitaryRetract d P U,
    formationUnitary_section d P U,formationUnitary_retract d P U hU,
    formationUnitary_exact d P U hU,formationUnitary_split d P U hU⟩

theorem unitaryIso_class : (ofUnitary (a.unitaryIso H) (a.unitaryIso_pairing H)).lClass=a.lClass :=
  class_congr _ _ (a.unitaryIso_f H) (a.unitaryIso_b H)

theorem exists_unitary_double {P Q : Karoubi C} (a : SplitFormation d P Q)
    (H : ProjectiveHomUniqueHalf (C:=C)) :
    ∃ (S : Karoubi C) (U : formationHyperbolicObject d S ≅ formationHyperbolicObject d S)
      (hU : IsFormationIsometry d U), (ofUnitary U hU).lClass=2•a.lClass := by
  let b := a.balanced H
  exact ⟨_,b.unitaryIso H,b.unitaryIso_pairing H,(b.unitaryIso_class H).trans (a.balanced_class H)⟩

end Novikov.AdditiveAdjoint.SplitFormation
