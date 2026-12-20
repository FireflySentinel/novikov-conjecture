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
def formationAdjointIso {P Q : Karoubi C} (e : P≅Q) : projectiveDualObj d Q ≅ projectiveDualObj d P where
  hom := projectiveAdjoint d e.hom
  inv := projectiveAdjoint d e.inv
  hom_inv_id := by rw [← projectiveAdjoint_comp,Iso.inv_hom_id,projectiveAdjoint_id]
  inv_hom_id := by rw [← projectiveAdjoint_comp,Iso.hom_inv_id,projectiveAdjoint_id]

def formationDiagonalIso {P : Karoubi C} (e : P≅P) :
    formationHyperbolicObject d P ≅ formationHyperbolicObject d P :=
  biprod.mapIso (formationAdjointIso d e) e.symm

theorem formationDiagonalIso_left {P : Karoubi C} (e : P≅P) :
    biprod.inl≫(formationDiagonalIso d e).hom=projectiveAdjoint d e.hom≫biprod.inl :=
  biprod.inl_map _ _

theorem formationDiagonalIso_right {P : Karoubi C} (e : P≅P) :
    biprod.inr≫(formationDiagonalIso d e).hom=e.inv≫biprod.inr :=
  biprod.inr_map _ _

set_option backward.isDefEq.respectTransparency false in
theorem formationDiagonalIso_isometry {P : Karoubi C} (e : P≅P) :
    IsFormationIsometry d (formationDiagonalIso d e) := by
  let U := formationDiagonalIso d e
  let E := formationHyperbolicObject d P
  let r : P⟶E := biprod.inr
  let l : projectiveDualObj d P⟶E := biprod.inl
  let a := projectiveAdjoint d r≫l
  let b := projectiveAdjoint d l≫eqToHom (projectiveDualObj_dual d P)≫r
  have hl : l≫U.hom=projectiveAdjoint d e.hom≫l := formationDiagonalIso_left d e
  have hr : r≫U.hom=e.inv≫r := formationDiagonalIso_right d e
  have h₁ : projectiveAdjoint d U.hom≫a≫U.hom=a := by
    unfold a
    rw [Category.assoc,← Category.assoc (projectiveAdjoint d U.hom),← projectiveAdjoint_comp,
      hr,projectiveAdjoint_comp,Category.assoc,hl,
      ← Category.assoc (projectiveAdjoint d e.inv),← projectiveAdjoint_comp,Iso.hom_inv_id,
      projectiveAdjoint_id,Category.id_comp]
  have h₂ : projectiveAdjoint d U.hom≫b≫U.hom=b := by
    unfold b
    rw [Category.assoc,← Category.assoc (projectiveAdjoint d U.hom),← projectiveAdjoint_comp,
      hl,projectiveAdjoint_comp,Category.assoc,Category.assoc,← Category.assoc (projectiveAdjoint d (projectiveAdjoint d e.hom)),
      projectiveAdjoint_involutive_transport,Category.assoc,hr,
      Iso.hom_inv_id_assoc]
  change projectiveAdjoint d U.hom≫(a+b)≫U.hom=a+b
  rw [add_comp,comp_add]
  exact congrArg₂ (·+·) h₁ h₂

end Novikov.AdditiveAdjoint
