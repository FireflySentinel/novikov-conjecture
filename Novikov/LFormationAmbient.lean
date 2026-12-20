module

public import Novikov.LFormationData
public import Novikov.LFormationUnitary

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

def IsFormationIsometry {P : Karoubi C}
    (u : formationHyperbolicObject d P ≅ formationHyperbolicObject d P) : Prop :=
  projectiveAdjoint d u.hom≫formationHyperbolicPairing d P≫u.hom=formationHyperbolicPairing d P

theorem formationIsometry_comp {P : Karoubi C}
    (u v : formationHyperbolicObject d P ≅ formationHyperbolicObject d P)
    (hu : IsFormationIsometry d u) (hv : IsFormationIsometry d v) :
    IsFormationIsometry d (u≪≫v) := by
  change projectiveAdjoint d (u.hom≫v.hom)≫formationHyperbolicPairing d P≫u.hom≫v.hom=_
  rw [projectiveAdjoint_comp]
  change projectiveAdjoint d u.hom≫formationHyperbolicPairing d P≫u.hom=_ at hu
  change projectiveAdjoint d v.hom≫formationHyperbolicPairing d P≫v.hom=_ at hv
  calc
    _ = projectiveAdjoint d v.hom≫(projectiveAdjoint d u.hom≫formationHyperbolicPairing d P≫u.hom)≫v.hom := by
      simp only [Category.assoc]
    _ = _ := by rw [hu,hv]

namespace SplitFormation

variable {d} {P Q : Karoubi C}

set_option backward.isDefEq.respectTransparency false in
def changeAmbient (a : SplitFormation d P Q)
    (u : formationHyperbolicObject d P ≅ formationHyperbolicObject d P)
    (hu : IsFormationIsometry d u) : SplitFormation d P Q := by
  let F := u.hom≫a.projection
  let f := (biprod.inr : P ⟶ formationHyperbolicObject d P)≫F
  let b := (biprod.inl : projectiveDualObj d P ⟶ formationHyperbolicObject d P)≫F
  have hF : formationProjection d f b=F := by
    apply biprod.hom_ext'
    · exact biprod.inl_desc _ _
    · exact biprod.inr_desc _ _
  have hI : formationInclusion d f b=a.inclusion≫u.inv := by
    have h := congrArg (fun x => x≫u.inv) hu
    change ((projectiveAdjoint d u.hom≫formationHyperbolicPairing d P≫u.hom)≫u.inv)=
      formationHyperbolicPairing d P≫u.inv at h
    simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id] at h
    rw [← formationRow_adjoint_hyperbolic,hF]
    change projectiveAdjoint d (u.hom≫a.projection)≫formationHyperbolicPairing d P=_
    rw [projectiveAdjoint_comp,Category.assoc,h,← Category.assoc]
    change (projectiveAdjoint d a.projection≫formationHyperbolicPairing d P)≫u.inv=_
    rw [formationRow_adjoint_hyperbolic]
  exact a.transform f b u hF.symm hI.symm

theorem changeAmbient_projection (a : SplitFormation d P Q)
    (u : formationHyperbolicObject d P ≅ formationHyperbolicObject d P)
    (hu : IsFormationIsometry d u) : (a.changeAmbient u hu).projection=u.hom≫a.projection := by
  apply biprod.hom_ext'
  · exact biprod.inl_desc _ _
  · exact biprod.inr_desc _ _

theorem changeAmbient_f (a : SplitFormation d P Q)
    (u : formationHyperbolicObject d P ≅ formationHyperbolicObject d P)
    (hu : IsFormationIsometry d u) :
    (a.changeAmbient u hu).differential=biprod.inr≫u.hom≫a.projection := rfl

theorem changeAmbient_b (a : SplitFormation d P Q)
    (u : formationHyperbolicObject d P ≅ formationHyperbolicObject d P)
    (hu : IsFormationIsometry d u) :
    (a.changeAmbient u hu).pairing=biprod.inl≫u.hom≫a.projection := rfl

end SplitFormation

end Novikov.AdditiveAdjoint
