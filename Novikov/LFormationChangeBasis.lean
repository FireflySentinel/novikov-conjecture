module

public import Novikov.LFormationRelative

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint.SplitFormation

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  {d : AdditiveAdjoint C} {P Q P' Q' : Karoubi C}

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

def hyperbolicBasisIso (u : P≅P') :
    formationHyperbolicObject d P≅formationHyperbolicObject d P' :=
  biprod.mapIso (formationAdjointIso d u.symm) u

set_option backward.isDefEq.respectTransparency false in
theorem basis_projection (x : SplitFormation d P Q) (u : P≅P') (v : Q≅Q') :
    formationProjection d (u.inv≫x.differential≫v.hom) (projectiveAdjoint d u.hom≫x.pairing≫v.hom)=
      (hyperbolicBasisIso (d:=d) u).inv≫x.projection≫v.hom := by
  apply biprod.hom_ext'
  · unfold formationProjection hyperbolicBasisIso
    change biprod.inl≫biprod.desc _ _ = biprod.inl≫biprod.map (projectiveAdjoint d u.hom) u.inv≫
      biprod.desc x.pairing x.differential≫v.hom
    rw [biprod.inl_desc,biprod.inl_map_assoc,biprod.inl_desc_assoc]
  · unfold formationProjection hyperbolicBasisIso
    change biprod.inr≫biprod.desc _ _ = biprod.inr≫biprod.map (projectiveAdjoint d u.hom) u.inv≫
      biprod.desc x.pairing x.differential≫v.hom
    rw [biprod.inr_desc,biprod.inr_map_assoc,biprod.inr_desc_assoc]

set_option backward.isDefEq.respectTransparency false in
theorem basis_inclusion (x : SplitFormation d P Q) (u : P≅P') (v : Q≅Q') :
    formationInclusion d (u.inv≫x.differential≫v.hom) (projectiveAdjoint d u.hom≫x.pairing≫v.hom)=
      projectiveAdjoint d v.hom≫x.inclusion≫(hyperbolicBasisIso (d:=d) u).hom := by
  apply biprod.hom_ext
  · unfold formationInclusion hyperbolicBasisIso
    change biprod.lift _ _≫biprod.fst=(projectiveAdjoint d v.hom≫
      biprod.lift (projectiveAdjoint d x.differential) (pairingTranspose d x.pairing)≫
      biprod.map (projectiveAdjoint d u.inv) u.hom)≫biprod.fst
    rw [biprod.lift_fst,projectiveAdjoint_comp,projectiveAdjoint_comp]
    simp only [Category.assoc,biprod.map_fst,biprod.lift_fst_assoc]
  · unfold formationInclusion hyperbolicBasisIso
    change biprod.lift _ _≫biprod.snd=(projectiveAdjoint d v.hom≫
      biprod.lift (projectiveAdjoint d x.differential) (pairingTranspose d x.pairing)≫
      biprod.map (projectiveAdjoint d u.inv) u.hom)≫biprod.snd
    rw [biprod.lift_snd,pairingTranspose_adjoint_comp]
    rw [pairingTranspose_comp]
    simp only [Category.assoc,biprod.map_snd,biprod.lift_snd_assoc]

set_option backward.isDefEq.respectTransparency false in
def changeBasis (x : SplitFormation d P Q) (u : P≅P') (v : Q≅Q') : SplitFormation d P' Q' := by
  let E := hyperbolicBasisIso (d:=d) u
  refine {
    differential := u.inv≫x.differential≫v.hom
    pairing := projectiveAdjoint d u.hom≫x.pairing≫v.hom
    sectionHom := v.inv≫x.sectionHom≫E.hom
    retract := E.inv≫x.retract≫projectiveAdjoint d v.inv
    section_projection := ?_
    inclusion_retract := ?_
    inclusion_projection := ?_
    split_identity := ?_ }
  · rw [basis_projection]
    change (v.inv≫x.sectionHom≫E.hom)≫E.inv≫x.projection≫v.hom=_
    simp only [Category.assoc,Iso.hom_inv_id_assoc]
    rw [← Category.assoc x.sectionHom,x.section_projection,Category.id_comp,Iso.inv_hom_id]
  · rw [basis_inclusion]
    change (projectiveAdjoint d v.hom≫x.inclusion≫E.hom)≫E.inv≫x.retract≫projectiveAdjoint d v.inv=_
    simp only [Category.assoc,Iso.hom_inv_id_assoc]
    rw [← Category.assoc x.inclusion,x.inclusion_retract,Category.id_comp,← projectiveAdjoint_comp,
      Iso.inv_hom_id,projectiveAdjoint_id]
  · rw [basis_inclusion,basis_projection]
    simp only [Category.assoc,Iso.hom_inv_id_assoc]
    rw [← Category.assoc x.inclusion,x.inclusion_projection,zero_comp,comp_zero]
  · rw [basis_projection,basis_inclusion]
    simp only [Category.assoc,Iso.hom_inv_id_assoc]
    have h : projectiveAdjoint d v.inv≫projectiveAdjoint d v.hom = 𝟙 _ := by
      rw [← projectiveAdjoint_comp,Iso.hom_inv_id,projectiveAdjoint_id]
    rw [← Category.assoc (projectiveAdjoint d v.inv),h,Category.id_comp]
    have hz := congrArg (fun z => E.inv≫z≫E.hom) x.split_identity
    simpa only [comp_add,add_comp,Category.assoc,Category.id_comp,E.inv_hom_id] using hz

theorem changeBasis_class (x : SplitFormation d P Q) (u : P≅P') (v : Q≅Q') :
    x.lClass=(x.changeBasis u v).lClass := by
  apply basis_class x (x.changeBasis u v) u v
  · change u.hom≫u.inv≫x.differential≫v.hom=x.differential≫v.hom
    rw [Iso.hom_inv_id_assoc]
  · rfl

end Novikov.AdditiveAdjoint.SplitFormation
