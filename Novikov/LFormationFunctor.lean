module

public import Novikov.LFormationRelative
public import Novikov.ProjectiveLFunctor

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint.SplitFormation

open ProjectiveLFunctor

universe u v w
variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D]
  [Preadditive C] [Preadditive D] [HasFiniteBiproducts C] [HasFiniteBiproducts D]
  {F : Karoubi C ⥤ Karoubi D} [F.Additive] {d : AdditiveAdjoint C} {d' : AdditiveAdjoint D}
  (H : DualityCompatibility F d d')

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

def mapMiddleIso (P : Karoubi C) : formationHyperbolicObject d' (F.obj P) ≅ F.obj (formationHyperbolicObject d P) :=
  biprod.mapIso (H.dualIso P).symm (Iso.refl (F.obj P)) ≪≫
    (F.mapBiprod (projectiveDualObj d P) P).symm

set_option backward.isDefEq.respectTransparency false in
theorem mapMiddleIso_inl (P : Karoubi C) :
    biprod.inl≫(mapMiddleIso H P).hom=(H.dualIso P).inv≫F.map biprod.inl := by
  unfold mapMiddleIso
  change biprod.inl≫biprod.map (H.dualIso P).inv (𝟙 (F.obj P))≫(F.mapBiprod _ _).inv=_
  rw [biprod.inl_map_assoc,Functor.mapBiprod_inv,biprod.inl_desc]

set_option backward.isDefEq.respectTransparency false in
theorem mapMiddleIso_inr (P : Karoubi C) :
    biprod.inr≫(mapMiddleIso H P).hom=F.map biprod.inr := by
  unfold mapMiddleIso
  change biprod.inr≫biprod.map (H.dualIso P).inv (𝟙 (F.obj P))≫(F.mapBiprod _ _).inv=_
  rw [biprod.inr_map_assoc,Category.id_comp,Functor.mapBiprod_inv,biprod.inr_desc]

set_option backward.isDefEq.respectTransparency false in
theorem mapMiddleIso_fst (P : Karoubi C) :
    (mapMiddleIso H P).inv≫biprod.fst=F.map biprod.fst≫(H.dualIso P).hom := by
  unfold mapMiddleIso
  change ((F.mapBiprod _ _).hom≫biprod.map (H.dualIso P).hom (𝟙 (F.obj P)))≫biprod.fst=_
  rw [Category.assoc,biprod.map_fst,Functor.mapBiprod_hom,biprod.lift_fst_assoc]

set_option backward.isDefEq.respectTransparency false in
theorem mapMiddleIso_snd (P : Karoubi C) :
    (mapMiddleIso H P).inv≫biprod.snd=F.map biprod.snd := by
  unfold mapMiddleIso
  change ((F.mapBiprod _ _).hom≫biprod.map (H.dualIso P).hom (𝟙 (F.obj P)))≫biprod.snd=_
  rw [Category.assoc,biprod.map_snd,Category.comp_id,Functor.mapBiprod_hom,biprod.lift_snd]

variable {P Q : Karoubi C}

set_option backward.isDefEq.respectTransparency false in
theorem map_projection (x : SplitFormation d P Q) :
    formationProjection d' (F.map x.differential) (ProjectiveLFunctor.mapProjectivePairing H x.pairing)=
      (mapMiddleIso H P).hom≫F.map x.projection := by
  apply biprod.hom_ext'
  · rw [formationProjection,biprod.inl_desc,← Category.assoc,mapMiddleIso_inl,Category.assoc,← F.map_comp]
    change ProjectiveLFunctor.mapProjectivePairing H x.pairing=(H.dualIso P).inv≫F.map (biprod.inl≫x.projection)
    rw [show biprod.inl≫x.projection=x.pairing from biprod.inl_desc _ _]
    rfl
  · rw [formationProjection,biprod.inr_desc,← Category.assoc,mapMiddleIso_inr,← F.map_comp]
    exact congrArg (F.map) (biprod.inr_desc x.pairing x.differential).symm

set_option backward.isDefEq.respectTransparency false in
theorem map_inclusion (x : SplitFormation d P Q) :
    formationInclusion d' (F.map x.differential) (ProjectiveLFunctor.mapProjectivePairing H x.pairing)=
      (H.dualIso Q).inv≫F.map x.inclusion≫(mapMiddleIso H P).inv := by
  apply biprod.hom_ext
  · rw [formationInclusion,biprod.lift_fst,Category.assoc,Category.assoc,mapMiddleIso_fst,
      ← F.map_comp_assoc]
    change projectiveAdjoint d' (F.map x.differential)=
      (H.dualIso Q).inv≫F.map (x.inclusion≫biprod.fst)≫(H.dualIso P).hom
    rw [show x.inclusion≫biprod.fst=projectiveAdjoint d x.differential from biprod.lift_fst _ _,
      H.dual_natural,Iso.inv_hom_id_assoc]
  · rw [formationInclusion,biprod.lift_snd,Category.assoc,Category.assoc,mapMiddleIso_snd,
      ← F.map_comp]
    change pairingTranspose d' (ProjectiveLFunctor.mapProjectivePairing H x.pairing)=
      (H.dualIso Q).inv≫F.map (x.inclusion≫biprod.snd)
    rw [show x.inclusion≫biprod.snd=pairingTranspose d x.pairing from biprod.lift_snd _ _]
    exact (H.pairing_transpose x.pairing).symm

set_option backward.isDefEq.respectTransparency false in
def map (x : SplitFormation d P Q) : SplitFormation d' (F.obj P) (F.obj Q) := by
  let M := mapMiddleIso H P
  let e := H.dualIso Q
  refine {
    differential := F.map x.differential
    pairing := ProjectiveLFunctor.mapProjectivePairing H x.pairing
    sectionHom := F.map x.sectionHom≫M.inv
    retract := M.hom≫F.map x.retract≫e.hom
    section_projection := ?_
    inclusion_retract := ?_
    inclusion_projection := ?_
    split_identity := ?_ }
  · rw [map_projection H,Category.assoc,Iso.inv_hom_id_assoc,← F.map_comp,x.section_projection,F.map_id]
  · rw [map_inclusion H]
    change (e.inv≫F.map x.inclusion≫M.inv)≫M.hom≫F.map x.retract≫e.hom=_
    simp only [Category.assoc,Iso.inv_hom_id_assoc]
    rw [← F.map_comp_assoc,x.inclusion_retract,F.map_id,Category.id_comp,Iso.inv_hom_id]
  · rw [map_inclusion H,map_projection H]
    change (e.inv≫F.map x.inclusion≫M.inv)≫M.hom≫F.map x.projection=_
    simp only [Category.assoc,Iso.inv_hom_id_assoc]
    rw [← F.map_comp,x.inclusion_projection,F.map_zero,comp_zero]
  · rw [map_projection H,map_inclusion H]
    change (M.hom≫F.map x.projection)≫F.map x.sectionHom≫M.inv+
      (M.hom≫F.map x.retract≫e.hom)≫e.inv≫F.map x.inclusion≫M.inv=_
    simp only [Category.assoc,Iso.hom_inv_id_assoc]
    have h := congrArg (fun z => M.hom≫F.map z≫M.inv) x.split_identity
    simpa only [F.map_add,F.map_comp,F.map_id,Category.assoc,comp_add,add_comp,Category.id_comp,M.hom_inv_id] using h

theorem map_differential (x : SplitFormation d P Q) :
    (x.map H).differential=F.map x.differential := rfl

theorem map_pairing (x : SplitFormation d P Q) :
    (x.map H).pairing=ProjectiveLFunctor.mapProjectivePairing H x.pairing := rfl

theorem map_sectionHom (x : SplitFormation d P Q) :
    (x.map H).sectionHom=F.map x.sectionHom≫(mapMiddleIso H P).inv := rfl

theorem map_retract (x : SplitFormation d P Q) :
    (x.map H).retract=(mapMiddleIso H P).hom≫F.map x.retract≫(H.dualIso Q).hom := rfl

end Novikov.AdditiveAdjoint.SplitFormation
