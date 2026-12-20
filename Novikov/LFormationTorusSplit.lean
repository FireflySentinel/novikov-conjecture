module

public import Novikov.LFormationTorus

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C) (H : ProjectiveHomUniqueHalf (C:=C))

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {P : Karoubi C} (J : projectiveDualObj d P ≅ P) (U : P≅P)
  (hJ : pairingTranspose d J.hom=J.hom)
  (hU : projectiveAdjoint d U.hom≫J.hom≫U.hom=J.hom)

omit [HasFiniteBiproducts C] in
include hU in
theorem torusSplit_first :
    torusB d J U≫formationHalf H J.inv+
      formationHalf H (projectiveAdjoint d U.inv)≫projectiveAdjoint d (torusF U)=𝟙 _ := by
  rw [comp_formationHalf,formationHalf_comp,formationHalf_add,torusF_adjoint]
  have h : torusB d J U≫J.inv+projectiveAdjoint d U.inv≫(projectiveAdjoint d U.hom-𝟙 _)
      =𝟙 _+𝟙 _ := by
    unfold torusB
    simp only [comp_add,add_comp,comp_sub,Category.assoc,Category.comp_id,torusAdjoint_inverse₂ d U]
    rw [← Category.assoc J.hom,torusJ_commute d J U hU,Category.assoc,Iso.hom_inv_id,
      Category.comp_id]
    abel
  rw [h,formationHalf_double]

omit [HasFiniteBiproducts C] in
include hJ hU in
theorem torusSplit_first_second :
    torusB d J U≫(-formationHalf H (𝟙 P))+
      formationHalf H (projectiveAdjoint d U.inv)≫pairingTranspose d (torusB d J U)=0 := by
  rw [comp_neg,comp_formationHalf,formationHalf_comp,formationHalf_neg,formationHalf_add,
    torusB_transpose d J U hJ]
  have h : -(torusB d J U≫𝟙 P)+projectiveAdjoint d U.inv≫
      (projectiveAdjoint d U.hom+𝟙 _)≫J.hom=0 := by
    unfold torusB
    simp only [Category.comp_id,comp_add,add_comp,Category.id_comp]
    rw [← Category.assoc (projectiveAdjoint d U.inv),torusAdjoint_inverse₂ d U,Category.id_comp,
      torusJ_commute d J U hU]
    abel
  rw [h]
  exact map_zero (halfAddEquiv (H _ _))

omit [HasFiniteBiproducts C] in
include hU in
theorem torusSplit_second_first :
    torusF U≫formationHalf H J.inv+
      formationHalf H (U.hom≫J.inv)≫projectiveAdjoint d (torusF U)=0 := by
  rw [comp_formationHalf,formationHalf_comp,formationHalf_add,torusF_adjoint]
  have h : torusF U≫J.inv+(U.hom≫J.inv)≫(projectiveAdjoint d U.hom-𝟙 _)=0 := by
    unfold torusF
    simp only [sub_comp,comp_sub,Category.assoc,Category.id_comp,Category.comp_id,
      torusJ_inv_commute d J U hU]
    abel
  rw [h]
  exact map_zero (halfAddEquiv (H _ _))

omit [HasFiniteBiproducts C] in
include hJ hU in
theorem torusSplit_second :
    torusF U≫(-formationHalf H (𝟙 P))+
      formationHalf H (U.hom≫J.inv)≫pairingTranspose d (torusB d J U)=𝟙 _ := by
  rw [comp_neg,comp_formationHalf,formationHalf_comp,formationHalf_neg,formationHalf_add,
    torusB_transpose d J U hJ]
  have h : -(torusF U≫𝟙 P)+(U.hom≫J.inv)≫(projectiveAdjoint d U.hom+𝟙 _)≫J.hom=𝟙 _+𝟙 _ := by
    unfold torusF
    simp only [Category.comp_id,comp_add,add_comp,Category.assoc,Category.id_comp]
    rw [← Category.assoc J.inv,← Category.assoc U.hom,torusJ_inv_commute d J U hU,
      Iso.inv_hom_id,Category.comp_id]
    abel
  rw [h,formationHalf_double]

set_option backward.isDefEq.respectTransparency false in
include hJ hU in
theorem torusSplit_identity :
    formationProjection d (torusF U) (torusB d J U)≫torusSection d H J+
      torusRetract d H J U≫formationInclusion d (torusF U) (torusB d J U)=𝟙 _ := by
  unfold formationProjection torusSection torusRetract formationInclusion
  apply biprod.hom_ext'
  · apply biprod.hom_ext
    · simp only [comp_add,add_comp,Category.assoc,biprod.inl_desc_assoc,biprod.lift_fst,
        Category.comp_id,biprod.inl_fst]
      exact torusSplit_first d H J U hU
    · simp only [comp_add,add_comp,Category.assoc,biprod.inl_desc_assoc,biprod.lift_snd,
        Category.comp_id,biprod.inl_snd]
      exact torusSplit_first_second d H J U hJ hU
  · apply biprod.hom_ext
    · simp only [comp_add,add_comp,Category.assoc,biprod.inr_desc_assoc,biprod.lift_fst,
        Category.comp_id,biprod.inr_fst]
      exact torusSplit_second_first d H J U hU
    · simp only [comp_add,add_comp,Category.assoc,biprod.inr_desc_assoc,biprod.lift_snd,
        Category.comp_id,biprod.inr_snd]
      exact torusSplit_second d H J U hJ hU

include hJ hU in
def torusFormation : SplitFormation d P P where
  differential := torusF U
  pairing := torusB d J U
  sectionHom := torusSection d H J
  retract := torusRetract d H J U
  section_projection := torusSection_projection d H J U
  inclusion_retract := torusInclusion_retract d H J U hJ hU
  inclusion_projection := torusInclusion_projection d J U hJ hU
  split_identity := torusSplit_identity d H J U hJ hU

end Novikov.AdditiveAdjoint
