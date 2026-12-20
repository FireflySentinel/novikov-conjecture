module

public import Novikov.LFormationCayley
public import Novikov.LFormationTorusClass

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov

open Banach ProjectiveLFunctor AdditiveAdjoint AdditiveAdjoint.SplitFormation

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {R : Type} [Ring R] [Algebra ℂ R] [StarRing R] [StarModule ℂ R]

local notation "d" => ringAdjoint R

omit [StarModule ℂ R] [Algebra ℂ R] in
theorem formSumPairing_push {X Y X' Y' : Karoubi (RingFree R)}
    (J : projectiveDualObj d X⟶X) (K : projectiveDualObj d Y⟶Y) (a : X≅X') (b : Y≅Y') :
    projectiveAdjoint d (biprod.mapIso a b).hom≫formSumPairing J K≫(biprod.mapIso a b).hom=
      formSumPairing (projectiveAdjoint d a.hom≫J≫a.hom) (projectiveAdjoint d b.hom≫K≫b.hom) := by
  let e := (biprod.mapIso a b).hom
  let l : X⟶X⊞Y := biprod.inl
  let r : Y⟶X⊞Y := biprod.inr
  let l' : X'⟶X'⊞Y' := biprod.inl
  let r' : Y'⟶X'⊞Y' := biprod.inr
  have hl : l≫e=a.hom≫l' := biprod.inl_map _ _
  have hr : r≫e=b.hom≫r' := biprod.inr_map _ _
  have h₁ : projectiveAdjoint d e≫projectiveAdjoint d l≫J≫l≫e=
      projectiveAdjoint d l'≫(projectiveAdjoint d a.hom≫J≫a.hom)≫l' := by
    rw [← Category.assoc (projectiveAdjoint d e),← projectiveAdjoint_comp,hl,projectiveAdjoint_comp]
    simp only [Category.assoc]
  have h₂ : projectiveAdjoint d e≫projectiveAdjoint d r≫K≫r≫e=
      projectiveAdjoint d r'≫(projectiveAdjoint d b.hom≫K≫b.hom)≫r' := by
    rw [← Category.assoc (projectiveAdjoint d e),← projectiveAdjoint_comp,hr,projectiveAdjoint_comp]
    simp only [Category.assoc]
  change projectiveAdjoint d e≫(projectiveAdjoint d l≫J≫l+projectiveAdjoint d r≫K≫r)≫e=
    projectiveAdjoint d l'≫(projectiveAdjoint d a.hom≫J≫a.hom)≫l'+
    projectiveAdjoint d r'≫(projectiveAdjoint d b.hom≫K≫b.hom)≫r'
  simpa only [add_comp,comp_add,Category.assoc] using congrArg₂ (·+·) h₁ h₂

omit [StarModule ℂ R] [Algebra ℂ R] in
theorem formConjugate_preserve {X Y : Karoubi (RingFree R)} (J : projectiveDualObj d X⟶X)
    (K : projectiveDualObj d Y⟶Y) (a : X≅Y) (b : Y≅Y)
    (ha : projectiveAdjoint d a.hom≫J≫a.hom=K)
    (hb : projectiveAdjoint d b.hom≫K≫b.hom=K) :
    projectiveAdjoint d (a≪≫b≪≫a.symm).hom≫J≫(a≪≫b≪≫a.symm).hom=J := by
  have h : projectiveAdjoint d a.inv≫projectiveAdjoint d a.hom=𝟙 _ := by
    rw [← projectiveAdjoint_comp,Iso.hom_inv_id,projectiveAdjoint_id]
  change projectiveAdjoint d (a.hom≫b.hom≫a.inv)≫J≫a.hom≫b.hom≫a.inv=J
  rw [projectiveAdjoint_comp,projectiveAdjoint_comp]
  calc
    _ = projectiveAdjoint d a.inv≫(projectiveAdjoint d b.hom≫
      (projectiveAdjoint d a.hom≫J≫a.hom)≫b.hom)≫a.inv := by simp only [Category.assoc]
    _ = projectiveAdjoint d a.inv≫K≫a.inv := by rw [ha,hb]
    _ = (projectiveAdjoint d a.inv≫projectiveAdjoint d a.hom)≫J≫(a.hom≫a.inv) := by rw [← ha]; simp only [Category.assoc]
    _ = _ := by rw [h,Iso.hom_inv_id,Category.id_comp,Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
def cayleyTorusUnitary (E : Karoubi (RingFree R)) (J₀ : projectiveDualObj d E≅E) (U : E≅E) : formationHyperbolicObject d E≅formationHyperbolicObject d E := by
  let e : formationHyperbolicObject d E≅E⊞E := cayleyIso E J₀
  let v : E⊞E≅E⊞E := biprod.mapIso (Iso.refl E) U
  exact e≪≫v≪≫e.symm

theorem cayleyTorusUnitary_isometry (E : Karoubi (RingFree R)) (J₀ : projectiveDualObj d E≅E) (U : E≅E) (hJ : pairingTranspose d J₀.hom=J₀.hom)
    (hU : projectiveAdjoint d U.hom≫J₀.hom≫U.hom=J₀.hom) :
    IsFormationIsometry d (cayleyTorusUnitary E J₀ U) := by
  have h₁ : projectiveAdjoint d (𝟙 E)≫(-J₀.hom)≫𝟙 E= -J₀.hom := by
    rw [projectiveAdjoint_id,Category.id_comp,Category.comp_id]
  have h₂ : projectiveAdjoint d (biprod.mapIso (Iso.refl E) U).hom≫formSumPairing (-J₀.hom) J₀.hom≫
      (biprod.mapIso (Iso.refl E) U).hom=formSumPairing (-J₀.hom) J₀.hom := by
    rw [formSumPairing_push]
    change formSumPairing (projectiveAdjoint d (𝟙 E)≫(-J₀.hom)≫𝟙 E)
      (projectiveAdjoint d U.hom≫J₀.hom≫U.hom)=_
    rw [h₁,hU]
  exact formConjugate_preserve (formationHyperbolicPairing d E) _ (cayleyIso E J₀) _
    (cayleyIso_pairing E J₀ hJ) h₂

omit [StarModule ℂ R] in
theorem cayleyIso_inl (E : Karoubi (RingFree R)) (J₀ : projectiveDualObj d E≅E) :
    (biprod.inl : projectiveDualObj d E⟶formationHyperbolicObject d E)≫(cayleyIso E J₀).hom=
      formationRealScale cayleyScalar (J₀.hom≫biprod.inl)+formationRealScale cayleyScalar (J₀.hom≫biprod.inr) := by
  simp only [cayleyIso,Iso.trans_hom,biprod.mapIso_hom,Iso.refl_hom,biprod.inl_map_assoc]
  change J₀.hom≫biprod.inl≫formationRotationHom E (Real.cos (Real.pi/4)) (Real.sin (Real.pi/4))=_
  rw [Real.cos_pi_div_four,Real.sin_pi_div_four,formationRotationHom_inl,comp_add,comp_formationRealScale,comp_formationRealScale]

omit [StarModule ℂ R] in
theorem cayleyIso_inr (E : Karoubi (RingFree R)) (J₀ : projectiveDualObj d E≅E) :
    (biprod.inr : E⟶formationHyperbolicObject d E)≫(cayleyIso E J₀).hom=
      formationRealScale (-cayleyScalar) biprod.inl+formationRealScale cayleyScalar biprod.inr := by
  simp only [cayleyIso,Iso.trans_hom,biprod.mapIso_hom,Iso.refl_hom,biprod.inr_map_assoc,Category.id_comp]
  change biprod.inr≫formationRotationHom E (Real.cos (Real.pi/4)) (Real.sin (Real.pi/4))=_
  rw [Real.cos_pi_div_four,Real.sin_pi_div_four,formationRotationHom_inr]

omit [StarModule ℂ R] in
theorem cayleyIso_inv_fst (E : Karoubi (RingFree R)) (J₀ : projectiveDualObj d E≅E) :
    (cayleyIso E J₀).inv≫(biprod.fst : formationHyperbolicObject d E⟶projectiveDualObj d E)=
      formationRealScale cayleyScalar (biprod.fst≫J₀.inv)+formationRealScale cayleyScalar (biprod.snd≫J₀.inv) := by
  simp only [cayleyIso,Iso.trans_inv,biprod.mapIso_inv,Iso.refl_inv,Category.assoc,biprod.map_fst]
  change formationRotationHom E (Real.cos (Real.pi/4)) (-Real.sin (Real.pi/4))≫biprod.fst≫J₀.inv=_
  rw [Real.cos_pi_div_four,Real.sin_pi_div_four,← Category.assoc,formationRotationHom_fst,neg_neg,
    add_comp,formationRealScale_comp,formationRealScale_comp]

omit [StarModule ℂ R] in
theorem cayleyTorusUnitary_row (E : Karoubi (RingFree R)) (J₀ : projectiveDualObj d E≅E) (U : E≅E) :
    (cayleyTorusUnitary E J₀ U).hom≫biprod.fst=
      (cayleyIso E J₀).hom≫(formationRealScale cayleyScalar (biprod.fst≫J₀.inv)+
        formationRealScale cayleyScalar (biprod.snd≫U.hom≫J₀.inv)) := by
  simp only [cayleyTorusUnitary,Iso.trans_hom,Iso.symm_hom,biprod.mapIso_hom,Iso.refl_hom,Category.assoc]
  rw [cayleyIso_inv_fst,comp_add,comp_formationRealScale,comp_formationRealScale,
    biprod.map_fst_assoc,biprod.map_snd_assoc,Category.id_comp]

omit [StarModule ℂ R] in
theorem cayleyTorusUnitary_f (E : Karoubi (RingFree R)) (J₀ : projectiveDualObj d E≅E) (U : E≅E) :
    formationUnitaryF d E (cayleyTorusUnitary E J₀ U)=torusF U≫formationRealScale (1/2) J₀.inv := by
  unfold formationUnitaryF formationUnitaryRow
  rw [cayleyTorusUnitary_row,← Category.assoc biprod.inr,cayleyIso_inr]
  simp only [add_comp,comp_add,formationRealScale_comp,comp_formationRealScale,formationRealScale_mul,
    biprod.inl_fst_assoc,biprod.inr_fst_assoc,biprod.inl_snd_assoc,biprod.inr_snd_assoc,
    zero_comp,formationRealScale_zeroHom,zero_add,add_zero]
  have hc : cayleyScalar*(-cayleyScalar)=-(1/2) := by rw [mul_neg,cayleyScalar_sq]
  rw [hc,cayleyScalar_sq,formationRealScale_neg,torusF,sub_comp,Category.id_comp]
  let S : (E⟶projectiveDualObj d E) →+ (E⟶projectiveDualObj d E) :=
    { toFun x := formationRealScale (1/2) x
      map_zero' := formationRealScale_zeroHom _
      map_add' x y := formationRealScale_add_hom _ x y }
  have h := S.map_sub (U.hom≫J₀.inv) J₀.inv
  change formationRealScale (1/2) (U.hom≫J₀.inv-J₀.inv)=
    formationRealScale (1/2) (U.hom≫J₀.inv)-formationRealScale (1/2) J₀.inv at h
  rw [h]
  abel

omit [StarModule ℂ R] in
theorem cayleyTorusUnitary_b (E : Karoubi (RingFree R)) (J₀ : projectiveDualObj d E≅E) (U : E≅E) :
    formationUnitaryB d E (cayleyTorusUnitary E J₀ U)=torusB d J₀ U≫formationRealScale (1/2) J₀.inv := by
  unfold formationUnitaryB formationUnitaryRow
  rw [cayleyTorusUnitary_row,← Category.assoc biprod.inl,cayleyIso_inl]
  simp only [add_comp,comp_add,formationRealScale_comp,comp_formationRealScale,formationRealScale_mul,
    Category.assoc,biprod.inl_fst_assoc,biprod.inr_fst_assoc,biprod.inl_snd_assoc,biprod.inr_snd_assoc,
    zero_comp,comp_zero,formationRealScale_zeroHom,zero_add,add_zero,cayleyScalar_sq]
  unfold torusB
  simp only [Category.assoc,add_comp,comp_add,Category.id_comp,formationRealScale_add_hom]
  abel

omit [StarModule ℂ R] in
def cayleyTargetIso (E : Karoubi (RingFree R)) (J₀ : projectiveDualObj d E≅E) : E≅projectiveDualObj d E where
  hom := formationRealScale (1/2) J₀.inv
  inv := formationRealScale 2 J₀.hom
  hom_inv_id := by
    rw [formationRealScale_comp,comp_formationRealScale,formationRealScale_mul,Iso.inv_hom_id]
    norm_num [formationRealScale_one]
  inv_hom_id := by
    rw [formationRealScale_comp,comp_formationRealScale,formationRealScale_mul,Iso.hom_inv_id]
    norm_num [formationRealScale_one]

theorem torusFormation_class_cayley (E : Karoubi (RingFree R)) (J₀ : projectiveDualObj d E≅E) (U : E≅E) (H : ProjectiveHomUniqueHalf (C:=RingFree R))
    (hJ : pairingTranspose d J₀.hom=J₀.hom) (hU : projectiveAdjoint d U.hom≫J₀.hom≫U.hom=J₀.hom) :
    (torusFormation d H J₀ U hJ hU).lClass=
      (ofUnitary (cayleyTorusUnitary E J₀ U) (cayleyTorusUnitary_isometry E J₀ U hJ hU)).lClass := by
  let a := torusFormation d H J₀ U hJ hU
  let b := ofUnitary (cayleyTorusUnitary E J₀ U) (cayleyTorusUnitary_isometry E J₀ U hJ hU)
  let v := cayleyTargetIso E J₀
  have hf : (a.changeBasis (Iso.refl E) v).differential=b.differential := by
    change 𝟙 E≫torusF U≫formationRealScale (1/2) J₀.inv=
      formationUnitaryF d E (cayleyTorusUnitary E J₀ U)
    rw [Category.id_comp]
    exact (cayleyTorusUnitary_f E J₀ U).symm
  have hb : (a.changeBasis (Iso.refl E) v).pairing=b.pairing := by
    change projectiveAdjoint d (𝟙 E)≫torusB d J₀ U≫formationRealScale (1/2) J₀.inv=
      formationUnitaryB d E (cayleyTorusUnitary E J₀ U)
    rw [projectiveAdjoint_id,Category.id_comp]
    exact (cayleyTorusUnitary_b E J₀ U).symm
  exact (a.changeBasis_class (Iso.refl E) v).trans (class_congr _ _ hf hb)

end Novikov
