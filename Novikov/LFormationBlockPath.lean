module

public import Novikov.LFormationRotation
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive Filter
open scoped Classical Topology

namespace Novikov

open Banach ProjectiveLFunctor AdditiveAdjoint AdditiveAdjoint.SplitFormation

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

section Algebra

variable {R : Type} [Ring R] [Algebra ℂ R] [StarRing R] [StarModule ℂ R]
  (E : Karoubi (RingFree R))

local notation "d" => ringAdjoint R

set_option backward.isDefEq.respectTransparency false in
def formationUnitaryBlockPath (U V : E≅E) (t : ℝ) : E⊞E≅E⊞E := by
  let a : E⊞E≅E⊞E := biprod.mapIso U (Iso.refl E)
  let b : E⊞E≅E⊞E := biprod.mapIso (Iso.refl E) V
  let r : E⊞E≅E⊞E := formationRotationIso E t
  exact a≪≫r.symm≪≫b≪≫r

variable (U V : E≅E)

omit [StarModule ℂ R] [StarRing R] in
theorem formationUnitaryBlockPath_zero : formationUnitaryBlockPath E U V 0=biprod.mapIso U V := by
  apply Iso.ext
  simp only [formationUnitaryBlockPath,formationRotationIso_zero,Iso.trans_hom,Iso.symm_hom,Iso.refl_hom,Iso.refl_inv,
    Category.id_comp,Category.comp_id,biprod.mapIso_hom]
  apply biprod.hom_ext'
  · simp only [biprod.inl_map_assoc,biprod.inl_map,Category.id_comp]
  · simp only [biprod.inr_map_assoc,biprod.inr_map,Category.id_comp]

omit [StarModule ℂ R] [StarRing R] in
theorem formationRotationIso_halfPi_inv_inl :
    biprod.inl≫(formationRotationIso E (Real.pi/2)).inv=-(biprod.inr : E⟶E⊞E) := by
  change biprod.inl≫formationRotationHom E (Real.cos (Real.pi/2)) (-Real.sin (Real.pi/2))=_
  rw [Real.cos_pi_div_two,Real.sin_pi_div_two,formationRotationHom_inl,formationRealScale_zero,
    formationRealScale_neg,formationRealScale_one,zero_add]

omit [StarModule ℂ R] [StarRing R] in
theorem formationRotationIso_halfPi_inv_inr :
    biprod.inr≫(formationRotationIso E (Real.pi/2)).inv=(biprod.inl : E⟶E⊞E) := by
  change biprod.inr≫formationRotationHom E (Real.cos (Real.pi/2)) (-Real.sin (Real.pi/2))=_
  rw [Real.cos_pi_div_two,Real.sin_pi_div_two,formationRotationHom_inr,neg_neg,
    formationRealScale_one,formationRealScale_zero,add_zero]

omit [StarModule ℂ R] [StarRing R] in
theorem formationUnitaryBlockPath_halfPi :
    formationUnitaryBlockPath E U V (Real.pi/2)=biprod.mapIso (U≪≫V) (Iso.refl E) := by
  apply Iso.ext
  simp only [formationUnitaryBlockPath,Iso.trans_hom,Iso.symm_hom,biprod.mapIso_hom,Iso.refl_hom]
  apply biprod.hom_ext'
  · rw [biprod.inl_map_assoc,biprod.inl_map,← Category.assoc biprod.inl,
      formationRotationIso_halfPi_inv_inl]
    simp only [Category.assoc,neg_comp,biprod.inr_map_assoc]
    rw [formationRotationIso_halfPi_inr]
    simp only [comp_neg,neg_neg]
  · rw [biprod.inr_map_assoc,biprod.inr_map,Category.id_comp,Category.id_comp,← Category.assoc biprod.inr,
      formationRotationIso_halfPi_inv_inr,biprod.inl_map_assoc,Category.id_comp,
      formationRotationIso_halfPi_inl]


omit [StarModule ℂ R] [Algebra ℂ R] in
theorem formationBlockPairing_preserve_comp (J : projectiveDualObj d E⟶E) (a b : E⊞E≅E⊞E)
    (ha : projectiveAdjoint d a.hom≫formationBlockPairing E J≫a.hom=formationBlockPairing E J)
    (hb : projectiveAdjoint d b.hom≫formationBlockPairing E J≫b.hom=formationBlockPairing E J) :
    projectiveAdjoint d (a≪≫b).hom≫formationBlockPairing E J≫(a≪≫b).hom=formationBlockPairing E J := by
  change projectiveAdjoint d (a.hom≫b.hom)≫formationBlockPairing E J≫(a.hom≫b.hom)=_
  rw [projectiveAdjoint_comp]
  calc
    _ = projectiveAdjoint d b.hom≫(projectiveAdjoint d a.hom≫formationBlockPairing E J≫a.hom)≫b.hom := by
      simp only [Category.assoc]
    _ = _ := by rw [ha,hb]

omit [StarModule ℂ R] [Algebra ℂ R] in
theorem formationBlockPairing_preserve_block (J : projectiveDualObj d E⟶E)
    (hU : projectiveAdjoint d U.hom≫J≫U.hom=J) (hV : projectiveAdjoint d V.hom≫J≫V.hom=J) :
    projectiveAdjoint d (biprod.mapIso U V).hom≫formationBlockPairing E J≫(biprod.mapIso U V).hom=
      formationBlockPairing E J := by
  let e := biprod.mapIso U V
  let l : E⟶E⊞E := biprod.inl
  let r : E⟶E⊞E := biprod.inr
  have hl : l≫e.hom=U.hom≫l := biprod.inl_map _ _
  have hr : r≫e.hom=V.hom≫r := biprod.inr_map _ _
  have h₁ : projectiveAdjoint d e.hom≫projectiveAdjoint d l≫J≫l≫e.hom=projectiveAdjoint d l≫J≫l := by
    rw [← Category.assoc (projectiveAdjoint d e.hom),← projectiveAdjoint_comp,hl,projectiveAdjoint_comp]
    simpa only [Category.assoc] using congrArg (fun x => projectiveAdjoint d l≫x≫l) hU
  have h₂ : projectiveAdjoint d e.hom≫projectiveAdjoint d r≫J≫r≫e.hom=projectiveAdjoint d r≫J≫r := by
    rw [← Category.assoc (projectiveAdjoint d e.hom),← projectiveAdjoint_comp,hr,projectiveAdjoint_comp]
    simpa only [Category.assoc] using congrArg (fun x => projectiveAdjoint d r≫x≫r) hV
  change projectiveAdjoint d e.hom≫(projectiveAdjoint d l≫J≫l+projectiveAdjoint d r≫J≫r)≫e.hom=_
  simpa only [add_comp,comp_add,Category.assoc] using congrArg₂ (·+·) h₁ h₂

theorem formationUnitaryBlockPath_preserve (J : projectiveDualObj d E⟶E)
    (hU : projectiveAdjoint d U.hom≫J≫U.hom=J) (hV : projectiveAdjoint d V.hom≫J≫V.hom=J) (t : ℝ) :
    projectiveAdjoint d (formationUnitaryBlockPath E U V t).hom≫formationBlockPairing E J≫
      (formationUnitaryBlockPath E U V t).hom=formationBlockPairing E J := by
  have hI : projectiveAdjoint d (𝟙 E)≫J≫𝟙 E=J := by rw [projectiveAdjoint_id,Category.id_comp,Category.comp_id]
  have ha := formationBlockPairing_preserve_block E U (Iso.refl E) J hU hI
  have hb := formationBlockPairing_preserve_block E (Iso.refl E) V J hI hV
  have hr := formationRotationIso_pairing E J t
  have hi : projectiveAdjoint d (formationRotationIso E t).inv≫formationBlockPairing E J≫
      (formationRotationIso E t).inv=formationBlockPairing E J :=
    formationRotationHom_pairing E J (Real.cos t) (-Real.sin t) (by nlinarith [Real.sin_sq_add_cos_sq t])
  exact formationBlockPairing_preserve_comp E J _ _ ha
    (formationBlockPairing_preserve_comp E J _ _ hi (formationBlockPairing_preserve_comp E J _ _ hb hr))

end Algebra

section Normed

variable {R : Type} [NormedRing R] [NormedAlgebra ℂ R] [StarRing R]
  (E : Karoubi (RingFree R)) (U V : E≅E)

omit [StarRing R] in
theorem formationUnitaryBlockPath_tendsto (t : ℝ) :
    MatrixHomTendsto (fun s => (formationUnitaryBlockPath E U V s).hom) (𝓝 t) (formationUnitaryBlockPath E U V t).hom :=
  MatrixHomTendsto_comp (MatrixHomTendsto_const _)
    (MatrixHomTendsto_comp (formationRotationIso_inv_tendsto E t)
      (MatrixHomTendsto_comp (MatrixHomTendsto_const _) (formationRotationIso_tendsto E t)))

end Normed

end Novikov
