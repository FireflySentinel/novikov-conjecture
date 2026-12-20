module

public import Novikov.LFormationCompletion
public import Novikov.LFormationGaussUpper

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

theorem formationSwapIso_left (P : Karoubi C) :
    (biprod.inl : projectiveDualObj d P ⟶ formationHyperbolicObject d P)≫
      (formationSwapIso d P).hom=biprod.inr := by
  unfold formationSwapIso
  change biprod.inl≫(biprod.braiding _ _).hom≫biprod.map _ (𝟙 (projectiveDualObj d P))=_
  rw [← biprod.braiding'_eq_braiding]
  simp only [biprod.braiding',biprod.inl_desc_assoc,biprod.inr_map,Category.id_comp]

theorem formationSwapIso_right (P : Karoubi C) :
    (biprod.inr : P ⟶ formationHyperbolicObject d P)≫(formationSwapIso d P).hom=
      eqToHom (projectiveDualObj_dual d P).symm≫biprod.inl := by
  unfold formationSwapIso
  change biprod.inr≫(biprod.braiding _ _).hom≫biprod.map (eqToHom (projectiveDualObj_dual d P).symm) _=_
  rw [← biprod.braiding'_eq_braiding]
  simp only [biprod.braiding',biprod.inr_desc_assoc,biprod.inl_map]

theorem formationSwapIso_inverse_fst (P : Karoubi C) :
    (formationSwapIso d P).inv≫(biprod.fst : formationHyperbolicObject d P ⟶ projectiveDualObj d P)=
      biprod.snd := by
  apply biprod.hom_ext'
  · have h := congrArg (fun x => x≫(formationSwapIso d P).inv) (formationSwapIso_right d P)
    simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id] at h
    have h' := congrArg (fun x => eqToHom (projectiveDualObj_dual d P)≫x) h
    rw [← Category.assoc (eqToHom (projectiveDualObj_dual d P)),eqToHom_trans,eqToHom_refl,Category.id_comp] at h'
    rw [← Category.assoc,← h',Category.assoc,biprod.inr_fst,comp_zero,biprod.inl_snd]
  · have h := congrArg (fun x => x≫(formationSwapIso d P).inv) (formationSwapIso_left d P)
    simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id] at h
    rw [← Category.assoc,← h,biprod.inl_fst,biprod.inr_snd]

set_option backward.isDefEq.respectTransparency false in
theorem formationSwapIso_pairing (P : Karoubi C) :
    projectiveAdjoint d (formationSwapIso d P).hom≫formationHyperbolicPairing d P≫
      (formationSwapIso d P).hom=formationHyperbolicPairing d (projectiveDualObj d P) := by
  let U := formationSwapIso d P
  let E := formationHyperbolicObject d P
  let E' := formationHyperbolicObject d (projectiveDualObj d P)
  let l : projectiveDualObj d P ⟶ E := biprod.inl
  let r : P ⟶ E := biprod.inr
  let l' : projectiveDualObj d (projectiveDualObj d P) ⟶ E' := biprod.inl
  let r' : projectiveDualObj d P ⟶ E' := biprod.inr
  let e := eqToHom (projectiveDualObj_dual d P)
  let e' := eqToHom (projectiveDualObj_dual d P).symm
  have hl : l≫U.hom=r' := formationSwapIso_left d P
  have hr : r≫U.hom=e'≫l' := formationSwapIso_right d P
  have ha : projectiveAdjoint d e'=eqToHom (projectiveDualObj_dual d (projectiveDualObj d P)) := by
    rw [projectiveAdjoint_eqToHom_dual]
  have he : e≫e'=𝟙 _ := by rw [eqToHom_trans,eqToHom_refl]
  change projectiveAdjoint d U.hom≫
    (projectiveAdjoint d r≫l+projectiveAdjoint d l≫e≫r)≫U.hom=
    projectiveAdjoint d r'≫l'+projectiveAdjoint d l'≫
      eqToHom (projectiveDualObj_dual d (projectiveDualObj d P))≫r'
  rw [add_comp,comp_add]
  have h₁ : (projectiveAdjoint d U.hom≫projectiveAdjoint d r≫l)≫U.hom=
      projectiveAdjoint d l'≫eqToHom (projectiveDualObj_dual d (projectiveDualObj d P))≫r' := by
    rw [← Category.assoc (projectiveAdjoint d U.hom),← projectiveAdjoint_comp,
      Category.assoc,hl,hr,projectiveAdjoint_comp,ha,Category.assoc]
  have h₂ : (projectiveAdjoint d U.hom≫projectiveAdjoint d l≫e≫r)≫U.hom=
      projectiveAdjoint d r'≫l' := by
    rw [← Category.assoc (projectiveAdjoint d U.hom),← projectiveAdjoint_comp,
      Category.assoc,Category.assoc,hl,hr,← Category.assoc e,he,Category.id_comp]
  simp only [Category.assoc] at h₁ h₂ ⊢
  rw [h₁,h₂,add_comm]

end Novikov.AdditiveAdjoint
