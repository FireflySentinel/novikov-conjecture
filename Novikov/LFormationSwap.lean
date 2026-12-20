module

public import Novikov.LFormationMorphisms

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex.homotopyCofiber

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

def formationSwappedPairing {P Q : Karoubi C} (f : P ⟶ Q) :
    projectiveDualObj d (projectiveDualObj d P) ⟶ Q :=
  eqToHom (projectiveDualObj_dual d P) ≫ f

def formationSwapIso (P : Karoubi C) :
    (projectiveDualObj d P ⊞ P) ≅ (projectiveDualObj d (projectiveDualObj d P) ⊞ projectiveDualObj d P) :=
  biprod.braiding _ _ ≪≫ biprod.mapIso (eqToIso (projectiveDualObj_dual d P)).symm (Iso.refl _)

set_option backward.isDefEq.respectTransparency false in
theorem formationSwapIso_projection {P Q : Karoubi C} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q) :
    (formationSwapIso d P).hom ≫ formationProjection d b (formationSwappedPairing d f)=
      formationProjection d f b := by
  let e := eqToHom (projectiveDualObj_dual d P).symm
  let g := eqToHom (projectiveDualObj_dual d P) ≫ f
  change ((biprod.braiding (projectiveDualObj d P) P).hom ≫
    biprod.map e (𝟙 (projectiveDualObj d P))) ≫ biprod.desc g b = biprod.desc b f
  rw [Category.assoc]
  rw [← biprod.braiding'_eq_braiding]
  apply biprod.hom_ext'
  · simp only [biprod.braiding', biprod.inl_desc_assoc,
      biprod.inr_map_assoc, Category.id_comp, biprod.inr_desc, biprod.inl_desc]
  · simp only [biprod.braiding', biprod.inr_desc_assoc,
      biprod.inl_map_assoc, biprod.inl_desc, biprod.inr_desc, e, g,
      ← Category.assoc (eqToHom (projectiveDualObj_dual d P).symm), eqToHom_trans,
      eqToHom_refl, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
theorem formationSwapIso_inclusion {P Q : Karoubi C} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q) :
    formationInclusion d f b ≫ (formationSwapIso d P).hom =
      formationInclusion d b (formationSwappedPairing d f) := by
  have h : pairingTranspose d (formationSwappedPairing d f)=projectiveAdjoint d f := by
    change pairingTranspose d (eqToHom (projectiveDualObj_dual d P)≫f) = _
    rw [← pairingTranspose_projectiveAdjoint, pairingTranspose_transpose]
  have h' : pairingTranspose d b ≫ eqToHom (projectiveDualObj_dual d P).symm =
      projectiveAdjoint d b := by
    rw [← projectiveAdjoint_doubleDual_eq_transpose, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  unfold formationSwapIso formationInclusion
  apply biprod.hom_ext
  · simp [h']
  · simp [h]

set_option backward.isDefEq.respectTransparency false in
theorem formationSwapSplit {P Q : Karoubi C} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q)
    (s : Q ⟶ (projectiveDualObj d P ⊞ P)) (k : (projectiveDualObj d P ⊞ P) ⟶ projectiveDualObj d Q)
    (hs : s≫formationProjection d f b=𝟙 _) (hk : formationInclusion d f b≫k=𝟙 _)
    (hi : formationInclusion d f b≫formationProjection d f b=0)
    (hsk : formationProjection d f b≫s+k≫formationInclusion d f b=𝟙 _) :
    let F := formationProjection d b (formationSwappedPairing d f)
    let I := formationInclusion d b (formationSwappedPairing d f)
    ∃ (s' : Q ⟶ (projectiveDualObj d (projectiveDualObj d P) ⊞ projectiveDualObj d P))
      (k' : (projectiveDualObj d (projectiveDualObj d P) ⊞ projectiveDualObj d P) ⟶ projectiveDualObj d Q),
      s'≫F=𝟙 _ ∧ I≫k'=𝟙 _ ∧ I≫F=0 ∧ F≫s'+k'≫I=𝟙 _ := by
  dsimp only
  let E := formationSwapIso d P
  let F := formationProjection d b (formationSwappedPairing d f)
  let I := formationInclusion d b (formationSwappedPairing d f)
  let F₀ := formationProjection d f b
  let I₀ := formationInclusion d f b
  have hF : E.hom≫F=F₀ := formationSwapIso_projection d f b
  have hI : I₀≫E.hom=I := formationSwapIso_inclusion d f b
  have hF' : F=E.inv≫F₀ := by rw [← hF,Iso.inv_hom_id_assoc]
  refine ⟨s≫E.hom,E.inv≫k,?_,?_,?_,?_⟩
  · change (s≫E.hom)≫F=𝟙 _
    rw [Category.assoc,hF,hs]
  · change I≫E.inv≫k=𝟙 _
    rw [← hI,Category.assoc,Iso.hom_inv_id_assoc,hk]
  · change I≫F=0
    rw [← hI,Category.assoc,hF,hi]
  · change F≫(s≫E.hom)+(E.inv≫k)≫I=𝟙 _
    rw [hF',← hI]
    have h := congrArg (fun u => E.inv≫u≫E.hom) hsk
    simpa only [Category.assoc,Category.id_comp,Iso.inv_hom_id,comp_add,add_comp] using h

end Novikov.AdditiveAdjoint
