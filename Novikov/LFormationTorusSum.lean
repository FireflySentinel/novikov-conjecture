module

public import Novikov.LFormationTorusClass

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {P Q : Karoubi C} (J : projectiveDualObj d P≅P) (K : projectiveDualObj d Q≅Q)

def torusSumPairing : projectiveDualObj d (P⊞Q)≅P⊞Q :=
  formationDualBiprodIso d P Q ≪≫ biprod.mapIso J K

set_option backward.isDefEq.respectTransparency false in
theorem torusSumPairing_hom :
    (torusSumPairing d J K).hom=
      projectiveAdjoint d (biprod.inl : P⟶P⊞Q)≫J.hom≫biprod.inl+
      projectiveAdjoint d (biprod.inr : Q⟶P⊞Q)≫K.hom≫biprod.inr := by
  apply biprod.hom_ext
  · change (biprod.lift (projectiveAdjoint d (biprod.inl : P⟶P⊞Q))
      (projectiveAdjoint d (biprod.inr : Q⟶P⊞Q))≫biprod.map J.hom K.hom)≫(biprod.fst : P⊞Q⟶P)=_
    simp only [Category.assoc,biprod.map_fst,biprod.lift_fst_assoc,add_comp,
      biprod.inl_fst,biprod.inr_fst,comp_zero,add_zero,Category.comp_id]
  · change (biprod.lift (projectiveAdjoint d (biprod.inl : P⟶P⊞Q))
      (projectiveAdjoint d (biprod.inr : Q⟶P⊞Q))≫biprod.map J.hom K.hom)≫(biprod.snd : P⊞Q⟶Q)=_
    simp only [Category.assoc,biprod.map_snd,biprod.lift_snd_assoc,add_comp,
      biprod.inr_snd,biprod.inl_snd,comp_zero,zero_add,Category.comp_id]

theorem torusSumPairing_symmetric (hJ : pairingTranspose d J.hom=J.hom)
    (hK : pairingTranspose d K.hom=K.hom) :
    pairingTranspose d (torusSumPairing d J K).hom=(torusSumPairing d J K).hom := by
  rw [torusSumPairing_hom,pairingTranspose_add,pairingTranspose_adjoint_comp,pairingTranspose_adjoint_comp,
    pairingTranspose_comp,pairingTranspose_comp,hJ,hK,Category.assoc,Category.assoc]

variable (U : P≅P) (V : Q≅Q)
  (hU : projectiveAdjoint d U.hom≫J.hom≫U.hom=J.hom)
  (hV : projectiveAdjoint d V.hom≫K.hom≫V.hom=K.hom)

set_option backward.isDefEq.respectTransparency false in
include hU hV in
theorem torusSumPairing_unitary :
    projectiveAdjoint d (biprod.mapIso U V).hom≫(torusSumPairing d J K).hom≫(biprod.mapIso U V).hom=
      (torusSumPairing d J K).hom := by
  let e := biprod.mapIso U V
  let l : P⟶P⊞Q := biprod.inl
  let r : Q⟶P⊞Q := biprod.inr
  have hl : l≫e.hom=U.hom≫l := biprod.inl_map _ _
  have hr : r≫e.hom=V.hom≫r := biprod.inr_map _ _
  have h₁ : projectiveAdjoint d e.hom≫projectiveAdjoint d l≫J.hom≫l≫e.hom=
      projectiveAdjoint d l≫J.hom≫l := by
    rw [← Category.assoc (projectiveAdjoint d e.hom),← projectiveAdjoint_comp,hl,projectiveAdjoint_comp]
    simpa only [Category.assoc] using congrArg (fun x => projectiveAdjoint d l≫x≫l) hU
  have h₂ : projectiveAdjoint d e.hom≫projectiveAdjoint d r≫K.hom≫r≫e.hom=
      projectiveAdjoint d r≫K.hom≫r := by
    rw [← Category.assoc (projectiveAdjoint d e.hom),← projectiveAdjoint_comp,hr,projectiveAdjoint_comp]
    simpa only [Category.assoc] using congrArg (fun x => projectiveAdjoint d r≫x≫r) hV
  rw [torusSumPairing_hom]
  simp only [add_comp,comp_add,Category.assoc]
  exact congrArg₂ (·+·) h₁ h₂

set_option backward.isDefEq.respectTransparency false in
theorem torusSum_f :
    torusF (biprod.mapIso U V)=biprod.map (torusF U) (torusF V) := by
  change biprod.map U.hom V.hom-𝟙 (P⊞Q)=biprod.map (U.hom-𝟙 P) (V.hom-𝟙 Q)
  apply biprod.hom_ext
  · simp only [sub_comp,biprod.map_fst,Category.id_comp,comp_sub,Category.comp_id]
  · simp only [sub_comp,biprod.map_snd,Category.id_comp,comp_sub,Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
theorem torusSum_b :
    torusB d (torusSumPairing d J K) (biprod.mapIso U V)=
      (formationDualBiprodIso d P Q).hom≫biprod.map (torusB d J U) (torusB d K V) := by
  change ((formationDualBiprodIso d P Q).hom≫biprod.map J.hom K.hom)≫
      (biprod.map U.hom V.hom+𝟙 _)=
    (formationDualBiprodIso d P Q).hom≫biprod.map (J.hom≫(U.hom+𝟙 P)) (K.hom≫(V.hom+𝟙 Q))
  apply biprod.hom_ext
  · simp only [Category.assoc,add_comp,biprod.map_fst,biprod.map_fst_assoc,comp_add,Category.comp_id]
  · simp only [Category.assoc,add_comp,biprod.map_snd,biprod.map_snd_assoc,comp_add,Category.comp_id]

theorem torusSum_class (H : ProjectiveHomUniqueHalf (C:=C))
    (hJ : pairingTranspose d J.hom=J.hom) (hK : pairingTranspose d K.hom=K.hom) :
    (torusFormation d H (torusSumPairing d J K) (biprod.mapIso U V)
      (torusSumPairing_symmetric d J K hJ hK) (torusSumPairing_unitary d J K U V hU hV)).lClass=
        (torusFormation d H J U hJ hU).lClass+(torusFormation d H K V hK hV).lClass := by
  let a := torusFormation d H J U hJ hU
  let b := torusFormation d H K V hK hV
  let c₀ := torusFormation d H (torusSumPairing d J K) (biprod.mapIso U V)
    (torusSumPairing_symmetric d J K hJ hK) (torusSumPairing_unitary d J K U V hU hV)
  obtain ⟨c,hf,hb,hc⟩ := SplitFormation.exists_sum_rows a b
  have hfc : c₀.differential=c.differential := (torusSum_f U V).trans hf.symm
  have hbc : c₀.pairing=c.pairing := (torusSum_b d J K U V).trans hb.symm
  exact (SplitFormation.class_congr c₀ c hfc hbc).trans hc

end Novikov.AdditiveAdjoint
