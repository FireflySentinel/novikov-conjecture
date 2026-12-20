module

public import Novikov.LFormationTorusSum
public import Novikov.LFormationFree

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C) (P Q : Karoubi C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

abbrev hyperbolicSumLeft : formationHyperbolicObject d (P⊞Q) ⟶ formationHyperbolicObject d P :=
  biprod.map (projectiveAdjoint d (biprod.inl : P ⟶ P⊞Q)) biprod.fst

abbrev hyperbolicSumRight : formationHyperbolicObject d (P⊞Q) ⟶ formationHyperbolicObject d Q :=
  biprod.map (projectiveAdjoint d (biprod.inr : Q ⟶ P⊞Q)) biprod.snd

abbrev hyperbolicSumInl : formationHyperbolicObject d P ⟶ formationHyperbolicObject d (P⊞Q) :=
  biprod.map (projectiveAdjoint d (biprod.fst : P⊞Q ⟶ P)) biprod.inl

abbrev hyperbolicSumInr : formationHyperbolicObject d Q ⟶ formationHyperbolicObject d (P⊞Q) :=
  biprod.map (projectiveAdjoint d (biprod.snd : P⊞Q ⟶ Q)) biprod.inr

set_option backward.isDefEq.respectTransparency false in
def hyperbolicSumIso : formationHyperbolicObject d (P⊞Q) ≅
    formationHyperbolicObject d P⊞formationHyperbolicObject d Q where
  hom := biprod.lift (hyperbolicSumLeft d P Q) (hyperbolicSumRight d P Q)
  inv := biprod.desc (hyperbolicSumInl d P Q) (hyperbolicSumInr d P Q)
  hom_inv_id := by
    rw [biprod.lift_desc]
    apply biprod.hom_ext
    · simp only [add_comp,Category.assoc,biprod.map_fst,biprod.map_fst_assoc,← projectiveAdjoint_comp]
      rw [← comp_add,← projectiveAdjoint_add,biprod.total,projectiveAdjoint_id,Category.comp_id,Category.id_comp]
    · simp only [add_comp,Category.assoc,biprod.map_snd,biprod.map_snd_assoc]
      rw [← comp_add,biprod.total,Category.comp_id,Category.id_comp]
  inv_hom_id := by
    apply biprod.hom_ext'
    · apply biprod.hom_ext
      · simp only [Category.assoc,biprod.inl_desc_assoc,biprod.lift_fst,Category.id_comp]
        apply biprod.hom_ext
        · simp only [Category.assoc,biprod.map_fst,biprod.map_fst_assoc,← projectiveAdjoint_comp,
            biprod.inl_fst,projectiveAdjoint_id,Category.comp_id,Category.id_comp]
        · simp only [Category.assoc,biprod.map_snd,biprod.map_snd_assoc,biprod.inl_fst,Category.comp_id,Category.id_comp]
      · simp only [Category.assoc,biprod.inl_desc_assoc,biprod.lift_snd,Category.id_comp,biprod.inl_snd]
        apply biprod.hom_ext
        · simp only [Category.assoc,biprod.map_fst,biprod.map_fst_assoc,← projectiveAdjoint_comp,
            biprod.inr_fst,projectiveAdjoint_zero,comp_zero,zero_comp]
        · simp only [Category.assoc,biprod.map_snd,biprod.map_snd_assoc,biprod.inl_snd,comp_zero,zero_comp]
    · apply biprod.hom_ext
      · simp only [Category.assoc,biprod.inr_desc_assoc,biprod.lift_fst,Category.id_comp,biprod.inr_fst]
        apply biprod.hom_ext
        · simp only [Category.assoc,biprod.map_fst,biprod.map_fst_assoc,← projectiveAdjoint_comp,
            biprod.inl_snd,projectiveAdjoint_zero,comp_zero,zero_comp]
        · simp only [Category.assoc,biprod.map_snd,biprod.map_snd_assoc,biprod.inr_fst,comp_zero,zero_comp]
      · simp only [Category.assoc,biprod.inr_desc_assoc,biprod.lift_snd,Category.id_comp]
        apply biprod.hom_ext
        · simp only [Category.assoc,biprod.map_fst,biprod.map_fst_assoc,← projectiveAdjoint_comp,
            biprod.inr_snd,projectiveAdjoint_id,Category.comp_id,Category.id_comp]
        · simp only [Category.assoc,biprod.map_snd,biprod.map_snd_assoc,biprod.inr_snd,Category.comp_id,Category.id_comp]

theorem hyperbolicSumIso_fst : (hyperbolicSumIso d P Q).hom≫biprod.fst=hyperbolicSumLeft d P Q :=
  biprod.lift_fst _ _
theorem hyperbolicSumIso_snd : (hyperbolicSumIso d P Q).hom≫biprod.snd=hyperbolicSumRight d P Q :=
  biprod.lift_snd _ _
theorem hyperbolicSumIso_inl : biprod.inl≫(hyperbolicSumIso d P Q).inv=hyperbolicSumInl d P Q :=
  biprod.inl_desc _ _
theorem hyperbolicSumIso_inr : biprod.inr≫(hyperbolicSumIso d P Q).inv=hyperbolicSumInr d P Q :=
  biprod.inr_desc _ _

set_option backward.isDefEq.respectTransparency false in
theorem hyperbolicSum_inl_hom :
    (biprod.inl : projectiveDualObj d (P⊞Q)⟶formationHyperbolicObject d (P⊞Q))≫(hyperbolicSumIso d P Q).hom =
      projectiveAdjoint d (biprod.inl : P⟶P⊞Q)≫biprod.inl≫biprod.inl+
      projectiveAdjoint d (biprod.inr : Q⟶P⊞Q)≫biprod.inl≫biprod.inr := by
  apply biprod.hom_ext <;>
    simp only [Category.assoc,hyperbolicSumIso_fst,hyperbolicSumIso_snd,biprod.inl_map,add_comp,
      biprod.inl_fst,biprod.inr_fst,biprod.inl_snd,biprod.inr_snd,comp_zero,add_zero,zero_add,Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
theorem hyperbolicSum_inr_hom :
    (biprod.inr : P⊞Q⟶formationHyperbolicObject d (P⊞Q))≫(hyperbolicSumIso d P Q).hom =
      (biprod.fst : P⊞Q⟶P)≫biprod.inr≫biprod.inl+
      (biprod.snd : P⊞Q⟶Q)≫biprod.inr≫biprod.inr := by
  apply biprod.hom_ext <;>
    simp only [Category.assoc,hyperbolicSumIso_fst,hyperbolicSumIso_snd,biprod.inr_map,add_comp,
      biprod.inl_fst,biprod.inr_fst,biprod.inl_snd,biprod.inr_snd,comp_zero,add_zero,zero_add,Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
theorem hyperbolicSumIso_inv_dualFst :
    (hyperbolicSumIso d P Q).inv≫(biprod.fst : formationHyperbolicObject d (P⊞Q)⟶projectiveDualObj d (P⊞Q))≫
      (formationDualBiprodIso d P Q).hom =
        biprod.map (biprod.fst : formationHyperbolicObject d P⟶projectiveDualObj d P)
          (biprod.fst : formationHyperbolicObject d Q⟶projectiveDualObj d Q) := by
  apply biprod.hom_ext'
  · rw [← Category.assoc biprod.inl,hyperbolicSumIso_inl]
    apply biprod.hom_ext
    · simp only [Category.assoc,biprod.map_fst_assoc,formationDualBiprodIso,biprod.lift_fst,
        ← projectiveAdjoint_comp,biprod.inl_fst,projectiveAdjoint_id,Category.comp_id,biprod.inl_map_assoc]
    · simp only [Category.assoc,biprod.map_fst_assoc,formationDualBiprodIso,biprod.lift_snd,
        ← projectiveAdjoint_comp,biprod.inr_fst,projectiveAdjoint_zero,comp_zero,biprod.inl_map_assoc,biprod.inl_snd]
  · rw [← Category.assoc biprod.inr,hyperbolicSumIso_inr]
    apply biprod.hom_ext
    · simp only [Category.assoc,biprod.map_fst_assoc,formationDualBiprodIso,biprod.lift_fst,
        ← projectiveAdjoint_comp,biprod.inl_snd,projectiveAdjoint_zero,comp_zero,biprod.inr_map_assoc,biprod.inr_fst]
    · simp only [Category.assoc,biprod.map_fst_assoc,formationDualBiprodIso,biprod.lift_snd,
        ← projectiveAdjoint_comp,biprod.inr_snd,projectiveAdjoint_id,Category.comp_id,biprod.inr_map_assoc]

abbrev hyperbolicPairingLeft (X : Karoubi C) :
    projectiveDualObj d (formationHyperbolicObject d X)⟶formationHyperbolicObject d X :=
  projectiveAdjoint d (biprod.inr : X⟶formationHyperbolicObject d X)≫biprod.inl

theorem hyperbolicPairing_decomp (X : Karoubi C) :
    formationHyperbolicPairing d X=hyperbolicPairingLeft d X+pairingTranspose d (hyperbolicPairingLeft d X) := by
  unfold formationHyperbolicPairing
  rw [pairingTranspose_comp,pairingTranspose_projectiveAdjoint]

set_option backward.isDefEq.respectTransparency false in
theorem hyperbolicSumIso_pairingLeft :
    projectiveAdjoint d (hyperbolicSumIso d P Q).hom≫hyperbolicPairingLeft d (P⊞Q)≫(hyperbolicSumIso d P Q).hom =
      projectiveAdjoint d (biprod.inl : formationHyperbolicObject d P⟶_)≫hyperbolicPairingLeft d P≫biprod.inl+
      projectiveAdjoint d (biprod.inr : formationHyperbolicObject d Q⟶_)≫hyperbolicPairingLeft d Q≫biprod.inr := by
  let e := (hyperbolicSumIso d P Q).hom
  have hx : projectiveAdjoint d e≫hyperbolicPairingLeft d (P⊞Q)≫e=
      projectiveAdjoint d ((biprod.inr : P⊞Q⟶formationHyperbolicObject d (P⊞Q))≫e)≫
        ((biprod.inl : projectiveDualObj d (P⊞Q)⟶formationHyperbolicObject d (P⊞Q))≫e) := by
    rw [projectiveAdjoint_comp]
    simp only [Category.assoc]
  rw [hx]
  dsimp only [e]
  rw [hyperbolicSum_inr_hom,hyperbolicSum_inl_hom]
  rw [projectiveAdjoint_add,add_comp,comp_add,comp_add]
  have h₁ : projectiveAdjoint d (biprod.fst : P⊞Q⟶P)≫projectiveAdjoint d (biprod.inl : P⟶P⊞Q)=𝟙 _ := by
    rw [← projectiveAdjoint_comp,biprod.inl_fst,projectiveAdjoint_id]
  have h₂ : projectiveAdjoint d (biprod.fst : P⊞Q⟶P)≫projectiveAdjoint d (biprod.inr : Q⟶P⊞Q)=0 := by
    rw [← projectiveAdjoint_comp,biprod.inr_fst,projectiveAdjoint_zero]
  have h₃ : projectiveAdjoint d (biprod.snd : P⊞Q⟶Q)≫projectiveAdjoint d (biprod.inl : P⟶P⊞Q)=0 := by
    rw [← projectiveAdjoint_comp,biprod.inl_snd,projectiveAdjoint_zero]
  have h₄ : projectiveAdjoint d (biprod.snd : P⊞Q⟶Q)≫projectiveAdjoint d (biprod.inr : Q⟶P⊞Q)=𝟙 _ := by
    rw [← projectiveAdjoint_comp,biprod.inr_snd,projectiveAdjoint_id]
  simp only [projectiveAdjoint_comp,Category.assoc,← Category.assoc
    (projectiveAdjoint d (biprod.fst : P⊞Q⟶P)),← Category.assoc
    (projectiveAdjoint d (biprod.snd : P⊞Q⟶Q)),h₁,h₂,h₃,h₄,
    Category.id_comp,zero_comp,comp_zero,zero_add,add_zero]

set_option backward.isDefEq.respectTransparency false in
theorem hyperbolicSumIso_pairing :
    projectiveAdjoint d (hyperbolicSumIso d P Q).hom≫formationHyperbolicPairing d (P⊞Q)≫(hyperbolicSumIso d P Q).hom =
      projectiveAdjoint d (biprod.inl : formationHyperbolicObject d P⟶_)≫formationHyperbolicPairing d P≫biprod.inl+
      projectiveAdjoint d (biprod.inr : formationHyperbolicObject d Q⟶_)≫formationHyperbolicPairing d Q≫biprod.inr := by
  have h := hyperbolicSumIso_pairingLeft d P Q
  have hpush {X Y : Karoubi C} (a : projectiveDualObj d X⟶X) (e : X⟶Y) :
      pairingTranspose d (projectiveAdjoint d e≫a≫e)=projectiveAdjoint d e≫pairingTranspose d a≫e := by
    rw [pairingTranspose_adjoint_comp,pairingTranspose_comp]
    simp only [Category.assoc]
  have ht := congrArg (pairingTranspose d) h
  rw [pairingTranspose_add,hpush,hpush,hpush] at ht
  rw [hyperbolicPairing_decomp,hyperbolicPairing_decomp,hyperbolicPairing_decomp]
  simp only [add_comp,comp_add,Category.assoc] at h ht ⊢
  rw [h,ht]
  abel_nf

abbrev hyperbolicSumPairing :
    projectiveDualObj d (formationHyperbolicObject d P⊞formationHyperbolicObject d Q) ⟶
    formationHyperbolicObject d P⊞formationHyperbolicObject d Q :=
  projectiveAdjoint d (biprod.inl : formationHyperbolicObject d P⟶_)≫formationHyperbolicPairing d P≫biprod.inl+
    projectiveAdjoint d (biprod.inr : formationHyperbolicObject d Q⟶_)≫formationHyperbolicPairing d Q≫biprod.inr

set_option backward.isDefEq.respectTransparency false in
theorem hyperbolicSum_conjugate_isometry
    (W : formationHyperbolicObject d P⊞formationHyperbolicObject d Q≅
      formationHyperbolicObject d P⊞formationHyperbolicObject d Q)
    (hW : projectiveAdjoint d W.hom≫hyperbolicSumPairing d P Q≫W.hom=hyperbolicSumPairing d P Q) :
    IsFormationIsometry d (hyperbolicSumIso d P Q≪≫W≪≫(hyperbolicSumIso d P Q).symm) := by
  let e := hyperbolicSumIso d P Q
  let J := formationHyperbolicPairing d (P⊞Q)
  have h : projectiveAdjoint d e.inv≫projectiveAdjoint d e.hom=𝟙 _ := by
    rw [← projectiveAdjoint_comp,Iso.hom_inv_id,projectiveAdjoint_id]
  change projectiveAdjoint d (e.hom≫W.hom≫e.inv)≫J≫e.hom≫W.hom≫e.inv=J
  rw [projectiveAdjoint_comp,projectiveAdjoint_comp]
  calc
    _ = projectiveAdjoint d e.inv≫(projectiveAdjoint d W.hom≫
      (projectiveAdjoint d e.hom≫J≫e.hom)≫W.hom)≫e.inv := by simp only [Category.assoc]
    _ = projectiveAdjoint d e.inv≫hyperbolicSumPairing d P Q≫e.inv := by
      rw [hyperbolicSumIso_pairing,hW]
    _ = _ := by
      have he : projectiveAdjoint d e.hom≫J≫e.hom=hyperbolicSumPairing d P Q := hyperbolicSumIso_pairing d P Q
      rw [← he]
      calc
        _ = (projectiveAdjoint d e.inv≫projectiveAdjoint d e.hom)≫J≫(e.hom≫e.inv) := by simp only [Category.assoc]
        _ = _ := by rw [h,Iso.hom_inv_id,Category.id_comp,Category.comp_id]

variable (U : formationHyperbolicObject d P≅formationHyperbolicObject d P)
  (V : formationHyperbolicObject d Q≅formationHyperbolicObject d Q)

abbrev hyperbolicUnitarySum := hyperbolicSumIso d P Q≪≫biprod.mapIso U V≪≫(hyperbolicSumIso d P Q).symm

set_option backward.isDefEq.respectTransparency false in
theorem hyperbolicSum_block_isometry (hU : IsFormationIsometry d U) (hV : IsFormationIsometry d V) :
    projectiveAdjoint d (biprod.mapIso U V).hom≫hyperbolicSumPairing d P Q≫(biprod.mapIso U V).hom=
      hyperbolicSumPairing d P Q := by
  let e := biprod.mapIso U V
  let l : formationHyperbolicObject d P⟶formationHyperbolicObject d P⊞formationHyperbolicObject d Q := biprod.inl
  let r : formationHyperbolicObject d Q⟶formationHyperbolicObject d P⊞formationHyperbolicObject d Q := biprod.inr
  have hl : l≫e.hom=U.hom≫l := biprod.inl_map _ _
  have hr : r≫e.hom=V.hom≫r := biprod.inr_map _ _
  change projectiveAdjoint d U.hom≫formationHyperbolicPairing d P≫U.hom=_ at hU
  change projectiveAdjoint d V.hom≫formationHyperbolicPairing d Q≫V.hom=_ at hV
  have h₁ : projectiveAdjoint d e.hom≫projectiveAdjoint d l≫formationHyperbolicPairing d P≫l≫e.hom=
      projectiveAdjoint d l≫formationHyperbolicPairing d P≫l := by
    rw [← Category.assoc (projectiveAdjoint d e.hom),← projectiveAdjoint_comp,hl,projectiveAdjoint_comp]
    simpa only [Category.assoc] using congrArg (fun x => projectiveAdjoint d l≫x≫l) hU
  have h₂ : projectiveAdjoint d e.hom≫projectiveAdjoint d r≫formationHyperbolicPairing d Q≫r≫e.hom=
      projectiveAdjoint d r≫formationHyperbolicPairing d Q≫r := by
    rw [← Category.assoc (projectiveAdjoint d e.hom),← projectiveAdjoint_comp,hr,projectiveAdjoint_comp]
    simpa only [Category.assoc] using congrArg (fun x => projectiveAdjoint d r≫x≫r) hV
  change projectiveAdjoint d e.hom≫(projectiveAdjoint d l≫_≫l+projectiveAdjoint d r≫_≫r)≫e.hom=_
  simpa only [add_comp,comp_add,Category.assoc] using congrArg₂ (·+·) h₁ h₂

theorem hyperbolicUnitarySum_isometry (hU : IsFormationIsometry d U) (hV : IsFormationIsometry d V) :
    IsFormationIsometry d (hyperbolicUnitarySum d P Q U V) :=
  hyperbolicSum_conjugate_isometry d P Q _ (hyperbolicSum_block_isometry d P Q U V hU hV)

set_option backward.isDefEq.respectTransparency false in
theorem hyperbolicUnitarySum_f :
    formationUnitaryF d (P⊞Q) (hyperbolicUnitarySum d P Q U V)≫(formationDualBiprodIso d P Q).hom=
      biprod.map (formationUnitaryF d P U) (formationUnitaryF d Q V) := by
  simp only [formationUnitaryF,formationUnitaryRow,hyperbolicUnitarySum,Iso.trans_hom,Iso.symm_hom,biprod.mapIso_hom,Category.assoc]
  rw [hyperbolicSumIso_inv_dualFst,← Category.assoc biprod.inr (hyperbolicSumIso d P Q).hom,hyperbolicSum_inr_hom]
  apply biprod.hom_ext
  · simp only [add_comp,Category.assoc,biprod.inl_map_assoc,biprod.inr_map_assoc,biprod.map_fst,
      biprod.inl_fst_assoc,biprod.inr_fst_assoc,zero_comp,comp_zero,add_zero]
  · simp only [add_comp,Category.assoc,biprod.inl_map_assoc,biprod.inr_map_assoc,biprod.map_snd,
      biprod.inl_snd_assoc,biprod.inr_snd_assoc,zero_comp,comp_zero,zero_add]

set_option backward.isDefEq.respectTransparency false in
theorem hyperbolicUnitarySum_b :
    formationUnitaryB d (P⊞Q) (hyperbolicUnitarySum d P Q U V)≫(formationDualBiprodIso d P Q).hom=
      (formationDualBiprodIso d P Q).hom≫biprod.map (formationUnitaryB d P U) (formationUnitaryB d Q V) := by
  simp only [formationUnitaryB,formationUnitaryRow,hyperbolicUnitarySum,Iso.trans_hom,Iso.symm_hom,biprod.mapIso_hom,Category.assoc]
  rw [hyperbolicSumIso_inv_dualFst,← Category.assoc biprod.inl (hyperbolicSumIso d P Q).hom,hyperbolicSum_inl_hom]
  apply biprod.hom_ext
  · simp only [add_comp,Category.assoc,biprod.inl_map_assoc,biprod.inr_map_assoc,biprod.map_fst,
      biprod.inl_fst_assoc,biprod.inr_fst_assoc,zero_comp,comp_zero,add_zero,formationDualBiprodIso,biprod.lift_fst_assoc]
  · simp only [add_comp,Category.assoc,biprod.inl_map_assoc,biprod.inr_map_assoc,biprod.map_snd,
      biprod.inl_snd_assoc,biprod.inr_snd_assoc,zero_comp,comp_zero,zero_add,formationDualBiprodIso,biprod.lift_snd_assoc]

namespace SplitFormation

set_option backward.isDefEq.respectTransparency false in
theorem ofUnitary_sum_class (hU : IsFormationIsometry d U) (hV : IsFormationIsometry d V) :
    (ofUnitary (hyperbolicUnitarySum d P Q U V) (hyperbolicUnitarySum_isometry d P Q U V hU hV)).lClass=
      (ofUnitary U hU).lClass+(ofUnitary V hV).lClass := by
  let a := ofUnitary U hU
  let b := ofUnitary V hV
  let c₀ := ofUnitary (hyperbolicUnitarySum d P Q U V) (hyperbolicUnitarySum_isometry d P Q U V hU hV)
  obtain ⟨c,hf,hb,hc⟩ := exists_sum_rows a b
  let e := formationDualBiprodIso d P Q
  have hfc : (c₀.changeBasis (Iso.refl _) e).differential=c.differential := by
    change 𝟙 _≫formationUnitaryF d (P⊞Q) (hyperbolicUnitarySum d P Q U V)≫e.hom=_
    rw [Category.id_comp,hyperbolicUnitarySum_f]
    exact hf.symm
  have hbc : (c₀.changeBasis (Iso.refl _) e).pairing=c.pairing := by
    change projectiveAdjoint d (𝟙 _)≫formationUnitaryB d (P⊞Q) (hyperbolicUnitarySum d P Q U V)≫e.hom=_
    rw [projectiveAdjoint_id,Category.id_comp,hyperbolicUnitarySum_b]
    exact hb.symm
  exact (c₀.changeBasis_class (Iso.refl _) e).trans ((class_congr _ _ hfc hbc).trans hc)

end SplitFormation

end Novikov.AdditiveAdjoint
