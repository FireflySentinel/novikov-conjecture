module

public import Novikov.FormationPairShear
public import Novikov.LFormationFree

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

set_option backward.isDefEq.respectTransparency false in
@[reassoc] theorem dualBiprod_adjoint_fst (P Q : Karoubi C) :
    projectiveAdjoint d (biprod.fst : P⊞Q⟶P)≫(formationDualBiprodIso d P Q).hom=biprod.inl := by
  have hl : (formationDualBiprodIso d P Q).hom≫biprod.fst=
      projectiveAdjoint d (biprod.inl : P⟶P⊞Q) := biprod.lift_fst _ _
  have hr : (formationDualBiprodIso d P Q).hom≫biprod.snd=
      projectiveAdjoint d (biprod.inr : Q⟶P⊞Q) := biprod.lift_snd _ _
  apply biprod.hom_ext
  · rw [Category.assoc,hl,← projectiveAdjoint_comp,biprod.inl_fst,projectiveAdjoint_id,biprod.inl_fst]
  · rw [Category.assoc,hr,← projectiveAdjoint_comp,biprod.inr_fst,projectiveAdjoint_zero,biprod.inl_snd]

set_option backward.isDefEq.respectTransparency false in
@[reassoc] theorem dualBiprod_adjoint_snd (P Q : Karoubi C) :
    projectiveAdjoint d (biprod.snd : P⊞Q⟶Q)≫(formationDualBiprodIso d P Q).hom=biprod.inr := by
  have hl : (formationDualBiprodIso d P Q).hom≫biprod.fst=
      projectiveAdjoint d (biprod.inl : P⟶P⊞Q) := biprod.lift_fst _ _
  have hr : (formationDualBiprodIso d P Q).hom≫biprod.snd=
      projectiveAdjoint d (biprod.inr : Q⟶P⊞Q) := biprod.lift_snd _ _
  apply biprod.hom_ext
  · rw [Category.assoc,hl,← projectiveAdjoint_comp,biprod.inl_snd,projectiveAdjoint_zero,biprod.inr_fst]
  · rw [Category.assoc,hr,← projectiveAdjoint_comp,biprod.inr_snd,projectiveAdjoint_id,biprod.inr_snd]

set_option backward.isDefEq.respectTransparency false in
theorem SplitFormation.zeroBalanced_differential (P : Karoubi C) :
    (SplitFormation.zeroBalanced d P).differential=0 := by
  change eqToHom (projectiveDualObj_dual d P).symm≫0≫𝟙 _=0
  rw [zero_comp,comp_zero]

set_option backward.isDefEq.respectTransparency false in
theorem SplitFormation.zeroBalanced_pairing (P : Karoubi C) :
    (SplitFormation.zeroBalanced d P).pairing=𝟙 _ := by
  change projectiveAdjoint d (eqToHom (projectiveDualObj_dual d P))≫
    (eqToHom (projectiveDualObj_dual d (projectiveDualObj d P))≫𝟙 _)≫𝟙 _=𝟙 _
  rw [projectiveAdjoint_eqToHom_dual,Category.comp_id,Category.comp_id,eqToHom_trans,eqToHom_refl]

variable (p : SymmetricPoincarePair d 2)
local notation "P" => p.boundaryChain.X 1
local notation "Q" => p.boundaryChain.X 0
local notation "D₁" => p.chain.X 1
local notation "D₂" => p.chain.X 2
local notation "E" => projectiveDualObj d D₁⊞D₂
local notation "F" => projectiveDualObj d D₂⊞D₁
local notation "A" => P⊞E
local notation "B" => Q⊞F

def formationPairZeroIso : projectiveDualObj d E≅F :=
  formationDualBiprodIso d (projectiveDualObj d D₁) D₂≪≫
    biprod.mapIso (eqToIso (projectiveDualObj_dual d D₁)) (Iso.refl _)≪≫biprod.braiding D₁ (projectiveDualObj d D₂)

def formationPairZero : SplitFormation d E F :=
  (SplitFormation.zeroBalanced d E).changeBasis (Iso.refl _) (formationPairZeroIso d p)

set_option backward.isDefEq.respectTransparency false in
theorem formationPairZero_f : (formationPairZero d p).differential=0 := by
  change 𝟙 E≫(SplitFormation.zeroBalanced d E).differential≫(formationPairZeroIso d p).hom=0
  rw [SplitFormation.zeroBalanced_differential,zero_comp,comp_zero]

set_option backward.isDefEq.respectTransparency false in
theorem formationPairZero_b : (formationPairZero d p).pairing=(formationPairZeroIso d p).hom := by
  change projectiveAdjoint d (𝟙 E)≫(SplitFormation.zeroBalanced d E).pairing≫(formationPairZeroIso d p).hom=_
  rw [projectiveAdjoint_id,SplitFormation.zeroBalanced_pairing,Category.id_comp,Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
@[reassoc] theorem formationPairZeroIso_left : eqToHom (projectiveDualObj_dual d D₁).symm≫
    projectiveAdjoint d (biprod.fst : E⟶projectiveDualObj d D₁)≫(formationPairZeroIso d p).hom=biprod.inr := by
  change eqToHom (projectiveDualObj_dual d D₁).symm≫projectiveAdjoint d (biprod.fst : E⟶projectiveDualObj d D₁)≫
    (formationDualBiprodIso d (projectiveDualObj d D₁) D₂).hom≫
    biprod.map (eqToHom (projectiveDualObj_dual d D₁)) (𝟙 (projectiveDualObj d D₂))≫
    (biprod.braiding D₁ (projectiveDualObj d D₂)).hom=_
  rw [dualBiprod_adjoint_fst_assoc,biprod.inl_map_assoc]
  rw [←Category.assoc (eqToHom (projectiveDualObj_dual d D₁).symm),eqToHom_trans,eqToHom_refl,Category.id_comp]
  rw [← biprod.braiding'_eq_braiding]
  exact biprod.inl_desc _ _

set_option backward.isDefEq.respectTransparency false in
@[reassoc] theorem formationPairZeroIso_right :
    projectiveAdjoint d (biprod.snd : E⟶D₂)≫(formationPairZeroIso d p).hom=biprod.inl := by
  change projectiveAdjoint d (biprod.snd : E⟶D₂)≫
    (formationDualBiprodIso d (projectiveDualObj d D₁) D₂).hom≫
    biprod.map (eqToHom (projectiveDualObj_dual d D₁)) (𝟙 (projectiveDualObj d D₂))≫
    (biprod.braiding D₁ (projectiveDualObj d D₂)).hom=_
  rw [dualBiprod_adjoint_snd_assoc,biprod.inr_map_assoc,Category.id_comp]
  rw [← biprod.braiding'_eq_braiding]
  exact biprod.inr_desc _ _

def formationPairAddedDifferential : A⟶B := biprod.map (p.boundaryChain.d 1 0) 0

def formationPairAddedPairing : projectiveDualObj d A⟶B :=
  (formationDualBiprodIso d P E).hom≫biprod.map (formationPairBoundaryRow d p) (formationPairZeroIso d p).hom

set_option backward.isDefEq.respectTransparency false in
@[reassoc] theorem formationPairAddedPairing_P : projectiveAdjoint d (formationPairProjectionP d p)≫formationPairAddedPairing d p=
    formationPairBoundaryRow d p≫biprod.inl := by
  unfold formationPairAddedPairing
  rw [← Category.assoc,dualBiprod_adjoint_fst,biprod.inl_map]

set_option backward.isDefEq.respectTransparency false in
@[reassoc] theorem formationPairAddedPairing_U : eqToHom (projectiveDualObj_dual d D₁).symm≫
    projectiveAdjoint d (formationPairProjectionU d p)≫formationPairAddedPairing d p=biprod.inr≫biprod.inr := by
  unfold formationPairAddedPairing formationPairProjectionU
  simp only [projectiveAdjoint_comp,Category.assoc,dualBiprod_adjoint_snd_assoc,biprod.inr_map,
    formationPairZeroIso_left_assoc]

set_option backward.isDefEq.respectTransparency false in
@[reassoc] theorem formationPairAddedPairing_V : projectiveAdjoint d (formationPairProjectionV d p)≫formationPairAddedPairing d p=
    biprod.inl≫biprod.inr := by
  unfold formationPairAddedPairing formationPairProjectionV
  simp only [projectiveAdjoint_comp,Category.assoc,dualBiprod_adjoint_snd_assoc,biprod.inr_map,
    formationPairZeroIso_right_assoc]

end Novikov.AdditiveAdjoint
