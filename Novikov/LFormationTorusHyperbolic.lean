module

public import Novikov.LFormationTorusHyperbolicCore
public import Novikov.LFormationTorusSplit
public import Novikov.LFormationMorphisms
public import Novikov.LFormationUnitary
public import Novikov.LFormationSum

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  [HasZeroObject (Karoubi C)] (d : AdditiveAdjoint C) (H : ProjectiveHomUniqueHalf (C:=C))

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {P Q : Karoubi C} (U : P≅P) (V : Q≅Q)

abbrev torusBlock := biprod.mapIso U V

omit [HasZeroObject (Karoubi C)] in
set_option backward.isDefEq.respectTransparency false in
theorem torusF_block : torusF (torusBlock U V)=biprod.map (torusF U) (torusF V) := by
  apply biprod.hom_ext
  · change ((biprod.map U.hom V.hom-𝟙 _)≫biprod.fst)=_
    rw [sub_comp,biprod.map_fst,Category.id_comp,biprod.map_fst]
    unfold torusF
    rw [comp_sub,Category.comp_id]
  · change ((biprod.map U.hom V.hom-𝟙 _)≫biprod.snd)=_
    rw [sub_comp,biprod.map_snd,Category.id_comp,biprod.map_snd]
    unfold torusF
    rw [comp_sub,Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
def torusBlockFst : formationChain (torusF (torusBlock U V)) ⟶ formationChain (torusF U) :=
  twoTermChainMap (X:=formationChain (torusF (torusBlock U V))) (Y:=formationChain (torusF U))
    (fun _ h₀ h₁ => formationChain_isZero _ h₀ h₁) (fun _ h₀ h₁ => formationChain_isZero _ h₀ h₁)
    (biprod.fst : P⊞Q ⟶ P) (biprod.fst : P⊞Q ⟶ P) (by
      rw [formationChain_d,formationChain_d]
      change (biprod.fst : P⊞Q ⟶ P)≫torusF U=torusF (torusBlock U V)≫biprod.fst
      rw [torusF_block,biprod.map_fst])

omit [HasZeroObject (Karoubi C)] in
@[simp] theorem torusBlockFst_zero : (torusBlockFst U V).f 0=(biprod.fst : P⊞Q ⟶ P) :=
  twoTermComponentMap_zero (X:=formationChain (torusF (torusBlock U V))) (Y:=formationChain (torusF U)) (biprod.fst : P⊞Q ⟶ P) (biprod.fst : P⊞Q ⟶ P)
omit [HasZeroObject (Karoubi C)] in
@[simp] theorem torusBlockFst_one : (torusBlockFst U V).f 1=(biprod.fst : P⊞Q ⟶ P) :=
  twoTermComponentMap_one (X:=formationChain (torusF (torusBlock U V))) (Y:=formationChain (torusF U)) (biprod.fst : P⊞Q ⟶ P) (biprod.fst : P⊞Q ⟶ P)

set_option backward.isDefEq.respectTransparency false in
def torusBlockSnd : formationChain (torusF (torusBlock U V)) ⟶ formationChain (torusF V) :=
  twoTermChainMap (X:=formationChain (torusF (torusBlock U V))) (Y:=formationChain (torusF V))
    (fun _ h₀ h₁ => formationChain_isZero _ h₀ h₁) (fun _ h₀ h₁ => formationChain_isZero _ h₀ h₁)
    (biprod.snd : P⊞Q ⟶ Q) (biprod.snd : P⊞Q ⟶ Q) (by
      rw [formationChain_d,formationChain_d]
      change (biprod.snd : P⊞Q ⟶ Q)≫torusF V=torusF (torusBlock U V)≫biprod.snd
      rw [torusF_block,biprod.map_snd])

omit [HasZeroObject (Karoubi C)] in
@[simp] theorem torusBlockSnd_zero : (torusBlockSnd U V).f 0=(biprod.snd : P⊞Q ⟶ Q) :=
  twoTermComponentMap_zero (X:=formationChain (torusF (torusBlock U V))) (Y:=formationChain (torusF V)) (biprod.snd : P⊞Q ⟶ Q) (biprod.snd : P⊞Q ⟶ Q)
omit [HasZeroObject (Karoubi C)] in
@[simp] theorem torusBlockSnd_one : (torusBlockSnd U V).f 1=(biprod.snd : P⊞Q ⟶ Q) :=
  twoTermComponentMap_one (X:=formationChain (torusF (torusBlock U V))) (Y:=formationChain (torusF V)) (biprod.snd : P⊞Q ⟶ Q) (biprod.snd : P⊞Q ⟶ Q)

set_option backward.isDefEq.respectTransparency false in
def torusBlockInl : formationChain (torusF U) ⟶ formationChain (torusF (torusBlock U V)) :=
  twoTermChainMap (X:=formationChain (torusF U)) (Y:=formationChain (torusF (torusBlock U V)))
    (fun _ h₀ h₁ => formationChain_isZero _ h₀ h₁) (fun _ h₀ h₁ => formationChain_isZero _ h₀ h₁)
    (biprod.inl : P ⟶ P⊞Q) (biprod.inl : P ⟶ P⊞Q) (by
      rw [formationChain_d,formationChain_d]
      change (biprod.inl : P ⟶ P⊞Q)≫torusF (torusBlock U V)=torusF U≫biprod.inl
      rw [torusF_block,biprod.inl_map])

omit [HasZeroObject (Karoubi C)] in
@[simp] theorem torusBlockInl_zero : (torusBlockInl U V).f 0=(biprod.inl : P ⟶ P⊞Q) :=
  twoTermComponentMap_zero (X:=formationChain (torusF U)) (Y:=formationChain (torusF (torusBlock U V))) (biprod.inl : P ⟶ P⊞Q) (biprod.inl : P ⟶ P⊞Q)
omit [HasZeroObject (Karoubi C)] in
@[simp] theorem torusBlockInl_one : (torusBlockInl U V).f 1=(biprod.inl : P ⟶ P⊞Q) :=
  twoTermComponentMap_one (X:=formationChain (torusF U)) (Y:=formationChain (torusF (torusBlock U V))) (biprod.inl : P ⟶ P⊞Q) (biprod.inl : P ⟶ P⊞Q)

set_option backward.isDefEq.respectTransparency false in
def torusBlockInr : formationChain (torusF V) ⟶ formationChain (torusF (torusBlock U V)) :=
  twoTermChainMap (X:=formationChain (torusF V)) (Y:=formationChain (torusF (torusBlock U V)))
    (fun _ h₀ h₁ => formationChain_isZero _ h₀ h₁) (fun _ h₀ h₁ => formationChain_isZero _ h₀ h₁)
    (biprod.inr : Q ⟶ P⊞Q) (biprod.inr : Q ⟶ P⊞Q) (by
      rw [formationChain_d,formationChain_d]
      change (biprod.inr : Q ⟶ P⊞Q)≫torusF (torusBlock U V)=torusF V≫biprod.inr
      rw [torusF_block,biprod.inr_map])

omit [HasZeroObject (Karoubi C)] in
@[simp] theorem torusBlockInr_zero : (torusBlockInr U V).f 0=(biprod.inr : Q ⟶ P⊞Q) :=
  twoTermComponentMap_zero (X:=formationChain (torusF V)) (Y:=formationChain (torusF (torusBlock U V))) (biprod.inr : Q ⟶ P⊞Q) (biprod.inr : Q ⟶ P⊞Q)
omit [HasZeroObject (Karoubi C)] in
@[simp] theorem torusBlockInr_one : (torusBlockInr U V).f 1=(biprod.inr : Q ⟶ P⊞Q) :=
  twoTermComponentMap_one (X:=formationChain (torusF V)) (Y:=formationChain (torusF (torusBlock U V))) (biprod.inr : Q ⟶ P⊞Q) (biprod.inr : Q ⟶ P⊞Q)

omit [HasZeroObject (Karoubi C)] in
set_option backward.isDefEq.respectTransparency false in
theorem torusBlockInl_fst : torusBlockInl U V≫torusBlockFst U V=𝟙 _ := by
  apply twoTermChainMap_ext (fun _ h₀ h₁ => formationChain_isZero _ h₀ h₁)
  · change (torusBlockInl U V).f 0≫(torusBlockFst U V).f 0=𝟙 _
    rw [torusBlockInl_zero,torusBlockFst_zero]
    exact biprod.inl_fst
  · change (torusBlockInl U V).f 1≫(torusBlockFst U V).f 1=𝟙 _
    rw [torusBlockInl_one,torusBlockFst_one]
    exact biprod.inl_fst

omit [HasZeroObject (Karoubi C)] in
set_option backward.isDefEq.respectTransparency false in
theorem torusBlockInr_snd : torusBlockInr U V≫torusBlockSnd U V=𝟙 _ := by
  apply twoTermChainMap_ext (fun _ h₀ h₁ => formationChain_isZero _ h₀ h₁)
  · change (torusBlockInr U V).f 0≫(torusBlockSnd U V).f 0=𝟙 _
    rw [torusBlockInr_zero,torusBlockSnd_zero]
    exact biprod.inr_snd
  · change (torusBlockInr U V).f 1≫(torusBlockSnd U V).f 1=𝟙 _
    rw [torusBlockInr_one,torusBlockSnd_one]
    exact biprod.inr_snd

omit [HasZeroObject (Karoubi C)] in
set_option backward.isDefEq.respectTransparency false in
theorem torusBlockInl_snd : torusBlockInl U V≫torusBlockSnd U V=0 := by
  apply twoTermChainMap_ext (fun _ h₀ h₁ => formationChain_isZero _ h₀ h₁)
  · change (torusBlockInl U V).f 0≫(torusBlockSnd U V).f 0=0
    rw [torusBlockInl_zero,torusBlockSnd_zero]
    exact biprod.inl_snd
  · change (torusBlockInl U V).f 1≫(torusBlockSnd U V).f 1=0
    rw [torusBlockInl_one,torusBlockSnd_one]
    exact biprod.inl_snd

omit [HasZeroObject (Karoubi C)] in
set_option backward.isDefEq.respectTransparency false in
theorem torusBlockInr_fst : torusBlockInr U V≫torusBlockFst U V=0 := by
  apply twoTermChainMap_ext (fun _ h₀ h₁ => formationChain_isZero _ h₀ h₁)
  · change (torusBlockInr U V).f 0≫(torusBlockFst U V).f 0=0
    rw [torusBlockInr_zero,torusBlockFst_zero]
    exact biprod.inr_fst
  · change (torusBlockInr U V).f 1≫(torusBlockFst U V).f 1=0
    rw [torusBlockInr_one,torusBlockFst_one]
    exact biprod.inr_fst

omit [HasZeroObject (Karoubi C)] in
set_option backward.isDefEq.respectTransparency false in
theorem torusBlock_total : torusBlockFst U V≫torusBlockInl U V+torusBlockSnd U V≫torusBlockInr U V=𝟙 _ := by
  apply twoTermChainMap_ext (fun _ h₀ h₁ => formationChain_isZero _ h₀ h₁)
  · change (torusBlockFst U V).f 0≫(torusBlockInl U V).f 0+(torusBlockSnd U V).f 0≫(torusBlockInr U V).f 0=𝟙 _
    rw [torusBlockFst_zero,torusBlockInl_zero,torusBlockSnd_zero,torusBlockInr_zero]
    exact biprod.total
  · change (torusBlockFst U V).f 1≫(torusBlockInl U V).f 1+(torusBlockSnd U V).f 1≫(torusBlockInr U V).f 1=𝟙 _
    rw [torusBlockFst_one,torusBlockInl_one,torusBlockSnd_one,torusBlockInr_one]
    exact biprod.total

section IsotropicBlock

variable {E R : Karoubi C} (J₀ : projectiveDualObj d E≅E) (U₀ : E≅E) (A₀ : R≅R) (r : E⟶R)
  (hr : U₀.hom≫r=r≫A₀.hom) (hJ₀ : pairingTranspose d J₀.hom=J₀.hom)
  (hiso : projectiveAdjoint d r≫J₀.hom≫r=0)

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
include hr hiso in
set_option backward.isDefEq.respectTransparency false in
theorem torusB_isotropic : projectiveAdjoint d r≫torusB d J₀ U₀≫r=0 := by
  have h : (U₀.hom+𝟙 E)≫r=r≫(A₀.hom+𝟙 R) := by rw [add_comp,comp_add,Category.id_comp,Category.comp_id,hr]
  calc
    _ = projectiveAdjoint d r≫J₀.hom≫((U₀.hom+𝟙 E)≫r) := by simp only [torusB,Category.assoc]
    _ = (projectiveAdjoint d r≫J₀.hom≫r)≫(A₀.hom+𝟙 R) := by rw [h]; simp only [Category.assoc]
    _ = _ := by rw [hiso,zero_comp]

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
include hr hJ₀ hiso in
set_option backward.isDefEq.respectTransparency false in
theorem torusB_transpose_isotropic : projectiveAdjoint d r≫pairingTranspose d (torusB d J₀ U₀)≫r=0 := by
  have h : projectiveAdjoint d r≫(projectiveAdjoint d U₀.hom+𝟙 _)=(projectiveAdjoint d A₀.hom+𝟙 _)≫projectiveAdjoint d r := by
    rw [comp_add,add_comp,Category.comp_id,Category.id_comp,← projectiveAdjoint_comp,hr,projectiveAdjoint_comp]
  calc
    _ = (projectiveAdjoint d r≫(projectiveAdjoint d U₀.hom+𝟙 _))≫J₀.hom≫r := by rw [torusB_transpose d J₀ U₀ hJ₀]; simp only [Category.assoc]
    _ = (projectiveAdjoint d A₀.hom+𝟙 _)≫(projectiveAdjoint d r≫J₀.hom≫r) := by rw [h]; simp only [Category.assoc]
    _ = _ := by rw [hiso,comp_zero]

end IsotropicBlock

variable (J : projectiveDualObj d (P⊞Q)≅P⊞Q) (hJ : pairingTranspose d J.hom=J.hom)

omit [HasZeroObject (Karoubi C)] in
include hJ in
set_option backward.isDefEq.respectTransparency false in
theorem torusBlockFst_isotropic (hA : projectiveAdjoint d (biprod.fst : P⊞Q ⟶ P)≫J.hom≫biprod.fst=0) :
    pushPairing d (torusBlockFst U V) 1 (formationPairing d (torusF (torusBlock U V)) (torusB d J (torusBlock U V)))=0 := by
  apply twoTermPairing_ext d (fun _ h₀ h₁ => formationChain_isZero _ h₀ h₁)
  · change projectiveAdjoint d ((torusBlockFst U V).f 0)≫formationPairing d _ _ ⟨(0,1),rfl⟩≫(torusBlockFst U V).f 1=0
    rw [torusBlockFst_zero,torusBlockFst_one,formationPairing_zero_one]
    exact torusB_transpose_isotropic d J (torusBlock U V) U biprod.fst (biprod.map_fst _ _) hJ hA
  · change projectiveAdjoint d ((torusBlockFst U V).f 1)≫formationPairing d _ _ ⟨(1,0),rfl⟩≫(torusBlockFst U V).f 0=0
    rw [torusBlockFst_one,torusBlockFst_zero,formationPairing_one_zero]
    exact torusB_isotropic d J (torusBlock U V) U biprod.fst (biprod.map_fst _ _) hA

omit [HasZeroObject (Karoubi C)] in
include hJ in
set_option backward.isDefEq.respectTransparency false in
theorem torusBlockSnd_isotropic (hB : projectiveAdjoint d (biprod.snd : P⊞Q ⟶ Q)≫J.hom≫biprod.snd=0) :
    pushPairing d (torusBlockSnd U V) 1 (formationPairing d (torusF (torusBlock U V)) (torusB d J (torusBlock U V)))=0 := by
  apply twoTermPairing_ext d (fun _ h₀ h₁ => formationChain_isZero _ h₀ h₁)
  · change projectiveAdjoint d ((torusBlockSnd U V).f 0)≫formationPairing d _ _ ⟨(0,1),rfl⟩≫(torusBlockSnd U V).f 1=0
    rw [torusBlockSnd_zero,torusBlockSnd_one,formationPairing_zero_one]
    exact torusB_transpose_isotropic d J (torusBlock U V) V biprod.snd (biprod.map_snd _ _) hJ hB
  · change projectiveAdjoint d ((torusBlockSnd U V).f 1)≫formationPairing d _ _ ⟨(1,0),rfl⟩≫(torusBlockSnd U V).f 0=0
    rw [torusBlockSnd_one,torusBlockSnd_zero,formationPairing_one_zero]
    exact torusB_isotropic d J (torusBlock U V) V biprod.snd (biprod.map_snd _ _) hB

include hJ in
set_option backward.isDefEq.respectTransparency false in
theorem torusBlock_class_zero
    (hU : projectiveAdjoint d (torusBlock U V).hom≫J.hom≫(torusBlock U V).hom=J.hom)
    (hA : projectiveAdjoint d (biprod.fst : P⊞Q ⟶ P)≫J.hom≫biprod.fst=0)
    (hB : projectiveAdjoint d (biprod.snd : P⊞Q ⟶ Q)≫J.hom≫biprod.snd=0) :
    (torusFormation d H J (torusBlock U V) hJ hU).lClass=0 := by
  let F := torusFormation d H J (torusBlock U V) hJ hU
  let p := F.strictComplex
  change symmetricLClass d p.complex=0
  exact hyperbolicOddClass_zero d p.complex p.transpose p.higher_zero
    (torusBlockInl U V) (torusBlockInr U V) (torusBlockFst U V) (torusBlockSnd U V)
    (torusBlockInl_fst U V) (torusBlockInr_snd U V) (torusBlockInl_snd U V) (torusBlockInr_fst U V)
    (torusBlock_total U V) (torusBlockFst_isotropic d U V J hJ hA) (torusBlockSnd_isotropic d U V J hJ hB)
    ⟨0,1,fun i hi => formationChain_isZero _ (by omega) (by omega)⟩

section Hyperbolic

variable (R : Karoubi C)

omit [HasZeroObject (Karoubi C)] in
set_option backward.isDefEq.respectTransparency false in
theorem formationHyperbolicPairing_fst_isotropic :
    projectiveAdjoint d (biprod.fst : formationHyperbolicObject d R ⟶ projectiveDualObj d R)≫
      formationHyperbolicPairing d R≫biprod.fst=0 := by
  simp only [formationHyperbolicPairing,add_comp,Category.assoc,biprod.inr_fst,biprod.inl_fst,comp_zero,add_zero,Category.comp_id]
  rw [← projectiveAdjoint_comp,biprod.inr_fst,projectiveAdjoint_zero]

omit [HasZeroObject (Karoubi C)] in
set_option backward.isDefEq.respectTransparency false in
theorem formationHyperbolicPairing_snd_isotropic :
    projectiveAdjoint d (biprod.snd : formationHyperbolicObject d R ⟶ R)≫
      formationHyperbolicPairing d R≫biprod.snd=0 := by
  simp only [formationHyperbolicPairing,add_comp,Category.assoc,biprod.inl_snd,biprod.inr_snd,comp_zero,zero_add,Category.comp_id]
  rw [← Category.assoc,← projectiveAdjoint_comp,biprod.inl_snd,projectiveAdjoint_zero,zero_comp]

set_option backward.isDefEq.respectTransparency false in
theorem torusHyperbolic_class_zero (J₀ : projectiveDualObj d (formationHyperbolicObject d R)≅formationHyperbolicObject d R)
    (hJ₀ : J₀.hom=formationHyperbolicPairing d R)
    (A : projectiveDualObj d R≅projectiveDualObj d R) (B : R≅R)
    (hs₀ : pairingTranspose d J₀.hom=J₀.hom)
    (hU₀ : projectiveAdjoint d (torusBlock A B).hom≫J₀.hom≫(torusBlock A B).hom=J₀.hom) :
    (torusFormation d H J₀ (torusBlock A B) hs₀ hU₀).lClass=0 := by
  apply torusBlock_class_zero d H A B J₀ hs₀ hU₀
  · rw [hJ₀]
    exact formationHyperbolicPairing_fst_isotropic d R
  · rw [hJ₀]
    exact formationHyperbolicPairing_snd_isotropic d R

end Hyperbolic

end Novikov.AdditiveAdjoint
