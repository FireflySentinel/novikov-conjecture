module

public import Novikov.LFormationTorusCayley
public import Novikov.LFormationUnitaryProduct

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov

open Banach ProjectiveLFunctor AdditiveAdjoint AdditiveAdjoint.SplitFormation

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

section Algebra

variable {R : Type} [Ring R] [Algebra ℂ R] [StarRing R] [StarModule ℂ R]
  (P : Karoubi (RingFree R))

local notation "d" => ringAdjoint R
local notation "E" => formationHyperbolicObject d P
local notation "D" => projectiveDualObj d P
local notation "J" => formationHyperbolicPairing d P

omit [Algebra ℂ R] [StarRing R] [StarModule ℂ R] in
def formationNegativeIso : P≅P where
  hom := -(𝟙 P)
  inv := -(𝟙 P)
  hom_inv_id := by rw [neg_comp,comp_neg,neg_neg,Category.id_comp]
  inv_hom_id := by rw [neg_comp,comp_neg,neg_neg,Category.id_comp]

omit [Algebra ℂ R] [StarModule ℂ R] in
def formationSignIso : E≅E :=
  biprod.mapIso (Iso.refl D) (formationNegativeIso P)

omit [Algebra ℂ R] [StarModule ℂ R] in
theorem formationSignIso_pairing :
    projectiveAdjoint d (formationSignIso P).hom≫J≫(formationSignIso P).hom= -J := by
  let u := (formationSignIso P).hom
  let l : D⟶E := biprod.inl
  let r : P⟶E := biprod.inr
  have hl : l≫u=l := by
    change l≫biprod.map (𝟙 D) (-𝟙 P)=l
    rw [biprod.inl_map,Category.id_comp]
  have hr : r≫u= -r := by
    change r≫biprod.map (𝟙 D) (-𝟙 P)= -r
    rw [biprod.inr_map,neg_comp,Category.id_comp]
  have hn : projectiveAdjoint d (-r)=-projectiveAdjoint d r :=
    (projectiveAdjointHom d P E).map_neg r
  have h₁ : projectiveAdjoint d u≫(projectiveAdjoint d r≫l)≫u= -(projectiveAdjoint d r≫l) := by
    calc
      _ = projectiveAdjoint d (r≫u)≫(l≫u) := by rw [projectiveAdjoint_comp]; simp only [Category.assoc]
      _ = _ := by rw [hl,hr,hn,neg_comp]
  have h₂ : projectiveAdjoint d u≫(projectiveAdjoint d l≫eqToHom (projectiveDualObj_dual d P)≫r)≫u=
      -(projectiveAdjoint d l≫eqToHom (projectiveDualObj_dual d P)≫r) := by
    calc
      _ = projectiveAdjoint d (l≫u)≫eqToHom (projectiveDualObj_dual d P)≫(r≫u) := by
        rw [projectiveAdjoint_comp]
        simp only [Category.assoc]
      _ = _ := by rw [hl,hr,comp_neg,comp_neg]
  change projectiveAdjoint d u≫J≫u=_
  unfold formationHyperbolicPairing
  rw [add_comp,comp_add,h₁,h₂,neg_add]

omit [Algebra ℂ R] [StarModule ℂ R] in
def formationSignSwapIso : E≅formationHyperbolicObject d D :=
  formationSignIso P≪≫formationSwapIso d P

omit [Algebra ℂ R] [StarModule ℂ R] in
theorem formationSignSwapIso_pairing :
    projectiveAdjoint d (formationSignSwapIso P).hom≫(-J)≫(formationSignSwapIso P).hom=
      formationHyperbolicPairing d D := by
  let a := (formationSignIso P).hom
  let b := (formationSwapIso d P).hom
  change projectiveAdjoint d (a≫b)≫(-J)≫(a≫b)=_
  rw [projectiveAdjoint_comp]
  calc
    _ = projectiveAdjoint d b≫(projectiveAdjoint d a≫(-J)≫a)≫b := by simp only [Category.assoc]
    _ = _ := by
      rw [neg_comp,comp_neg,formationSignIso_pairing,neg_neg]
      exact formationSwapIso_pairing d P

set_option backward.isDefEq.respectTransparency false in
def cayleyTransportIso (J₀ : projectiveDualObj d E≅E) : formationHyperbolicObject d E≅formationHyperbolicObject d D⊞E := by
  let a : formationHyperbolicObject d E≅E⊞E := cayleyIso E J₀
  let b : E⊞E≅formationHyperbolicObject d D⊞E := biprod.mapIso (formationSignSwapIso P) (Iso.refl E)
  exact a≪≫b

set_option backward.isDefEq.respectTransparency false in
theorem cayleyTransportIso_pairing (J₀ : projectiveDualObj d E≅E) (hJ : J₀.hom=J) :
    projectiveAdjoint d (cayleyTransportIso P J₀).hom≫formationHyperbolicPairing d E≫(cayleyTransportIso P J₀).hom=
      hyperbolicSumPairing d D P := by
  have hs : pairingTranspose d J₀.hom=J₀.hom := by rw [hJ,formationHyperbolicPairing_symmetric]
  let a := (cayleyIso E J₀).hom
  let b := (biprod.mapIso (formationSignSwapIso P) (Iso.refl E)).hom
  change projectiveAdjoint d (a≫b)≫formationHyperbolicPairing d E≫(a≫b)=_
  rw [projectiveAdjoint_comp]
  calc
    _ = projectiveAdjoint d b≫(projectiveAdjoint d a≫formationHyperbolicPairing d E≫a)≫b := by simp only [Category.assoc]
    _ = _ := by
      rw [cayleyIso_pairing E J₀ hs,formSumPairing_push,hJ,formationSignSwapIso_pairing]
      change formSumPairing (formationHyperbolicPairing d D) (projectiveAdjoint d (𝟙 E)≫J≫𝟙 E)=_
      rw [projectiveAdjoint_id,Category.id_comp,Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
def cayleyComparisonIso (J₀ : projectiveDualObj d E≅E) : formationHyperbolicObject d E≅formationHyperbolicObject d E := by
  let a : formationHyperbolicObject d E≅formationHyperbolicObject d D⊞E := cayleyTransportIso P J₀
  let b : formationHyperbolicObject d E≅formationHyperbolicObject d D⊞E := hyperbolicSumIso d D P
  exact a≪≫b.symm

set_option backward.isDefEq.respectTransparency false in
theorem cayleyComparisonIso_isometry (J₀ : projectiveDualObj d E≅E) (hJ : J₀.hom=J) :
    IsFormationIsometry d (cayleyComparisonIso P J₀) := by
  let a := cayleyTransportIso P J₀
  let b := hyperbolicSumIso d D P
  let K := formationHyperbolicPairing d E
  have h₁ : projectiveAdjoint d a.hom≫K≫a.hom=hyperbolicSumPairing d D P := cayleyTransportIso_pairing P J₀ hJ
  have h₂ : projectiveAdjoint d b.hom≫K≫b.hom=hyperbolicSumPairing d D P := hyperbolicSumIso_pairing d D P
  have h₃ : projectiveAdjoint d b.inv≫projectiveAdjoint d b.hom=𝟙 _ := by
    rw [← projectiveAdjoint_comp,Iso.hom_inv_id,projectiveAdjoint_id]
  change projectiveAdjoint d (a.hom≫b.inv)≫K≫(a.hom≫b.inv)=K
  rw [projectiveAdjoint_comp]
  calc
    _ = projectiveAdjoint d b.inv≫(projectiveAdjoint d a.hom≫K≫a.hom)≫b.inv := by simp only [Category.assoc]
    _ = projectiveAdjoint d b.inv≫(projectiveAdjoint d b.hom≫K≫b.hom)≫b.inv := by rw [h₁,h₂]
    _ = (projectiveAdjoint d b.inv≫projectiveAdjoint d b.hom)≫K≫(b.hom≫b.inv) := by simp only [Category.assoc]
    _ = _ := by rw [h₃,Iso.hom_inv_id,Category.id_comp,Category.comp_id]

omit [StarModule ℂ R] [Algebra ℂ R] in
theorem cayleySignSwap_conjugate (U : E≅E) :
    (biprod.mapIso (formationSignSwapIso P) (Iso.refl E))≪≫
      biprod.mapIso (Iso.refl (formationHyperbolicObject d D)) U≪≫
      (biprod.mapIso (formationSignSwapIso P) (Iso.refl E)).symm=biprod.mapIso (Iso.refl E) U := by
  apply Iso.ext
  simp only [Iso.trans_hom,Iso.symm_hom,biprod.mapIso_hom,biprod.mapIso_inv,Iso.refl_hom,Iso.refl_inv]
  apply biprod.hom_ext'
  · simp only [biprod.inl_map_assoc,biprod.inl_map,Category.id_comp,Iso.hom_inv_id_assoc]
  · simp only [biprod.inr_map_assoc,biprod.inr_map,Category.id_comp]

omit [StarModule ℂ R] in
set_option backward.isDefEq.respectTransparency false in
theorem cayleyTorusUnitary_compare (J₀ : projectiveDualObj d E≅E) (U : E≅E) :
    cayleyTorusUnitary E J₀ U=
      cayleyComparisonIso P J₀≪≫hyperbolicUnitarySum d D P (Iso.refl (formationHyperbolicObject d D)) U≪≫
        (cayleyComparisonIso P J₀).symm := by
  apply Iso.ext
  simp only [cayleyTorusUnitary,cayleyComparisonIso,cayleyTransportIso,hyperbolicUnitarySum,
    Iso.trans_hom,Iso.trans_inv,Iso.symm_hom,Iso.symm_inv,Category.assoc,Iso.inv_hom_id_assoc]
  have h := congrArg Iso.hom (cayleySignSwap_conjugate P U)
  simp only [Iso.trans_hom,Iso.symm_hom] at h
  rw [← h]
  simp only [Category.assoc]

end Algebra

section Normed

variable {R : Type} [NormedRing R] [NormedAlgebra ℂ R] [StarRing R] [StarModule ℂ R]
  [ContinuousStar R] [CompleteSpace R] (P : Karoubi (RingFree R))

local notation "d" => ringAdjoint R
local notation "E" => formationHyperbolicObject d P

theorem ofUnitary_inverse_class (U : E≅E) (hU : IsFormationIsometry d U)
    (H : ProjectiveHomUniqueHalf (C:=RingFree R)) :
    (ofUnitary U.symm (formationIsometry_inv d U hU)).lClass= -(ofUnitary U hU).lClass := by
  let hV := formationIsometry_inv d U hU
  have h : U≪≫U.symm=Iso.refl E := Iso.ext U.hom_inv_id
  have hzero : (ofUnitary (U≪≫U.symm) (formationIsometry_comp d U U.symm hU hV)).lClass=0 :=
    (ofUnitary_iso_congr P _ _ h).trans (ofUnitary_identity_class P)
  have hh := (ofUnitary_comp_class P U U.symm hU hV H).symm.trans hzero
  exact eq_neg_of_add_eq_zero_right hh

theorem ofUnitary_conjugate_class (U V : E≅E) (hU : IsFormationIsometry d U) (hV : IsFormationIsometry d V)
    (H : ProjectiveHomUniqueHalf (C:=RingFree R)) (hW : IsFormationIsometry d (U≪≫V≪≫U.symm)) :
    (ofUnitary (U≪≫V≪≫U.symm) hW).lClass=(ofUnitary V hV).lClass := by
  let hS := formationIsometry_inv d U hU
  let hVS := formationIsometry_comp d V U.symm hV hS
  have h := ofUnitary_comp_class P U (V≪≫U.symm) hU hVS H
  have h' := ofUnitary_comp_class P V U.symm hV hS H
  rw [h',ofUnitary_inverse_class P U hU H] at h
  exact h.trans (by abel)

set_option backward.isDefEq.respectTransparency false in
theorem torusFormation_class_ofUnitary (J₀ : projectiveDualObj d E≅E) (U : E≅E)
    (H : ProjectiveHomUniqueHalf (C:=RingFree R))
    (hJ : J₀.hom=formationHyperbolicPairing d P)
    (hs : pairingTranspose d J₀.hom=J₀.hom)
    (hU : projectiveAdjoint d U.hom≫J₀.hom≫U.hom=J₀.hom) :
    (torusFormation d H J₀ U hs hU).lClass=
      (ofUnitary U (show IsFormationIsometry d U from by simpa only [IsFormationIsometry,← hJ] using hU)).lClass := by
  let D := projectiveDualObj d P
  let I := Iso.refl (formationHyperbolicObject d D)
  let S := cayleyComparisonIso P J₀
  let W := hyperbolicUnitarySum d D P I U
  have hu : IsFormationIsometry d U := by
    change projectiveAdjoint d U.hom≫formationHyperbolicPairing d P≫U.hom=_
    rw [← hJ]
    exact hU
  have hi : IsFormationIsometry d I := formationIsometry_refl D
  have hw := hyperbolicUnitarySum_isometry d D P I U hi hu
  have hs' := cayleyComparisonIso_isometry P J₀ hJ
  let hh := formationIsometry_comp d S (W≪≫S.symm) hs'
    (formationIsometry_comp d W S.symm hw (formationIsometry_inv d S hs'))
  calc
    _ = (ofUnitary (cayleyTorusUnitary E J₀ U) (cayleyTorusUnitary_isometry E J₀ U hs hU)).lClass :=
      torusFormation_class_cayley E J₀ U H hs hU
    _ = (ofUnitary (S≪≫W≪≫S.symm) hh).lClass := ofUnitary_iso_congr E _ _ (cayleyTorusUnitary_compare P J₀ U)
    _ = (ofUnitary W hw).lClass := ofUnitary_conjugate_class E S W hs' hw H hh
    _ = (ofUnitary I hi).lClass+(ofUnitary U hu).lClass := ofUnitary_sum_class d D P I U hi hu
    _ = _ := by rw [ofUnitary_identity_class D,zero_add]

end Normed

end Novikov
