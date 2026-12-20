module

public import Novikov.LFormationUnitarySum
public import Novikov.LFormationBlockPath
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
  (P : Karoubi (RingFree R))

local notation "d" => ringAdjoint R
local notation "E" => formationHyperbolicObject d P
local notation "J" => hyperbolicSumPairing d P P

omit [StarModule ℂ R] [Algebra ℂ R] in
theorem formationIsometry_refl : IsFormationIsometry d (Iso.refl E) := by
  change projectiveAdjoint d (𝟙 E)≫formationHyperbolicPairing d P≫𝟙 E=_
  rw [projectiveAdjoint_id,Category.id_comp,Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
def unitaryProductPath (U V : E≅E) (t : ℝ) : formationHyperbolicObject d (P⊞P)≅formationHyperbolicObject d (P⊞P) := by
  let e : formationHyperbolicObject d (P⊞P)≅E⊞E := hyperbolicSumIso d P P
  let w : E⊞E≅E⊞E := formationUnitaryBlockPath E U V t
  exact e≪≫w≪≫e.symm

set_option backward.isDefEq.respectTransparency false in
theorem unitaryProductPath_isometry (U V : E≅E) (hU : IsFormationIsometry d U) (hV : IsFormationIsometry d V) (t : ℝ) :
    IsFormationIsometry d (unitaryProductPath P U V t) := by
  have h : projectiveAdjoint d (formationUnitaryBlockPath E U V t).hom≫hyperbolicSumPairing d P P≫
      (formationUnitaryBlockPath E U V t).hom=hyperbolicSumPairing d P P :=
    formationUnitaryBlockPath_preserve E U V (formationHyperbolicPairing d P) hU hV t
  exact hyperbolicSum_conjugate_isometry d P P _ h

omit [StarModule ℂ R] in
theorem unitaryProductPath_zero (U V : E≅E) :
    unitaryProductPath P U V 0=hyperbolicUnitarySum d P P U V := by
  unfold unitaryProductPath
  rw [formationUnitaryBlockPath_zero]

omit [StarModule ℂ R] in
theorem unitaryProductPath_halfPi (U V : E≅E) :
    unitaryProductPath P U V (Real.pi/2)=hyperbolicUnitarySum d P P (U≪≫V) (Iso.refl E) := by
  unfold unitaryProductPath
  rw [formationUnitaryBlockPath_halfPi]

omit [StarModule ℂ R] [Algebra ℂ R] in
theorem ofUnitary_identity_class :
    (ofUnitary (Iso.refl E) (formationIsometry_refl P)).lClass=0 := by
  let a := ofUnitary (Iso.refl E) (formationIsometry_refl P)
  let z := zeroBalanced d P
  have hf : a.differential=z.differential := by
    change biprod.inr≫𝟙 E≫biprod.fst=eqToHom (projectiveDualObj_dual d P).symm≫0≫𝟙 _
    rw [Category.id_comp,biprod.inr_fst,Category.comp_id,comp_zero]
  have hb : a.pairing=z.pairing := by
    change biprod.inl≫𝟙 E≫biprod.fst=projectiveAdjoint d (eqToHom (projectiveDualObj_dual d P))≫
      (eqToHom (projectiveDualObj_dual d (projectiveDualObj d P))≫𝟙 _)≫𝟙 _
    rw [Category.id_comp,biprod.inl_fst,Category.comp_id,Category.comp_id,projectiveAdjoint_eqToHom_dual,
      eqToHom_trans,eqToHom_refl]
  exact (class_congr a z hf hb).trans (zeroBalanced_class d P)

omit [StarModule ℂ R] [Algebra ℂ R] in
theorem ofUnitary_iso_congr {U V : E≅E} (hU : IsFormationIsometry d U) (hV : IsFormationIsometry d V)
    (h : U=V) : (ofUnitary U hU).lClass=(ofUnitary V hV).lClass := by
  subst V
  rfl

end Algebra

section Normed

variable {R : Type} [NormedRing R] [NormedAlgebra ℂ R] [StarRing R] [StarModule ℂ R]
  [ContinuousStar R] [CompleteSpace R] (P : Karoubi (RingFree R))
  (U V : formationHyperbolicObject (ringAdjoint R) P≅formationHyperbolicObject (ringAdjoint R) P)

local notation "d" => ringAdjoint R
local notation "E" => formationHyperbolicObject d P
local notation "J" => hyperbolicSumPairing d P P

omit [ContinuousStar R] [CompleteSpace R] [StarModule ℂ R] in
set_option backward.isDefEq.respectTransparency false in
theorem unitaryProductPath_tendsto (t : ℝ) :
    MatrixHomTendsto (fun s => (unitaryProductPath P U V s).hom) (𝓝 t) (unitaryProductPath P U V t).hom :=
  MatrixHomTendsto_comp (MatrixHomTendsto_const _)
    (MatrixHomTendsto_comp (formationUnitaryBlockPath_tendsto E U V t) (MatrixHomTendsto_const _))

theorem unitaryProductPath_class_constant
    (hU : IsFormationIsometry d U) (hV : IsFormationIsometry d V)
    (H : ProjectiveHomUniqueHalf (C:=RingFree R)) (s t : ℝ) :
    (ofUnitary (unitaryProductPath P U V s) (unitaryProductPath_isometry P U V hU hV s)).lClass=
      (ofUnitary (unitaryProductPath P U V t) (unitaryProductPath_isometry P U V hU hV t)).lClass := by
  let a := fun z => ofUnitary (unitaryProductPath P U V z) (unitaryProductPath_isometry P U V hU hV z)
  have hh : IsLocallyConstant (fun z => (a z).lClass) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr (fun z =>
      eventually_class_eq_of_row a (a z) H
        (MatrixHomTendsto_comp (MatrixHomTendsto_const biprod.inr)
          (MatrixHomTendsto_comp (unitaryProductPath_tendsto P U V z) (MatrixHomTendsto_const biprod.fst)))
        (MatrixHomTendsto_comp (MatrixHomTendsto_const biprod.inl)
          (MatrixHomTendsto_comp (unitaryProductPath_tendsto P U V z) (MatrixHomTendsto_const biprod.fst))))
  exact hh.apply_eq_of_preconnectedSpace s t

theorem ofUnitary_comp_class (hU : IsFormationIsometry d U) (hV : IsFormationIsometry d V)
    (H : ProjectiveHomUniqueHalf (C:=RingFree R)) :
    (ofUnitary (U≪≫V) (formationIsometry_comp d U V hU hV)).lClass=
      (ofUnitary U hU).lClass+(ofUnitary V hV).lClass := by
  let a := fun z => ofUnitary (unitaryProductPath P U V z) (unitaryProductPath_isometry P U V hU hV z)
  let hUV := formationIsometry_comp d U V hU hV
  have h0 : (a 0).lClass=(ofUnitary U hU).lClass+(ofUnitary V hV).lClass := by
    let b := ofUnitary (hyperbolicUnitarySum d P P U V) (hyperbolicUnitarySum_isometry d P P U V hU hV)
    have hh : (a 0).lClass=b.lClass := class_congr _ _ (by
      change formationUnitaryF d _ (unitaryProductPath P U V 0)=formationUnitaryF d _ (hyperbolicUnitarySum d P P U V)
      rw [unitaryProductPath_zero]) (by
      change formationUnitaryB d _ (unitaryProductPath P U V 0)=formationUnitaryB d _ (hyperbolicUnitarySum d P P U V)
      rw [unitaryProductPath_zero])
    exact hh.trans (ofUnitary_sum_class d P P U V hU hV)
  have h1 : (a (Real.pi/2)).lClass=(ofUnitary (U≪≫V) hUV).lClass := by
    let b := ofUnitary (hyperbolicUnitarySum d P P (U≪≫V) (Iso.refl E))
      (hyperbolicUnitarySum_isometry d P P (U≪≫V) (Iso.refl E) hUV (formationIsometry_refl P))
    have hh : (a (Real.pi/2)).lClass=b.lClass := class_congr _ _ (by
      change formationUnitaryF d _ (unitaryProductPath P U V (Real.pi/2))=formationUnitaryF d _ (hyperbolicUnitarySum d P P (U≪≫V) (Iso.refl E))
      rw [unitaryProductPath_halfPi]) (by
      change formationUnitaryB d _ (unitaryProductPath P U V (Real.pi/2))=formationUnitaryB d _ (hyperbolicUnitarySum d P P (U≪≫V) (Iso.refl E))
      rw [unitaryProductPath_halfPi])
    exact hh.trans ((ofUnitary_sum_class d P P (U≪≫V) (Iso.refl E) hUV (formationIsometry_refl P)).trans (by rw [ofUnitary_identity_class,add_zero]))
  exact h1.symm.trans ((unitaryProductPath_class_constant P U V hU hV H (Real.pi/2) 0).trans h0)

end Normed

end Novikov
