module

public import Novikov.LFormationEvaluationContinuity
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents Filter
open scoped Classical Topology

namespace Novikov

open ProjectiveLFunctor AdditiveAdjoint AdditiveAdjoint.SplitFormation

variable {S R : Type} [Ring S] [Algebra ℂ S] [StarRing S]
  [NormedRing R] [NormedAlgebra ℂ R] [StarRing R] [ContinuousStar R] [CompleteSpace R]
  {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
  (f : Z → S →⋆ₙ+* R) (hc : ∀ a : S, Continuous fun z => f z a)

local instance formationTargetComplexLinear : CategoryTheory.Linear ℂ (SingleObj R) where
  homModule _ _ := inferInstanceAs (Module ℂ R)
  smul_comp _ _ _ c f g := mul_smul_comm c (g : R) (f : R)
  comp_smul _ _ _ f c g := smul_mul_assoc c (g : R) (f : R)

include hc

set_option backward.isDefEq.respectTransparency false in
omit [Algebra ℂ S] in
theorem formationEval_class_constant {P Q : Karoubi (RingFree S)} (x : SplitFormation (ringAdjoint S) P Q)
    (z₀ z₁ : Z) :
    (formationEvalData f x z₀).lClass=(formationEvalData f x z₁).lClass := by
  have H : ProjectiveHomUniqueHalf (C := RingFree R) := karoubiComplexUniqueHalf (C := RingFree R)
  have h : IsLocallyConstant (fun z => (formationEvalData f x z).lClass) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr (fun z => formationEval_class_eventually_eq f hc x z H)
  exact h.apply_eq_of_preconnectedSpace z₀ z₁

set_option backward.isDefEq.respectTransparency false in
theorem ringLMap_one_eq_of_homotopy (z₀ z₁ : Z) :
    ringLMap (f z₀) 1=ringLMap (f z₁) 1 := by
  apply symmetricLClass_hom_ext
  intro p
  obtain ⟨q,hq,hs,hz,hpq⟩ := ringProjectiveL_one_formation p
  obtain ⟨s,k,hs₀,hk,hi,hsk,hE⟩ :=
    degreeOnePoincare_equivalent_formation (ringAdjoint S) q hq hs hz
  let x : SplitFormation (ringAdjoint S) (q.chain.X 1) (q.chain.X 0) :=
    ⟨q.chain.d 1 0,(q.structureData.chainMap (ringAdjoint S)).f 0,s,k,hs₀,hk,hi,hsk⟩
  have hp : symmetricLClass (ringAdjoint S) p=x.lClass :=
    hpq.trans (symmetricLClass_equivalent (ringAdjoint S) q x.complex hE)
  rw [hp,← formationEvalData_class f x z₀,← formationEvalData_class f x z₁]
  exact formationEval_class_constant f hc x z₀ z₁

end Novikov
