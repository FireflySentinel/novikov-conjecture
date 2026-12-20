module

public import Novikov.BottWedge

@[expose] public section

noncomputable section

open scoped Classical TensorProduct

namespace Novikov.BottIndex

set_option backward.isDefEq.respectTransparency false
open BottPeriodicity

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [StarRing R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R]

local notation "S" => Cut.Sphere
local notation "A" => C(S,R)
local notation "B" => C(S,A)

local instance : ContinuousStar A := ⟨by apply ContinuousMap.continuous_of_continuous_uncurry; exact continuous_star.comp continuous_eval⟩

def sphereUncurryEquiv : B ≃⋆+* C(SpherePair,R) where
  toFun := ContinuousMap.uncurry
  invFun := ContinuousMap.curry
  left_inv a := by ext x y; rfl
  right_inv a := by ext ⟨x,y⟩; rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

def sphereSwapEquiv : B ≃⋆+* B where
  toFun a := (a.uncurry.comp spherePairFlip).curry
  invFun a := (a.uncurry.comp spherePairFlip).curry
  left_inv a := by ext x y; rfl
  right_inv a := by ext x y; rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℂ R] [StarModule ℝ R] in
theorem sphereWedge_first_uncurry :
    ((NonUnitalStarRingHom.ofClass (wedgeFirstRestriction (R:=R))).comp
      (NonUnitalStarRingHom.ofClass (restrictWedge (R:=R)))).comp
      (sphereUncurryEquiv (R:=R)).toNonUnitalStarRingHom=
      functionStarMap S (evaluationStar S R OnePoint.infty) (continuous_eval_const _) := by
  ext a x
  rfl

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℂ R] [StarModule ℝ R] in
theorem sphereWedge_second_uncurry :
    ((NonUnitalStarRingHom.ofClass (wedgeSecondRestriction (R:=R))).comp
      (NonUnitalStarRingHom.ofClass (restrictWedge (R:=R)))).comp
      (sphereUncurryEquiv (R:=R)).toNonUnitalStarRingHom=
      evaluationStar S A OnePoint.infty := by
  ext a x
  rfl

omit [CompleteSpace R] in
theorem beta_uncurry_wedge_zero [Nontrivial R] {δ : ℝ} (hδ : 0 < δ) (x : RationalWitt A)
    (hx : sphereEvaluation R x=0) :
    RationalWitt.map (NonUnitalStarRingHom.ofClass (restrictWedge (R:=R)))
      (RationalWitt.map (sphereUncurryEquiv (R:=R)).toNonUnitalStarRingHom (betaRational A hδ x))=0 := by
  apply wedgeWitt_eq_zero_of_axes
  · have hn := betaRational_natural (R:=A) (D:=R) (evaluationStar S R OnePoint.infty)
      (continuous_eval_const _) (fun _ _ => rfl) hδ
    rw [← LinearMap.comp_apply,← RationalWitt.map_comp,← LinearMap.comp_apply,← RationalWitt.map_comp,
      sphereWedge_first_uncurry,← LinearMap.comp_apply,hn,LinearMap.comp_apply]
    change betaRational R hδ (sphereEvaluation R x)=0
    rw [hx,map_zero]
  · rw [← LinearMap.comp_apply,← RationalWitt.map_comp,← LinearMap.comp_apply,← RationalWitt.map_comp,
      sphereWedge_second_uncurry,← LinearMap.comp_apply,betaRational_at_infinity,LinearMap.zero_apply]

omit [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℂ R] [StarModule ℝ R] in
theorem sphereSwap_uncurry :
    (sphereUncurryEquiv (R:=R)).toNonUnitalStarRingHom.comp (sphereSwapEquiv (R:=R)).toNonUnitalStarRingHom=
    (LTheory.pullbackStar (R:=R) spherePairFlip).comp (sphereUncurryEquiv (R:=R)).toNonUnitalStarRingHom := by
  ext a z
  rfl

theorem beta_nestedSphere_swap [Nontrivial R] {δ : ℝ} (hδ : 0 < δ) (x : RationalWitt A)
    (hx : sphereEvaluation R x=0) :
    RationalWitt.map (sphereSwapEquiv (R:=R)).toNonUnitalStarRingHom (betaRational A hδ x)=betaRational A hδ x := by
  let e := rationalWittEquiv (sphereUncurryEquiv (R:=R))
  apply e.injective
  change RationalWitt.map (sphereUncurryEquiv (R:=R)).toNonUnitalStarRingHom
    (RationalWitt.map (sphereSwapEquiv (R:=R)).toNonUnitalStarRingHom (betaRational A hδ x))=
    RationalWitt.map (sphereUncurryEquiv (R:=R)).toNonUnitalStarRingHom (betaRational A hδ x)
  rw [← LinearMap.comp_apply,← RationalWitt.map_comp,sphereSwap_uncurry,RationalWitt.map_comp,LinearMap.comp_apply]
  exact spherePairFlip_wedge_zero _ (beta_uncurry_wedge_zero hδ x hx)

end Novikov.BottIndex
