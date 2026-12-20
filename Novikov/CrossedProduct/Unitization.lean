module

public import NovikovDefinitions.CoefficientLift
public import Novikov.CrossedProduct.CoefficientMap
public import Novikov.BottSupport

@[expose] public section

noncomputable section

namespace Bost.Analytic

open WithLp

section Unitization

variable (𝕜 : Type*) [NormedField 𝕜] {I : Type*} [NonUnitalNormedRing I] [NormedSpace 𝕜 I]
    [IsScalarTower 𝕜 I I] [SMulCommClass 𝕜 I I]

@[simp] theorem includeIdeal_norm (a : I) :
    ‖includeIdeal 𝕜 a‖ = ‖a‖ := unitization_norm_inr a

@[simp] theorem unitizationEquiv_first (f : I ≃+* I) (hf)
    (a : BanachUnitization 𝕜 I) :
    (ofLp (unitizationEquiv 𝕜 f hf a)).fst = (ofLp a).fst := rfl

@[simp] theorem unitizationEquiv_second (f : I ≃+* I) (hf)
    (a : BanachUnitization 𝕜 I) :
    (ofLp (unitizationEquiv 𝕜 f hf a)).snd = f (ofLp a).snd := rfl

end Unitization

variable {𝕜 G A : Type*} [NormedField 𝕜] [Group G] [NonUnitalNormedRing A]
    [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    (α : IsometricAction 𝕜 G A)

theorem unitizationAction_include (g : G) (a : A) :
    unitizationAction α g (includeIdeal 𝕜 a) = includeIdeal 𝕜 (α g a) := rfl

variable [CompleteSpace 𝕜] [CompleteSpace A]

@[simp] theorem includeCrossedIdeal_apply (a : CrossedProduct α) (g : G) :
    includeCrossedIdeal α a g = includeIdeal 𝕜 (a g) := rfl

@[simp] theorem crossedUnitizationLift_apply (a : BanachUnitization 𝕜 (CrossedProduct α)) :
    crossedUnitizationLift α a = algebraMap 𝕜 _ (ofLp a).fst +
      includeCrossedIdeal α (ofLp a).snd := rfl

end Bost.Analytic
