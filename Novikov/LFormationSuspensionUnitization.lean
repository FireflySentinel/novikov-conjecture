module

public import Novikov.LFormationCircleMonodromyEquiv
public import Novikov.LFormationSuspensionCoefficients

@[expose] public section

noncomputable section

open scoped ZeroAtInfty

namespace Novikov

open BottPeriodicity KK ProjectiveLFunctor

variable (A : Type) [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] [StarModule ℂ A]
  [ContinuousStar A] [CompleteSpace A]

theorem reducedSuspensionMonodromy_bijective :
    Function.Bijective (reducedSuspensionMonodromy A) := by
  let : Subsingleton (rationalProjectiveRingL ℂ 1) := rationalScalarProjectiveL_odd_subsingleton 1 (by decide)
  have hw : Subsingleton (ReducedRationalWitt C₀(ℝ,ℂ)) :=
    (unitalSuspensionMonodromy_bijective ℂ).injective.subsingleton
  exact (fullOddUnitizationEquiv A).symm.bijective.comp
    ((unitalSuspensionMonodromy_bijective (BanachUnitization A)).comp
      (suspensionUnitizationWittMap_bijective_of_scalar_zero A hw))

def reducedOddSuspensionEquiv : ReducedProjectiveRationalL A 1 ≃+ ReducedRationalWitt C₀(ℝ,A) :=
  (AddEquiv.ofBijective (reducedSuspensionMonodromy A) (reducedSuspensionMonodromy_bijective A)).symm

variable {A} {B : Type} [NonUnitalNormedRing B] [NormedSpace ℂ B]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarRing B] [StarModule ℂ B]
  [ContinuousStar B] [CompleteSpace B]

theorem reducedOddSuspensionEquiv_natural (f : A →⋆ₙₐ[ℂ] B) (hf : Continuous f)
    (x : ReducedProjectiveRationalL A 1) :
    reducedOddSuspensionEquiv B (reducedProjectiveRationalLMap f 1 x)=
      reducedRationalWittMap (postcomposeC0 f hf) (reducedOddSuspensionEquiv A x) := by
  apply (reducedOddSuspensionEquiv B).symm.injective
  let w := reducedOddSuspensionEquiv A x
  have h : reducedSuspensionMonodromy A w=x := (reducedOddSuspensionEquiv A).symm_apply_apply x
  calc
    _ = reducedProjectiveRationalLMap f 1 x := (reducedOddSuspensionEquiv B).symm_apply_apply _
    _ = reducedProjectiveRationalLMap f 1 (reducedSuspensionMonodromy A w) :=
      congrArg (reducedProjectiveRationalLMap f 1) h.symm
    _ = reducedSuspensionMonodromy B (reducedRationalWittMap (postcomposeC0 f hf) w) :=
      (reducedSuspensionMonodromy_natural f hf w).symm
    _ = _ := rfl

theorem reducedOddSuspensionEquiv_map_eq_zero (f : A →⋆ₙₐ[ℂ] B) (hf : Continuous f)
    (x : ReducedProjectiveRationalL A 1) :
    reducedRationalWittMap (postcomposeC0 f hf) (reducedOddSuspensionEquiv A x)=0 ↔
      reducedProjectiveRationalLMap f 1 x=0 := by
  have h := reducedOddSuspensionEquiv_natural f hf x
  have h₀ := (reducedOddSuspensionEquiv B).map_zero
  constructor
  · intro hz
    exact (reducedOddSuspensionEquiv B).injective (h.trans (hz.trans h₀.symm))
  · intro hz
    exact h.symm.trans ((congrArg (reducedOddSuspensionEquiv B) hz).trans h₀)

end Novikov
