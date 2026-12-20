module

public import Novikov.LFormationCircleMonodromyMap
public import Novikov.LFormationCircleMonodromyInjective

@[expose] public section

noncomputable section

open scoped Classical ZeroAtInfty unitInterval

namespace Novikov

open BottIndex BottPeriodicity ProjectiveLFunctor AdditiveAdjoint

variable (R : Type) [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [StarRing R] [StarModule ℂ R] [ContinuousStar R]

theorem unitalSuspensionMonodromy_bijective : Function.Bijective (unitalSuspensionMonodromy R) := by
  let : NormedAlgebra ℝ R := NormedAlgebra.restrictScalars ℝ ℂ R
  let : StarModule ℝ R := ⟨fun r a => by
    change star ((r:ℂ) • a) = (↑(star r):ℂ) • star a
    simp⟩
  have hinj : Function.Injective (reducedLoopMonodromy R) :=
    rationalReducedLoopMonodromy_injective (circleUniqueHalf R) (circleUniqueHalf C(I,R))
  exact ⟨hinj.comp (reducedLoopSuspensionEquiv R).symm.injective,
    (reducedLoopMonodromy_surjective R).comp (reducedLoopSuspensionEquiv R).symm.surjective⟩

end Novikov
