module

public import Novikov.BottStableClutchEnd
public import Novikov.BottReduction

@[expose] public section

noncomputable section

open scoped Classical Matrix TensorProduct

namespace Novikov.BottPeriodicity

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] [StarRing R] [StarModule ℂ R] [ContinuousStar R]

theorem betaRational_injective {δ : ℝ} (hδ : 0 < δ) : Function.Injective (betaRational R hδ) := by
  let : NormedAlgebra ℝ R := NormedAlgebra.restrictScalars ℝ ℂ R
  let : StarModule ℝ R := ⟨fun r a => by
    change star ((r:ℂ) • a)=(↑(star r):ℂ) • star a
    simp⟩
  apply BottIndex.betaRational_injective_of_freeHyperbolicIntegral hδ
  intro d _ _ p hp hpJ hb
  exact BottIndex.freeHyperbolic_beta_integral_zero p hp hpJ hδ hb

theorem bottMap_injective {δ : ℝ} (hδ : 0 < δ) : Function.Injective (bottMap R hδ) := by
  intro a b h
  apply betaRational_injective hδ
  exact congrArg Subtype.val h

end Novikov.BottPeriodicity
