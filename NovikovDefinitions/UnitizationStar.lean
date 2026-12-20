module

public import Mathlib.Analysis.Normed.Algebra.UnitizationL1

@[expose] public section

noncomputable section

open WithLp

namespace Novikov.Cut

section UnitizationStar

variable {R : Type*} [NonUnitalNormedRing R] [NormedSpace ℂ R]
  [IsScalarTower ℂ R R] [SMulCommClass ℂ R R] [StarRing R] [StarModule ℂ R]

instance : StarRing (WithLp 1 (Unitization ℂ R)) where
  star a := toLp 1 (star (ofLp a))
  star_involutive a := by apply ofLp_injective 1; simp
  star_mul a b := by
    apply ofLp_injective 1
    change star ((ofLp a) * (ofLp b)) = star (ofLp b) * star (ofLp a)
    exact StarMul.star_mul (ofLp a) (ofLp b)
  star_add a b := by apply ofLp_injective 1; simp [star_add]

instance : StarModule ℂ (WithLp 1 (Unitization ℂ R)) where
  star_smul c a := by
    apply ofLp_injective 1
    change star (c • ofLp a) = star c • star (ofLp a)
    exact StarModule.star_smul c (ofLp a)

instance [NormedStarGroup R] : NormedStarGroup (WithLp 1 (Unitization ℂ R)) where
  norm_star_le a := by
    rw [unitization_norm_def]
    change ‖(star (ofLp a)).fst‖ + ‖(star (ofLp a)).snd‖ ≤ ‖a‖
    rw [unitization_norm_def]
    simp

end UnitizationStar

end Novikov.Cut
