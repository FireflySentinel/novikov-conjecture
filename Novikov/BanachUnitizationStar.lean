module

public import NovikovDefinitions.UnitizationStar

public import Mathlib.Analysis.Normed.Algebra.UnitizationL1

@[expose] public section

noncomputable section

open WithLp

namespace Novikov.Cut

section UnitizationStar

variable {R : Type*} [NonUnitalNormedRing R] [NormedSpace ℂ R]
  [IsScalarTower ℂ R R] [SMulCommClass ℂ R R] [StarRing R] [StarModule ℂ R]

@[simp] theorem unitizationStar_apply (a : WithLp 1 (Unitization ℂ R)) :
    ofLp (star a) = star (ofLp a) := rfl

end UnitizationStar

end Novikov.Cut
