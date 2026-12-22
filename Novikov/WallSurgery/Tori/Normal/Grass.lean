module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open Matrix

namespace Novikov.WallSurgery.Tori

abbrev NormalGrass (m K : ℕ) :=
  {P : Matrix (Fin m) (Fin m) ℝ // Pᵀ = P ∧ P * P = P ∧ P.rank = K}

end Novikov.WallSurgery.Tori
