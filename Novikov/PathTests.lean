module

public import NovikovDefinitions.Curvature

public import NovikovDefinitions.TestForms

public import Novikov.PathEvaluation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

noncomputable section

open scoped ContDiff

namespace Novikov.PathCalculus

variable {G : Type*} [Group G]

def TestForm.apply {n : ℕ} (f : TestForm G) (labels : Fin (n+1) → G) (v : Fin n → ℝ) : Gr ℝ :=
  f.charts n labels (cutCoordinates v)

end Novikov.PathCalculus
