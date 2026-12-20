module

public import NovikovDefinitions.Rows
public import NovikovDefinitions.Density

@[expose] public section

noncomputable section

namespace Novikov

open PathCalculus

variable {G : Type*}

def rowPairBasisWeight (κ ζ : ℝ) (n : ℕ) (V : Path G → ℝ)
    (i j : RowIndex G × RowIndex G) : ℝ :=
  (j.1.weight κ ζ n V / i.1.weight κ ζ n V) *
    (j.2.weight κ ζ n V / i.2.weight κ ζ n V)

end Novikov
