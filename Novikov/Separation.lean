module

public import Novikov.TestSeparation

@[expose] public section

namespace Novikov

open MeasureTheory MeasureTheory.VectorMeasure
open scoped VectorMeasure
open Novikov.PathCalculus Sampling

variable {G D : Type*} [Group G] [Countable G] [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

theorem separation_weighted
    (μ ν : VectorMeasure (RowIndex G × RowIndex G) D)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (htests : ∀ F H : TestForm G,
      (∫ᵛ i, i.1.eval F.charts * i.2.eval H.charts ∂•μ) =
      (∫ᵛ i, i.1.eval F.charts * i.2.eval H.charts ∂•ν))
    (κ ζ : ℝ) (n : ℕ) (V : Path G → ℝ) (i : RowIndex G × RowIndex G) :
    μ = ν ∧
      differentialMeasure μ (rowPairBasisWeight κ ζ n V i) =
      differentialMeasure ν (rowPairBasisWeight κ ζ n V i) := by
  have h := separation μ ν htests
  exact ⟨h,congrArg (fun m => differentialMeasure m (rowPairBasisWeight κ ζ n V i)) h⟩

end Novikov
