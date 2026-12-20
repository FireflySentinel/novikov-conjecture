module

public import Mathlib

@[expose] public section

noncomputable section

namespace Novikov.Sampling

open Set MeasureTheory MeasureTheory.VectorMeasure
open scoped ENNReal NNReal VectorMeasure

variable {X P D : Type*} [MeasurableSpace X] [MeasurableSpace P]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

def differentialMeasure (μ : VectorMeasure X D) (η : X → ℝ) : VectorMeasure X D :=
  μ.withDensity η (ContinuousLinearMap.lsmul ℝ ℝ)

end Novikov.Sampling
