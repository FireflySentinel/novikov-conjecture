module

public import NovikovDefinitions.ParityTests
public import NovikovDefinitions.Projection

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open IntegratedWords

universe u v

variable {G : Type u} {A : Type v} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

local instance : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

def gradedTestInput (P : TestForm G → TestForm G) (g : ParityIndex) (x : ChartTestValue G) : ChartTestValue G :=
  if g.toAdd.1 = 0 then x else { x with form := P x.form }

def gradedSeriesValue (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (P : TestForm G → TestForm G) (a : ParityIndex → AdmissibleSeries)
    (x y : ChartTestValue G) (h : G) : A :=
  ∑ g, rightParityOutput g y • evaluateSeries (R.connection τ) α p (a g).1 (gradedTestInput P g x) y h

structure SeriesCalculus (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (B : Type (max u v)) [Ring B] [Algebra ℝ B] [StarRing B] [StarModule ℝ B] where
  testParity : TestForm G → TestForm G
  parity_formula : ∀ f, (testParity f).charts = parityOperator f.charts
  value : B →ₗ[ℝ] (ChartTestValue G → ChartTestValue G → G → A)
  faithful : Function.Injective value
  series : AdmissibleSeries → B
  signs : ParityIndex →* B
  signs_star : ∀ g, star (signs g) = signs (paritySwap g)
  signs_value : ∀ g x y h, value (signs g) x y h =
    rightParityOutput g y • identityTestValue (gradedTestInput testParity g x) y h
  series_value : ∀ a x y h, value (series a) x y h = evaluateSeries (R.connection τ) α p a.1 x y h
  series_parity : ∀ a g x y h, value (series a * signs g) x y h =
    rightParityOutput g y • evaluateSeries (R.connection τ) α p a.1 (gradedTestInput testParity g x) y h
  series_mul : ∀ a b : AdmissibleSeries, ∃ h : IsAdmissible (mulRaw a.1 b.1),
    series ⟨mulRaw a.1 b.1,h⟩ = series a * series b
  series_star : ∀ a : AdmissibleSeries, ∃ h : IsAdmissible (starRaw a.1),
    series ⟨starRaw a.1,h⟩ = star (series a)

end Novikov.PathCalculus
