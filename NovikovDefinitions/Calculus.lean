module

public import NovikovDefinitions.SeriesCalculus
public import NovikovDefinitions.ScalarPairing
public import NovikovDefinitions.NormalWord
public import NovikovDefinitions.CoefficientLift

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open IntegratedWords

universe u v

variable {G : Type u} {A : Type v} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

local instance : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

structure NormalCalculus (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (B : Type (max u v)) [Ring B] [Algebra ℝ B] [StarRing B] [StarModule ℝ B]
    extends SeriesCalculus R τ α p B where
  normal_representative : ∀ b : B, ∃ a : ParityIndex→AdmissibleSeries,
    ∃ r : ParityIndex→ℝ, (∀ g m q, q∈(a g).1 m → NormalWord q.word) ∧
      ∀ x y h, value b x y h =
        ∑ g : ParityIndex, let x' := gradedTestInput testParity g x
          rightParityOutput g y • (evaluateSeries (R.connection τ) α p (a g).1 x' y h +
            r g • (identityTestValue x' y h - evaluateSeries (R.connection τ) α p oneRaw x' y h))
  timeIdeal : Side → Ideal B
  time_ideal_membership : ∀ s b, b ∈ timeIdeal s ↔ ∃ a : ParityIndex→AdmissibleSeries,
      (∀ g, HasSideSupport (a g).1 s 2) ∧ ∀ x y h,
        value b x y h = gradedSeriesValue R τ α p testParity a x y h
  time_ideals_twoSided : ∀ s, (timeIdeal s).IsTwoSided
  time_ideals_star : ∀ s b, b∈timeIdeal s → star b∈timeIdeal s.other
  time_product_normal_representative : ∀ b ∈ projectionIdeal (timeIdeal .x) (timeIdeal .y),
      ∃ a : ParityIndex→AdmissibleSeries, (∀ g m q, q∈(a g).1 m → NormalWord q.word) ∧
        (∀ g s,HasSideSupport (a g).1 s 2) ∧ ∀ x y h,
          value b x y h = gradedSeriesValue R τ α p testParity a x y h

def HasNormalCalculus (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) : Prop :=
  ∃ (B : Type (max u v)) (_ : Ring B) (_ : Algebra ℝ B) (_ : StarRing B) (_ : StarModule ℝ B),
    Nonempty (NormalCalculus R τ α p B)

end Novikov.PathCalculus
