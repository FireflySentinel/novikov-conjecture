module

public import NovikovDefinitions.WordEvaluation
public import Mathlib.Data.ZMod.Basic

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Novikov.IntegratedWords

abbrev ParityIndex := Multiplicative (ZMod 2 × ZMod 2)

def parityX : ParityIndex := Multiplicative.ofAdd (1,0)

def parityY : ParityIndex := Multiplicative.ofAdd (0,1)

def paritySwap : ParityIndex ≃* ParityIndex where
  toFun g := Multiplicative.ofAdd (g.toAdd.2,g.toAdd.1)
  invFun g := Multiplicative.ofAdd (g.toAdd.2,g.toAdd.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

local instance : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

def rightParityOutput (g : ParityIndex) (y : ChartTestValue G) : ℝ :=
  if g.toAdd.2 = 0 then 1 else (-1)^y.monomial.card

def identityTestValue (x y : ChartTestValue G) (t : G) : A := by
  classical
  exact if t=1 then (x.evaluate x.form.charts*y.evaluate y.form.charts) • (1:A) else 0

variable (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)

def TestEq (a b : RawSeries) : Prop :=
  ∀ x y : ChartTestValue G, ∀ h : G, evaluateSeries (R.connection τ) α p a x y h =
    evaluateSeries (R.connection τ) α p b x y h

def TestMulCongruence : Prop :=
  ∀ a b c d : AdmissibleSeries,
    TestEq R τ α p a.1 b.1 → TestEq R τ α p c.1 d.1 →
    TestEq R τ α p (mulRaw a.1 c.1) (mulRaw b.1 d.1)

def TestStarCongruence : Prop :=
  ∀ a b : AdmissibleSeries, TestEq R τ α p a.1 b.1 → TestEq R τ α p (starRaw a.1) (starRaw b.1)

end Novikov.PathCalculus
