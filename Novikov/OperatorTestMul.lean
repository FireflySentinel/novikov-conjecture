module

public import Novikov.OperatorProbeIntegral
public import Novikov.OperatorProductIntegral
public import Novikov.CoefficientAdjoint

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Set MeasureTheory IntegratedWords
open scoped Classical

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] {α : IsometricAction ℂ G A}
    {a b s : RawSeries}
    (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1) (p : CrossedProduct α)
    (x y : ChartTestValue G) (h : G)

local instance instRealTestMul : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

def prefixAction (l : List G) : A →L[ℝ] A :=
  (ContinuousLinearMap.mul ℝ A (groupCoefficient α p l).2).comp
    (actionRealEquiv α (groupCoefficient α p l).1).toContinuousLinearMap

theorem prefixAction_coefficient (l r : List G) :
    coefficientAt α p (l++r) h =
      prefixAction p l (coefficientAt α p r ((groupCoefficient α p l).1⁻¹*h)) := by
  simp only [coefficientAt,groupCoefficient_append]
  by_cases he : (groupCoefficient α p r).1 = (groupCoefficient α p l).1⁻¹*h
  · rw [ite_eq_left he,ite_eq_left (eq_inv_mul_iff_mul_eq.mp he)]
    rfl
  · rw [ite_eq_right he,ite_eq_right (mt eq_inv_mul_iff_mul_eq.mpr he),map_zero]

def WordPoint.expandedOps (z : WordPoint G s) :=
  expandWord (timeAssignment z.1.term.word z.2) z.1.2.2

def WordPoint.rightTest (z : WordPoint G s) : ChartTestValue G :=
  {y with form := y.form.evaluateSecondWord R τ z.expandedOps}

theorem productIntegrand_probeValue (z : WordPoint G s) (u : WordPoint G a) :
    productIntegrand R τ p x y h (z,u) =
      z.1.term.multiplier z.2 • prefixAction p (List.ofFn z.1.2.2)
        (probeValue R τ p x.form (z.rightTest R τ y)
          ((groupCoefficient α p (List.ofFn z.1.2.2)).1⁻¹*h)
          (firstProbe R τ x z.expandedOps) u) := by
  unfold productIntegrand evaluateExpandedCoefficient probeValue WordPoint.factor firstProbe
  dsimp only [WordPoint.rightTest,WordPoint.expandedOps,ChartTestValue.evaluate]
  rw [evaluateFirst_append,evaluateSecond_append,TestForm.evaluateFirstWord_charts,TestForm.evaluateSecondWord_charts,
    prefixAction_coefficient p h]
  simp only [Complex.coe_smul,map_smul,← mul_smul]
  congr 1
  ring

variable [Countable G] [CompleteSpace A]

theorem TestEq.prefix_integral (ha : IsAdmissible a) (hb : IsAdmissible b)
    (he : TestEq R τ α p a b) (z : WordPoint G s) :
    (∫ u, productIntegrand R τ p x y h (z,u) ∂wordMeasure G a) =
      ∫ u, productIntegrand R τ p x y h (z,u) ∂wordMeasure G b := by
  obtain ⟨h₁,h₂,heq⟩ := he.firstProbe R τ p (z.rightTest R τ y)
    ((groupCoefficient α p (List.ofFn z.1.2.2)).1⁻¹*h) ha hb x z.expandedOps
  simp_rw [productIntegrand_probeValue]
  rw [integral_smul,integral_smul,ContinuousLinearMap.integral_comp_comm _ h₁,
    ContinuousLinearMap.integral_comp_comm _ h₂,heq]

theorem TestEq.mul_left (hp : p*p=p) (ha : IsAdmissible a) (hb : IsAdmissible b)
    (he : TestEq R τ α p a b) (hs : IsAdmissible s) :
    TestEq R τ α p (mulRaw s a) (mulRaw s b) := by
  intro x y h
  rw [evaluateSeries_productIntegral R τ p x y h hp hs ha,evaluateSeries_productIntegral R τ p x y h hp hs hb]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => he.prefix_integral R τ p x y h ha hb z)

theorem testMulCongruence (hp : p*p=p) (hstar : TestStarCongruence R τ α p) :
    TestMulCongruence R τ α p := by
  intro a b c d hab hcd
  have hac : TestEq R τ α p (a.mul c).star.1 (b.mul c).star.1 := by
    have h := (hstar a b hab).mul_left R τ p hp a.star.2 b.star.2 c.star.2
    intro u v k
    exact (evaluateSeries_rawPerm (R.connection τ) α p (rawPerm_star_mul a.1 c.1) u v k).trans
      ((h u v k).trans (evaluateSeries_rawPerm (R.connection τ) α p (rawPerm_star_mul b.1 c.1) u v k).symm)
  have hac' := hstar _ _ hac
  change TestEq R τ α p (starRaw (starRaw (mulRaw a.1 c.1))) (starRaw (starRaw (mulRaw b.1 c.1))) at hac'
  rw [starRaw_starRaw,starRaw_starRaw] at hac'
  exact fun u v k => (hac' u v k).trans (hcd.mul_left R τ p hp c.2 d.2 b.2 u v k)

end Novikov.PathCalculus

namespace Novikov.Cut

open Bost PathCalculus
open scoped Matrix Matrix.Norms.Operator

variable {G A : Type*} [Group G] [Countable G] [NonUnitalCStarAlgebra A]
    {α : IsometricAction ℂ G A} {d : Type} [Fintype d] [DecidableEq d]

theorem operator_test_mul [α.PreservesStar] (p : Matrix d d (CutAlgebra α))
    (J : Matrix d d ℂ) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hp : pᴴ*Moment.scalarPairing J=Moment.scalarPairing J*p) (hidem : p*p=p)
    (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) :
    TestMulCongruence R τ (wordAction α d) (coefficientLift α d p) :=
  testMulCongruence R τ (coefficientLift α d p)
    ((map_mul (coefficientLift α d) p p).symm.trans (congrArg (coefficientLift α d) hidem))
    (operator_test_star p J hJ hJJ hp R τ)

end Novikov.Cut
