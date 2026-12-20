module

public import NovikovDefinitions.Calculus
public import Novikov.OperatorNormalForm

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open IntegratedWords SkewMonoidAlgebra

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {R : RegularPathConnection G} {τ : Set.Icc (0:ℝ) 1}
    {α : Bost.IsometricAction ℂ G A} {p : Bost.CrossedProduct α}

local instance instRealSeriesCalculus : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

theorem evaluateParityOperator_outer (hm : TestMulCongruence R τ α p) (g : ParityIndex)
    (x y : ChartTestValue G) (t : G) :
    letI := operatorRing hm
    evaluateParityOperator (R:=R) (τ:=τ) (α:=α) (p:=p) (outerParity g) x y t =
      rightParityOutput g y • identityTestValue (rightParityInput g x) y t := by
  classical
  let instR := operatorRing hm
  unfold evaluateParityOperator outerParity
  rw [Finset.sum_eq_single g]
  · simp only [coeff_single, Finsupp.single_eq_same, Prod.fst_one, Prod.snd_one, one_smul]
    change _ • (evaluateSeries _ _ _ oneRaw _ _ _ + _) = _
    rw [add_sub_cancel]
  · intro j _ hj
    simp [coeff_single, Ne.symm hj]
  · simp

variable [Countable G]

def testedLinear (hm : TestMulCongruence R τ α p) (hi : p*p=p) (J : CoefficientAdjoint α p) :
    letI := projectionOperatorRing hm
    letI := testedOperatorRing hm hi J
    letI := testedOperatorAlgebra hm hi J
    letI : Module ℝ (TestedOperatorAlgebra hm hi) := Algebra.toModule
    TestedOperatorAlgebra hm hi →ₗ[ℝ] (ChartTestValue G → ChartTestValue G → G → A) := by
  let inst0 := projectionOperatorRing hm
  let inst1 := testedOperatorRing hm hi J
  let inst2 := testedOperatorAlgebra hm hi J
  let instM : Module ℝ (TestedOperatorAlgebra hm hi) := Algebra.toModule
  refine { toFun := testedOperatorValue hm hi J, map_add' := ?_, map_smul' := ?_ }
  · intro a b
    obtain ⟨f,rfl⟩ := testedOperator_surjective hm hi J a
    obtain ⟨g,rfl⟩ := testedOperator_surjective hm hi J b
    exact (parityTestLinear (R:=R) (τ:=τ) (α:=α) (p:=p)).map_add f g
  · intro r a
    obtain ⟨f,rfl⟩ := testedOperator_surjective hm hi J a
    exact (parityTestLinear (R:=R) (τ:=τ) (α:=α) (p:=p)).map_smul r f

def testedSigns (hm : TestMulCongruence R τ α p) (hi : p*p=p) (J : CoefficientAdjoint α p) :
    letI := projectionOperatorRing hm
    letI := testedOperatorRing hm hi J
    ParityIndex →* TestedOperatorAlgebra hm hi := by
  letI := operatorRing hm
  letI := projectionOperatorAction hm
  let inst0 := projectionOperatorRing hm
  let inst1 := testedOperatorRing hm hi J
  exact {
    toFun := fun g => testedOperator hm hi J (outerParity g)
    map_one' := (testedOperator hm hi J).map_one
    map_mul' := fun g k => by rw [← map_mul, outerParity_mul]
  }

def testedSeries (hm : TestMulCongruence R τ α p) (hi : p*p=p) (J : CoefficientAdjoint α p)
    (a : AdmissibleSeries) : TestedOperatorAlgebra hm hi := by
  let inst0 := projectionOperatorRing hm
  let inst1 := testedOperatorRing hm hi J
  exact testedOperator hm hi J (parityCorner (ofSeries R τ α p a))

def testedSeriesCalculus (hm : TestMulCongruence R τ α p) (hi : p*p=p) (J : CoefficientAdjoint α p) :
    letI := projectionOperatorRing hm
    letI := testedOperatorRing hm hi J
    letI := testedOperatorAlgebra hm hi J
    letI := testedOperatorStar hm hi J
    letI := testedOperatorStarModule hm hi J
    SeriesCalculus R τ α p (TestedOperatorAlgebra hm hi) := by
  let hs := J.starCongruence R τ
  letI := operatorRing hm
  letI := operatorStarRing hm hs
  letI := projectionOperatorAction hm
  let inst0 := projectionOperatorRing hm
  letI := projectionOperatorStar hm hs
  let inst1 := testedOperatorRing hm hi J
  let inst2 := testedOperatorAlgebra hm hi J
  let inst3 := testedOperatorStar hm hi J
  let inst4 := testedOperatorStarModule hm hi J
  refine {
    testParity := TestForm.parity
    parity_formula := fun _ => rfl
    value := testedLinear hm hi J
    faithful := ?_
    series := testedSeries hm hi J
    signs := testedSigns hm hi J
    signs_star := ?_
    signs_value := fun g x y t => evaluateParityOperator_outer hm g x y t
    series_value := fun a x y t => evaluateParityOperator_corner (ofSeries R τ α p a) x y t
    series_parity := ?_
    series_mul := ?_
    series_star := ?_
  }
  · intro a b hab
    obtain ⟨f,rfl⟩ := testedOperator_surjective hm hi J a
    obtain ⟨g,rfl⟩ := testedOperator_surjective hm hi J b
    exact (testedOperator_eq_iff hm hi J f g).2 fun x y t => congrFun (congrFun (congrFun hab x) y) t
  · intro g
    change star (testedOperator hm hi J (outerParity g)) = testedOperator hm hi J (outerParity (paritySwap g))
    rw [testedOperator_star_mk]
    exact congrArg (testedOperator hm hi J) (outerParity_star g)
  · intro a g x y t
    change testedOperatorValue hm hi J
      (testedOperator hm hi J (parityCorner (ofSeries R τ α p a)) * testedOperator hm hi J (outerParity g)) x y t = _
    rw [← map_mul,parityCorner_outerParity]
    exact evaluateParityOperator_single (ofSeries R τ α p a) g x y t
  · intro a b
    refine ⟨(a.mul b).2,?_⟩
    change testedOperator hm hi J (parityCorner (ofSeries R τ α p (a.mul b))) =
      testedOperator hm hi J (parityCorner (ofSeries R τ α p a)) *
      testedOperator hm hi J (parityCorner (ofSeries R τ α p b))
    rw [ofSeries_mul hm,parityCorner_mul,map_mul]
  · intro a
    refine ⟨a.star.2,?_⟩
    change testedOperator hm hi J (parityCorner (ofSeries R τ α p a.star)) =
      star (testedOperator hm hi J (parityCorner (ofSeries R τ α p a)))
    rw [ofSeries_star hs,testedOperator_star_mk]
    exact congrArg (testedOperator hm hi J) (parityCorner_star (ofSeries R τ α p a)).symm

theorem hasNormalCalculus (hm : TestMulCongruence R τ α p) (hi : p*p=p)
    (J : CoefficientAdjoint α p) : HasNormalCalculus R τ α p := by
  let inst0 := projectionOperatorRing hm
  let inst1 := testedOperatorRing hm hi J
  let inst2 := testedOperatorAlgebra hm hi J
  let inst3 := testedOperatorStar hm hi J
  let inst4 := testedOperatorStarModule hm hi J
  have H := fullCalculus hm hi J
  exact ⟨TestedOperatorAlgebra hm hi, inferInstance, inferInstance, inferInstance, inferInstance, ⟨{
    toSeriesCalculus := testedSeriesCalculus hm hi J
    normal_representative := H.normal_representative
    timeIdeal := testedTimeIdeal hm hi J
    time_ideal_membership := H.time_ideal_membership
    time_ideals_twoSided := H.time_ideals_twoSided
    time_ideals_star := H.time_ideals_star
    time_product_normal_representative := H.time_product_normal_representative
  }⟩⟩

end Novikov.PathCalculus
