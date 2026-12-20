module

public import Novikov.WordProductMeasure
public import Novikov.ConcatIntegral

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Bost.Analytic Cut Sampling MeasureTheory MeasureTheory.VectorMeasure Set Function Filter IntegratedWords
open scoped Matrix.Norms.Operator Novikov.Cut ENNReal VectorMeasure Classical

variable {G A : Type*} {d : Type} [Group G] [Countable G] [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
  [Fintype d] [DecidableEq d] {l r : RawSeries} {N : ℕ}
  (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1) (p : Matrix d d (CutAlgebra α))
  (s : PositionField G N) (a : ℝ) (dG : G→G→ℝ) (κ ζ : ℝ) (k : ℕ)

local notation "D" => Matrix d d (CutAlgebra α)
local notation "C" => R.connection τ
local notation "μ" => Measure.prod (wordMeasure G l) (wordMeasure G r)
local notation "wt" => RowIndex.weight κ ζ k (pathVariation dG)
attribute [local instance] productCoeffNormed productCoeffAddCommMonoid productCoeffTopologicalSpace productCoeffENorm productCoeffComplete

local notation "cost" => wordProductCost (l:=l) (r:=r) R τ p s a dG κ ζ k

variable (hl : IsAdmissible l) (hr : IsAdmissible r)
    (hL : ∀ m,∀ q∈l m, NormalWord q.word) (hR : ∀ m,∀ q∈r m, NormalWord q.word)
    (hbL : absoluteSum (R.connection τ) (RowIndex.weight κ ζ k (pathVariation dG)) p s a none l ≠ ∞)
    (hbR : absoluteSum (R.connection τ) (RowIndex.weight κ ζ k (pathVariation dG)) p s a none r ≠ ∞)

include hl hr hL hR hbL hbR in
theorem wordProductTestValue_integrable (hw : ∀ j, 1≤wt j) (i : RowIndex G×RowIndex G) (F H : TestForm G)
    (hf : Measurable (fun j : RowIndex G×RowIndex G => j.1.eval F.charts*j.2.eval H.charts)) (B : ℝ) (hB : 0≤B)
    (hfB : ∀ j : RowIndex G×RowIndex G, ‖j.1.eval F.charts*j.2.eval H.charts‖≤B) :
    Integrable (fun z => wordProductTestValue R τ p z.1 z.2 i F H) μ := by
  let η := inversePairWeight wt i
  let B' := wt i.1 * wt i.2
  let K : WordPoint G l × WordPoint G r → VectorMeasure (RowIndex G×RowIndex G) D := fun z => wordProductPairRow R τ wt p z.1 z.2 i
  let K' := fun z => differentialMeasure (K z) η
  let M' := fun z => B' * cost z
  let f := fun j : RowIndex G×RowIndex G => j.1.eval F.charts*j.2.eval H.charts
  have hη : Measurable η := inversePairWeight_measurable wt (pathWeight_measurable dG κ ζ k) i
  have hB' : 0≤B' := mul_nonneg (by linarith [hw i.1]) (by linarith [hw i.2])
  have hηB : ∀ j, ‖η j‖≤B' := inversePairWeight_bound wt hw i
  have hK := wordProductPairRow_measurable R τ wt p hl hr hL hR (pathWeight_measurable dG κ ζ k) (fun j => (zero_lt_one.trans_le (hw j)).ne') i
  have hM := wordProductPairRow_cost_integrable R τ p s a dG κ ζ k hl hr hL hR hbL hbR
  have hbound := wordProductPairRow_cost_bound R τ p s a dG κ ζ k hl hr hL hR hbL hbR i
  have hm' : Integrable M' μ := hM.const_mul _
  have hK' : ∀ E : Set (RowIndex G×RowIndex G), MeasurableSet E → AEStronglyMeasurable (fun z => K' z E) μ :=
    integralRow_density_measurable μ K hK cost hM hbound η hη B' hB' hηB
  have hbound' : ∀ᵐ z ∂μ, 0≤M' z ∧ (K' z).variation univ ≤ ENNReal.ofReal (M' z) :=
    integralRow_density_bound μ K cost hbound η hη B' hB' hηB
  have hi : Integrable (fun z => ∫ᵛ j, f j ∂•(K' z)) μ := by
    refine (hm'.const_mul (B*‖ContinuousLinearMap.lsmul ℝ ℝ (E := D)‖)).mono'
      (integralRow_bounded_measurable μ K' hK' M' hm' hbound' f hf B hB hfB) ?_
    exact integralRow_integral_bound μ K' M' hbound' f B hB hfB
  refine hi.congr ?_
  have hreg : (∀ᵐ z : WordPoint G l×WordPoint G r ∂μ, RegularTimes z.1.2 ∧ RegularTimes z.2.2) :=
    ae_wordMeasure_prod_iff.mpr fun p => (Measure.quasiMeasurePreserving_fst.ae (regularTimes_ae p.1.1)).and
      (Measure.quasiMeasurePreserving_snd.ae (regularTimes_ae p.2.1))
  filter_upwards [hreg] with z hz
  change (∫ᵛ j, f j ∂•(differentialMeasure (wordProductPairRow R τ wt p z.1 z.2 i) η)) = _
  rw [wordProductPairRow_removeWeight R τ p dG κ ζ k (fun j => zero_lt_one.trans_le (hw j)) z.1 z.2 i]
  exact wordProductPairRow_testValue R τ p z.1 z.2 hz.1 hz.2 i F H

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Bost Bost.Analytic Cut Sampling MeasureTheory MeasureTheory.VectorMeasure Set Function Filter IntegratedWords
open scoped Matrix.Norms.Operator Novikov.Cut ENNReal VectorMeasure Classical

variable {G A : Type*} {d : Type} [Group G] [Countable G] [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
  [Fintype d] [DecidableEq d] {l r : RawSeries}
  (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1) (p : Matrix d d (CutAlgebra α))

local notation "C" => R.connection τ
attribute [local instance] productCoeffNormed productCoeffAddCommMonoid productCoeffTopologicalSpace productCoeffENorm productCoeffComplete

theorem wordProductTestValue_coefficient (x : WordPoint G l) (y : WordPoint G r)
    (hSupportL : ∀ t, HasSideSupport l t 2) (hSupportR : ∀ t, HasSideSupport r t 2)
    (hu : x.2∈orthant x.1.1) (hv : y.2∈orthant y.1.1)
    (hureg : RegularTimes x.2) (hvreg : RegularTimes y.2)
    (hL : NormalWord x.1.term.word) (hR : NormalWord y.1.term.word)
    (i : RowIndex G×RowIndex G) (F H : TestForm G) (h : G) :
    coefficientLiftCLM h (wordProductTestValue R τ p x y i F H) =
      (((x.1.term.multiplier x.2 * y.1.term.multiplier y.2 : ℝ):ℂ)) •
      evaluateExpandedCoefficient C (wordAction α d) (coefficientLift α d p)
        (expandWord (timeAssignment x.1.term.word x.2) x.1.2.2 ++ expandWord (timeAssignment y.1.term.word y.2) y.1.2.2)
        (x.increments++y.increments) (i.1.test F) (i.2.test H) h := by
  by_cases hx : x.active <;> by_cases hy : y.active
  · have he := evaluateExpandedProduct_measure x.1.term x.2 x.1.2.2 hu hx.2 y.1.term y.2 y.1.2.2 hv hy.2 R τ hL hR hureg hvreg p i.1 i.2 F H h
    rw [composedPairWordRow_test _ _ _ _ _ _ R τ F H (kernelSide_valid x.1.2.2 hu hx.2 hureg .x)
      (kernelSide_valid x.1.2.2 hu hx.2 hureg .y) (kernelSide_valid y.1.2.2 hv hy.2 hvreg .x)
      (kernelSide_valid y.1.2.2 hv hy.2 hvreg .y)] at he
    rw [wordProductTestValue,dite_eq_left hx,dite_eq_left hy,WordPoint.increments,WordPoint.increments,he]
    simp only [_root_.map_smul,coefficientLiftCLM_apply,WordPoint.scalar]
    simp only [← Complex.coe_smul,smul_smul,← Complex.ofReal_mul]
    let X := i.1.eval ((x.side hx .x).operator C ((y.side hy .x).operator C F.charts))
    let Y := i.2.eval ((y.side hy .y).operator C ((x.side hx .y).operator C H.charts))
    let B := coefficientLift α d (wordBlock p (List.ofFn x.1.2.2) * wordBlock p (List.ofFn y.1.2.2)) h
    change (((X*Y)*((x.1.term.multiplier x.2*wordSign x.1.term x.2 x.1.2.2 .x*wordSign x.1.term x.2 x.1.2.2 .y)*
      (y.1.term.multiplier y.2*wordSign y.1.term y.2 y.1.2.2 .x*wordSign y.1.term y.2 y.1.2.2 .y)) : ℝ):ℂ) • B =
      (((x.1.term.multiplier x.2*y.1.term.multiplier y.2)*((X*Y)*((wordSign x.1.term x.2 x.1.2.2 .x*wordSign x.1.term x.2 x.1.2.2 .y)*
      (wordSign y.1.term y.2 y.1.2.2 .x*wordSign y.1.term y.2 y.1.2.2 .y))) : ℝ):ℂ) • B
    exact congrArg (fun z : ℝ => (z:ℂ) • B) (by ring)
  · have hm : y.1.term.multiplier y.2=0 := by by_contra hn; exact hy (y.active_of_ne hSupportR hv hn)
    simp [wordProductTestValue,hx,hy,hm]
  · have hm : x.1.term.multiplier x.2=0 := by by_contra hn; exact hx (x.active_of_ne hSupportL hu hn)
    simp [wordProductTestValue,hx,hm]
  · have hm : x.1.term.multiplier x.2=0 := by by_contra hn; exact hx (x.active_of_ne hSupportL hu hn)
    simp [wordProductTestValue,hx,hm]

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Bost Bost.Analytic Cut Sampling MeasureTheory MeasureTheory.VectorMeasure Set Function Filter IntegratedWords
open scoped Matrix.Norms.Operator Novikov.Cut ENNReal VectorMeasure Classical

variable {G A : Type*} {d : Type} [Group G] [Countable G] [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
  [Fintype d] [DecidableEq d] {l r : RawSeries}
  (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1) (p : Matrix d d (CutAlgebra α))

local notation "C" => R.connection τ
local notation "D" => Matrix d d (BanachUnitization ℂ A)
local instance prodEvalNormed : NormedAddCommGroup D := Matrix.linftyOpNormedAddCommGroup
local instance prodEvalAddCommMonoid : AddCommMonoid D := prodEvalNormed.toAddCommGroup.toAddCommMonoid
local instance prodEvalTopologicalSpace : TopologicalSpace D := prodEvalNormed.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
local instance prodEvalENorm : ESeminormedAddCommMonoid D := SeminormedAddCommGroup.toESeminormedAddCommMonoid
local instance prodEvalComplete : CompleteSpace D := inferInstanceAs (CompleteSpace (d → d → BanachUnitization ℂ A))

variable (hp : coefficientLift α d p * coefficientLift α d p = coefficientLift α d p)
    (hL : ∀ m,∀ q∈l m, NormalWord q.word) (hR : ∀ m,∀ q∈r m, NormalWord q.word)
    (hSupportL : ∀ t, HasSideSupport l t 2) (hSupportR : ∀ t, HasSideSupport r t 2)
    (i : RowIndex G×RowIndex G) (F H : TestForm G) (h : G)

def wordProductCoefficientValue (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1) (p : Matrix d d (CutAlgebra α))
    (i : RowIndex G×RowIndex G) (F H : TestForm G) (h : G) (z : WordPoint G l×WordPoint G r) : D :=
  coefficientLiftCLM h (wordProductTestValue R τ p z.1 z.2 i F H)

local notation "f" => wordProductCoefficientValue (l:=l) (r:=r) R τ p i F H h

include hp hL hR hSupportL hSupportR in
theorem productWordFiberIntegral_evaluateConcat (hf : Integrable f ((wordMeasure G l).prod (wordMeasure G r)))
    (z : ProductWordIndex l r) :
    productWordFiberIntegral f z = evaluateIntegratedWord C (wordAction α d) (coefficientLift α d p)
      (concatWord ((l z.2.1.val.1).get z.2.2.1) ((r z.2.1.val.2).get z.2.2.2)) (i.1.test F) (i.2.test H) h := by
  let m := z.2.1.val.1
  let n := z.2.1.val.2
  apply productWordFiberIntegral_of_expansion R τ (coefficientLift α d p) hp (i.1.test F) (i.2.test H) h hf z
  dsimp only
  intro u hu hreg g
  let x : WordPoint G l := ⟨⟨m,z.2.2.1,g.1⟩,frontTimes u⟩
  let y : WordPoint G r := ⟨⟨n,z.2.2.2,g.2⟩,backTimes u⟩
  exact wordProductTestValue_coefficient R τ p x y hSupportL hSupportR
      (fun j => hu (Fin.castAdd n j)) (fun j => hu (Fin.natAdd m j)) hreg.1 hreg.2
      (hL _ _ (List.get_mem _ _)) (hR _ _ (List.get_mem _ _)) i F H h

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Bost Bost.Analytic Cut Sampling MeasureTheory MeasureTheory.VectorMeasure Set Function Filter IntegratedWords
open scoped Matrix.Norms.Operator Novikov.Cut ENNReal VectorMeasure Classical

variable {G A : Type*} {d : Type} [Group G] [Countable G] [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
  [Fintype d] [DecidableEq d] {l r : RawSeries} {N : ℕ}
  (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1) (p : Matrix d d (CutAlgebra α))
  (s : PositionField G N) (a : ℝ) (dG : G→G→ℝ) (κ ζ : ℝ) (k : ℕ)

local notation "D" => Matrix d d (CutAlgebra α)
local notation "V" => Matrix d d (BanachUnitization ℂ A)
local notation "C" => R.connection τ
local notation "μ" => Measure.prod (wordMeasure G l) (wordMeasure G r)
local notation "wt" => RowIndex.weight κ ζ k (pathVariation dG)
attribute [local instance] productCoeffNormed productCoeffAddCommMonoid productCoeffTopologicalSpace productCoeffENorm productCoeffComplete

variable (hl : IsAdmissible l) (hr : IsAdmissible r)
    (hL : ∀ m,∀ q∈l m, NormalWord q.word) (hR : ∀ m,∀ q∈r m, NormalWord q.word)
    (hbL : absoluteSum (R.connection τ) (RowIndex.weight κ ζ k (pathVariation dG)) p s a none l ≠ ∞)
    (hbR : absoluteSum (R.connection τ) (RowIndex.weight κ ζ k (pathVariation dG)) p s a none r ≠ ∞)

include hl hr hL hR hbL hbR in
theorem integratedWordProductPairRow_evaluateMulRaw_coeff
    (hp : coefficientLift α d p * coefficientLift α d p = coefficientLift α d p)
    (hSupportL : ∀ t, HasSideSupport l t 2) (hSupportR : ∀ t, HasSideSupport r t 2)
    (hw : ∀ j, 1≤wt j) (i : RowIndex G×RowIndex G) (F H : TestForm G)
    (hf : Measurable (fun j : RowIndex G×RowIndex G => j.1.eval F.charts*j.2.eval H.charts)) (B : ℝ) (hB : 0≤B)
    (hfB : ∀ j : RowIndex G×RowIndex G, ‖j.1.eval F.charts*j.2.eval H.charts‖≤B) (h : G) :
    coefficientLiftCLM h (∫ᵛ j, j.1.eval F.charts*j.2.eval H.charts ∂•(differentialMeasure
      (integratedWordProductPairRow R τ p s a dG κ ζ k hl hr hL hR hbL hbR hw i) (inversePairWeight wt i))) =
    evaluateSeries C (wordAction α d) (coefficientLift α d p) (mulRaw l r) (i.1.test F) (i.2.test H) h := by
  let : NormedAddCommGroup V := Matrix.linftyOpNormedAddCommGroup
  let : ESeminormedAddCommMonoid V := SeminormedAddCommGroup.toESeminormedAddCommMonoid
  let : CompleteSpace V := inferInstanceAs (CompleteSpace (d→d→BanachUnitization ℂ A))
  let L : D →L[ℝ] V := coefficientLiftCLM h
  let f := fun z : WordPoint G l×WordPoint G r => L (wordProductTestValue R τ p z.1 z.2 i F H)
  have hi := wordProductTestValue_integrable R τ p s a dG κ ζ k hl hr hL hR hbL hbR hw i F H hf B hB hfB
  have hfi : Integrable f μ := L.integrable_comp hi
  rw [integratedWordProductPairRow_testValue R τ p s a dG κ ζ k hl hr hL hR hbL hbR hw i F H hf B hB hfB]
  change L (∫ z, wordProductTestValue R τ p z.1 z.2 i F H ∂μ) = _
  have he : L (∫ z, wordProductTestValue R τ p z.1 z.2 i F H ∂μ) = ∫ z, f z ∂μ := (L.integral_comp_comm hi).symm
  rw [he]
  rw [integral_wordMeasure_prod_grouped hfi,evaluateSeries_mulRaw_eq C (wordAction α d) (coefficientLift α d p) l r (i.1.test F) (i.2.test H) h]
  apply tsum_congr
  intro m
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  exact productWordFiberIntegral_evaluateConcat R τ p hp hL hR hSupportL hSupportR i F H h hfi ⟨m,z,j,j'⟩

end Novikov.PathCalculus
