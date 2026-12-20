module

public import Novikov.PairWordDensity
public import Novikov.WordCostIntegrable
public import Novikov.WordCoefficientContinuous
public import Novikov.WordIntegralSeries
public import Novikov.SampleIntegral

@[expose] public section

noncomputable section

namespace Novikov.Sampling

open MeasureTheory MeasureTheory.VectorMeasure Set Function

variable {Ω X Y D : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup D] [CompleteSpace D]

theorem aestronglyMeasurable_vectorKernel_of_rect (ρ : Measure Ω) (K : Ω → VectorMeasure (X×Y) D)
    (hK : ∀ (S : Set X) (U : Set Y), MeasurableSet S → MeasurableSet U →
      AEStronglyMeasurable (fun u => K u (S ×ˢ U)) ρ)
    (E : Set (X×Y)) (hE : MeasurableSet E) : AEStronglyMeasurable (fun u => K u E) ρ := by
  induction E, hE using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty => simp [aestronglyMeasurable_const]
  | basic s hs =>
      obtain ⟨S,hS,U,hU,rfl⟩ := hs
      exact hK S U hS hU
  | compl s hs ih =>
      simp_rw [VectorMeasure.of_compl hs]
      exact ((hK univ univ MeasurableSet.univ MeasurableSet.univ).congr
        (ae_of_all ρ fun u => by rw [univ_prod_univ])).sub ih
  | iUnion f hd hm ih =>
      have he (u : Ω) : K u (⋃ i, f i) = ∑' i, K u (f i) := ((K u).m_iUnion hm hd).tsum_eq.symm
      simp_rw [he]
      exact AEStronglyMeasurable.tsum ih

end Novikov.Sampling

namespace Novikov.PathCalculus

open Bost Bost.Analytic Cut Sampling MeasureTheory MeasureTheory.VectorMeasure Set Function Filter IntegratedWords
open scoped Matrix.Norms.Operator Novikov.Cut ENNReal VectorMeasure Classical

variable {G A : Type*} {d : Type} [Group G] [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
  [Fintype d] [DecidableEq d] {l : RawSeries} {N : ℕ}
  (C : ChartConnection G) (weight : RowIndex G → ℝ) (p : Matrix d d (CutAlgebra α))

local notation "D" => Matrix d d (CutAlgebra α)
local instance pairCoeffNormed : NormedAddCommGroup D := Matrix.linftyOpNormedAddCommGroup
local instance pairCoeffAddCommMonoid : AddCommMonoid D := pairCoeffNormed.toAddCommGroup.toAddCommMonoid
local instance pairCoeffTopologicalSpace : TopologicalSpace D := pairCoeffNormed.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
local instance pairCoeffENorm : ESeminormedAddCommMonoid D := SeminormedAddCommGroup.toESeminormedAddCommMonoid
local instance pairCoeffComplete : CompleteSpace D := inferInstanceAs (CompleteSpace (d → d → CutAlgebra α))


def wordPairRow (x : WordPoint G l) (i : RowIndex G × RowIndex G) : VectorMeasure (RowIndex G × RowIndex G) D :=
  if h : x.active then pairWordRow C weight (x.side h .x) (x.side h .y) i (x.scalar • wordBlock p x.increments) else 0

theorem wordPairRow_rect (x : WordPoint G l) (i : RowIndex G × RowIndex G)
    (S U : Set (RowIndex G)) (hS : MeasurableSet S) (hU : MeasurableSet U) :
    wordPairRow C weight p x i (S ×ˢ U) =
      (sideSample x.1.term x.1.2.2 .x C i.1 weight S x.2 *
        sideSample x.1.term x.1.2.2 .y C i.2 weight U x.2) • (x.scalar • wordBlock p x.increments) := by
  by_cases hx : x.active
  · have ht : longTimes x.1.term x.2 := hx
    rw [wordPairRow,dite_eq_left hx,pairWordRow_rect _ _ _ _ _ _ _ _ hS hU]
    simp only [sideSample,dite_eq_left ht,WordPoint.side]
  · have ht : ¬longTimes x.1.term x.2 := hx
    simp [wordPairRow,hx,sideSample,ht]

theorem wordPairRow_sampleTerm {X : Type*} [Fintype X] (x : WordPoint G l) (s : PositionField G N)
    (cells : X → Set (RowIndex G)) (points : X → RowIndex G) (hcell : ∀ j, MeasurableSet (cells j))
    (i j : X×X) :
    (sampleTerm x C weight p s cells points).value i j =
      wordPairRow C weight p x (points i.1,points j.2) (cells j.1 ×ˢ cells i.2) := by
  by_cases hx : x.active
  · rw [sampleTerm,dite_eq_left hx,wordPairRow,dite_eq_left hx,
      pairWordRow_rect _ _ _ _ _ _ _ _ (hcell _) (hcell _)]
    unfold SampleSummand.value sampledWord pairedTensor
    simp only [Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,smul_smul]
    change (x.scalar * (x.side hx .x).weightedRows C weight (points i.1) (cells j.1) *
      (x.side hx .y).weightedRows C weight (points j.2) (cells i.2)) • wordBlock p x.increments = _
    congr 1
    ring
  · simp [sampleTerm,hx,emptySummand,SampleSummand.value,pairedTensor,wordPairRow]

variable [Countable G]

theorem wordPairRow_measurable (hl : IsAdmissible l) (hq : ∀ m,∀ q ∈ l m, NormalWord q.word)
    (hC : Invariant C) (hw : Measurable weight) (i : RowIndex G × RowIndex G)
    (E : Set (RowIndex G × RowIndex G)) (hE : MeasurableSet E) :
    AEStronglyMeasurable (fun x : WordPoint G l => wordPairRow C weight p x i E) (wordMeasure G l) := by
  apply aestronglyMeasurable_vectorKernel_of_rect (wordMeasure G l) _ _ E hE
  intro S U hS hU
  have h₁ : AEStronglyMeasurable (fun x : WordPoint G l => sideSample x.1.term x.1.2.2 .x C i.1 weight S x.2) (wordMeasure G l) :=
    aestronglyMeasurable_wordMeasure_iff.mpr fun k => (sideSample_aemeasurable k.term k.2.2 .x C i.1 hC (hq _ _ k.term_mem) weight hw S hS).aestronglyMeasurable
  have h₂ : AEStronglyMeasurable (fun x : WordPoint G l => sideSample x.1.term x.1.2.2 .y C i.2 weight U x.2) (wordMeasure G l) :=
    aestronglyMeasurable_wordMeasure_iff.mpr fun k => (sideSample_aemeasurable k.term k.2.2 .y C i.2 hC (hq _ _ k.term_mem) weight hw U hU).aestronglyMeasurable
  have ha : AEStronglyMeasurable (fun x : WordPoint G l => wordBlock p x.increments) (wordMeasure G l) :=
    aestronglyMeasurable_wordMeasure_iff.mpr fun k => aestronglyMeasurable_const (b := wordBlock p (List.ofFn k.2.2))
  simp_rw [wordPairRow_rect C weight p _ _ _ _ hS hU]
  exact (h₁.mul h₂).smul ((scalar_measurable hl).smul ha)

theorem wordPairRow_variation_le (s : PositionField G N) (r : ℝ) (x : WordPoint G l)
    (i : RowIndex G × RowIndex G) :
    (wordPairRow C weight p x i).variation univ ≤ ENNReal.ofReal (Fintype.card d) * absoluteTerm x C weight p s r none := by
  by_cases hx : x.active
  · rw [wordPairRow,dite_eq_left hx,pairWordRow_variation,enorm_smul,x.scalar_norm,absoluteTerm,dite_eq_left hx]
    let w := x.side hx .x
    let z := x.side hx .y
    have h₁ : (w.weightedRows C weight i.1).variation univ ≤ w.rowNorm C weight (fun _ => True) :=
      le_iSup₂_of_le i.1 trivial le_rfl
    have h₂ : (z.weightedRows C weight i.2).variation univ ≤ z.rowNorm C weight (fun _ => True) :=
      le_iSup₂_of_le i.2 trivial le_rfl
    have hc : ‖wordBlock p x.increments‖ₑ ≤ ENNReal.ofReal (Fintype.card d) * ENNReal.ofReal (blockNorm (wordBlock p x.increments)) := by
      rw [← ENNReal.ofReal_mul (by positivity),← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (op_le_blockNorm _)
    simp only [rowProduct,reduceCtorEq,ite_false]
    calc
      _ ≤ w.rowNorm C weight (fun _ => True) * z.rowNorm C weight (fun _ => True) *
          (‖x.1.term.multiplier x.2‖ₑ * (ENNReal.ofReal (Fintype.card d) * ENNReal.ofReal (blockNorm (wordBlock p x.increments)))) := by gcongr
      _ = _ := by ring
  · simp [wordPairRow,absoluteTerm,hx]

variable (s : PositionField G N) (r : ℝ) (dG : G→G→ℝ) (κ ζ : ℝ) (n : ℕ)

local notation "wt" => RowIndex.weight κ ζ n (pathVariation dG)
local notation "cost" => fun x : WordPoint G l => (Fintype.card d : ℝ) * ENNReal.toReal (absoluteTerm x C wt p s r none)
local notation "terms" => wordMeasure G l

variable (hl : IsAdmissible l) (hq : ∀ m,∀ q ∈ l m, NormalWord q.word) (hC : Invariant C)
    (hb : absoluteSum C (RowIndex.weight κ ζ n (pathVariation dG)) p s r none l ≠ ∞)

include hl hq hC hb in
theorem wordPairRow_cost_integrable : Integrable cost terms :=
  absoluteCost_integrable C p s r dG κ ζ n hl hq hC hb

include hl hq hC hb in
theorem wordPairRow_cost_bound (i : RowIndex G × RowIndex G) :
    ∀ᵐ x ∂terms, 0 ≤ cost x ∧ (wordPairRow C wt p x i).variation univ ≤ ENNReal.ofReal (cost x) := by
  filter_upwards [absoluteCost_ae_ne_top C p s r dG κ ζ n hl hq hC hb] with x hx
  refine ⟨by positivity,(wordPairRow_variation_le C wt p s r x i).trans_eq ?_⟩
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal hx.ne]

include hl hq hC hb in
def integratedWordPairRow (i : RowIndex G × RowIndex G) : VectorMeasure (RowIndex G × RowIndex G) D :=
  integralRow terms (fun x => wordPairRow C wt p x i)
    (wordPairRow_measurable C wt p hl hq hC (pathWeight_measurable dG κ ζ n) i) cost
    (wordPairRow_cost_integrable C p s r dG κ ζ n hl hq hC hb)
    (wordPairRow_cost_bound C p s r dG κ ζ n hl hq hC hb i)

include hl hq hC hb in
theorem integratedWordPairRow_finite (i : RowIndex G × RowIndex G) :
    IsFiniteMeasure (integratedWordPairRow C p s r dG κ ζ n hl hq hC hb i).variation := by
  exact ⟨(integralRow_variation _ _ _ _ _ _).trans_lt ENNReal.ofReal_lt_top⟩

include hl hq hC hb in
theorem integratedWordPairRow_sampleTerm {X : Type*} [Fintype X]
    (cells : X → Set (RowIndex G)) (points : X → RowIndex G) (hcell : ∀ j, MeasurableSet (cells j))
    (i j : X×X) :
    integratedWordPairRow C p s r dG κ ζ n hl hq hC hb (points i.1,points j.2) (cells j.1 ×ˢ cells i.2) =
      ∫ x : WordPoint G l, (sampleTerm x C wt p s cells points).value i j ∂terms := by
  rw [integratedWordPairRow,integralRow_apply]
  exact MeasureTheory.integral_congr_ae (ae_of_all _ fun x => (wordPairRow_sampleTerm C wt p x s cells points hcell i j).symm)

theorem wordPairRow_removeWeight (hpos : ∀ j, 0<weight j) (x : WordPoint G l)
    (i : RowIndex G × RowIndex G) :
    differentialMeasure (wordPairRow C weight p x i) (inversePairWeight weight i) =
      wordPairRow C (fun _ => 1) p x i := by
  by_cases hx : x.active
  · simp only [wordPairRow,dite_eq_left hx]
    exact pairWordRow_removeWeight C weight hpos (x.side hx .x) (x.side hx .y) i _
  · simp [wordPairRow,hx,differentialMeasure]

include hl hq hC hb in
theorem integratedWordPairRow_inverse_test (hw : ∀ j, 1≤wt j) (i : RowIndex G × RowIndex G)
    (f : RowIndex G × RowIndex G → ℝ) (hf : Measurable f) (B : ℝ) (hB : 0≤B)
    (hfB : ∀ j, ‖f j‖≤B) :
    (∫ᵛ j, f j ∂•(differentialMeasure (integratedWordPairRow C p s r dG κ ζ n hl hq hC hb i) (inversePairWeight wt i))) =
      ∫ x : WordPoint G l, (∫ᵛ j, f j ∂•(wordPairRow C (fun _ => 1) p x i)) ∂terms := by
  let η := inversePairWeight wt i
  let B' := wt i.1 * wt i.2
  have hη : Measurable η := inversePairWeight_measurable wt (pathWeight_measurable dG κ ζ n) i
  have hB' : 0≤B' := mul_nonneg (by linarith [hw i.1]) (by linarith [hw i.2])
  have hηB : ∀ j, ‖η j‖≤B' := inversePairWeight_bound wt hw i
  unfold integratedWordPairRow
  rw [integralRow_density _ _ _ _ _ _ η hη B' hB' hηB,
      integralRow_integral_bounded _ _ _ _ _ _ f hf B hB hfB]
  apply MeasureTheory.integral_congr_ae
  exact ae_of_all _ fun x => by
    dsimp only [η]
    rw [wordPairRow_removeWeight C wt p (fun j => (zero_lt_one.trans_le (hw j))) x i]

def wordPairTestValue (x : WordPoint G l) (i : RowIndex G × RowIndex G) (F H : TestForm G) : D :=
  if hx : x.active then (i.1.eval ((x.side hx .x).operator C F.charts) *
    i.2.eval ((x.side hx .y).operator C H.charts)) • (x.scalar • wordBlock p x.increments) else 0

theorem wordPairRow_testValue (x : WordPoint G l) (hreg : RegularTimes x.2)
    (i : RowIndex G × RowIndex G) (F H : TestForm G) :
    (∫ᵛ j, j.1.eval F.charts * j.2.eval H.charts ∂•(wordPairRow C (fun _ => 1) p x i)) = wordPairTestValue C p x i F H := by
  by_cases hx : x.active
  · simp only [wordPairRow,wordPairTestValue,dite_eq_left hx]
    exact pairWordRow_test C (x.side hx .x) (x.side hx .y) i _ F H
      (kernelSide_valid x.1.2.2 hx.1 hx.2 hreg .x) (kernelSide_valid x.1.2.2 hx.1 hx.2 hreg .y)
  · simp [wordPairRow,wordPairTestValue,hx]

include hl hq hC hb in
theorem integratedWordPairRow_testValue (hw : ∀ j, 1≤wt j) (i : RowIndex G × RowIndex G) (F H : TestForm G)
    (hf : Measurable (fun j : RowIndex G × RowIndex G => j.1.eval F.charts * j.2.eval H.charts))
    (B : ℝ) (hB : 0≤B) (hfB : ∀ j : RowIndex G × RowIndex G, ‖j.1.eval F.charts * j.2.eval H.charts‖≤B) :
    (∫ᵛ j, j.1.eval F.charts * j.2.eval H.charts ∂•(differentialMeasure (integratedWordPairRow C p s r dG κ ζ n hl hq hC hb i) (inversePairWeight wt i))) =
      ∫ x : WordPoint G l, wordPairTestValue C p x i F H ∂terms := by
  rw [integratedWordPairRow_inverse_test C p s r dG κ ζ n hl hq hC hb hw i _ hf B hB hfB]
  apply MeasureTheory.integral_congr_ae
  have hreg : ∀ᵐ x : WordPoint G l ∂terms, RegularTimes x.2 := ae_wordMeasure_iff.mpr fun k => regularTimes_ae k.1
  exact hreg.mono fun x hx => wordPairRow_testValue C p x hx i F H

include hl hq hC hb in
theorem wordPairTestValue_integrable (hw : ∀ j, 1 ≤ wt j) (i : RowIndex G × RowIndex G) (F H : TestForm G)
    (hf : Measurable (fun j : RowIndex G × RowIndex G => j.1.eval F.charts * j.2.eval H.charts))
    (B : ℝ) (hB : 0 ≤ B) (hfB : ∀ j : RowIndex G × RowIndex G, ‖j.1.eval F.charts * j.2.eval H.charts‖≤B) :
    Integrable (fun x => wordPairTestValue C p x i F H) terms := by
  let η := inversePairWeight wt i
  let B' := wt i.1 * wt i.2
  let K : WordPoint G l → VectorMeasure (RowIndex G × RowIndex G) D := fun x => wordPairRow C wt p x i
  let K' := fun x => differentialMeasure (K x) η
  let M' := fun x : WordPoint G l => B' * cost x
  let f := fun j : RowIndex G × RowIndex G => j.1.eval F.charts * j.2.eval H.charts
  have hη : Measurable η := inversePairWeight_measurable wt (pathWeight_measurable dG κ ζ n) i
  have hB' : 0≤B' := mul_nonneg (by linarith [hw i.1]) (by linarith [hw i.2])
  have hηB : ∀ j, ‖η j‖≤B' := inversePairWeight_bound wt hw i
  have hK := wordPairRow_measurable C wt p hl hq hC (pathWeight_measurable dG κ ζ n) i
  have hM := wordPairRow_cost_integrable C p s r dG κ ζ n hl hq hC hb
  have hbound := wordPairRow_cost_bound C p s r dG κ ζ n hl hq hC hb i
  have hm' : Integrable M' terms := hM.const_mul _
  have hK' : ∀ E : Set (RowIndex G × RowIndex G), MeasurableSet E → AEStronglyMeasurable (fun u => K' u E) terms :=
    integralRow_density_measurable terms K hK cost hM hbound η hη B' hB' hηB
  have hbound' : ∀ᵐ x ∂terms, 0≤M' x ∧ (K' x).variation univ ≤ ENNReal.ofReal (M' x) :=
    integralRow_density_bound terms K cost hbound η hη B' hB' hηB
  have hi : Integrable (fun x => ∫ᵛ j, f j ∂•(K' x)) terms :=
    ((hm'.const_mul (B*‖ContinuousLinearMap.lsmul ℝ ℝ (E := D)‖)).mono'
      (integralRow_bounded_measurable terms K' hK' M' hm' hbound' f hf B hB hfB)
      (integralRow_integral_bound terms K' M' hbound' f B hB hfB))
  have hreg : ∀ᵐ x : WordPoint G l ∂terms, RegularTimes x.2 := ae_wordMeasure_iff.mpr fun k => regularTimes_ae k.1
  exact hi.congr (hreg.mono fun x hx => by
    dsimp only [K',K,η,f]
    rw [wordPairRow_removeWeight C wt p (fun j => zero_lt_one.trans_le (hw j)) x i]
    exact wordPairRow_testValue C p x hx i F H)

theorem wordPairTestValue_coefficient (x : WordPoint G l) (hSupport : ∀ t, HasSideSupport l t 2)
    (hu : x.2 ∈ orthant x.1.1) (hreg : RegularTimes x.2) (hq : NormalWord x.1.term.word) (hC : Invariant C)
    (i : RowIndex G × RowIndex G) (F H : TestForm G) (h : G) :
    coefficientLiftCLM h (wordPairTestValue C p x i F H) = ((x.1.term.multiplier x.2 : ℝ) : ℂ) •
      evaluateTerm C (wordAction α d) (coefficientLift α d p) x.1.term x.2 x.1.2.2 (i.1.test F) (i.2.test H) h := by
  by_cases hx : x.active
  · rw [wordPairTestValue,dite_eq_left hx,_root_.map_smul,_root_.map_smul,coefficientLiftCLM_apply,
      evaluateTerm_kernel x.1.2.2 hx.1 hx.2 hreg hq hC]
    rw [(x.side hx .x).integral_representation C i.1 F (kernelSide_valid x.1.2.2 hx.1 hx.2 hreg .x),
      (x.side hx .y).integral_representation C i.2 H (kernelSide_valid x.1.2.2 hx.1 hx.2 hreg .y)]
    change ((_ : ℝ) : ℂ) • (((x.scalar : ℝ) : ℂ) • coefficientLift α d (wordBlock p x.increments) h) = _
    simp only [smul_smul,WordPoint.scalar,WordPoint.increments,WordPoint.side,Complex.ofReal_mul]
    congr 1
    ring
  · have hm : x.1.term.multiplier x.2 = 0 := by
      by_contra hn
      exact hx (x.active_of_ne hSupport hu hn)
    simp [wordPairTestValue,hx,hm]

include hl hq hC hb in
theorem integratedWordPairRow_evaluateSeries_coeff (hw : ∀ j, 1≤wt j) (hSupport : ∀ t, HasSideSupport l t 2)
    (i : RowIndex G × RowIndex G) (F H : TestForm G)
    (hf : Measurable (fun j : RowIndex G × RowIndex G => j.1.eval F.charts * j.2.eval H.charts))
    (B : ℝ) (hB : 0 ≤ B) (hfB : ∀ j : RowIndex G × RowIndex G, ‖j.1.eval F.charts * j.2.eval H.charts‖≤B)
    (h : G) :
    coefficientLiftCLM h (∫ᵛ j, j.1.eval F.charts * j.2.eval H.charts ∂•
      (differentialMeasure (integratedWordPairRow C p s r dG κ ζ n hl hq hC hb i) (inversePairWeight wt i))) =
    evaluateSeries C (wordAction α d) (coefficientLift α d p) l (i.1.test F) (i.2.test H) h := by
  let : NormedAddCommGroup (Matrix d d (BanachUnitization ℂ A)) := Matrix.linftyOpNormedAddCommGroup
  let : ESeminormedAddCommMonoid (Matrix d d (BanachUnitization ℂ A)) := SeminormedAddCommGroup.toESeminormedAddCommMonoid
  let : CompleteSpace (Matrix d d (BanachUnitization ℂ A)) := inferInstanceAs (CompleteSpace (d → d → BanachUnitization ℂ A))
  have htest := wordPairTestValue_integrable C p s r dG κ ζ n hl hq hC hb hw i F H hf B hB hfB
  rw [integratedWordPairRow_testValue C p s r dG κ ζ n hl hq hC hb hw i F H hf B hB hfB]
  let L : D →L[ℝ] Matrix d d (BanachUnitization ℂ A) := coefficientLiftCLM h
  let f := fun x : WordPoint G l => L (wordPairTestValue C p x i F H)
  have hfi : Integrable f terms := L.integrable_comp htest
  have he : L (∫ x, wordPairTestValue C p x i F H ∂terms) = ∫ x, f x ∂terms :=
    (L.integral_comp_comm htest).symm
  change L (∫ x, wordPairTestValue C p x i F H ∂terms) = _
  rw [he]
  rw [integral_wordMeasure_eq hfi,evaluateSeries]
  apply tsum_congr
  intro m
  rw [← List.ofFn_getElem_eq_map,List.sum_ofFn]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold evaluateIntegratedWord
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ae_restrict_mem (orthant_measurable m),regularTimes_ae m] with u hu hr
  rw [← tsum_const_smul'']
  apply tsum_congr
  intro g
  exact wordPairTestValue_coefficient C p (⟨⟨m,j,g⟩,u⟩ : WordPoint G l) hSupport hu hr
    (hq m _ (List.get_mem _ _)) hC i F H h

include hl hq hC hb in
theorem integratedWordPairRow_eq_of_tests (hweight : ∀ j, 1≤wt j) (hSupport : ∀ t, HasSideSupport l t 2)
    (l' : RawSeries) (hl' : IsAdmissible l') (hq' : ∀ m,∀ q∈l' m, NormalWord q.word)
    (hb' : absoluteSum C (RowIndex.weight κ ζ n (pathVariation dG)) p s r none l' ≠ ∞)
    (hSupport' : ∀ t, HasSideSupport l' t 2) (i : RowIndex G × RowIndex G)
    (he : ∀ (F H : TestForm G) (h : G),
      evaluateSeries C (wordAction α d) (coefficientLift α d p) l (i.1.test F) (i.2.test H) h =
      evaluateSeries C (wordAction α d) (coefficientLift α d p) l' (i.1.test F) (i.2.test H) h) :
    integratedWordPairRow C p s r dG κ ζ n hl hq hC hb i =
      integratedWordPairRow C p s r dG κ ζ n hl' hq' hC hb' i := by
  let μ := integratedWordPairRow C p s r dG κ ζ n hl hq hC hb i
  let ν := integratedWordPairRow C p s r dG κ ζ n hl' hq' hC hb' i
  let : IsFiniteMeasure μ.variation := integratedWordPairRow_finite C p s r dG κ ζ n hl hq hC hb i
  let : IsFiniteMeasure ν.variation := integratedWordPairRow_finite C p s r dG κ ζ n hl' hq' hC hb' i
  change μ=ν
  apply separation_inverse_weighted μ ν wt (pathWeight_measurable dG κ ζ n) hweight i
  intro F H hf ⟨B,hB⟩
  have hB₀ : 0≤B := (norm_nonneg _).trans (hB i)
  apply coefficientLift_injective α d
  apply CrossedProduct.ext
  intro h
  change coefficientLiftCLM h (∫ᵛ j, j.1.eval F.charts*j.2.eval H.charts ∂•
      (differentialMeasure μ (inversePairWeight wt i))) =
    coefficientLiftCLM h (∫ᵛ j, j.1.eval F.charts*j.2.eval H.charts ∂•
      (differentialMeasure ν (inversePairWeight wt i)))
  rw [show μ = integratedWordPairRow C p s r dG κ ζ n hl hq hC hb i from rfl,
    show ν = integratedWordPairRow C p s r dG κ ζ n hl' hq' hC hb' i from rfl,
    integratedWordPairRow_evaluateSeries_coeff C p s r dG κ ζ n hl hq hC hb hweight hSupport i F H hf B hB₀ hB h,
    integratedWordPairRow_evaluateSeries_coeff C p s r dG κ ζ n hl' hq' hC hb' hweight hSupport' i F H hf B hB₀ hB h]
  exact he F H h


section MatrixSample

variable {X : Type*} [Fintype X]

attribute [local instance] transferMatrixNorm transferMatrixENorm transferMatrixComplete

def sampleEntryCLM (i j : X × X) : TransferMatrix α X d →L[ℝ] D :=
  LinearMap.mkContinuous
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun M => by rw [one_mul]; exact norm_entry_le_op M i j)

include hl hq hC hb in
theorem sampledSeries_eq_of_tests (hweight : ∀ j, 1≤wt j) (hSupport : ∀ t, HasSideSupport l t 2)
    (l' : RawSeries) (hl' : IsAdmissible l') (hq' : ∀ m,∀ q∈l' m, NormalWord q.word)
    (hb' : absoluteSum C (RowIndex.weight κ ζ n (pathVariation dG)) p s r none l' ≠ ∞)
    (hSupport' : ∀ t, HasSideSupport l' t 2)
    (he : ∀ (i : RowIndex G × RowIndex G) (F H : TestForm G) (h : G),
      evaluateSeries C (wordAction α d) (coefficientLift α d p) l (i.1.test F) (i.2.test H) h =
      evaluateSeries C (wordAction α d) (coefficientLift α d p) l' (i.1.test F) (i.2.test H) h)
    (cells : X → Set (RowIndex G)) (points : X → RowIndex G) (hcell : ∀ j, MeasurableSet (cells j))
    (hd : Pairwise (Disjoint on cells)) :
    ∫ x : WordPoint G l, (sampleTerm x C wt p s cells points).value ∂wordMeasure G l =
      ∫ x : WordPoint G l', (sampleTerm x C wt p s cells points).value ∂wordMeasure G l' := by
  have h1 := sampleTerm_integrable C wt s r cells points p hl hq hC (pathWeight_measurable dG κ ζ n) hcell hd hb
  have h2 := sampleTerm_integrable C wt s r cells points p hl' hq' hC (pathWeight_measurable dG κ ζ n) hcell hd hb'
  apply Matrix.ext
  intro i j
  let L : TransferMatrix α X d →L[ℝ] D := sampleEntryCLM i j
  change L (∫ x : WordPoint G l, (sampleTerm x C wt p s cells points).value ∂wordMeasure G l) =
    L (∫ x : WordPoint G l', (sampleTerm x C wt p s cells points).value ∂wordMeasure G l')
  calc
    _ = ∫ x : WordPoint G l, L ((sampleTerm x C wt p s cells points).value) ∂wordMeasure G l :=
      (L.integral_comp_comm h1).symm
    _ = ∫ x : WordPoint G l', L ((sampleTerm x C wt p s cells points).value) ∂wordMeasure G l' := by
      change (∫ x : WordPoint G l, (sampleTerm x C wt p s cells points).value i j ∂wordMeasure G l) =
        (∫ x : WordPoint G l', (sampleTerm x C wt p s cells points).value i j ∂wordMeasure G l')
      rw [← integratedWordPairRow_sampleTerm C p s r dG κ ζ n hl hq hC hb cells points hcell i j,
        ← integratedWordPairRow_sampleTerm C p s r dG κ ζ n hl' hq' hC hb' cells points hcell i j,
        integratedWordPairRow_eq_of_tests C p s r dG κ ζ n hl hq hC hb hweight hSupport l' hl' hq' hb' hSupport'
          (points i.1,points j.2) (he (points i.1,points j.2))]
    _ = _ := L.integral_comp_comm h2

end MatrixSample

end Novikov.PathCalculus
