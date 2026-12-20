module

public import Novikov.IntegratedProductEvaluation
public import Novikov.ProductSamplingMajorant

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Cut Sampling MeasureTheory MeasureTheory.VectorMeasure Set Function IntegratedWords
open scoped Classical ENNReal NNReal Matrix.Norms.Operator

variable {G A : Type*} [Group G] [Countable G] [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
    {d : Type} [Fintype d] [DecidableEq d] {l r : RawSeries} {N : ℕ}
    (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1) (p : Matrix d d (CutAlgebra α))
    (s : PositionField G N) (a : ℝ) (dG : G→G→ℝ) (κ ζ : ℝ) (k : ℕ)

local notation "C" => R.connection τ
local notation "wt" => RowIndex.weight κ ζ k (pathVariation dG)
local notation "D" => Matrix d d (CutAlgebra α)
local notation "μ" => Measure.prod (wordMeasure G l) (wordMeasure G r)
attribute [local instance] productCoeffNormed productCoeffAddCommMonoid productCoeffENorm productCoeffComplete

variable (hl : IsAdmissible l) (hr : IsAdmissible r)
    (hL : ∀ m,∀ q∈l m, NormalWord q.word) (hR : ∀ m,∀ q∈r m, NormalWord q.word)
    (hbL : absoluteSum (R.connection τ) (RowIndex.weight κ ζ k (pathVariation dG)) p s a none l ≠ ∞)
    (hbR : absoluteSum (R.connection τ) (RowIndex.weight κ ζ k (pathVariation dG)) p s a none r ≠ ∞)

include hl hr hL hR hbL hbR in
theorem integratedWordProductPairRow_eq_of_tests
    (hp : coefficientLift α d p * coefficientLift α d p = coefficientLift α d p)
    (hSupportL : ∀ t, HasSideSupport l t 2) (hSupportR : ∀ t, HasSideSupport r t 2)
    (hweight : ∀ j, 1≤wt j) (l' : RawSeries) (hl' : IsAdmissible l')
    (hq' : ∀ m,∀ q∈l' m, NormalWord q.word)
    (hb' : absoluteSum C wt p s a none l' ≠ ∞) (hSupport' : ∀ t, HasSideSupport l' t 2)
    (i : RowIndex G×RowIndex G)
    (he : ∀ (F H : TestForm G) (h : G), evaluateSeries C (wordAction α d) (coefficientLift α d p) (mulRaw l r) (i.1.test F) (i.2.test H) h =
      evaluateSeries C (wordAction α d) (coefficientLift α d p) l' (i.1.test F) (i.2.test H) h) :
    integratedWordProductPairRow R τ p s a dG κ ζ k hl hr hL hR hbL hbR hweight i =
      integratedWordPairRow C p s a dG κ ζ k hl' hq' (R.invariant τ) hb' i := by
  let L := integratedWordProductPairRow R τ p s a dG κ ζ k hl hr hL hR hbL hbR hweight i
  let M := integratedWordPairRow C p s a dG κ ζ k hl' hq' (R.invariant τ) hb' i
  let : IsFiniteMeasure L.variation := integratedWordProductPairRow_finite R τ p s a dG κ ζ k hl hr hL hR hbL hbR hweight i
  let : IsFiniteMeasure M.variation := integratedWordPairRow_finite C p s a dG κ ζ k hl' hq' (R.invariant τ) hb' i
  change L=M
  apply separation_inverse_weighted L M wt (pathWeight_measurable dG κ ζ k) hweight i
  intro F H hf ⟨B,hB⟩
  have hB₀ : 0≤B := (norm_nonneg _).trans (hB i)
  apply coefficientLift_injective α d
  apply CrossedProduct.ext
  intro h
  change coefficientLiftCLM h (∫ᵛ j, j.1.eval F.charts*j.2.eval H.charts ∂•(differentialMeasure L (inversePairWeight wt i))) =
    coefficientLiftCLM h (∫ᵛ j, j.1.eval F.charts*j.2.eval H.charts ∂•(differentialMeasure M (inversePairWeight wt i)))
  unfold L M
  rw [integratedWordProductPairRow_evaluateMulRaw_coeff R τ p s a dG κ ζ k hl hr hL hR hbL hbR hp hSupportL hSupportR hweight i F H hf B hB₀ hB h,
    integratedWordPairRow_evaluateSeries_coeff C p s a dG κ ζ k hl' hq' (R.invariant τ) hb' hweight hSupport' i F H hf B hB₀ hB h]
  exact he F H h

variable {X : Type*} [Fintype X] (cells : X→Set (RowIndex G)) (points : X→RowIndex G)

include hl hr hL hR hbL hbR in
omit [Fintype X] in
theorem integratedWordProductPairRow_sample (hw : ∀ j, 1≤wt j) (i j : X×X) :
    integratedWordProductPairRow R τ p s a dG κ ζ k hl hr hL hR hbL hbR hw (points i.1,points j.2) (cells j.1 ×ˢ cells i.2) =
      ∫ z : WordPoint G l×WordPoint G r, sampledWordProduct R τ wt p cells points z.1 z.2 i j ∂μ := by
  rw [integratedWordProductPairRow,integralRow_apply]
  rfl

attribute [local instance] transferMatrixNorm transferMatrixENorm transferMatrixComplete

include hl hr hL hR in
theorem sampledWordProduct_measurable (hw : ∀ j, 1≤wt j) (hC : ∀ j, MeasurableSet (cells j)) :
    AEStronglyMeasurable (fun z : WordPoint G l×WordPoint G r => sampledWordProduct R τ wt p cells points z.1 z.2) μ := by
  classical
  let f := fun z : WordPoint G l×WordPoint G r => sampledWordProduct R τ wt p cells points z.1 z.2
  have hf (i j : X×X) : AEStronglyMeasurable (fun z => f z i j) μ :=
    wordProductPairRow_measurable R τ wt p hl hr hL hR (pathWeight_measurable dG κ ζ k) (fun j => (zero_lt_one.trans_le (hw j)).ne')
      (points i.1,points j.2) _ ((hC j.1).prod (hC i.2))
  have he (z : WordPoint G l×WordPoint G r) : f z = ∑ i : X×X, ∑ j : X×X, Matrix.single i j (f z i j) := by
    apply Matrix.ext
    intro i j
    simp [Matrix.single_apply,Matrix.sum_apply,ite_and]
  change AEStronglyMeasurable f μ
  have he' : f = fun z => ∑ i : X×X, ∑ j : X×X, Matrix.single i j (f z i j) := funext he
  rw [he']
  apply Finset.aestronglyMeasurable_fun_sum
  intro i _
  apply Finset.aestronglyMeasurable_fun_sum
  intro j _
  have hc : Continuous (fun a : D => (Matrix.single i j a : TransferMatrix α X d)) := by
    apply continuous_matrix
    intro k l
    by_cases h : i=k ∧ j=l
    · simp only [Matrix.single_apply,h]; exact continuous_id
    · simp only [Matrix.single_apply,h,ite_false]; exact continuous_const
  exact hc.comp_aestronglyMeasurable (hf i j)

include hl hr hL hR hbL hbR cells points in
theorem sampledWordProduct_integrable (hw : ∀ j, 1≤wt j) (hC : ∀ j, MeasurableSet (cells j)) (hd : Pairwise (Disjoint on cells)) :
    Integrable (fun z : WordPoint G l×WordPoint G r => (sampledWordProduct R τ wt p cells points z.1 z.2 : TransferMatrix α X d)) μ := by
  have Hi := wordProductPairRow_cost_integrable R τ p s a dG κ ζ k hl hr hL hR hbL hbR
  apply Integrable.mono' (Hi.const_mul (Fintype.card (X×X):ℝ)) (sampledWordProduct_measurable R τ p dG κ ζ k hl hr hL hR cells points hw hC)
  have hL' := absoluteCost_ae_ne_top (l:=l) C p s a dG κ ζ k hl hL (R.invariant τ) hbL
  have hR' := absoluteCost_ae_ne_top (l:=r) C p s a dG κ ζ k hr hR (R.invariant τ) hbR
  have hfst : QuasiMeasurePreserving Prod.fst μ (wordMeasure G l) := Measure.quasiMeasurePreserving_fst
  have hsnd : QuasiMeasurePreserving Prod.snd μ (wordMeasure G r) := Measure.quasiMeasurePreserving_snd
  filter_upwards [hfst.ae hL',hsnd.ae hR'] with z h₁ h₂
  refine (opNorm_le_card_domNorm _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h := sampledWordProduct_enorm R τ wt p s cells points a z.1 z.2 hC hd
  have he : ENNReal.ofReal (wordProductCost R τ p s a dG κ ζ k z) =
      (ENNReal.ofReal (Fintype.card d))^2 * absoluteTerm z.1 C wt p s a none * absoluteTerm z.2 C wt p s a none := by
    unfold wordProductCost
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal h₁.ne,ENNReal.ofReal_toReal h₂.ne]
    ring
  exact (ENNReal.ofReal_le_ofReal_iff (by unfold wordProductCost; positivity)).mp (h.trans_eq he.symm)

include hl hr hL hR hbL hbR in
theorem sampledWordProduct_integral_eq_of_tests
    (hp : coefficientLift α d p * coefficientLift α d p = coefficientLift α d p)
    (hSupportL : ∀ t, HasSideSupport l t 2) (hSupportR : ∀ t, HasSideSupport r t 2)
    (hweight : ∀ j, 1≤wt j) (l' : RawSeries) (hl' : IsAdmissible l')
    (hq' : ∀ m,∀ q∈l' m, NormalWord q.word)
    (hb' : absoluteSum C wt p s a none l' ≠ ∞) (hSupport' : ∀ t, HasSideSupport l' t 2)
    (he : ∀ (i : RowIndex G×RowIndex G) (F H : TestForm G) (h : G),
      evaluateSeries C (wordAction α d) (coefficientLift α d p) (mulRaw l r) (i.1.test F) (i.2.test H) h =
      evaluateSeries C (wordAction α d) (coefficientLift α d p) l' (i.1.test F) (i.2.test H) h)
    (hC : ∀ j, MeasurableSet (cells j)) (hd : Pairwise (Disjoint on cells)) :
    (∫ z : WordPoint G l×WordPoint G r, sampledWordProduct R τ wt p cells points z.1 z.2 ∂μ) =
      ∫ x : WordPoint G l', (sampleTerm x C wt p s cells points).value ∂wordMeasure G l' := by
  have h1 := sampledWordProduct_integrable R τ p s a dG κ ζ k hl hr hL hR hbL hbR cells points hweight hC hd
  have h2 := sampleTerm_integrable C wt s a cells points p hl' hq' (R.invariant τ) (pathWeight_measurable dG κ ζ k) hC hd hb'
  apply Matrix.ext
  intro i j
  let L : TransferMatrix α X d →L[ℝ] D := sampleEntryCLM i j
  change L (∫ z : WordPoint G l×WordPoint G r, sampledWordProduct R τ wt p cells points z.1 z.2 ∂μ) =
    L (∫ x : WordPoint G l', (sampleTerm x C wt p s cells points).value ∂wordMeasure G l')
  calc
    _ = ∫ z : WordPoint G l×WordPoint G r, L (sampledWordProduct R τ wt p cells points z.1 z.2) ∂μ := (L.integral_comp_comm h1).symm
    _ = ∫ x : WordPoint G l', L ((sampleTerm x C wt p s cells points).value) ∂wordMeasure G l' := by
      change (∫ z : WordPoint G l×WordPoint G r, sampledWordProduct R τ wt p cells points z.1 z.2 i j ∂μ) =
        (∫ x : WordPoint G l', (sampleTerm x C wt p s cells points).value i j ∂wordMeasure G l')
      rw [← integratedWordProductPairRow_sample R τ p s a dG κ ζ k hl hr hL hR hbL hbR cells points hweight i j,
        ← integratedWordPairRow_sampleTerm C p s a dG κ ζ k hl' hq' (R.invariant τ) hb' cells points hC i j,
        integratedWordProductPairRow_eq_of_tests R τ p s a dG κ ζ k hl hr hL hR hbL hbR hp hSupportL hSupportR hweight l' hl' hq' hb' hSupport'
          (points i.1,points j.2) (he (points i.1,points j.2))]
    _ = _ := L.integral_comp_comm h2

end Novikov.PathCalculus
