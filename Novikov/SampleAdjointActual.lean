module

public import Novikov.AdjointMeasure
public import Novikov.SampleCoefficientStar
public import Novikov.IntegratedPairMeasure
public import Novikov.SeriesSample

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Sampling Cut Bost Bost.Analytic IntegratedWords MeasureTheory MeasureTheory.VectorMeasure Set Function
open scoped Matrix Matrix.Norms.Operator Classical Novikov.Cut VectorMeasure ENNReal

variable {G : Type*} [Group G]

local notation "X" => (RowIndex G×RowIndex G)

theorem RowIndex.test_parityPower (i j : RowIndex G) (F : TestForm G) :
    j.test (F.parityPower i.degree) = (j.test F).twist i.monomial.card := by
  have e : i.degree=0 ↔ Even i.monomial.card := by
    unfold RowIndex.degree
    exact ZMod.natCast_eq_zero_iff_even
  unfold TestForm.parityPower ChartTestValue.twist
  by_cases h : i.degree=0
  · rw [ite_eq_left h,ite_eq_left (e.mp h)]
  · rw [ite_eq_right h,ite_eq_right (fun h' => h (e.mpr h'))]
    rfl

theorem adjustedPairTest (i : X) (F H : TestForm G)
    (hf : Measurable (fun z : X => z.1.eval F.charts*z.2.eval H.charts))
    (B : ℝ) (hB : ∀ z : X, ‖z.1.eval F.charts*z.2.eval H.charts‖ ≤ B) :
    (Measurable (fun z : X => z.1.eval (H.parityPower i.1.degree).charts*z.2.eval (F.parityPower i.2.degree).charts)) ∧
    (∀ z : X, ‖z.1.eval (H.parityPower i.1.degree).charts*z.2.eval (F.parityPower i.2.degree).charts‖ ≤ B) := by
  have he (z : X) : z.1.eval (H.parityPower i.1.degree).charts*z.2.eval (F.parityPower i.2.degree).charts =
      (z.swap.1.eval F.charts*z.swap.2.eval H.charts) * rowAdjointSign i z.swap := by
    rw [RowIndex.eval_parityPower,RowIndex.eval_parityPower]
    unfold rowAdjointSign
    rw [← paritySign_mul]
    dsimp only [Prod.swap]
    rw [mul_comm z.2.degree i.2.degree]
    ring
  constructor
  · simp_rw [he]
    exact (hf.comp measurable_swap).mul ((rowAdjointSign_measurable i).comp measurable_swap)
  · intro z
    rw [he,norm_mul,rowAdjointSign_norm,mul_one]
    exact hB _

variable {A : Type*} [Countable G] [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A} [α.PreservesStar]
    {d : Type} [Fintype d] [DecidableEq d] {l r : RawSeries} {N : ℕ}
    (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1) (p : Matrix d d (CutAlgebra α))
    (s : PositionField G N) (a : ℝ) (dG : G→G→ℝ) (κ ζ : ℝ) (k : ℕ)
    (hl : IsAdmissible l) (hqL : ∀ m,∀ q∈l m, NormalWord q.word)
    (hr : IsAdmissible r) (hqR : ∀ m,∀ q∈r m, NormalWord q.word)
    (hbL : absoluteSum (R.connection τ) (RowIndex.weight κ ζ k (pathVariation dG)) p s a none l ≠ ∞)
    (hbR : absoluteSum (R.connection τ) (RowIndex.weight κ ζ k (pathVariation dG)) p s a none r ≠ ∞)

local notation "D" => Matrix d d (CutAlgebra α)
local notation "C" => R.connection τ
local notation "wt" => RowIndex.weight κ ζ k (pathVariation dG)
attribute [local instance] pairCoeffNormed pairCoeffAddCommMonoid pairCoeffENorm pairCoeffComplete

local instance pairCoefficientContinuousStar : @ContinuousStar D
    pairCoeffNormed.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace inferInstance :=
  inferInstanceAs (@ContinuousStar D instTopologicalSpaceMatrix inferInstance)

variable (J : Matrix d d ℂ) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hp : pᴴ*Moment.scalarPairing J=Moment.scalarPairing J*p)

local notation "J₀" => scalarLift α J

include hJ hJJ hp in
theorem pairRow_adjoint_normalRepresentative
    (huL : ∀ t, HasSideSupport l t 2) (huR : ∀ t, HasSideSupport r t 2)
    (hweight : ∀ j, 1≤wt j) (i : X)
    (he : ∀ (F H : TestForm G) (g : G), evaluateSeries C (wordAction α d) (coefficientLift α d p) r (i.1.test F) (i.2.test H) g =
      evaluateSeries C (wordAction α d) (coefficientLift α d p) (starRaw l) (i.1.test F) (i.2.test H) g) :
    adjointPairMeasure (coefficientAdjointCLM J₀) (integratedWordPairRow C p s a dG κ ζ k hl hqL (R.invariant τ) hbL i.swap) i =
      integratedWordPairRow C p s a dG κ ζ k hr hqR (R.invariant τ) hbR i := by
  let μ := integratedWordPairRow C p s a dG κ ζ k hl hqL (R.invariant τ) hbL i.swap
  let ν := integratedWordPairRow C p s a dG κ ζ k hr hqR (R.invariant τ) hbR i
  let : IsFiniteMeasure μ.variation := integratedWordPairRow_finite C p s a dG κ ζ k hl hqL (R.invariant τ) hbL i.swap
  let : IsFiniteMeasure ν.variation := integratedWordPairRow_finite C p s a dG κ ζ k hr hqR (R.invariant τ) hbR i
  change adjointPairMeasure (coefficientAdjointCLM J₀) μ i = ν
  apply adjointPairMeasure_eq_of_tests _ _ _ wt (pathWeight_measurable dG κ ζ k) hweight i
  intro F H hf B hB hfB
  obtain ⟨hg,hgB⟩ := adjustedPairTest i F H hf B hfB
  apply coefficientLift_injective α d
  apply CrossedProduct.ext
  intro g
  let b : D := ∫ᵛ z, z.1.eval (H.parityPower i.1.degree).charts*z.2.eval (F.parityPower i.2.degree).charts
          ∂•(differentialMeasure μ (inversePairWeight wt i.swap))
  change coefficientLiftCLM g (∫ᵛ z, z.1.eval F.charts*z.2.eval H.charts ∂•(differentialMeasure ν (inversePairWeight wt i))) =
    coefficientLift α d (J₀*bᴴ*J₀) g
  unfold ν
  rw [integratedWordPairRow_evaluateSeries_coeff C p s a dG κ ζ k hr hqR (R.invariant τ) hbR hweight huR i F H hf B hB hfB g,
    he F H g,coefficientLift_clm_adjoint]
  let K := pathCoefficientAdjoint p J hJ hJJ hp
  rw [K.evaluateSeries_star R τ (i.1.test F) (i.2.test H) g l]
  change K.atGroup g (evaluateSeries C (wordAction α d) (coefficientLift α d p) l
    ((i.2.test H).twist i.1.monomial.card) ((i.1.test F).twist i.2.monomial.card) g⁻¹) = _
  rw [← RowIndex.test_parityPower,← RowIndex.test_parityPower]
  have hv : coefficientLift α d b g⁻¹ = evaluateSeries C (wordAction α d) (coefficientLift α d p) l
      (i.2.test (H.parityPower i.1.degree)) (i.1.test (F.parityPower i.2.degree)) g⁻¹ :=
    integratedWordPairRow_evaluateSeries_coeff C p s a dG κ ζ k hl hqL (R.invariant τ) hbL hweight huL i.swap
      (H.parityPower i.1.degree) (F.parityPower i.2.degree) hg B hB hgB g⁻¹
  rw [hv]
  rfl

attribute [local instance] transferMatrixNorm transferMatrixENorm transferMatrixComplete

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (cells : ι→Set (RowIndex G)) (pt : ι→RowIndex G)
    (hc : ∀ j, MeasurableSet (cells j)) (hd : Pairwise (Disjoint on cells))

include hc hd in
omit [α.PreservesStar] in
theorem seriesSample_as_samplePairMeasure :
    seriesSample C wt s cells pt p l = samplePairMeasure cells pt (integratedWordPairRow C p s a dG κ ζ k hl hqL (R.invariant τ) hbL) := by
  have hi := sampleTerm_integrable C wt s a cells pt p hl hqL (R.invariant τ) (pathWeight_measurable dG κ ζ k) hc hd hbL
  apply Matrix.ext
  intro i j
  let L : TransferMatrix α ι d →L[ℝ] D := sampleEntryCLM i j
  change L (∫ x : WordPoint G l, (sampleTerm x C wt p s cells pt).value ∂wordMeasure G l) =
    integratedWordPairRow C p s a dG κ ζ k hl hqL (R.invariant τ) hbL (pt i.1,pt j.2) (cells j.1 ×ˢ cells i.2)
  calc
    _ = ∫ x : WordPoint G l, L ((sampleTerm x C wt p s cells pt).value) ∂wordMeasure G l :=
      (L.integral_comp_comm hi).symm
    _ = _ := (integratedWordPairRow_sampleTerm C p s a dG κ ζ k hl hqL (R.invariant τ) hbL cells pt hc i j).symm

include a hl hqL hr hqR hbL hbR hc hd hJ hJJ hp in
theorem seriesSample_adjoint_normalRepresentative
    (huL : ∀ t, HasSideSupport l t 2) (huR : ∀ t, HasSideSupport r t 2)
    (hweight : ∀ j, 1≤wt j)
    (hdeg : ∀ j x, x∈cells j → (RowIndex.degree x)=(pt j).degree)
    (he : ∀ (i : X) (F H : TestForm G) (g : G), evaluateSeries C (wordAction α d) (coefficientLift α d p) r (i.1.test F) (i.2.test H) g =
      evaluateSeries C (wordAction α d) (coefficientLift α d p) (starRaw l) (i.1.test F) (i.2.test H) g) :
    Cut.pair (fun j=>(pt j).degree) J₀ * star (seriesSample C wt s cells pt p l) * Cut.pair (fun j=>(pt j).degree) J₀ =
      seriesSample C wt s cells pt p r := by
  let μ := integratedWordPairRow C p s a dG κ ζ k hl hqL (R.invariant τ) hbL
  let ν := integratedWordPairRow C p s a dG κ ζ k hr hqR (R.invariant τ) hbR
  have hμ (i : X) : IsFiniteMeasure (μ i).variation := integratedWordPairRow_finite C p s a dG κ ζ k hl hqL (R.invariant τ) hbL i
  rw [seriesSample_as_samplePairMeasure R τ p s a dG κ ζ k hl hqL hbL cells pt hc hd,
    seriesSample_as_samplePairMeasure R τ p s a dG κ ζ k hr hqR hbR cells pt hc hd]
  change Cut.pair (fun j=>(pt j).degree) J₀ * star (samplePairMeasure cells pt μ) * Cut.pair (fun j=>(pt j).degree) J₀ =
    samplePairMeasure cells pt ν
  rw [samplePairMeasure_adjoint cells pt J₀ μ hμ hc hdeg]
  apply congrArg (samplePairMeasure cells pt)
  funext i
  exact pairRow_adjoint_normalRepresentative R τ p s a dG κ ζ k hl hqL hr hqR hbL hbR J hJ hJJ hp huL huR hweight i (he i)

end Novikov.PathCalculus
