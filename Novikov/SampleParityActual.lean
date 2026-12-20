module

public import Novikov.ParitySamplingMeasure

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Sampling Cut Bost Bost.Analytic IntegratedWords MeasureTheory MeasureTheory.VectorMeasure Set Function
open scoped Matrix Matrix.Norms.Operator Classical Novikov.Cut VectorMeasure ENNReal

variable {G A : Type*} [Group G] [Countable G] [NonUnitalCStarAlgebra A]
    {α : IsometricAction ℂ G A} {d : Type} [Fintype d] [DecidableEq d] {l r : RawSeries} {N : ℕ}
    (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1) (p : Matrix d d (CutAlgebra α))
    (s : PositionField G N) (a : ℝ) (dG : G→G→ℝ) (κ ζ : ℝ) (k : ℕ)
    (hl : IsAdmissible l) (hqL : ∀ m,∀ q∈l m, NormalWord q.word)
    (hr : IsAdmissible r) (hqR : ∀ m,∀ q∈r m, NormalWord q.word)
    (hbL : absoluteSum (R.connection τ) (RowIndex.weight κ ζ k (pathVariation dG)) p s a none l ≠ ∞)
    (hbR : absoluteSum (R.connection τ) (RowIndex.weight κ ζ k (pathVariation dG)) p s a none r ≠ ∞)

local notation "D" => Matrix d d (CutAlgebra α)
local notation "C" => R.connection τ
local notation "wt" => RowIndex.weight κ ζ k (pathVariation dG)
local notation "X" => RowIndex G × RowIndex G
local notation "χ" => pairParitySign (RowIndex.degree (G:=G))
attribute [local instance] pairCoeffNormed pairCoeffAddCommMonoid pairCoeffENorm pairCoeffComplete

theorem pairRow_parity_normalRepresentative (g : ParityIndex)
    (huL : ∀ t, HasSideSupport l t 2) (huR : ∀ t, HasSideSupport r t 2)
    (hweight : ∀ j, 1≤wt j) (i : X)
    (he : ∀ (F H : TestForm G) (t : G), evaluateSeries C (wordAction α d) (coefficientLift α d p) r (i.1.test F) (i.2.test H) t =
      χ g i • evaluateSeries C (wordAction α d) (coefficientLift α d p) l
        (i.1.test (F.parityPower g.toAdd.1)) (i.2.test (H.parityPower g.toAdd.2)) t) :
    parityPairMeasure g i (integratedWordPairRow C p s a dG κ ζ k hl hqL (R.invariant τ) hbL i) =
      integratedWordPairRow C p s a dG κ ζ k hr hqR (R.invariant τ) hbR i := by
  let μ := integratedWordPairRow C p s a dG κ ζ k hl hqL (R.invariant τ) hbL i
  let ν := integratedWordPairRow C p s a dG κ ζ k hr hqR (R.invariant τ) hbR i
  let : IsFiniteMeasure μ.variation := integratedWordPairRow_finite C p s a dG κ ζ k hl hqL (R.invariant τ) hbL i
  let : IsFiniteMeasure ν.variation := integratedWordPairRow_finite C p s a dG κ ζ k hr hqR (R.invariant τ) hbR i
  let : IsFiniteMeasure (parityPairMeasure g i μ).variation := parityPairMeasure_finite g i μ
  change parityPairMeasure g i μ = ν
  apply separation_inverse_weighted _ _ wt (pathWeight_measurable dG κ ζ k) hweight i
  intro F H hf ⟨B,hB⟩
  have hn : 0≤B := (norm_nonneg _).trans (hB i)
  obtain ⟨hg,hgB⟩ := parityPairTest g F H hf B hB
  rw [parityPairMeasure_inverse_test g i μ wt (pathWeight_measurable dG κ ζ k) hweight F H hf B hn hB]
  apply coefficientLift_injective α d
  apply CrossedProduct.ext
  intro t
  let f : D := ∫ᵛ z, z.1.eval F.charts*z.2.eval H.charts ∂•(differentialMeasure ν (inversePairWeight wt i))
  let b : D := ∫ᵛ z, z.1.eval (F.parityPower g.toAdd.1).charts*z.2.eval (H.parityPower g.toAdd.2).charts
    ∂•(differentialMeasure μ (inversePairWeight wt i))
  change coefficientLiftCLM t (χ g i • b) = coefficientLiftCLM t f
  rw [_root_.map_smul]
  unfold b f ν μ
  rw [integratedWordPairRow_evaluateSeries_coeff C p s a dG κ ζ k hl hqL (R.invariant τ) hbL hweight huL i
      (F.parityPower g.toAdd.1) (H.parityPower g.toAdd.2) hg B hn hgB t,
    integratedWordPairRow_evaluateSeries_coeff C p s a dG κ ζ k hr hqR (R.invariant τ) hbR hweight huR i F H hf B hn hB t]
  exact (he F H t).symm

attribute [local instance] transferMatrixNorm transferMatrixENorm transferMatrixComplete

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (cells : ι→Set (RowIndex G)) (pt : ι→RowIndex G)
    (hc : ∀ j, MeasurableSet (cells j)) (hd : Pairwise (Disjoint on cells))

include a hl hqL hr hqR hbL hbR hc hd in
theorem seriesSample_parity_normalRepresentative (g : ParityIndex)
    (huL : ∀ t, HasSideSupport l t 2) (huR : ∀ t, HasSideSupport r t 2)
    (hweight : ∀ j, 1≤wt j) (hdeg : ∀ j z, z∈cells j → RowIndex.degree z=(pt j).degree)
    (he : ∀ (i : X) (F H : TestForm G) (t : G),
      evaluateSeries C (wordAction α d) (coefficientLift α d p) r (i.1.test F) (i.2.test H) t =
        χ g i • evaluateSeries C (wordAction α d) (coefficientLift α d p) l
          (i.1.test (F.parityPower g.toAdd.1)) (i.2.test (H.parityPower g.toAdd.2)) t) :
    let P := sampleParityMatrix (A:=D) (fun j => (pt j).degree) g
    P * seriesSample C wt s cells pt p l * P = seriesSample C wt s cells pt p r := by
  rw [seriesSample_as_samplePairMeasure R τ p s a dG κ ζ k hl hqL hbL cells pt hc hd,
    seriesSample_as_samplePairMeasure R τ p s a dG κ ζ k hr hqR hbR cells pt hc hd]
  let P := sampleParityMatrix (A:=D) (fun j => (pt j).degree) g
  let μ := integratedWordPairRow C p s a dG κ ζ k hl hqL (R.invariant τ) hbL
  let ν := integratedWordPairRow C p s a dG κ ζ k hr hqR (R.invariant τ) hbR
  change P * samplePairMeasure cells pt μ * P = samplePairMeasure cells pt ν
  apply Matrix.ext
  intro i j
  rw [mul_sampleParityMatrix_apply,sampleParityMatrix_mul_apply]
  let z := (pt i.1,pt j.2)
  let : IsFiniteMeasure (μ z).variation := integratedWordPairRow_finite C p s a dG κ ζ k hl hqL (R.invariant τ) hbL z
  change pairParitySign (fun j => (pt j).degree) g j •
    (pairParitySign (fun j => (pt j).degree) g i • μ z (cells j.1 ×ˢ cells i.2)) = ν z (cells j.1 ×ˢ cells i.2)
  have hμν : parityPairMeasure g z (μ z) = ν z :=
    pairRow_parity_normalRepresentative R τ p s a dG κ ζ k hl hqL hr hqR hbL hbR g huL huR hweight z (he z)
  rw [← hμν,
    parityPairMeasure_rectangle g z (μ z) _ _ (hc j.1) (hc i.2) (pt j.1) (pt i.2) (hdeg _) (hdeg _),smul_smul]
  have hs : pairParitySign (fun j => (pt j).degree) g j * pairParitySign (fun j => (pt j).degree) g i =
      χ g z * χ g (pt j.1,pt i.2) := by
    unfold pairParitySign
    rw [paritySign_mul,paritySign_mul]
    apply congrArg paritySign
    dsimp only [z]
    ring
  rw [hs]

end Novikov.PathCalculus
