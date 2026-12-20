module

public import Novikov.ProjectionMesh
public import Novikov.SampleParityActual

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Cut Sampling IntegratedWords MeasureTheory MeasureTheory.VectorMeasure Set Function
open scoped Matrix Matrix.Norms.Operator Classical Novikov.Cut VectorMeasure ENNReal

section PairMeasure

variable {G D X : Type*} [Group G] [Fintype X] [DecidableEq X]
    [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]

local notation "Y" => (RowIndex G × RowIndex G)

omit [Group G] in
theorem samplePairMeasure_parity (cells : X → Set (RowIndex G)) (pt : X → RowIndex G)
    (hc : ∀ j, MeasurableSet (cells j)) (hdeg : ∀ j z, z∈cells j → RowIndex.degree z=(pt j).degree)
    (g : ParityIndex) (μ : Y → VectorMeasure Y D) (hμ : ∀ i, IsFiniteMeasure (μ i).variation) :
    let P := sampleParityMatrix (A:=D) (fun j => (pt j).degree) g
    P * samplePairMeasure cells pt μ * P = samplePairMeasure cells pt (fun i => parityPairMeasure g i (μ i)) := by
  apply Matrix.ext
  intro i j
  rw [mul_sampleParityMatrix_apply,sampleParityMatrix_mul_apply,smul_smul]
  let z := (pt i.1,pt j.2)
  let : IsFiniteMeasure (μ z).variation := hμ z
  change (pairParitySign (fun j => (pt j).degree) g j * pairParitySign (fun j => (pt j).degree) g i) •
    μ z (cells j.1 ×ˢ cells i.2) = parityPairMeasure g z (μ z) (cells j.1 ×ˢ cells i.2)
  rw [parityPairMeasure_rectangle g z (μ z) _ _ (hc j.1) (hc i.2) (pt j.1) (pt i.2) (hdeg _) (hdeg _)]
  congr 1
  unfold pairParitySign
  rw [paritySign_mul,paritySign_mul]
  apply congrArg paritySign
  dsimp only [z]
  ring

end PairMeasure

section SampleAdjoint

variable {G A X : Type*} {d : Type} [Group G] [Countable G] [NonUnitalCStarAlgebra A]
    {α : IsometricAction ℂ G A} [α.PreservesStar]
    [Fintype d] [DecidableEq d] [Fintype X] [DecidableEq X] {N : ℕ}
    (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1) (p : Matrix d d (CutAlgebra α))
    (s : PositionField G N) (a : ℝ) (dG : G → G → ℝ) (κ ζ : ℝ) (k : ℕ)
    (J : Matrix d d ℂ) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hp : pᴴ*Moment.scalarPairing J=Moment.scalarPairing J*p)
    (cells : X → Set (RowIndex G)) (pt : X → RowIndex G)
    (hc : ∀ j, MeasurableSet (cells j)) (hd : Pairwise (Disjoint on cells))
    (hdeg : ∀ j z, z∈cells j → RowIndex.degree z=(pt j).degree)
    (hweight : ∀ j, 1≤RowIndex.weight κ ζ k (pathVariation dG) j)

local notation "Y" => (RowIndex G × RowIndex G)
local notation "D" => Matrix d d (CutAlgebra α)
local notation "C" => R.connection τ
local notation "wt" => RowIndex.weight κ ζ k (pathVariation dG)
local notation "J₀" => scalarLift α J
local notation "χ" => pairParitySign (RowIndex.degree (G:=G))
local notation "Jp" => Cut.pair (fun j => RowIndex.degree (pt j)) J₀
local notation "P" => sampleParityMatrix (A:=D) (fun j => RowIndex.degree (pt j))
local notation "S" => fun l => seriesSample C wt s cells pt p l
attribute [local instance] pairCoeffNormed pairCoeffAddCommMonoid pairCoeffENorm pairCoeffComplete

local instance projectionPairCoefficientContinuousStar : @ContinuousStar D
    pairCoeffNormed.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace inferInstance :=
  inferInstanceAs (@ContinuousStar D instTopologicalSpaceMatrix inferInstance)

include hJ hJJ hp hweight in
private theorem pairRow_parityAdjoint_eq {l r : RawSeries}
    (hl : IsAdmissible l) (hqL : ∀ m q, q∈l m → NormalWord q.word)
    (hr : IsAdmissible r) (hqR : ∀ m q, q∈r m → NormalWord q.word)
    (huL : ∀ t, HasSideSupport l t 2) (huR : ∀ t, HasSideSupport r t 2)
    (hbL : absoluteSum C wt p s a none l ≠ ∞) (hbR : absoluteSum C wt p s a none r ≠ ∞)
    (g : ParityIndex) (c : ℝ) (i : Y)
    (he : ∀ (F H : TestForm G) (h : G),
      (χ g i) • evaluateSeries C (wordAction α d) (coefficientLift α d p) (starRaw l)
        (i.1.test (F.parityPower g.toAdd.1)) (i.2.test (H.parityPower g.toAdd.2)) h =
      c • evaluateSeries C (wordAction α d) (coefficientLift α d p) r (i.1.test F) (i.2.test H) h) :
    parityPairMeasure g i (adjointPairMeasure (coefficientAdjointCLM J₀)
      (integratedWordPairRow C p s a dG κ ζ k hl hqL (R.invariant τ) hbL i.swap) i) =
      c • integratedWordPairRow C p s a dG κ ζ k hr hqR (R.invariant τ) hbR i := by
  let μ := integratedWordPairRow C p s a dG κ ζ k hl hqL (R.invariant τ) hbL i.swap
  let ν := integratedWordPairRow C p s a dG κ ζ k hr hqR (R.invariant τ) hbR i
  let L := coefficientAdjointCLM J₀
  let σ := adjointPairMeasure L μ i
  let : IsFiniteMeasure μ.variation := integratedWordPairRow_finite C p s a dG κ ζ k hl hqL (R.invariant τ) hbL i.swap
  let : IsFiniteMeasure ν.variation := integratedWordPairRow_finite C p s a dG κ ζ k hr hqR (R.invariant τ) hbR i
  let : IsFiniteMeasure σ.variation := adjointPairMeasure_finite L μ i
  let : IsFiniteMeasure (parityPairMeasure g i σ).variation := parityPairMeasure_finite g i σ
  let : IsFiniteMeasure (c • ν).variation := by
    refine ⟨?_⟩
    rw [variation_smul,Measure.smul_apply]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top ν.variation univ)
  change parityPairMeasure g i σ = c • ν
  have hwt := pathWeight_measurable dG κ ζ k
  apply separation_inverse_weighted _ _ wt hwt hweight i
  intro F H hf ⟨B,hB⟩
  have hB₀ := (norm_nonneg _).trans (hB i)
  let Fg := F.parityPower g.toAdd.1
  let Hg := H.parityPower g.toAdd.2
  obtain ⟨hfg,hBg⟩ := parityPairTest g F H hf B hB
  obtain ⟨hs,hsB⟩ := adjustedPairTest i Fg Hg hfg B hBg
  rw [parityPairMeasure_inverse_test g i σ wt hwt hweight F H hf B hB₀ hB]
  unfold σ
  rw [adjointPairMeasure_inverse_test L μ wt hwt hweight i Fg Hg hfg B hB₀ hBg]
  let f : Y → ℝ := fun z => z.1.eval F.charts*z.2.eval H.charts
  let η := inversePairWeight wt i
  let M := wt i.1 * wt i.2
  have hη := inversePairWeight_measurable wt hwt i
  have hηB := inversePairWeight_bound wt hweight i
  have hη₁ : (c • ν).Integrable η := Integrable.of_bound hη.aestronglyMeasurable M (ae_of_all _ hηB)
  have hη₂ : ν.Integrable η := Integrable.of_bound hη.aestronglyMeasurable M (ae_of_all _ hηB)
  have hscale : (∫ᵛ z, f z ∂•(differentialMeasure (c • ν) η)) =
      c • (∫ᵛ z, f z ∂•(differentialMeasure ν η)) := by
    rw [integral_density_bounded _ _ hη₁ f hf B hB₀ hB, integral_density_bounded _ _ hη₂ f hf B hB₀ hB,
      integral_smul_vectorMeasure]
  rw [hscale]
  apply coefficientLift_injective α d
  apply CrossedProduct.ext
  intro h
  let b : D := ∫ᵛ z, z.1.eval (Hg.parityPower i.1.degree).charts*z.2.eval (Fg.parityPower i.2.degree).charts
      ∂•(differentialMeasure μ (inversePairWeight wt i.swap))
  let e : D := ∫ᵛ z, z.1.eval F.charts*z.2.eval H.charts ∂•(differentialMeasure ν (inversePairWeight wt i))
  change coefficientLiftCLM h (χ g i • (J₀*bᴴ*J₀)) = coefficientLiftCLM h (c • e)
  rw [_root_.map_smul,_root_.map_smul]
  change χ g i • coefficientLift α d (J₀*bᴴ*J₀) h = c • coefficientLiftCLM h e
  rw [coefficientLift_clm_adjoint]
  let K := pathCoefficientAdjoint p J hJ hJJ hp
  have hb : coefficientLift α d b h⁻¹ = evaluateSeries C (wordAction α d) (coefficientLift α d p) l
      (i.2.test (Hg.parityPower i.1.degree)) (i.1.test (Fg.parityPower i.2.degree)) h⁻¹ :=
    integratedWordPairRow_evaluateSeries_coeff C p s a dG κ ζ k hl hqL (R.invariant τ) hbL hweight huL i.swap
      (Hg.parityPower i.1.degree) (Fg.parityPower i.2.degree) hs B hB₀ hsB h⁻¹
  have hstar := K.evaluateSeries_star R τ (i.1.test Fg) (i.2.test Hg) h l
  change _ = K.atGroup h (evaluateSeries C (wordAction α d) (coefficientLift α d p) l
    ((i.2.test Hg).twist i.1.monomial.card) ((i.1.test Fg).twist i.2.monomial.card) h⁻¹) at hstar
  rw [← RowIndex.test_parityPower i.1 i.2 Hg,← RowIndex.test_parityPower i.2 i.1 Fg,← hb] at hstar
  have hcoeff : coefficientLiftCLM h e = evaluateSeries C (wordAction α d) (coefficientLift α d p) r
      (i.1.test F) (i.2.test H) h :=
    integratedWordPairRow_evaluateSeries_coeff C p s a dG κ ζ k hr hqR (R.invariant τ) hbR hweight huR i F H hf B hB₀ hB h
  change χ g i • K.atGroup h (coefficientLift α d b h⁻¹) = c • coefficientLiftCLM h e
  rw [← hstar,hcoeff]
  exact he F H h

include hJ hJJ hp hc hd hdeg hweight in
theorem seriesSample_parityAdjoint_normalRepresentative {l r : RawSeries}
    (hl : IsAdmissible l) (hqL : ∀ m q, q∈l m → NormalWord q.word)
    (hr : IsAdmissible r) (hqR : ∀ m q, q∈r m → NormalWord q.word)
    (huL : ∀ t, HasSideSupport l t 2) (huR : ∀ t, HasSideSupport r t 2)
    (hbL : absoluteSum C wt p s a none l ≠ ∞) (hbR : absoluteSum C wt p s a none r ≠ ∞)
    (g : ParityIndex) (c : ℝ)
    (he : ∀ (i : Y) (F H : TestForm G) (h : G),
      (χ g i) • evaluateSeries C (wordAction α d) (coefficientLift α d p) (starRaw l)
        (i.1.test (F.parityPower g.toAdd.1)) (i.2.test (H.parityPower g.toAdd.2)) h =
      c • evaluateSeries C (wordAction α d) (coefficientLift α d p) r (i.1.test F) (i.2.test H) h) :
    P g * (Jp * star (S l) * Jp) * P g = c • S r := by
  let μ (i : Y) := integratedWordPairRow C p s a dG κ ζ k hl hqL (R.invariant τ) hbL i
  let ν (i : Y) := integratedWordPairRow C p s a dG κ ζ k hr hqR (R.invariant τ) hbR i
  let σ (i : Y) := adjointPairMeasure (coefficientAdjointCLM J₀) (μ i.swap) i
  have hμ (i : Y) : IsFiniteMeasure (μ i).variation := integratedWordPairRow_finite C p s a dG κ ζ k hl hqL (R.invariant τ) hbL i
  have hσ (i : Y) : IsFiniteMeasure (σ i).variation := by
    let := hμ i.swap
    exact adjointPairMeasure_finite _ _ _
  have heq (i : Y) : parityPairMeasure g i (σ i) = c • ν i :=
    pairRow_parityAdjoint_eq R τ p s a dG κ ζ k J hJ hJJ hp hweight hl hqL hr hqR huL huR hbL hbR g c i (he i)
  have hsL : S l = samplePairMeasure cells pt μ :=
    seriesSample_as_samplePairMeasure R τ p s a dG κ ζ k hl hqL hbL cells pt hc hd
  have hsR : S r = samplePairMeasure cells pt ν :=
    seriesSample_as_samplePairMeasure R τ p s a dG κ ζ k hr hqR hbR cells pt hc hd
  rw [hsL,hsR,samplePairMeasure_adjoint cells pt J₀ μ hμ hc hdeg]
  change P g * samplePairMeasure cells pt σ * P g = _
  rw [samplePairMeasure_parity cells pt hc hdeg g σ hσ]
  ext i j : 1
  exact congrArg (fun μ : VectorMeasure Y D => μ (cells j.1 ×ˢ cells i.2)) (heq (pt i.1,pt j.2))

end SampleAdjoint

section ParityProbes

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (C : ChartConnection G) (α : IsometricAction ℂ G A) (p : CrossedProduct α)

local instance realAlgebraProjectionSampleAdjoint : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

omit [CompleteSpace A] in
private theorem evaluateSeries_parityTransform (g : ParityIndex) (l : AdmissibleSeries)
    (i : RowIndex G × RowIndex G) (F H : TestForm G) (h : G) :
    evaluateSeries C α p (parityTransform g l).1 (i.1.test F) (i.2.test H) h =
      pairParitySign RowIndex.degree g i • evaluateSeries C α p l.1
        (i.1.test (F.parityPower g.toAdd.1)) (i.2.test (H.parityPower g.toAdd.2)) h := by
  rcases g with ⟨x,y⟩
  change evaluateSeries C α p (↑(if x=0 then
    (if y=0 then l else AdmissibleSeries.sideParity .y l) else
      AdmissibleSeries.sideParity .x (if y=0 then l else AdmissibleSeries.sideParity .y l)))
      (i.1.test F) (i.2.test H) h =
    paritySign (x*i.1.degree + y*i.2.degree) •
      evaluateSeries C α p l.1 (i.1.test (F.parityPower x)) (i.2.test (H.parityPower y)) h
  obtain rfl | rfl := zmod2_cases x <;> obtain rfl | rfl := zmod2_cases y <;>
    simp only [zero_mul,one_mul,zero_add,add_zero,ite_eq_right one_ne_zero,
      AdmissibleSeries.sideParity,TestForm.parityPower]
  · simp [paritySign]
  · simp [evaluateSeries_sideParity,parityProbeSign,parityProbeLeft,parityProbeRight,
      RowIndex.degree,RowIndex.test,ChartTestValue.parity]
  · simp [evaluateSeries_sideParity,parityProbeSign,parityProbeLeft,parityProbeRight,
      RowIndex.degree,RowIndex.test,ChartTestValue.parity]
  · simp [evaluateSeries_sideParity,parityProbeSign,parityProbeLeft,parityProbeRight,
      RowIndex.degree,RowIndex.test,ChartTestValue.parity,smul_smul]
    rw [← Nat.cast_add,paritySign_natCast,pow_add]

end ParityProbes

section ProjectionEntries

private def pairedProjectionIndex (i : Fin 4) : Fin 4 := ![1,0,2,3] i

private def pairedProjectionSign (i : Fin 4) : ℝ := if i=3 then -1 else 1

private theorem projectionEntry_adjoint {B : Type*} [Ring B] [StarRing B] [Algebra ℝ B]
    (M : Matrix (Fin 4) (Fin 4) B) (hM : Mᴴ * projectionForm = projectionForm * M)
    (i j : Fin 4) : star (M i j) =
      (pairedProjectionSign i * pairedProjectionSign j) • M (pairedProjectionIndex j) (pairedProjectionIndex i) := by
  have h := congrArg (fun N : Matrix (Fin 4) (Fin 4) B => N j (pairedProjectionIndex i)) hM
  fin_cases i <;> fin_cases j <;>
    simp [pairedProjectionIndex,pairedProjectionSign,projectionForm,Matrix.mul_apply,Fin.sum_univ_four,
      Matrix.conjTranspose_apply] at h ⊢
  all_goals first | exact h | exact neg_eq_iff_eq_neg.mp h

private def projectionPairingMatrix {B : Type*} [Ring B] (K : B) : Matrix (Fin 4) (Fin 4) B :=
  !![0,K,0,0; K,0,0,0; 0,0,K,0; 0,0,0,-K]

private theorem blockPairing_orthogonal_of_entries {B : Type*} [Ring B] [StarRing B] [Algebra ℝ B]
    (K : B) (hK : K*K=1) (M : Matrix (Fin 4) (Fin 4) B)
    (hM : ∀ i j, K * star (M i j) * K =
      (pairedProjectionSign i * pairedProjectionSign j) • M (pairedProjectionIndex j) (pairedProjectionIndex i)) :
    star M * projectionPairingMatrix K = projectionPairingMatrix K * M := by
  have he (i j : Fin 4) : star (M i j) * K =
      (pairedProjectionSign i * pairedProjectionSign j) • (K * M (pairedProjectionIndex j) (pairedProjectionIndex i)) := by
    have h := congrArg (K * ·) (hM i j)
    rwa [← mul_assoc K (K * star (M i j)) K,← mul_assoc K K,hK,one_mul,mul_smul_comm] at h
  apply Matrix.ext
  intro i j
  have h := he (pairedProjectionIndex j) i
  fin_cases i <;> fin_cases j <;>
    simp [pairedProjectionIndex,pairedProjectionSign,projectionPairingMatrix,Matrix.mul_apply,Fin.sum_univ_four,
      Matrix.star_apply] at h ⊢
  all_goals first | exact h | rw [h,neg_neg]

private theorem projectionZero_blockPairing {B : Type*} [Ring B] [StarRing B] (K : B) :
    star (projectionZero : Matrix (Fin 4) (Fin 4) B) * projectionPairingMatrix K = projectionPairingMatrix K * projectionZero := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [projectionZero,projectionPairingMatrix,Matrix.mul_apply,Fin.sum_univ_four,Matrix.star_apply]

end ProjectionEntries

section ProjectionSampling

open SkewMonoidAlgebra

variable {G A X : Type*} [Group G] [Countable G] [NonUnitalCStarAlgebra A]
    {α : IsometricAction ℂ G A} [α.PreservesStar] {d : Type} [Fintype d] [DecidableEq d]
    [Fintype X] [DecidableEq X] {N : ℕ}
    (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1) (p : Matrix d d (CutAlgebra α))
    (s : PositionField G N) (a : ℝ) (dG : G → G → ℝ) (κ ζ : ℝ) (k : ℕ)
    (J : Matrix d d ℂ) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hp : pᴴ*Moment.scalarPairing J=Moment.scalarPairing J*p)
    (cells : X → Set (RowIndex G)) (pt : X → RowIndex G)
    (hc : ∀ j, MeasurableSet (cells j)) (hd : Pairwise (Disjoint on cells))
    (hdeg : ∀ j z, z∈cells j → RowIndex.degree z=(pt j).degree)
    (hweight : ∀ j, 1≤RowIndex.weight κ ζ k (pathVariation dG) j)

local notation "C" => R.connection τ
local notation "wt" => RowIndex.weight κ ζ k (pathVariation dG)
local notation "Jp" => transferPairing α (fun j => RowIndex.degree (pt j)) J
local notation "P" => sampleParityMatrix (A:=Matrix d d (CutAlgebra α)) (fun j => RowIndex.degree (pt j))
local notation "S" => seriesSample C wt s cells pt p
local notation "B" => ProjectionOperatorAlgebra R τ (wordAction α d) (coefficientLift α d p)

omit [Countable G] [α.PreservesStar] in
private theorem coefficient_adjoint_tests
    (hmul : TestMulCongruence R τ (wordAction α d) (coefficientLift α d p))
    (hstar : TestStarCongruence R τ (wordAction α d) (coefficientLift α d p))
    (l r : AdmissibleSeries) (g : ParityIndex) (c : ℝ) (x y : B)
    (he : letI := projectionOperatorRing hmul
      letI := projectionOperatorStar hmul hstar
      star x = c • y)
    (hl : x.coeff (paritySwap g) = (0,ofSeries R τ (wordAction α d) (coefficientLift α d p) l))
    (hr : y.coeff g = (0,ofSeries R τ (wordAction α d) (coefficientLift α d p) r)) :
    ∀ (i : RowIndex G × RowIndex G) (F H : TestForm G) (h : G),
      pairParitySign RowIndex.degree g i •
        evaluateSeries C (wordAction α d) (coefficientLift α d p) (starRaw l.1)
          (i.1.test (F.parityPower g.toAdd.1)) (i.2.test (H.parityPower g.toAdd.2)) h =
      c • evaluateSeries C (wordAction α d) (coefficientLift α d p) r.1 (i.1.test F) (i.2.test H) h := by
  let instRing := operatorRing hmul
  let instStar := operatorStarRing hmul hstar
  let instAction := projectionOperatorAction hmul
  have e := congrArg (fun z : B => z.coeff g) he
  change (parityExtensionStar x).coeff g = (c • y).coeff g at e
  rw [parityExtensionStar_coeff,hl] at e
  change g • star ((0:ℝ),ofSeries R τ (wordAction α d) (coefficientLift α d p) l) = c • y.coeff g at e
  rw [hr] at e
  have hs0 (a : OperatorAlgebra R τ (wordAction α d) (coefficientLift α d p)) :
      star ((0:ℝ),a) = (0,star a) := Prod.ext (star_zero _) rfl
  rw [hs0,Prod.smul_mk,smul_zero,← ofSeries_star hstar l,parityTransform_eval hmul g l.star 0] at e
  intro i F H h
  have ex := congrArg (fun q : ℝ × OperatorAlgebra R τ (wordAction α d) (coefficientLift α d p) =>
    q.2.1 (i.1.test F) (i.2.test H) h) e
  change evaluateSeries C (wordAction α d) (coefficientLift α d p) (parityTransform g l.star).1
    (i.1.test F) (i.2.test H) h = _ at ex
  rw [evaluateSeries_parityTransform] at ex
  exact ex

include hJ hJJ hp hc hd hdeg hweight in
theorem sampledProjectionDifference_orthogonal
    (hmul : TestMulCongruence R τ (wordAction α d) (coefficientLift α d p))
    (hstar : TestStarCongruence R τ (wordAction α d) (coefficientLift α d p))
    (M : Matrix (Fin 4) (Fin 4) B)
    (hM : letI := projectionOperatorRing hmul
      letI := projectionOperatorStar hmul hstar
      Mᴴ * projectionForm = projectionForm * M)
    (l : Fin 4 → Fin 4 → ParityIndex → AdmissibleSeries)
    (hrep : ∀ i j g, (M i j).coeff g = (0,ofSeries R τ (wordAction α d) (coefficientLift α d p) (l i j g)))
    (hn : ∀ i j g m q, q∈(l i j g).1 m → NormalWord q.word)
    (hu : ∀ i j g t, HasSideSupport (l i j g).1 t 2)
    (hb : ∀ i j g, absoluteSum C wt p s a none (l i j g).1 ≠ ∞) :
    let V : Matrix (Fin 4) (Fin 4) (TransferMatrix α X d) :=
      Matrix.of fun i j => ∑ g, S (l i j g).1 * P g
    star (projectionZero + V) * sampledBlockPairing Jp = sampledBlockPairing Jp * (projectionZero + V) := by
  let V : Matrix (Fin 4) (Fin 4) (TransferMatrix α X d) :=
    Matrix.of fun i j => ∑ g, S (l i j g).1 * P g
  change star (projectionZero + V) * projectionPairingMatrix Jp = projectionPairingMatrix Jp * (projectionZero + V)
  have hentry (i j : Fin 4) : Jp * star (V i j) * Jp =
      (pairedProjectionSign i * pairedProjectionSign j) • V (pairedProjectionIndex j) (pairedProjectionIndex i) := by
    let i' := pairedProjectionIndex j
    let j' := pairedProjectionIndex i
    let e := pairedProjectionSign i * pairedProjectionSign j
    let instRing := projectionOperatorRing hmul
    let instStar := projectionOperatorStar hmul hstar
    let instAlgebra := projectionOperatorAlgebra hmul
    have hE : star (M i j) = e • M i' j' := projectionEntry_adjoint M hM i j
    have hterm (g : ParityIndex) : Jp * star (S (l i j g).1 * P g) * Jp =
        e • (S (l i' j' (paritySwap g)).1 * P (paritySwap g)) := by
      let g' := paritySwap g
      have he := coefficient_adjoint_tests R τ p hmul hstar (l i j g) (l i' j' g') g' e (M i j) (M i' j') hE
        (by simpa only [g',paritySwap_swap] using hrep i j g) (hrep i' j' g')
      have hs := seriesSample_parityAdjoint_normalRepresentative R τ p s a dG κ ζ k J hJ hJJ hp cells pt hc hd
        hdeg hweight (l i j g).2 (hn i j g) (l i' j' g').2 (hn i' j' g') (hu i j g) (hu i' j' g')
        (hb i j g) (hb i' j' g') g' e he
      have hs' : P g' * (Jp * star (S (l i j g).1) * Jp) * P g' = e • S (l i' j' g').1 := hs
      simp only [transferPairing,sampleParityMatrix_sharp_mul]
      calc
        P g' * (Jp * star (S (l i j g).1) * Jp) =
            (P g' * (Jp * star (S (l i j g).1) * Jp) * P g') * P g' := by
          rw [mul_assoc _ (P g') (P g'),sampleParityMatrix_square,mul_one]
        _ = e • (S (l i' j' g').1 * P g') := by rw [hs',smul_mul_assoc]
    change Jp * star (∑ g, S (l i j g).1 * P g) * Jp = e • ∑ g, S (l i' j' g).1 * P g
    simp only [star_sum,Finset.mul_sum,Finset.sum_mul,hterm,Finset.smul_sum]
    exact paritySwap.toEquiv.sum_comp (fun g => e • (S (l i' j' g).1 * P g))
  have hv := blockPairing_orthogonal_of_entries Jp (transferPairing_sq _ hJJ) V hentry
  rw [star_add,add_mul,mul_add,hv,projectionZero_blockPairing]

include hJ hJJ hp hc hd hdeg hweight in
theorem actualProjectionPath_sampled_orthogonal
    (hidem : p*p=p) (v : ProjectionPathTime) (hv : τ=projectionConnectionTime v)
    (l : Fin 4 → Fin 4 → ParityIndex → AdmissibleSeries)
    (hrep : ∀ i j g, (actualProjectionPathDifference (operator_test_mul p J hJ hJJ hp hidem R)
      (operator_test_star p J hJ hJJ hp R) v i j).coeff g =
        (0,ofSeries R (projectionConnectionTime v) (wordAction α d) (coefficientLift α d p) (l i j g)))
    (hn : ∀ i j g m q, q∈(l i j g).1 m → NormalWord q.word)
    (hu : ∀ i j g t, HasSideSupport (l i j g).1 t 2)
    (hb : ∀ i j g, absoluteSum C wt p s a none (l i j g).1 ≠ ∞) :
    let V : Matrix (Fin 4) (Fin 4) (TransferMatrix α X d) :=
      Matrix.of fun i j => ∑ g, S (l i j g).1 * P g
    star (projectionZero + V) * sampledBlockPairing Jp = sampledBlockPairing Jp * (projectionZero + V) := by
  subst τ
  let hmul := operator_test_mul p J hJ hJJ hp hidem R (projectionConnectionTime v)
  let hstar := operator_test_star p J hJ hJJ hp R (projectionConnectionTime v)
  let instRing := projectionOperatorRing hmul
  let instStar := projectionOperatorStar hmul hstar
  let M := actualProjectionPathDifference (operator_test_mul p J hJ hJJ hp hidem R)
    (operator_test_star p J hJ hJJ hp R) v
  have hE := (Cut.actualProjectionPath_valid R p J hJ hJJ hp hidem v).1.2
  have hM : Mᴴ * projectionForm = projectionForm * M := by
    change (Cut.actualProjectionPath R p J hJ hJJ hp hidem v - projectionZero)ᴴ * projectionForm =
      projectionForm * (Cut.actualProjectionPath R p J hJ hJJ hp hidem v - projectionZero)
    let Bv := ProjectionOperatorAlgebra R (projectionConnectionTime v) (wordAction α d) (coefficientLift α d p)
    have hz := projectionZero_blockPairing (1 : Bv)
    change (projectionZero : Matrix (Fin 4) (Fin 4) Bv)ᴴ * projectionForm = projectionForm * projectionZero at hz
    rw [Matrix.conjTranspose_sub,sub_mul,mul_sub,hE,hz]
  exact sampledProjectionDifference_orthogonal R _ p s a dG κ ζ k J hJ hJJ hp cells pt hc hd hdeg hweight
    hmul hstar M hM l hrep hn hu hb

end ProjectionSampling

section WeightedGrades

private theorem weightedGrade_support (v : ProjectionPathTime) (g : ParityIndex) (L : List ProjectionTerm)
    (hn : NormalProjectionTerms L) (s : Side) : HasSideSupport (weightedGrade v g L) s 2 := by
  induction L with
  | nil => simp [weightedGrade,HasSideSupport,zeroRaw]
  | cons b L ih =>
    have ht := ih (fun a ha => hn a (List.mem_cons_of_mem _ ha))
    rw [weightedGrade]
    split
    · exact sumRaw_sideSupport _ _ _ _ (smulRaw_sideSupport _ _ _ _ ((hn b (List.mem_cons_self ..)).2 s)) ht
    · exact ht

private theorem weightedGrade_ofSeries {G A : Type*} [Group G] [Countable G] [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1)
    (α : IsometricAction ℂ G A) (p : CrossedProduct α) (v : ProjectionPathTime) (g : ParityIndex)
    (L : List ProjectionTerm) :
    letI := NormedAlgebra.restrictScalars ℝ ℂ A
    ofSeries R τ α p (⟨weightedGrade v g L,weightedGrade_admissible v g L⟩ : AdmissibleSeries) =
      ((L.filter fun b => b.1=g).map fun b => b.2.1 v • ofSeries R τ α p b.2.2).sum := by
  let instReal := NormedAlgebra.restrictScalars ℝ ℂ A
  induction L with
  | nil =>
    apply Subtype.ext
    funext x y h
    simp [ofSeries,weightedGrade,zeroRaw,evaluateSeries]
  | cons b L ih =>
    let tail : AdmissibleSeries := ⟨weightedGrade v g L,weightedGrade_admissible v g L⟩
    let cons : AdmissibleSeries := ⟨weightedGrade v g (b::L),weightedGrade_admissible v g (b::L)⟩
    by_cases hb : b.1=g
    · have h : cons = (b.2.2.smul (b.2.1 v)).add tail := by
        apply Subtype.ext
        exact ite_eq_left hb
      change ofSeries R τ α p cons = _
      rw [h,ofSeries_add,ofSeries_smul]
      change (b.2.1 v) • ofSeries R τ α p b.2.2 +
        ofSeries R τ α p (⟨weightedGrade v g L,weightedGrade_admissible v g L⟩ : AdmissibleSeries) = _
      rw [ih]
      simp [hb]
    · have h : cons = tail := Subtype.ext (ite_eq_right hb)
      change ofSeries R τ α p cons = _
      rw [h]
      simpa [hb] using ih

end WeightedGrades

namespace ProjectionWeightedProduct

variable {G A : Type*} [SeminormedGroup G] [DecidableEq G] [Countable G]
    [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A} [α.PreservesStar]
    {d : Type} [Fintype d] [DecidableEq d] {p : Matrix d d (CutAlgebra α)}
    {κ₀ D H T ζ γ c : ℝ} {s N n : ℕ}
    (W : ProjectionWeightedProduct)
    (K : KernelControl p κ₀ D H T ζ γ c s N n)
    {δ : ℝ} (hδ : 0 < δ) [Fintype (RowSample G n hδ)] [DecidableEq (RowSample G n hδ)]

local notation "X" => RowSample G n hδ
local notation "pt" => RowSample.point
local notation "deg" => (fun j : X => RowIndex.degree (pt j))
local notation "P" => sampleParityMatrix (A:=Matrix d d (CutAlgebra α)) deg
local notation "wt" => RowIndex.weight (κ₀/12) ζ n (pathVariation dist)
local notation "cell" => (RowSample.cell (G:=G) (n:=n) (hδ:=hδ))
local notation "R" => K.rows.regular

theorem sampledBlocks_orthogonal
    (Hrep : ProjectionWeightedRepresentation (wordAction α d) (coefficientLift α d p) W)
    (J : Matrix d d ℂ) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hp : pᴴ*Moment.scalarPairing J=Moment.scalarPairing J*p) (hidem : p*p=p)
    (v : ProjectionPathTime)
    (hsyntax : ∀ i j g, KernelSyntax D T s (weightedGrade v g (W.terms i j))) :
    star (W.sampledBlocks K hδ v) * sampledBlockPairing (transferPairing α deg J) =
      sampledBlockPairing (transferPairing α deg J) * W.sampledBlocks K hδ v := by
  let τ := projectionConnectionTime v
  let l (i j : Fin 4) (g : ParityIndex) : AdmissibleSeries :=
    ⟨weightedGrade v g (W.terms i j),weightedGrade_admissible v g (W.terms i j)⟩
  let hmul := operator_test_mul p J hJ hJJ hp hidem R
  let hstar := operator_test_star p J hJ hJJ hp R
  have hrep (i j : Fin 4) (g : ParityIndex) :
      (actualProjectionPathDifference hmul hstar v i j).coeff g =
        (0,ofSeries R τ (wordAction α d) (coefficientLift α d p) (l i j g)) := by
    rw [Hrep.entry R hmul hstar v i j,weightedSeriesSum,weightedSeries_coeff]
    exact congrArg (fun a : OperatorAlgebra R τ (wordAction α d) (coefficientLift α d p) => ((0:ℝ),a))
      (weightedGrade_ofSeries R τ (wordAction α d) (coefficientLift α d p) v g (W.terms i j)).symm
  have hn (i j : Fin 4) (g : ParityIndex) : ∀ m q, q∈(l i j g).1 m → NormalWord q.word :=
    weightedGrade_normal v g (W.normalTerms i j)
  have hu (i j : Fin 4) (g : ParityIndex) (t : Side) : HasSideSupport (l i j g).1 t 2 :=
    weightedGrade_support v g (W.terms i j) (W.normalTerms i j) t
  have hb (i j : Fin 4) (g : ParityIndex) : absoluteSum ((R).connection τ) wt p K.rows.position (radius n) none (l i j g).1 ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (K.absolute (hsyntax i j g) (hn i j g) τ).1
  have hV : W.sampledDifference K hδ v = Matrix.of (fun i j => ∑ g,
      seriesSample ((R).connection τ) wt K.rows.position cell pt p (l i j g).1 * P g) := by
    apply Matrix.ext
    intro i j
    exact (K.sample_grade_sum hδ τ v (W.terms i j) (W.normalTerms i j) (hsyntax i j) P).symm
  rw [sampledBlocks,hV]
  exact actualProjectionPath_sampled_orthogonal R τ p K.rows.position (radius n) dist (κ₀/12) ζ n J hJ hJJ hp
    cell pt RowSample.cell_measurable RowSample.disjoint (fun _ _ hz => RowSample.parity hz)
    (pathWeight_ge_one (κ₀/12) ζ n (by linarith [K.moment]) K.degree) hidem v rfl l hrep hn hu hb

end ProjectionWeightedProduct

end Novikov.PathCalculus
