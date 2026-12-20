module

public import Novikov.ParitySamplingMeasure

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Set Sampling MeasureTheory MeasureTheory.VectorMeasure
open scoped Classical VectorMeasure ENNReal

variable {G D : Type*} [Group G] [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

local notation "X" => (RowIndex G × RowIndex G)
local notation "χ" => pairParitySign (RowIndex.degree (G:=G))

def rightParityPairMeasure (g : ParityIndex) (i : X) (μ : VectorMeasure X D) : VectorMeasure X D :=
  differentialMeasure μ fun z => χ g (z.1,i.2)

omit [Group G] [NormedSpace ℝ D] [CompleteSpace D] in
theorem rightParityPairMeasure_integrable (g : ParityIndex) (i : X) (μ : VectorMeasure X D)
    [IsFiniteMeasure μ.variation] : μ.Integrable (fun z => χ g (z.1,i.2)) := by
  have hm : Measurable (fun z : X => χ g (z.1,i.2)) :=
    (rowPairParity_measurable (G:=G) g).comp (measurable_fst.prodMk measurable_const)
  exact Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun z => (pairParitySign_norm _ g (z.1,i.2)).le)

omit [Group G] in
theorem rightParityPairMeasure_finite (g : ParityIndex) (i : X) (μ : VectorMeasure X D) [IsFiniteMeasure μ.variation] :
    IsFiniteMeasure (rightParityPairMeasure g i μ).variation :=
  differentialMeasure_finite _ _ (rightParityPairMeasure_integrable g i μ)

theorem rightParityPairTest (g : ParityIndex) (F H : TestForm G)
    (hf : Measurable (fun z : X => z.1.eval F.charts*z.2.eval H.charts))
    (B : ℝ) (hB : ∀ z : X, ‖z.1.eval F.charts*z.2.eval H.charts‖≤B) :
    (Measurable (fun z : X => z.1.eval (F.parityPower g.toAdd.1).charts*z.2.eval H.charts)) ∧
    (∀ z : X, ‖z.1.eval (F.parityPower g.toAdd.1).charts*z.2.eval H.charts‖≤B) := by
  have h := parityPairTest (Multiplicative.ofAdd (g.toAdd.1,0)) F H hf B hB
  change (Measurable (fun z : X => z.1.eval (F.parityPower g.toAdd.1).charts*z.2.eval (H.parityPower 0).charts)) ∧
    (∀ z : X, ‖z.1.eval (F.parityPower g.toAdd.1).charts*z.2.eval (H.parityPower 0).charts‖≤B) at h
  have h0 : H.parityPower 0 = H := by rw [TestForm.parityPower,ite_eq_left rfl]
  rwa [h0] at h

theorem rightParityPairMeasure_inverse_test (g : ParityIndex) (i : X) (μ : VectorMeasure X D)
    [IsFiniteMeasure μ.variation] (w : RowIndex G → ℝ) (hw : Measurable w) (hw₁ : ∀ j, 1≤w j)
    (F H : TestForm G) (hf : Measurable (fun z : X => z.1.eval F.charts*z.2.eval H.charts))
    (B : ℝ) (hB : 0≤B) (hb : ∀ z : X, ‖z.1.eval F.charts*z.2.eval H.charts‖≤B) :
    (∫ᵛ z, z.1.eval F.charts*z.2.eval H.charts ∂•
        (differentialMeasure (rightParityPairMeasure g i μ) (inversePairWeight w i))) =
      paritySign (g.toAdd.2*i.2.degree) • (∫ᵛ z, z.1.eval (F.parityPower g.toAdd.1).charts*z.2.eval H.charts
        ∂•(differentialMeasure μ (inversePairWeight w i))) := by
  let ν := rightParityPairMeasure g i μ
  let : IsFiniteMeasure ν.variation := rightParityPairMeasure_finite g i μ
  let f := fun z : X => z.1.eval F.charts*z.2.eval H.charts
  let t := fun z : X => z.1.eval (F.parityPower g.toAdd.1).charts*z.2.eval H.charts
  let η := inversePairWeight w i
  let M := w i.1*w i.2
  have hη : Measurable η := inversePairWeight_measurable w hw i
  have hn : 0≤M := mul_nonneg (zero_le_one.trans (hw₁ _)) (zero_le_one.trans (hw₁ _))
  have hi : ν.Integrable η := Integrable.of_bound hη.aestronglyMeasurable M (ae_of_all _ (inversePairWeight_bound w hw₁ i))
  have hj : μ.Integrable η := Integrable.of_bound hη.aestronglyMeasurable M (ae_of_all _ (inversePairWeight_bound w hw₁ i))
  obtain ⟨ht,htb⟩ := rightParityPairTest g F H hf B hb
  have hfb (z : X) : ‖f z*η z‖≤B*M := by
    rw [norm_mul]
    exact mul_le_mul (hb z) (inversePairWeight_bound w hw₁ i z) (norm_nonneg _) hB
  change (∫ᵛ z, f z ∂•(differentialMeasure ν η)) = _
  rw [integral_density_bounded ν η hi f hf B hB hb,integral_density_bounded μ η hj t ht B hB htb]
  unfold ν rightParityPairMeasure
  rw [integral_density_bounded μ _ (rightParityPairMeasure_integrable g i μ) (fun z => f z*η z) (hf.mul hη) (B*M)
    (mul_nonneg hB hn) hfb,← VectorMeasure.integral_fun_smul]
  apply VectorMeasure.integral_congr_ae
  exact ae_of_all _ fun z => by
    change f z*η z*χ g (z.1,i.2) = paritySign (g.toAdd.2*i.2.degree)*(t z*η z)
    dsimp only [f,t,pairParitySign]
    rw [RowIndex.eval_parityPower,← paritySign_mul]
    ring

omit [Group G] in
theorem rightParityPairMeasure_rectangle (g : ParityIndex) (i : X) (μ : VectorMeasure X D)
    [IsFiniteMeasure μ.variation] (E F : Set (RowIndex G)) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (a : RowIndex G) (he : ∀ z∈E, RowIndex.degree z=a.degree) :
    rightParityPairMeasure g i μ (E×ˢF) = χ g (a,i.2) • μ (E×ˢF) := by
  unfold rightParityPairMeasure differentialMeasure
  rw [VectorMeasure.withDensity_apply (rightParityPairMeasure_integrable g i μ),← VectorMeasure.integral_indicator (hE.prod hF)]
  have heq (z : X) : (E×ˢF).indicator (fun z => χ g (z.1,i.2)) z = (E×ˢF).indicator (fun _ : X => χ g (a,i.2)) z := by
    by_cases hz : z∈E×ˢF
    · simp only [indicator_of_mem hz,pairParitySign,he _ hz.1]
    · simp only [indicator_of_notMem hz]
  simp_rw [heq]
  rw [VectorMeasure.integral_indicator_const _ (hE.prod hF)]
  rfl

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Sampling Cut Bost Bost.Analytic IntegratedWords MeasureTheory Set Function
open scoped Matrix Matrix.Norms.Operator Classical Novikov.Cut ENNReal

variable {G A : Type*} [Group G] [Countable G] [NonUnitalCStarAlgebra A]
    {α : IsometricAction ℂ G A} {d : Type} [Fintype d] [DecidableEq d] {l : RawSeries} {N : ℕ}
    (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1) (p : Matrix d d (CutAlgebra α))
    (s : PositionField G N) (a : ℝ) (dG : G→G→ℝ) (κ ζ : ℝ) (k : ℕ)
    (hl : IsAdmissible l) (hq : ∀ m,∀ q∈l m, NormalWord q.word)
    (hb : absoluteSum (R.connection τ) (RowIndex.weight κ ζ k (pathVariation dG)) p s a none l ≠ ∞)

local notation "D" => Matrix d d (CutAlgebra α)
local notation "C" => R.connection τ
local notation "wt" => RowIndex.weight κ ζ k (pathVariation dG)
attribute [local instance] pairCoeffNormed pairCoeffAddCommMonoid pairCoeffENorm pairCoeffComplete

theorem seriesSample_rightParity_as_measure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cells : ι → Set (RowIndex G)) (pt : ι → RowIndex G) (hc : ∀ j, MeasurableSet (cells j))
    (hd : Pairwise (Disjoint on cells)) (hdeg : ∀ j z, z∈cells j → RowIndex.degree z=(pt j).degree) (g : ParityIndex) :
    seriesSample C wt s cells pt p l * sampleParityMatrix (fun j => (pt j).degree) g =
      samplePairMeasure cells pt (fun i => rightParityPairMeasure g i
        (integratedWordPairRow C p s a dG κ ζ k hl hq (R.invariant τ) hb i)) := by
  rw [seriesSample_as_samplePairMeasure R τ p s a dG κ ζ k hl hq hb cells pt hc hd]
  apply Matrix.ext
  intro i j
  rw [mul_sampleParityMatrix_apply]
  let z := (pt i.1,pt j.2)
  let μ := integratedWordPairRow C p s a dG κ ζ k hl hq (R.invariant τ) hb z
  let : IsFiniteMeasure μ.variation := integratedWordPairRow_finite C p s a dG κ ζ k hl hq (R.invariant τ) hb z
  change pairParitySign (fun j => (pt j).degree) g j • μ (cells j.1×ˢcells i.2) =
    rightParityPairMeasure g z μ (cells j.1×ˢcells i.2)
  rw [rightParityPairMeasure_rectangle g z μ _ _ (hc j.1) (hc i.2) (pt j.1) (hdeg j.1)]
  rfl

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Set Sampling MeasureTheory MeasureTheory.VectorMeasure
open scoped Classical VectorMeasure ENNReal

theorem finiteMeasure_variation_weightedSum {Z V J : Type*} [MeasurableSpace Z] [Fintype J]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (μ : J → VectorMeasure Z V) (a : J → ℝ)
    (hμ : ∀ j, IsFiniteMeasure (μ j).variation) : IsFiniteMeasure (∑ j, a j • μ j).variation := by
  have hle : (∑ j, a j • μ j).variation ≤ ∑ j, (a j • μ j).variation := variation_finsetSum_le _ _
  refine ⟨(hle univ).trans_lt ?_⟩
  rw [Measure.finsetSum_apply _ _ univ]
  apply ENNReal.sum_lt_top.mpr
  intro j _
  let := hμ j
  exact measure_lt_top (a j • μ j).variation univ

theorem integral_density_weightedSum {Z V J : Type*} [MeasurableSpace Z] [Fintype J]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (μ : J → VectorMeasure Z V) (a : J → ℝ)
    (hμ : ∀ j, IsFiniteMeasure (μ j).variation) (f η : Z → ℝ) (hf : Measurable f) (hη : Measurable η)
    (B M : ℝ) (hB : 0≤B) (hbf : ∀ z, ‖f z‖≤B) (hbη : ∀ z, ‖η z‖≤M) :
    (∫ᵛ z, f z ∂•(differentialMeasure (∑ j, a j • μ j) η)) =
      ∑ j, a j • (∫ᵛ z, f z ∂•(differentialMeasure (μ j) η)) := by
  let ν : VectorMeasure Z V := ∑ j, a j • μ j
  let : IsFiniteMeasure ν.variation := finiteMeasure_variation_weightedSum μ a hμ
  have hi : ν.Integrable η := Integrable.of_bound hη.aestronglyMeasurable M (ae_of_all _ hbη)
  have hprod (j : J) : (a j • μ j).Integrable (fun z => f z*η z) := by
    let := hμ j
    apply Integrable.of_bound (hf.mul hη).aestronglyMeasurable (B*M)
    exact ae_of_all _ fun z => by
      change ‖f z*η z‖≤B*M
      rw [norm_mul]
      exact mul_le_mul (hbf z) (hbη z) (norm_nonneg _) hB
  change (∫ᵛ z, f z ∂•(differentialMeasure ν η)) = _
  rw [integral_density_bounded ν η hi f hf B hB hbf]
  unfold ν
  rw [integral_finsetSum_vectorMeasure (fun j _ => hprod j)]
  simp only [integral_smul_vectorMeasure]
  apply Finset.sum_congr rfl
  intro j _
  let := hμ j
  have hηi : (μ j).Integrable η := Integrable.of_bound hη.aestronglyMeasurable M (ae_of_all _ hbη)
  rw [integral_density_bounded (μ j) η hηi f hf B hB hbf]

end Novikov.PathCalculus
