module

public import NovikovDefinitions.ProjectionMesh
public import NovikovDefinitions.KernelEstimates

public import Novikov.RowKernel
public import Novikov.GradedPairing

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open MeasureTheory Set Function
open scoped ENNReal NNReal Matrix.Norms.Operator Classical

variable {G : Type*} [Group G]





theorem pathVariation_rowIndex (dist : G → G → ℝ) (i : RowIndex G) :
    pathVariation dist i.path = labelsVariation dist i.1.2.1.val := by
  have hn := i.card_jumps.symm
  let I : Finset (Fin i.path.jumps.card) := i.1.2.2.map (finCongr hn).toEmbedding
  have he : RowIndex.ofPath i.path I = i := by
    apply RowIndex.ext
    · exact RowIndex.ofPath_path _ _
    · rw [RowIndex.ofPath_monomial,RowIndex.monomial]
      dsimp [I]
      rw [Finset.map_map]
      congr 1
  exact congrArg (fun r : RowIndex G => labelsVariation dist r.1.2.1.val) he

theorem pathWeight_label (dist : G → G → ℝ) (κ ζ : ℝ) (n : ℕ) (i : RowIndex G) :
    i.weight κ ζ n (pathVariation dist) =
      Real.exp (κ * labelsVariation dist i.1.2.1.val) * (ζ*n)^i.1.2.2.card := by
  rw [RowIndex.weight,pathVariation_rowIndex,RowIndex.monomial,Finset.card_map]

theorem pathWeight_measurable (dist : G → G → ℝ) (κ ζ : ℝ) (n : ℕ) :
    Measurable (RowIndex.weight κ ζ n (pathVariation dist)) := by
  apply measurable_of_sigma
  intro k
  have he : (fun v : OpenCuts k.1 => RowIndex.weight κ ζ n (pathVariation dist) (⟨k,v⟩ : RowIndex G)) =
      fun _ => Real.exp (κ * labelsVariation dist k.2.1.val) * (ζ*n)^k.2.2.card := by
    funext v
    exact pathWeight_label dist κ ζ n _
  rw [he]
  exact measurable_const

namespace SmoothedWord

variable (w : SmoothedWord G)





theorem weightedRows_mass (C : ChartConnection G) (weight : RowIndex G → ℝ) (i : RowIndex G) :
    (w.weightedRows C weight i).variation univ ≤ ∑ J, ‖w.weightedRowCoefficient C weight i J‖ₑ :=
  Sampling.atomicRow_mass _ _

theorem weightedCoefficient_measurable (C : ChartConnection G) (weight : RowIndex G → ℝ)
    (hw : Measurable weight) (J : w.Monomial) :
    Measurable (fun i => w.weightedRowCoefficient C weight i J) :=
  ((w.rowCoefficient_measurable C J).mul measurable_const).div hw

theorem weightedRows_measurable (C : ChartConnection G) (weight : RowIndex G → ℝ)
    (hw : Measurable weight) (U : Set (RowIndex G)) (hU : MeasurableSet U) :
    StronglyMeasurable (fun i => w.weightedRows C weight i U) :=
  Sampling.atomicRow_stronglyMeasurable_eval w.output _ (w.weightedCoefficient_measurable C weight hw) U hU

theorem weightedRows_supported (C : ChartConnection G) (weight : RowIndex G → ℝ) (i : RowIndex G)
    {U : Set (RowIndex G)} (hU : MeasurableSet U) (hmem : ∀ J, w.output J ∈ U) :
    (w.weightedRows C weight i).restrict U = w.weightedRows C weight i :=
  Sampling.atomicRow_restrict _ _ hU hmem

theorem weighted_integral_representation [Countable G] (C : ChartConnection G) (weight : RowIndex G → ℝ)
    (i : RowIndex G) (f : RowIndex G → ℝ) :
    (∫ᵛ z, f z ∂[Sampling.rowMul; w.weightedRows C weight i]) =
      (∫ᵛ z, weight z * f z ∂[Sampling.rowMul; w.rows C i]) / weight i := by
  have hint (J : w.Monomial) : (VectorMeasure.dirac (w.output J) (w.weightedRowCoefficient C weight i J)).Integrable f := by
    rw [VectorMeasure.Integrable,MeasureTheory.VectorMeasure.variation_dirac]
    exact (integrable_dirac (by finiteness)).smul_measure (by finiteness)
  rw [weightedRows,Sampling.atomicRow,MeasureTheory.VectorMeasure.integral_finsetSum_vectorMeasure (fun J _ => hint J),w.integrate_rows,Finset.sum_div]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [MeasureTheory.VectorMeasure.integral_dirac]
  change w.weightedRowCoefficient C weight i J * f (w.output J) = _
  unfold weightedRowCoefficient
  field_simp

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem sampledRows_apply (C : ChartConnection G) (weight : RowIndex G → ℝ) (cells : ι → Set (RowIndex G))
    (points : ι → RowIndex G) (hC : ∀ j, MeasurableSet (cells j)) (i j : ι) :
    w.sampledRows C weight cells points i j =
      ∑ J : w.Monomial, if w.output J ∈ cells j then w.weightedRowCoefficient C weight (points i) J else 0 := by
  classical
  unfold sampledRows Sampling.cellSample weightedRows Sampling.atomicRow
  simp only [Matrix.of_apply,_root_.sum_apply]
  apply Finset.sum_congr rfl
  intro J _
  by_cases he : w.output J ∈ cells j <;> simp [hC,he]

theorem norm_sampledRows_le (C : ChartConnection G) (weight : RowIndex G → ℝ)
    (cells : ι → Set (RowIndex G)) (points : ι → RowIndex G)
    (hC : ∀ j, MeasurableSet (cells j)) (hd : Pairwise (Disjoint on cells))
    {M : ℝ≥0} (hM : ∀ i, (w.weightedRows C weight (points i)).variation univ ≤ M) :
    ‖w.sampledRows C weight cells points‖ ≤ M :=
  Sampling.norm_cellSample_le cells hC hd points (w.weightedRows C weight) hM

end SmoothedWord

variable {ι A : Type*} [Fintype ι] [NormedAddCommGroup A] [NormedSpace ℝ A]

def samplePairWord (C : ChartConnection G) (weight : RowIndex G → ℝ) (cells : ι → Set (RowIndex G))
    (points : ι → RowIndex G) (w z : SmoothedWord G) (a : A) : Matrix (ι × ι) (ι × ι) A :=
  Sampling.pairedTensor (w.sampledRows C weight cells points) (z.sampledRows C weight cells points) a

omit [Fintype ι] in
theorem samplePairWord_apply (C : ChartConnection G) (weight : RowIndex G → ℝ)
    (cells : ι → Set (RowIndex G)) (points : ι → RowIndex G) (w z : SmoothedWord G) (a : A)
    (hC : ∀ j, MeasurableSet (cells j)) (i j : ι × ι) :
    samplePairWord C weight cells points w z a i j =
      ((∑ J : w.Monomial, if w.output J ∈ cells j.1 then w.weightedRowCoefficient C weight (points i.1) J else 0) *
        (∑ K : z.Monomial, if z.output K ∈ cells i.2 then z.weightedRowCoefficient C weight (points j.2) K else 0)) • a := by
  change (w.sampledRows C weight cells points i.1 j.1 * z.sampledRows C weight cells points j.2 i.2) • a = _
  rw [w.sampledRows_apply C weight cells points hC,z.sampledRows_apply C weight cells points hC]

theorem domNorm_samplePairWord (C : ChartConnection G) (weight : RowIndex G → ℝ)
    (cells : ι → Set (RowIndex G)) (points : ι → RowIndex G) (w z : SmoothedWord G) (a : A)
    (hC : ∀ j, MeasurableSet (cells j)) (hd : Pairwise (Disjoint on cells))
    {M N : ℝ≥0} (hM : ∀ i, (w.weightedRows C weight (points i)).variation univ ≤ M)
    (hN : ∀ i, (z.weightedRows C weight (points i)).variation univ ≤ N) :
    domNorm (samplePairWord C weight cells points w z a) ≤ (M:ℝ) * (N:ℝ) * ‖a‖ := by
  refine (Sampling.domNorm_pairedTensor_le _ _ _).trans ?_
  gcongr
  · exact w.norm_sampledRows_le C weight cells points hC hd hM
  · exact z.norm_sampledRows_le C weight cells points hC hd hN

end Novikov.PathCalculus
