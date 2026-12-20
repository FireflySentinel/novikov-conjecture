module

public import Novikov.ProductSamplingBound

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus.SmoothedWord

open Sampling Set Function MeasureTheory MeasureTheory.VectorMeasure
open scoped Classical ENNReal NNReal Matrix.Norms.Operator

variable {G : Type*} [Group G] (C : ChartConnection G) (weight : RowIndex G → ℝ)
    (S : Set (RowIndex G)) (hS : MeasurableSet S)

omit hS in
def restrictedScalarKernel (hS : MeasurableSet S) (w : SmoothedWord G) {M : ℝ≥0} (hM : w.rowNorm C weight (fun i => i∈S) ≤ M)
    (hw : Measurable weight) : ScalarKernel (RowIndex G) M where
  rows i := if i∈S then w.weightedRows C weight i else 0
  mass i := by
    split_ifs with hi
    · exact (le_iSup₂_of_le i hi le_rfl).trans hM
    · simp
  measurable_eval E hE := by
    have he := w.weightedRows_measurable C weight hw E hE
    convert he.indicator hS using 1
    funext i
    by_cases hi : i∈S <;> simp [hi,Set.indicator]

omit hS in
theorem restrictedScalarKernel_rows (w : SmoothedWord G) {M : ℝ≥0}
    (hM : w.rowNorm C weight (fun i => i∈S) ≤ M) (hw : Measurable weight) (hS : MeasurableSet S)
    {i : RowIndex G} (hi : i∈S) :
    (w.restrictedScalarKernel C weight S hS hM hw).rows i = w.weightedRows C weight i := by
  simp [restrictedScalarKernel,hi]

theorem restrictedScalarKernel_compose [Countable G] (w z : SmoothedWord G) {M N : ℝ≥0}
    (hw : w.rowNorm C weight (fun i => i∈S) ≤ M) (hz : z.rowNorm C weight (fun i => i∈S) ≤ N)
    (hweight : Measurable weight) (i : RowIndex G) (hi : i∈S) (hcov : ∀ J, w.output J∈S) :
    (w.restrictedScalarKernel C weight S hS hw hweight).composedRows (z.restrictedScalarKernel C weight S hS hz hweight) i =
      w.composedWeightedRows C weight z i := by
  apply VectorMeasure.ext
  intro E hE
  rw [ScalarKernel.composedRows,composeRow_apply]
  let L := z.restrictedScalarKernel C weight S hS hz hweight
  change (∫ᵛ y, L.rows y E ∂[rowMul; (w.restrictedScalarKernel C weight S hS hw hweight).rows i]) = _
  rw [restrictedScalarKernel_rows C weight S _ hw hweight hS hi]
  have hInt (J : w.Monomial) :
      (VectorMeasure.dirac (w.output J) (w.weightedRowCoefficient C weight i J)).Integrable
        (fun y => L.rows y E) := by
    rw [VectorMeasure.Integrable,variation_dirac]
    exact (integrable_dirac (by finiteness)).smul_measure (by finiteness)
  rw [weightedRows,atomicRow,integral_finsetSum_vectorMeasure (fun J _ => hInt J)]
  unfold composedWeightedRows
  simp only [_root_.sum_apply]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [VectorMeasure.integral_dirac]
  simp only [L,restrictedScalarKernel_rows C weight S _ hz hweight hS (hcov J)]
  rfl

variable {ι A : Type*} [Fintype ι] [NormedRing A] [NormedAlgebra ℝ A]

include hS in
theorem samplePairWord_product_bound_restricted [Countable G] (w z v u : SmoothedWord G)
    {M₁ M₂ N₁ N₂ D₁ D₂ : ℝ≥0}
    (hw : w.rowNorm C weight (fun i=>i∈S) ≤ M₁) (hz : z.rowNorm C weight (fun i=>i∈S) ≤ M₂)
    (hv : v.rowNorm C weight (fun i=>i∈S) ≤ N₁) (hu : u.rowNorm C weight (fun i=>i∈S) ≤ N₂)
    (hweight : Measurable weight) (cells : ι → Set (RowIndex G)) (points : ι → RowIndex G)
    (hC : ∀ j, MeasurableSet (cells j)) (hd : Pairwise (Disjoint on cells))
    (hpoints : ∀ j, points j∈S) (hcells : ∀ j, cells j⊆S)
    (hcover₁ : ∀ J, w.output J ∈ ⋃ j, cells j) (hcover₂ : ∀ J, u.output J ∈ ⋃ j, cells j)
    (hosc₁ : ∀ j, ∀ y ∈ cells j, (v.weightedRows C weight y - v.weightedRows C weight (points j)).variation univ ≤ D₁)
    (hosc₂ : ∀ j, ∀ y ∈ cells j, (z.weightedRows C weight y - z.weightedRows C weight (points j)).variation univ ≤ D₂)
    (a b : A) :
    domNorm (pairedTensor
      (cellSample cells points (w.composedWeightedRows C weight v))
      (cellSample cells points (u.composedWeightedRows C weight z)) (a*b) -
      samplePairWord C weight cells points w z a * samplePairWord C weight cells points v u b) ≤
      ((M₁ : ℝ) * D₁ * (N₂ * M₂ : ℝ) + (M₁*N₁ : ℝ) * ((N₂ : ℝ)*D₂)) * (‖a‖*‖b‖) := by
  let K₁ := w.restrictedScalarKernel C weight S hS hw hweight
  let K₂ := z.restrictedScalarKernel C weight S hS hz hweight
  let L₁ := v.restrictedScalarKernel C weight S hS hv hweight
  let L₂ := u.restrictedScalarKernel C weight S hS hu hweight
  have hcov₁ (i : ι) : (K₁.rows (points i)).restrict (⋃ j, cells j) = K₁.rows (points i) := by
    simp only [K₁,restrictedScalarKernel_rows C weight S _ hw hweight hS (hpoints i)]
    exact w.weightedRows_supported C weight (points i) (MeasurableSet.iUnion hC) hcover₁
  have hcov₂ (i : ι) : (L₂.rows (points i)).restrict (⋃ j, cells j) = L₂.rows (points i) := by
    simp only [L₂,restrictedScalarKernel_rows C weight S _ hu hweight hS (hpoints i)]
    exact u.weightedRows_supported C weight (points i) (MeasurableSet.iUnion hC) hcover₂
  have hs₁ : ∀ J, w.output J∈S := fun J => (iUnion_subset hcells) (hcover₁ J)
  have hs₂ : ∀ J, u.output J∈S := fun J => (iUnion_subset hcells) (hcover₂ J)
  have h₁ : cellSample cells points (K₁.composedRows L₁) = cellSample cells points (w.composedWeightedRows C weight v) := by
    ext i j
    change K₁.composedRows L₁ (points i) (cells j) = _
    rw [restrictedScalarKernel_compose C weight S hS w v hw hv hweight (points i) (hpoints i) hs₁]
    rfl
  have h₂ : cellSample cells points (L₂.composedRows K₂) = cellSample cells points (u.composedWeightedRows C weight z) := by
    ext i j
    change L₂.composedRows K₂ (points i) (cells j) = _
    rw [restrictedScalarKernel_compose C weight S hS u z hu hz hweight (points i) (hpoints i) hs₂]
    rfl
  have hosc₁' (j : ι) (y : RowIndex G) (hy : y∈cells j) : (L₁.rows y-L₁.rows (points j)).variation univ ≤ D₁ := by
    simpa only [L₁,restrictedScalarKernel_rows C weight S _ hv hweight hS (hcells j hy),restrictedScalarKernel_rows C weight S _ hv hweight hS (hpoints j)] using hosc₁ j y hy
  have hosc₂' (j : ι) (y : RowIndex G) (hy : y∈cells j) : (K₂.rows y-K₂.rows (points j)).variation univ ≤ D₂ := by
    simpa only [K₂,restrictedScalarKernel_rows C weight S _ hz hweight hS (hcells j hy),restrictedScalarKernel_rows C weight S _ hz hweight hS (hpoints j)] using hosc₂ j y hy
  have H := pairedSampling_product_error K₁ K₂ L₁ L₂ cells hC hd points hcov₁ hcov₂ hosc₁' hosc₂' a b
  rw [h₁,h₂] at H
  have hsample (v : SmoothedWord G) {M : ℝ≥0} (hM : v.rowNorm C weight (fun i=>i∈S) ≤ M) :
      cellSample cells points (v.restrictedScalarKernel C weight S hS hM hweight).rows = cellSample cells points (v.weightedRows C weight) := by
    ext i j
    change (v.restrictedScalarKernel C weight S hS hM hweight).rows (points i) (cells j) = _
    rw [restrictedScalarKernel_rows C weight S _ hM hweight hS (hpoints i)]
    rfl
  simpa only [K₁,K₂,L₁,L₂,hsample,samplePairWord,SmoothedWord.sampledRows] using H

end Novikov.PathCalculus.SmoothedWord
