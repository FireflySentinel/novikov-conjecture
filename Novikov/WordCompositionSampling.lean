module

public import Novikov.RowSupremum
public import Novikov.RowPartition

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus.SmoothedWord

open Sampling Set Function MeasureTheory MeasureTheory.VectorMeasure
open scoped Classical ENNReal NNReal Matrix.Norms.Operator

variable {G : Type*} [Group G] (C : ChartConnection G) (weight : RowIndex G → ℝ)

def scalarKernel (w : SmoothedWord G) {M : ℝ≥0} (hM : w.rowNorm C weight (fun _ => True) ≤ M)
    (hw : Measurable weight) : ScalarKernel (RowIndex G) M where
  rows := w.weightedRows C weight
  mass i := (le_iSup₂_of_le i trivial le_rfl).trans hM
  measurable_eval := w.weightedRows_measurable C weight hw

def composedWeightedRows (w z : SmoothedWord G) (i : RowIndex G) : VectorMeasure (RowIndex G) ℝ :=
  ∑ J : w.Monomial, w.weightedRowCoefficient C weight i J • z.weightedRows C weight (w.output J)

theorem composedWeightedRows_eq [Countable G] (w z : SmoothedWord G) {M N : ℝ≥0}
    (hw : w.rowNorm C weight (fun _ => True) ≤ M) (hz : z.rowNorm C weight (fun _ => True) ≤ N)
    (hweight : Measurable weight) (i : RowIndex G) :
    (w.scalarKernel C weight hw hweight).composedRows (z.scalarKernel C weight hz hweight) i =
      w.composedWeightedRows C weight z i := by
  apply VectorMeasure.ext
  intro E hE
  rw [ScalarKernel.composedRows, composeRow_apply]
  change (∫ᵛ x, z.weightedRows C weight x E ∂[rowMul; w.weightedRows C weight i]) = _
  have hInt (J : w.Monomial) :
      (VectorMeasure.dirac (w.output J) (w.weightedRowCoefficient C weight i J)).Integrable
        (fun x => z.weightedRows C weight x E) := by
    rw [VectorMeasure.Integrable,variation_dirac]
    exact (integrable_dirac (by finiteness)).smul_measure (by finiteness)
  rw [weightedRows, atomicRow, integral_finsetSum_vectorMeasure (fun J _ => hInt J)]
  unfold composedWeightedRows
  simp only [_root_.sum_apply]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [VectorMeasure.integral_dirac]
  rfl

variable {ι A : Type*} [Fintype ι] [NormedRing A] [NormedAlgebra ℝ A]

theorem samplePairWord_product_bound [Countable G] (w z v u : SmoothedWord G)
    {M₁ M₂ N₁ N₂ D₁ D₂ : ℝ≥0}
    (hw : w.rowNorm C weight (fun _=>True) ≤ M₁) (hz : z.rowNorm C weight (fun _=>True) ≤ M₂)
    (hv : v.rowNorm C weight (fun _=>True) ≤ N₁) (hu : u.rowNorm C weight (fun _=>True) ≤ N₂)
    (hweight : Measurable weight) (cells : ι → Set (RowIndex G)) (points : ι → RowIndex G)
    (hC : ∀ j, MeasurableSet (cells j)) (hd : Pairwise (Disjoint on cells))
    (hcover₁ : ∀ J, w.output J ∈ ⋃ j, cells j) (hcover₂ : ∀ J, u.output J ∈ ⋃ j, cells j)
    (hosc₁ : ∀ j, ∀ y ∈ cells j, (v.weightedRows C weight y - v.weightedRows C weight (points j)).variation univ ≤ D₁)
    (hosc₂ : ∀ j, ∀ y ∈ cells j, (z.weightedRows C weight y - z.weightedRows C weight (points j)).variation univ ≤ D₂)
    (a b : A) :
    domNorm (pairedTensor
      (cellSample cells points (w.composedWeightedRows C weight v))
      (cellSample cells points (u.composedWeightedRows C weight z)) (a*b) -
      samplePairWord C weight cells points w z a * samplePairWord C weight cells points v u b) ≤
      ((M₁ : ℝ) * D₁ * (N₂ * M₂ : ℝ) + (M₁*N₁ : ℝ) * ((N₂ : ℝ)*D₂)) * (‖a‖*‖b‖) := by
  let K₁ := w.scalarKernel C weight hw hweight
  let K₂ := z.scalarKernel C weight hz hweight
  let L₁ := v.scalarKernel C weight hv hweight
  let L₂ := u.scalarKernel C weight hu hweight
  have hcov₁ (i : ι) : (K₁.rows (points i)).restrict (⋃ j, cells j) = K₁.rows (points i) :=
    w.weightedRows_supported C weight (points i) (MeasurableSet.iUnion hC) hcover₁
  have hcov₂ (i : ι) : (L₂.rows (points i)).restrict (⋃ j, cells j) = L₂.rows (points i) :=
    u.weightedRows_supported C weight (points i) (MeasurableSet.iUnion hC) hcover₂
  have h₁ : K₁.composedRows L₁ = w.composedWeightedRows C weight v :=
    funext (w.composedWeightedRows_eq C weight v hw hv hweight)
  have h₂ : L₂.composedRows K₂ = u.composedWeightedRows C weight z :=
    funext (u.composedWeightedRows_eq C weight z hu hz hweight)
  have H := pairedSampling_product_error K₁ K₂ L₁ L₂ cells hC hd points hcov₁ hcov₂ hosc₁ hosc₂ a b
  rw [h₁,h₂] at H
  exact H

end Novikov.PathCalculus.SmoothedWord
