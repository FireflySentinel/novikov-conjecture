module

public import NovikovDefinitions.KernelEstimates

public import Novikov.PositionField
public import Novikov.PairWordBound

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.VectorMeasure Set Function
open scoped Classical ENNReal NNReal Matrix.Norms.Operator

namespace Novikov.Sampling

variable {J : Type*} [Fintype J]

theorem matrix_enorm_le {M : Matrix J J ℝ} {b : ℝ≥0∞} (h : ∀ i, ∑ j, ‖M i j‖ₑ ≤ b) :
    ‖M‖ₑ ≤ b := by
  by_cases ht : b = ⊤
  · rw [ht]
    exact le_top
  lift b to ℝ≥0 using ht
  rw [enorm_eq_nnnorm,Matrix.linfty_opNNNorm_def, ENNReal.coe_le_coe]
  refine Finset.sup_le fun i _ => ?_
  specialize h i
  simp only [enorm_eq_nnnorm] at h
  exact_mod_cast h

end Novikov.Sampling

namespace Novikov.PathCalculus.SmoothedWord

open Cut Sampling

variable {G J : Type*} [Group G] (w : SmoothedWord G)
    (C : ChartConnection G) (weight : RowIndex G → ℝ)



theorem rowNorm_eq [Countable G] (P : RowIndex G → Prop) :
    w.rowNorm C weight P =
      ⨆ i, ⨆ (_ : P i), ∑ j, ‖w.weightedRowCoefficient C weight i j‖ₑ := by
  simp only [rowNorm,w.weightedRows_mass_eq]

theorem rowNorm_mono {P Q : RowIndex G → Prop} (h : ∀ i, P i → Q i) :
    w.rowNorm C weight P ≤ w.rowNorm C weight Q :=
  iSup_le fun i => iSup_le fun hi => le_iSup₂_of_le i (h i hi) le_rfl

variable [Fintype J] (cells : J → Set (RowIndex G)) (points : J → RowIndex G)
    (hC : ∀ j, MeasurableSet (cells j)) (hd : Pairwise (Disjoint on cells))

include hC hd in
theorem sampledRows_enorm_row (i : J) :
    (∑ j, ‖w.sampledRows C weight cells points i j‖ₑ) ≤
    (w.weightedRows C weight (points i)).variation univ := by
  let μ := w.weightedRows C weight (points i)
  refine le_trans ?_ (sum_measure_le_measure_univ (μ:=μ.variation) (s:=Finset.univ)
    (t:=cells) (fun j _ => (hC j).nullMeasurableSet) (fun _ _ _ _ hi => Disjoint.aedisjoint (hd hi)))
  exact Finset.sum_le_sum fun j _ => enorm_measure_le_variation μ (cells j)

include hC hd in
theorem sampledRows_enorm :
    ‖w.sampledRows C weight cells points‖ₑ ≤ w.rowNorm C weight (fun _ => True) := by
  refine matrix_enorm_le fun i => ?_
  exact (w.sampledRows_enorm_row C weight cells points hC hd i).trans
    (le_iSup₂_of_le (points i) trivial le_rfl)

include hC hd in
theorem filteredRows_enorm (P : RowIndex G → Prop) :
    ‖filterRows (fun i _ => P (points i)) (w.sampledRows C weight cells points)‖ₑ ≤
    w.rowNorm C weight P := by
  refine matrix_enorm_le fun i => ?_
  by_cases h : P (points i)
  · simp only [filterRows,Matrix.of_apply,ite_eq_left h]
    exact (w.sampledRows_enorm_row C weight cells points hC hd i).trans
      (le_iSup₂_of_le (points i) h le_rfl)
  · simp [filterRows,h]

end Novikov.PathCalculus.SmoothedWord
