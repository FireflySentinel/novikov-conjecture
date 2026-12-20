module

public import NovikovDefinitions.KernelEstimates

public import Novikov.Sampling

@[expose] public section

noncomputable section

namespace Novikov.Sampling

open Set MeasureTheory MeasureTheory.VectorMeasure
open scoped ENNReal NNReal Matrix.Norms.Operator

variable {X J : Type*} [MeasurableSpace X] [Fintype J]



theorem atomicRow_sub (z : J → X) (c d : J → ℝ) :
    atomicRow z c - atomicRow z d = atomicRow z (fun j => c j-d j) := by
  classical
  unfold atomicRow
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ext E hE
  by_cases h : z j ∈ E <;> simp [hE,h]

theorem atomicRow_mass (z : J → X) (c : J → ℝ) :
    (atomicRow z c).variation univ ≤ ∑ j, ‖c j‖ₑ := by
  classical
  have h := variation_finsetSum_le (Finset.univ : Finset J)
    (fun j => VectorMeasure.dirac (z j) (c j))
  have H := (Measure.le_iff.mp h univ MeasurableSet.univ)
  simpa [atomicRow, Measure.finsetSum_apply, variation_dirac] using H

theorem atomicRow_variation_sub (z : J → X) (c d : J → ℝ) :
    (atomicRow z c - atomicRow z d).variation univ ≤ ∑ j, ‖c j-d j‖ₑ := by
  rw [atomicRow_sub]
  exact atomicRow_mass _ _

theorem atomicRow_restrict (z : J → X) (c : J → ℝ)
    {E : Set X} (hE : MeasurableSet E) (hz : ∀ j, z j ∈ E) :
    (atomicRow z c).restrict E = atomicRow z c := by
  classical
  ext U hU
  rw [VectorMeasure.restrict_apply _ hE hU]
  unfold atomicRow
  simp only [_root_.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : z j ∈ U
  · simp [hE,hU,h,hz j]
  · simp [hE,hU,h]

theorem atomicRow_stronglyMeasurable_eval (z : J → X) (c : X → J → ℝ)
    (hc : ∀ j, Measurable fun x => c x j) (E : Set X) (hE : MeasurableSet E) :
    StronglyMeasurable (fun x => atomicRow z (c x) E) := by
  classical
  unfold atomicRow
  simp only [_root_.sum_apply]
  apply Finset.stronglyMeasurable_fun_sum
  intro j _
  by_cases h : z j ∈ E
  · simpa [hE,h] using (hc j).stronglyMeasurable
  · simpa [hE,h] using (stronglyMeasurable_const : StronglyMeasurable (fun _ : X => (0 : ℝ)))

def atomicKernel (z : J → X) (c : X → J → ℝ)
    (hc : ∀ j, Measurable fun x => c x j)
    (M : ℝ≥0) (hM : ∀ x, (∑ j, ‖c x j‖ₑ) ≤ M) : ScalarKernel X M where
  rows := fun x => atomicRow z (c x)
  mass := fun x => (atomicRow_mass z (c x)).trans (hM x)
  measurable_eval := atomicRow_stronglyMeasurable_eval z c hc

theorem atomicKernel_oscillation (z : J → X) (c : X → J → ℝ)
    (hc : ∀ j, Measurable fun x => c x j)
    (M : ℝ≥0) (hM : ∀ x, (∑ j, ‖c x j‖ₑ) ≤ M) (x y : X) :
    ((atomicKernel z c hc M hM).rows x - (atomicKernel z c hc M hM).rows y).variation univ ≤
      ∑ j, ‖c x j-c y j‖ₑ := atomicRow_variation_sub z (c x) (c y)

end Novikov.Sampling
