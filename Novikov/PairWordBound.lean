module

public import Novikov.PairWordMeasure

@[expose] public section

noncomputable section

namespace Novikov.Sampling

open MeasureTheory MeasureTheory.VectorMeasure Set Function
open scoped ENNReal

variable {X J D : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
  [Fintype J] [NormedAddCommGroup D]

theorem variation_atomicVectorRow (z : J → X) (c : J → D) (hz : Injective z) :
    (∑ j : J, VectorMeasure.dirac (z j) (c j)).variation univ = ∑ j, ‖c j‖ₑ := by
  classical
  let μ : VectorMeasure X D := ∑ j : J, VectorMeasure.dirac (z j) (c j)
  change μ.variation univ = _
  apply le_antisymm
  · have h := variation_finsetSum_le (Finset.univ : Finset J) (fun j => VectorMeasure.dirac (z j) (c j))
    simpa [μ, Measure.finsetSum_apply, variation_dirac] using (Measure.le_iff.mp h univ MeasurableSet.univ)
  · have he (j : J) : μ {z j} = c j := by
      unfold μ
      simp only [_root_.sum_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        exact VectorMeasure.dirac_apply_of_notMem (by simpa [hz.eq_iff] using hk)
      · simp
    have hd : Pairwise (Disjoint on fun j : J => ({z j} : Set X)) := by
      intro j k hjk
      simpa [hz.eq_iff] using hjk
    calc
      ∑ j, ‖c j‖ₑ = ∑ j, μ.variation {z j} := by simp [variation_apply_singleton,he]
      _ = μ.variation (⋃ j : J, ({z j} : Set X)) := by
        rw [measure_iUnion hd (fun _ => MeasurableSet.singleton _),tsum_fintype]
      _ ≤ μ.variation univ := measure_mono (subset_univ _)

end Novikov.Sampling

namespace Novikov.PathCalculus

open MeasureTheory MeasureTheory.VectorMeasure Sampling Set Function
open scoped ENNReal

variable {G D : Type*} [Group G] [Countable G] [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem SmoothedWord.weightedRows_mass_eq (C : ChartConnection G) (weight : RowIndex G → ℝ)
    (w : SmoothedWord G) (i : RowIndex G) :
    (w.weightedRows C weight i).variation univ = ∑ J, ‖w.weightedRowCoefficient C weight i J‖ₑ :=
  variation_atomicVectorRow _ _ w.output_injective

theorem pairWordRow_variation (C : ChartConnection G) (weight : RowIndex G → ℝ)
    (w z : SmoothedWord G) (i : RowIndex G × RowIndex G) (a : D) :
    (pairWordRow C weight w z i a).variation univ =
      (w.weightedRows C weight i.1).variation univ *
      (z.weightedRows C weight i.2).variation univ * ‖a‖ₑ := by
  classical
  unfold pairWordRow
  rw [variation_atomicVectorRow, w.weightedRows_mass_eq C weight i.1, z.weightedRows_mass_eq C weight i.2]
  · simp only [enorm_smul,enorm_mul,Fintype.sum_prod_type,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
  · intro p q h
    exact Prod.ext (w.output_injective (congrArg Prod.fst h)) (z.output_injective (congrArg Prod.snd h))

omit [Countable G] in
theorem pairWordRow_measurable (C : ChartConnection G) (weight : RowIndex G → ℝ)
    (hw : Measurable weight) (w z : SmoothedWord G) (a : D)
    (E : Set (RowIndex G × RowIndex G)) (hE : MeasurableSet E) :
    StronglyMeasurable (fun i => pairWordRow C weight w z i a E) := by
  classical
  unfold pairWordRow
  simp only [_root_.sum_apply]
  apply Finset.stronglyMeasurable_fun_sum
  intro p _
  by_cases hp : (w.output p.1,z.output p.2) ∈ E
  · simp only [VectorMeasure.dirac_apply_of_mem hE hp]
    exact (((w.weightedCoefficient_measurable C weight hw p.1).comp measurable_fst).mul
      ((z.weightedCoefficient_measurable C weight hw p.2).comp measurable_snd)).stronglyMeasurable.smul
          stronglyMeasurable_const
  · simpa [hp] using (stronglyMeasurable_const : StronglyMeasurable (fun _ : RowIndex G × RowIndex G => (0 : D)))

end Novikov.PathCalculus
