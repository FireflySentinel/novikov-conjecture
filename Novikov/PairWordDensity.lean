module

public import Novikov.PairWordBound

@[expose] public section

noncomputable section

namespace Novikov.Sampling

open Set MeasureTheory MeasureTheory.VectorMeasure Filter Topology
open scoped VectorMeasure ENNReal

variable {X J D : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
  [Fintype J] [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

theorem differentialMeasure_atomic (z : J → X) (c : J → D) (η : X → ℝ) :
    differentialMeasure (∑ j : J, VectorMeasure.dirac (z j) (c j)) η =
      ∑ j : J, VectorMeasure.dirac (z j) (η (z j) • c j) := by
  classical
  have hi (f : X → ℝ) (j : J) : (VectorMeasure.dirac (z j) (c j)).Integrable f := by
    rw [VectorMeasure.Integrable,variation_dirac]
    exact (integrable_dirac (by finiteness)).smul_measure (by finiteness)
  ext E hE
  rw [differentialMeasure,VectorMeasure.withDensity_apply (Integrable.finsetSum_vectorMeasure fun j _ => hi η j),
    ← VectorMeasure.integral_indicator hE,integral_finsetSum_vectorMeasure (fun j _ => hi (E.indicator η) j)]
  simp_rw [VectorMeasure.integral_dirac,_root_.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : z j ∈ E <;> simp [hE,hj]

omit [Fintype J] [MeasurableSingletonClass X] in
theorem differentialMeasure_injective_of_positive
    (μ ν : VectorMeasure X D) [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (η : X → ℝ) (hη : Measurable η) (hpos : ∀ x, 0 < η x)
    (hμ : μ.Integrable η) (hν : ν.Integrable η)
    (he : differentialMeasure μ η = differentialMeasure ν η) : μ = ν := by
  ext S hS
  let f : ℕ → X → ℝ := fun n => S.indicator (fun x => min (n : ℝ) (η x)⁻¹)
  have hf (n : ℕ) : Measurable (f n) := (measurable_const.min hη.inv).indicator hS
  have hb (n : ℕ) (x : X) : ‖f n x‖ ≤ n := by
    by_cases hx : x ∈ S
    · dsimp only [f]
      rw [Set.indicator_of_mem hx,Real.norm_eq_abs,abs_of_nonneg (le_min (Nat.cast_nonneg n) (inv_nonneg.mpr (hpos x).le))]
      exact min_le_left _ _
    · simp [f,hx]
  have hb' (n : ℕ) (x : X) : ‖f n x * η x‖ ≤ 1 := by
    by_cases hx : x ∈ S
    · dsimp only [f]
      rw [Set.indicator_of_mem hx,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (le_min (Nat.cast_nonneg n) (inv_nonneg.mpr (hpos x).le)) (hpos x).le)]
      calc
        _ ≤ (η x)⁻¹ * η x := mul_le_mul_of_nonneg_right (min_le_right _ _) (hpos x).le
        _ = 1 := inv_mul_cancel₀ (hpos x).ne'
    · simp [f,hx]
  have ht (x : X) : Tendsto (fun n => f n x * η x) atTop (𝓝 (S.indicator (fun _ : X => (1 : ℝ)) x)) := by
    by_cases hx : x ∈ S
    · obtain ⟨N,hN⟩ := exists_nat_ge ((η x)⁻¹)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      dsimp only [f]
      rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx,min_eq_right (hN.trans (by exact_mod_cast hn)),inv_mul_cancel₀ (hpos x).ne']
    · simp [f,hx]
  have hlim (τ : VectorMeasure X D) [IsFiniteMeasure τ.variation] :
      Tendsto (fun n => ∫ᵛ x, f n x * η x ∂•τ) atTop (𝓝 (τ S)) := by
    have h := VectorMeasure.tendsto_integral_of_dominated_convergence (μ := τ)
      (B := ContinuousLinearMap.lsmul ℝ ℝ (E := D)) (fun _ => (1 : ℝ))
      (fun n => ((hf n).mul hη).aestronglyMeasurable) (integrable_const _) (fun n => ae_of_all _ (hb' n)) (ae_of_all _ ht)
    rw [VectorMeasure.integral_indicator_const _ hS] at h
    simpa using h
  have heq (n : ℕ) : (∫ᵛ x, f n x * η x ∂•μ) = ∫ᵛ x, f n x * η x ∂•ν := by
    rw [← integral_density_bounded μ η hμ (f n) (hf n) n (Nat.cast_nonneg n) (hb n),he,
      integral_density_bounded ν η hν (f n) (hf n) n (Nat.cast_nonneg n) (hb n)]
  exact tendsto_nhds_unique (hlim μ) ((hlim ν).congr (fun n => (heq n).symm))


section IntegratedDensity

variable {Ω : Type*} [MeasurableSpace Ω]
  (ρ : Measure Ω) (K : Ω→VectorMeasure X D)
  (hK : ∀ E : Set X, MeasurableSet E → AEStronglyMeasurable (fun u => K u E) ρ)
  (M : Ω→ℝ) (hM : Integrable M ρ)
  (hb : ∀ᵐ u ∂ρ, 0≤M u ∧ (K u).variation univ ≤ ENNReal.ofReal (M u))

include hK hM hb in
omit [Fintype J] [MeasurableSingletonClass X] in
theorem integralRow_bounded_measurable (f : X→ℝ) (hf : Measurable f) (C : ℝ) (hC : 0≤C)
    (hbound : ∀ x, ‖f x‖≤C) : AEStronglyMeasurable (fun u => ∫ᵛ x, f x ∂•(K u)) ρ := by
  let F := SimpleFunc.approxOn f hf (Icc (-C) C) 0 ⟨by linarith,hC⟩
  have hF (n : ℕ) (x : X) : ‖F n x‖ ≤ C := by
    rw [Real.norm_eq_abs,abs_le]
    exact SimpleFunc.approxOn_mem (s := Icc (-C) C) hf ⟨by linarith,hC⟩ n x
  have hlim (x : X) : Tendsto (fun n => F n x) atTop (𝓝 (f x)) :=
    SimpleFunc.tendsto_approxOn hf (s := Icc (-C) C) (y₀ := 0) ⟨by linarith,hC⟩
      (subset_closure (abs_le.mp (by simpa [Real.norm_eq_abs] using hbound x)))
  apply aestronglyMeasurable_of_tendsto_ae atTop (fun n => (integralRow_integral_simple ρ K hK M hM hb (F n)).1)
  filter_upwards [hb] with u hu
  let : IsFiniteMeasure (K u).variation := ⟨hu.2.trans_lt ENNReal.ofReal_lt_top⟩
  exact VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (F n).measurable.aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (hF n)) (ae_of_all _ hlim)

include hK hM hb in
omit [Fintype J] [MeasurableSingletonClass X] in
theorem integralRow_density_measurable (η : X→ℝ) (hη : Measurable η) (C : ℝ) (hC : 0≤C)
    (hbound : ∀ x, ‖η x‖≤C) (S : Set X) (hS : MeasurableSet S) :
    AEStronglyMeasurable (fun u => differentialMeasure (K u) η S) ρ := by
  have hS' : ∀ x, ‖S.indicator η x‖ ≤ C := by
    intro x
    by_cases hx : x∈S
    · rw [Set.indicator_of_mem hx]
      exact hbound x
    · rw [Set.indicator_of_notMem hx]
      simpa using hC
  apply (integralRow_bounded_measurable ρ K hK M hM hb (S.indicator η) (hη.indicator hS) C hC hS').congr
  filter_upwards [hb] with u hu
  let : IsFiniteMeasure (K u).variation := ⟨hu.2.trans_lt ENNReal.ofReal_lt_top⟩
  have hi : (K u).Integrable η := Integrable.of_bound hη.aestronglyMeasurable C (ae_of_all _ hbound)
  rw [differentialMeasure,VectorMeasure.withDensity_apply hi,VectorMeasure.integral_indicator hS]

include hb in
omit [Fintype J] [MeasurableSingletonClass X] in
theorem integralRow_density_bound (η : X→ℝ) (hη : Measurable η) (C : ℝ) (hC : 0≤C)
    (hbound : ∀ x, ‖η x‖≤C) :
    ∀ᵐ u ∂ρ, 0≤C*M u ∧ (differentialMeasure (K u) η).variation univ ≤ ENNReal.ofReal (C*M u) := by
  filter_upwards [hb] with u hu
  let : IsFiniteMeasure (K u).variation := ⟨hu.2.trans_lt ENNReal.ofReal_lt_top⟩
  have hi : (K u).Integrable η := Integrable.of_bound hη.aestronglyMeasurable C (ae_of_all _ hbound)
  refine ⟨mul_nonneg hC hu.1,?_⟩
  rw [variation_differentialMeasure _ _ hi,ENNReal.ofReal_mul hC]
  have hle : (K u).variation.withDensity (fun x => ‖η x‖ₑ) ≤
      (K u).variation.withDensity (fun _ => ENNReal.ofReal C) := by
    apply withDensity_mono
    exact ae_of_all _ (fun x => by
      change ‖η x‖ₑ ≤ ENNReal.ofReal C
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hbound x))
  refine (hle univ).trans ?_
  rw [withDensity_const,Measure.smul_apply]
  change ENNReal.ofReal C * (K u).variation univ ≤ ENNReal.ofReal C * ENNReal.ofReal (M u)
  gcongr
  exact hu.2

omit [Fintype J] [MeasurableSingletonClass X] in
theorem integralRow_density (η : X→ℝ) (hη : Measurable η) (C : ℝ) (hC : 0≤C)
    (hbound : ∀ x, ‖η x‖≤C) :
    differentialMeasure (integralRow ρ K hK M hM hb) η =
      integralRow ρ (fun u => differentialMeasure (K u) η)
        (integralRow_density_measurable ρ K hK M hM hb η hη C hC hbound)
        (fun u => C*M u) (hM.const_mul C) (integralRow_density_bound ρ K M hb η hη C hC hbound) := by
  let ν := integralRow ρ K hK M hM hb
  let : IsFiniteMeasure ν.variation := ⟨(integralRow_variation ρ K hK M hM hb).trans_lt ENNReal.ofReal_lt_top⟩
  have hi : ν.Integrable η := Integrable.of_bound hη.aestronglyMeasurable C (ae_of_all _ hbound)
  ext S hS
  have hS' : ∀ x, ‖S.indicator η x‖ ≤ C := by
    intro x
    by_cases hx : x∈S
    · rw [Set.indicator_of_mem hx]
      exact hbound x
    · rw [Set.indicator_of_notMem hx]
      simpa using hC
  rw [differentialMeasure,VectorMeasure.withDensity_apply hi,← VectorMeasure.integral_indicator hS,integralRow_apply]
  rw [integralRow_integral_bounded ρ K hK M hM hb (S.indicator η) (hη.indicator hS) C hC hS']
  apply MeasureTheory.integral_congr_ae
  filter_upwards [hb] with u hu
  let : IsFiniteMeasure (K u).variation := ⟨hu.2.trans_lt ENNReal.ofReal_lt_top⟩
  have hu' : (K u).Integrable η := Integrable.of_bound hη.aestronglyMeasurable C (ae_of_all _ hbound)
  rw [differentialMeasure,VectorMeasure.withDensity_apply hu',VectorMeasure.integral_indicator hS]

end IntegratedDensity

end Novikov.Sampling

namespace Novikov.PathCalculus

open Set MeasureTheory MeasureTheory.VectorMeasure Sampling
open scoped ENNReal

variable {G D : Type*} [Group G] [Countable G] [NormedAddCommGroup D]
  [NormedSpace ℝ D] [CompleteSpace D]

def inversePairWeight (weight : RowIndex G → ℝ) (i : RowIndex G × RowIndex G)
    (j : RowIndex G × RowIndex G) : ℝ :=
  (weight i.1 * weight i.2) / (weight j.1 * weight j.2)

omit [Group G] [Countable G] in
theorem inversePairWeight_measurable (weight : RowIndex G → ℝ) (hw : Measurable weight)
    (i : RowIndex G × RowIndex G) : Measurable (inversePairWeight weight i) :=
  measurable_const.div ((hw.comp measurable_fst).mul (hw.comp measurable_snd))

omit [Group G] [Countable G] in
theorem inversePairWeight_bound (weight : RowIndex G → ℝ) (hw : ∀ j, 1 ≤ weight j)
    (i j : RowIndex G × RowIndex G) : ‖inversePairWeight weight i j‖ ≤ weight i.1 * weight i.2 := by
  have hi : 0 ≤ weight i.1 * weight i.2 := mul_nonneg (by linarith [hw i.1]) (by linarith [hw i.2])
  have hj : 1 ≤ weight j.1 * weight j.2 := by simpa using mul_le_mul (hw j.1) (hw j.2) (by norm_num) (by linarith [hw j.1])
  rw [inversePairWeight,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hi (by linarith [hj]))]
  exact div_le_self hi hj

theorem pairWordRow_removeWeight (C : ChartConnection G) (weight : RowIndex G → ℝ)
    (hw : ∀ i, 0 < weight i) (w z : SmoothedWord G) (i : RowIndex G × RowIndex G) (a : D) :
    differentialMeasure (pairWordRow C weight w z i a) (inversePairWeight weight i) =
      pairWordRow C (fun _ => 1) w z i a := by
  unfold pairWordRow
  rw [differentialMeasure_atomic]
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  rw [smul_smul]
  congr 1
  unfold SmoothedWord.weightedRowCoefficient inversePairWeight
  dsimp
  simp only [mul_one,div_one]
  field_simp [ne_of_gt (hw i.1),ne_of_gt (hw i.2),ne_of_gt (hw (w.output p.1)),ne_of_gt (hw (z.output p.2))]

end Novikov.PathCalculus


namespace Novikov

open PathCalculus Sampling MeasureTheory MeasureTheory.VectorMeasure
open scoped VectorMeasure ENNReal

variable {G D : Type*} [Group G] [Countable G] [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

theorem separation_inverse_weighted (μ ν : VectorMeasure (RowIndex G × RowIndex G) D)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (weight : RowIndex G → ℝ) (hw : Measurable weight) (hpositive : ∀ x, 1≤weight x)
    (i : RowIndex G × RowIndex G)
    (htests : ∀ F H : TestForm G,
      Measurable (fun j : RowIndex G × RowIndex G => j.1.eval F.charts * j.2.eval H.charts) →
      (∃ C : ℝ, ∀ j : RowIndex G × RowIndex G, ‖j.1.eval F.charts * j.2.eval H.charts‖ ≤ C) →
      (∫ᵛ j, j.1.eval F.charts * j.2.eval H.charts ∂•(differentialMeasure μ (inversePairWeight weight i))) =
      (∫ᵛ j, j.1.eval F.charts * j.2.eval H.charts ∂•(differentialMeasure ν (inversePairWeight weight i)))) : μ=ν := by
  let η := inversePairWeight weight i
  have hη : Measurable η := inversePairWeight_measurable weight hw i
  have hpos (j : RowIndex G × RowIndex G) : 0<η j := by
    unfold η inversePairWeight
    exact div_pos (mul_pos (by linarith [hpositive i.1]) (by linarith [hpositive i.2]))
      (mul_pos (by linarith [hpositive j.1]) (by linarith [hpositive j.2]))
  have hμ : μ.Integrable η := Integrable.of_bound hη.aestronglyMeasurable _ (ae_of_all _ (inversePairWeight_bound weight hpositive i))
  have hν : ν.Integrable η := Integrable.of_bound hη.aestronglyMeasurable _ (ae_of_all _ (inversePairWeight_bound weight hpositive i))
  let : IsFiniteMeasure (differentialMeasure μ η).variation := differentialMeasure_finite μ η hμ
  let : IsFiniteMeasure (differentialMeasure ν η).variation := differentialMeasure_finite ν η hν
  exact differentialMeasure_injective_of_positive μ ν η hη hpos hμ hν
    (separation_of_bounded_tests (differentialMeasure μ η) (differentialMeasure ν η) htests)

end Novikov

namespace Novikov.PathCalculus

variable {G : Type*} [SeminormedGroup G]

theorem pathVariation_nonneg (p : Path G) : 0 ≤ pathVariation dist p := by
  unfold pathVariation labelsVariation
  exact add_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) dist_nonneg

theorem pathWeight_ge_one (κ ζ : ℝ) (n : ℕ) (hκ : 0≤κ) (hζn : 1≤ζ*n) (i : RowIndex G) :
    (1 : ℝ) ≤ i.weight κ ζ n (pathVariation dist) := by
  have he : (1 : ℝ) ≤ Real.exp (κ*pathVariation dist i.path) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg hκ (pathVariation_nonneg i.path))
  have hp : (1 : ℝ) ≤ (ζ*n)^i.monomial.card := one_le_pow₀ hζn
  rw [RowIndex.weight]
  exact one_le_mul_of_one_le_of_one_le he hp

end Novikov.PathCalculus
