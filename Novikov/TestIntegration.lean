module

public import Novikov.BumpWedge

@[expose] public section

noncomputable section

namespace Novikov.Sampling

open Set Filter Topology MeasureTheory MeasureTheory.VectorMeasure
open scoped VectorMeasure ENNReal

variable {X D : Type*} [MeasurableSpace X] [NormedAddCommGroup D]
  [NormedSpace ℝ D] [CompleteSpace D]

theorem differentialMeasure_finite (μ : VectorMeasure X D) (η : X → ℝ)
    (hη : μ.Integrable η) : IsFiniteMeasure (differentialMeasure μ η).variation := by
  rw [variation_differentialMeasure _ _ hη]
  exact isFiniteMeasure_withDensity (ne_of_lt hη.2)

theorem integral_density_simple (μ : VectorMeasure X D) [IsFiniteMeasure μ.variation]
    (η : X → ℝ) (hη : μ.Integrable η) (f : SimpleFunc X ℝ) :
    ∫ᵛ x, f x ∂•(differentialMeasure μ η) = ∫ᵛ x, f x * η x ∂•μ := by
  let ν := differentialMeasure μ η
  let : IsFiniteMeasure ν.variation := differentialMeasure_finite _ _ hη
  have hi (f : SimpleFunc X ℝ) : μ.Integrable (fun x => f x*η x) := by
    let C := ∑ y ∈ f.range, ‖y‖
    have hC : ∀ x, ‖f x‖ ≤ C := fun x => Finset.single_le_sum (fun y _ => norm_nonneg y) (SimpleFunc.mem_range_self f x)
    refine ((hη.norm.const_mul C).mono' (f.measurable.aestronglyMeasurable.mul hη.aestronglyMeasurable) ?_)
    exact ae_of_all _ fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  change ∫ᵛ x, f x ∂•ν = _
  induction f using SimpleFunc.induction with
  | @const c s hs =>
      have he : (fun x => SimpleFunc.piecewise s hs (SimpleFunc.const X c) (SimpleFunc.const X 0) x) =
          s.indicator (fun _ => c) := by
        funext x
        by_cases h : x∈s <;> simp [SimpleFunc.piecewise_apply,h,Set.indicator]
      rw [he,VectorMeasure.integral_indicator_const _ hs]
      have hm : (fun x => s.indicator (fun _ => c) x * η x) =
          c • s.indicator η := by
        funext x
        by_cases h : x∈s <;> simp [Set.indicator,h,smul_eq_mul]
      have hm' : (fun x => SimpleFunc.piecewise s hs (SimpleFunc.const X c) (SimpleFunc.const X 0) x * η x) = c • s.indicator η := by
        funext x
        rw [congrFun he x, congrFun hm x]
      rw [hm',VectorMeasure.integral_smul,VectorMeasure.integral_indicator hs]
      simp only [ν,differentialMeasure,VectorMeasure.withDensity_apply hη]
      rfl
  | @add f g hd hf hg =>
      simp only [SimpleFunc.add_apply]
      rw [VectorMeasure.integral_fun_add f.integrable_of_isFiniteMeasure g.integrable_of_isFiniteMeasure, hf, hg]
      simp_rw [add_mul]
      exact (VectorMeasure.integral_fun_add (hi f) (hi g)).symm

theorem integral_density_bounded (μ : VectorMeasure X D) [IsFiniteMeasure μ.variation]
    (η : X → ℝ) (hη : μ.Integrable η) (f : X → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ x, ‖f x‖ ≤ C) :
    ∫ᵛ x, f x ∂•(differentialMeasure μ η) = ∫ᵛ x, f x * η x ∂•μ := by
  let ν := differentialMeasure μ η
  let : IsFiniteMeasure ν.variation := differentialMeasure_finite _ _ hη
  let F := SimpleFunc.approxOn f hf (Icc (-C) C) 0 ⟨by linarith,hC⟩
  have hF (n : ℕ) (x : X) : ‖F n x‖ ≤ C := by
    rw [Real.norm_eq_abs,abs_le]
    exact SimpleFunc.approxOn_mem (s := Icc (-C) C) hf ⟨by linarith,hC⟩ n x
  have hlim (x : X) : Tendsto (fun n => F n x) atTop (𝓝 (f x)) :=
    SimpleFunc.tendsto_approxOn hf (s := Icc (-C) C) (y₀ := 0) ⟨by linarith,hC⟩ (subset_closure (abs_le.mp (by simpa [Real.norm_eq_abs] using hbound x)))
  have h₁ : Tendsto (fun n => ∫ᵛ x, F n x ∂•ν) atTop (𝓝 (∫ᵛ x, f x ∂•ν)) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (F n).measurable.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (hF n)) (ae_of_all _ hlim)
  have h₂ : Tendsto (fun n => ∫ᵛ x, F n x * η x ∂•μ) atTop (𝓝 (∫ᵛ x, f x * η x ∂•μ)) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun x => C * ‖η x‖)
      (fun n => (F n).measurable.aestronglyMeasurable.mul hη.aestronglyMeasurable) (hη.norm.const_mul C)
      (fun n => ae_of_all _ fun x => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hF n x) (norm_nonneg _))
      (ae_of_all _ fun x => (hlim x).mul tendsto_const_nhds)
  exact tendsto_nhds_unique h₁ (h₂.congr fun n => (integral_density_simple μ η hη (F n)).symm)

omit [CompleteSpace D] in
theorem scalarMeasure_finite (μ : VectorMeasure X D) [IsFiniteMeasure μ.variation]
    (L : D →L[ℝ] ℝ) :
    IsFiniteMeasure (μ.mapRange (L : D →+ ℝ) L.continuous).variation := by
  have hle : (μ.mapRange (L : D →+ ℝ) L.continuous).variation ≤ ‖L‖ₑ • μ.variation := by
    apply variation_le_of_forall_enorm_le
    intro E hE
    rw [mapRange_apply,AddMonoidHom.coe_ofClass,Measure.smul_apply]
    refine (L.le_opENorm _).trans ?_
    change ‖L‖ₑ * ‖μ E‖ₑ ≤ ‖L‖ₑ * μ.variation E
    gcongr
    exact enorm_measure_le_variation _ _
  refine ⟨(hle univ).trans_lt ?_⟩
  rw [Measure.smul_apply]
  exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)

theorem integral_scalarMeasure_simple (μ : VectorMeasure X D) [IsFiniteMeasure μ.variation]
    (L : D →L[ℝ] ℝ) (f : SimpleFunc X ℝ) :
    ∫ᵛ x, f x ∂<•(μ.mapRange (L : D →+ ℝ) L.continuous) = L (∫ᵛ x, f x ∂•μ) := by
  let ν := μ.mapRange (L : D →+ ℝ) L.continuous
  let : IsFiniteMeasure ν.variation := scalarMeasure_finite μ L
  change ∫ᵛ x, f x ∂<•ν = _
  induction f using SimpleFunc.induction with
  | @const c s hs =>
      have he : (fun x => SimpleFunc.piecewise s hs (SimpleFunc.const X c) (SimpleFunc.const X 0) x) =
          s.indicator (fun _ => c) := by
        funext x
        by_cases h : x∈s <;> simp [SimpleFunc.piecewise_apply,h,Set.indicator]
      rw [he,VectorMeasure.integral_indicator_const _ hs,VectorMeasure.integral_indicator_const _ hs]
      simp [ν,mapRange_apply,mul_comm]
  | @add f g hd hf hg =>
      simp only [SimpleFunc.add_apply]
      rw [VectorMeasure.integral_fun_add f.integrable_of_isFiniteMeasure g.integrable_of_isFiniteMeasure, hf, hg,
        VectorMeasure.integral_fun_add f.integrable_of_isFiniteMeasure g.integrable_of_isFiniteMeasure,_root_.map_add]

theorem integral_scalarMeasure_bounded (μ : VectorMeasure X D) [IsFiniteMeasure μ.variation]
    (L : D →L[ℝ] ℝ) (f : X → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ x, ‖f x‖ ≤ C) :
    ∫ᵛ x, f x ∂<•(μ.mapRange (L : D →+ ℝ) L.continuous) = L (∫ᵛ x, f x ∂•μ) := by
  let ν := μ.mapRange (L : D →+ ℝ) L.continuous
  let : IsFiniteMeasure ν.variation := scalarMeasure_finite μ L
  let F := SimpleFunc.approxOn f hf (Icc (-C) C) 0 ⟨by linarith,hC⟩
  have hF (n : ℕ) (x : X) : ‖F n x‖ ≤ C := by
    rw [Real.norm_eq_abs,abs_le]
    exact SimpleFunc.approxOn_mem (s := Icc (-C) C) hf ⟨by linarith,hC⟩ n x
  have hlim (x : X) : Tendsto (fun n => F n x) atTop (𝓝 (f x)) :=
    SimpleFunc.tendsto_approxOn hf (s := Icc (-C) C) (y₀ := 0) ⟨by linarith,hC⟩ (subset_closure (abs_le.mp (by simpa [Real.norm_eq_abs] using hbound x)))
  have h₁ : Tendsto (fun n => ∫ᵛ x, F n x ∂<•ν) atTop (𝓝 (∫ᵛ x, f x ∂<•ν)) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (F n).measurable.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (hF n)) (ae_of_all _ hlim)
  have h₂ : Tendsto (fun n => ∫ᵛ x, F n x ∂•μ) atTop (𝓝 (∫ᵛ x, f x ∂•μ)) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (F n).measurable.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (hF n)) (ae_of_all _ hlim)
  exact tendsto_nhds_unique h₁ ((L.continuous.continuousAt.tendsto.comp h₂).congr fun n =>
    (integral_scalarMeasure_simple μ L (F n)).symm)

end Novikov.Sampling
