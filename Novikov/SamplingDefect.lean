module

public import Novikov.Sampling

@[expose] public section

noncomputable section

namespace Novikov.Sampling

open Set MeasureTheory
open scoped NNReal ENNReal

theorem sampled_integral_defect
    {Ω A : Type*} [MeasurableSpace Ω] [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (μ : Measure Ω) [SFinite μ]
    (φ : A → ℝ) (h0 : φ 0 = 0) {C : ℝ≥0} (hLip : LipschitzWith C φ)
    (hadd : ∀ v w, φ (v+w) ≤ φ v + φ w)
    (hsmul : ∀ (c : ℝ) v, φ (c • v) ≤ ‖c‖ * φ v)
    (E₀ : A) (he₀ : E₀*E₀=E₀)
    (F : Ω → A) (P : Ω × Ω → A)
    (hf : Integrable F μ) (hP : Integrable P (μ.prod μ))
    (hs : (∫ z, P z ∂μ.prod μ) =
      (∫ u, F u ∂μ) - E₀*(∫ u, F u ∂μ) - (∫ u, F u ∂μ)*E₀)
    (b : Ω × Ω → ℝ) (hb : Integrable b (μ.prod μ))
    (hbound : ∀ᵐ z ∂μ.prod μ, φ (F z.1 * F z.2 - P z) ≤ b z) :
    φ ((E₀ + ∫ u, F u ∂μ) * (E₀ + ∫ u, F u ∂μ) - (E₀ + ∫ u, F u ∂μ)) ≤
      ∫ z, b z ∂μ.prod μ := by
  let S := ∫ u, F u ∂μ
  have hprod : Integrable (fun z : Ω × Ω => F z.1 * F z.2) (μ.prod μ) :=
    hf.mul_prod hf
  have hF₂ : (∫ z : Ω × Ω, F z.1*F z.2 ∂μ.prod μ) = S*S :=
    integral_prod_bilin (ContinuousLinearMap.mul ℝ A) hf hf
  have hD : Integrable (fun z : Ω × Ω => F z.1 * F z.2 - P z) (μ.prod μ) := hprod.sub hP
  have hφ : Integrable (fun z : Ω × Ω => φ (F z.1 * F z.2 - P z)) (μ.prod μ) := by
    rw [← memLp_one_iff_integrable] at hD ⊢
    exact hLip.comp_memLp h0 hD
  have hid : (E₀+S)*(E₀+S)-(E₀+S) = ∫ z : Ω × Ω, F z.1*F z.2 - P z ∂μ.prod μ := by
    rw [integral_sub hprod hP, hF₂, hs]
    change _ = S*S-(S-E₀*S-S*E₀)
    noncomm_ring [he₀]
  change φ ((E₀+S)*(E₀+S)-(E₀+S)) ≤ _
  rw [hid]
  exact (integral_sublinear_le φ h0 hLip hadd hsmul hD).trans (integral_mono_ae hφ hb hbound)

theorem sampling_tail_defect_bound (c γ : ℝ) (hc : 0 < c)
    (a b : ℕ → ℝ)
    (ha : ∀ᶠ n in Filter.atTop, a n ≤ Real.exp (γ*n))
    (hb : ∀ᶠ n in Filter.atTop, b n ≤ Real.exp (-c*(n : ℝ)^2))
    (_hann : ∀ n, 0 ≤ a n) (hbnn : ∀ n, 0 ≤ b n) :
    ∀ᶠ n in Filter.atTop, 2*a n*b n + b n*b n + Real.exp (-(n : ℝ)^2) ≤
      Real.exp (-(min (c/2) (1/2))*(n : ℝ)^2 / 2) := by
  have hc' : 0 < min (c/2) (1/2) := lt_min (half_pos hc) (by norm_num)
  have hcm : min (c/2) (1/2) ≤ c/2 := min_le_left _ _
  have hc1 : min (c/2) (1/2) ≤ 1/2 := min_le_right _ _
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 * |γ| / c) (4 / min (c/2) (1/2)))
  filter_upwards [ha, hb, Filter.eventually_ge_atTop N] with n han hbn hn
  have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hnonneg : (0 : ℝ) ≤ n := by positivity
  have hnγ : γ*(n : ℝ) ≤ (c/2)*(n : ℝ)^2 := by
    have h' : 2*|γ|/c < (n : ℝ) := (lt_of_le_of_lt (le_max_left _ _) hN).trans_le hnR
    have h'' := (div_lt_iff₀ hc).mp h'
    have hmul := mul_le_mul_of_nonneg_right (le_abs_self γ) hnonneg
    nlinarith
  have hterm : Real.exp (γ*n)*Real.exp (-c*(n : ℝ)^2) ≤
      Real.exp (-(min (c/2) (1/2))*(n : ℝ)^2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hterm₂ : Real.exp (-c*(n : ℝ)^2)*Real.exp (-c*(n : ℝ)^2) ≤
      Real.exp (-(min (c/2) (1/2))*(n : ℝ)^2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hterm₃ : Real.exp (-(n : ℝ)^2) ≤ Real.exp (-(min (c/2) (1/2))*(n : ℝ)^2) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hn4 : 4 / min (c/2) (1/2) < (n : ℝ) :=
    (lt_of_le_of_lt (le_max_right _ _) hN).trans_le hnR
  have hbig : (4 : ℝ) ≤ Real.exp (min (c/2) (1/2)*(n : ℝ)^2/2) := by
    have h' := (div_lt_iff₀ hc').mp hn4
    have hn₁ : (1 : ℝ) ≤ n := by
      by_contra! hn₀
      nlinarith
    have h'' : 4 ≤ min (c/2) (1/2)*(n : ℝ)^2/2 + 1 := by nlinarith
    exact h''.trans (Real.add_one_le_exp _)
  calc
    _ ≤ 2*(Real.exp (γ*n)*Real.exp (-c*(n : ℝ)^2))+
      Real.exp (-c*(n : ℝ)^2)*Real.exp (-c*(n : ℝ)^2)+Real.exp (-(n : ℝ)^2) := by
        have hab := mul_le_mul han hbn (hbnn n) (Real.exp_pos _).le
        have hbb := mul_le_mul hbn hbn (hbnn n) (Real.exp_pos _).le
        linarith
    _ ≤ 4*Real.exp (-(min (c/2) (1/2))*(n : ℝ)^2) := by linarith
    _ ≤ _ := by
      calc
        _ ≤ Real.exp (min (c/2) (1/2)*(n : ℝ)^2/2) *
            Real.exp (-(min (c/2) (1/2))*(n : ℝ)^2) :=
          mul_le_mul_of_nonneg_right hbig (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Novikov.Sampling

namespace Novikov.Sampling

open Set MeasureTheory
open scoped NNReal ENNReal

theorem sampled_integral_product_error
    {Ω A : Type*} [MeasurableSpace Ω] [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (μ : Measure Ω) [SFinite μ]
    (φ : A → ℝ) (h0 : φ 0 = 0) {C : ℝ≥0} (hLip : LipschitzWith C φ)
    (hadd : ∀ v w, φ (v+w) ≤ φ v + φ w)
    (hsmul : ∀ (c : ℝ) v, φ (c • v) ≤ ‖c‖ * φ v)
    (F : Ω → A) (P : Ω × Ω → A)
    (hf : Integrable F μ) (hP : Integrable P (μ.prod μ))
    (b : Ω × Ω → ℝ) (hb : Integrable b (μ.prod μ))
    (hbound : ∀ᵐ z ∂μ.prod μ, φ (F z.1 * F z.2 - P z) ≤ b z) :
    φ ((∫ u, F u ∂μ)*(∫ u, F u ∂μ) - ∫ z, P z ∂μ.prod μ) ≤ ∫ z, b z ∂μ.prod μ := by
  have hprod : Integrable (fun z : Ω × Ω => F z.1 * F z.2) (μ.prod μ) := hf.mul_prod hf
  have hF₂ : (∫ z : Ω × Ω, F z.1*F z.2 ∂μ.prod μ) =
      (∫ u, F u ∂μ)*(∫ u, F u ∂μ) :=
    integral_prod_bilin (ContinuousLinearMap.mul ℝ A) hf hf
  have hD : Integrable (fun z : Ω × Ω => F z.1 * F z.2 - P z) (μ.prod μ) := hprod.sub hP
  have hφ : Integrable (fun z : Ω × Ω => φ (F z.1 * F z.2 - P z)) (μ.prod μ) := by
    rw [← memLp_one_iff_integrable] at hD ⊢
    exact hLip.comp_memLp h0 hD
  rw [← hF₂,← integral_sub hprod hP]
  exact (integral_sublinear_le φ h0 hLip hadd hsmul hD).trans (integral_mono_ae hφ hb hbound)

end Novikov.Sampling
