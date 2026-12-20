module

public import Novikov.TransferRate

@[expose] public section

namespace Novikov.PathCalculus

open Cut Filter
open scoped Topology

theorem sample_product_bound_exponential (γ c M : ℝ) (hc : 0<c) (hM : 0≤M) :
    ∃ c' : ℝ, 0<c' ∧ ∀ᶠ n : ℕ in atTop,
      Real.exp (-(n:ℝ)^2) + M * Real.exp (γ*n) * Real.exp (-c*(n:ℝ)^2) ≤ Real.exp (-c'*(n:ℝ)^2) := by
  let t := min (1/2:ℝ) (c/4)
  have ht : 0<t := lt_min (by norm_num) (by positivity)
  refine ⟨t,ht,?_⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (max 1 (2*|γ|/c))
  filter_upwards [eventually_ge_atTop N, exp_eventually_ge ht (1+M)] with n hn hne
  have hnR : (N:ℝ)≤n := by exact_mod_cast hn
  have hn₁ : (1:ℝ) ≤ n := ((le_max_left _ _).trans hN.le).trans hnR
  have hγ : γ*n≤c/2*(n:ℝ)^2 := by
    have hN' := ((le_max_right _ _).trans hN.le).trans hnR
    have hγ' := (div_le_iff₀ hc).mp hN'
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self γ) (show (0:ℝ)≤n by positivity),
      mul_le_mul_of_nonneg_right hγ' (show (0:ℝ)≤n by positivity)]
  have ht₁ : t ≤ 1/2 := min_le_left _ _
  have ht₂ : t ≤ c/4 := min_le_right _ _
  have hfirst : Real.exp (-(n:ℝ)^2) ≤ Real.exp (-2*t*(n:ℝ)^2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right ht₁ (sq_nonneg (n:ℝ))]
  have hsecond : Real.exp (γ*n)*Real.exp (-c*(n:ℝ)^2) ≤ Real.exp (-2*t*(n:ℝ)^2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right ht₂ (sq_nonneg (n:ℝ))]
  have hne' : 1+M ≤ Real.exp (t*(n:ℝ)^2) := hne.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (sub_nonneg.mpr hn₁) (show (0:ℝ)≤n by positivity)]) ht.le))
  calc
    _ = Real.exp (-(n:ℝ)^2) + M*(Real.exp (γ*n)*Real.exp (-c*(n:ℝ)^2)) := by ring
    _ ≤ Real.exp (-2*t*(n:ℝ)^2)+M*Real.exp (-2*t*(n:ℝ)^2) := add_le_add hfirst (mul_le_mul_of_nonneg_left hsecond hM)
    _ = (1+M)*Real.exp (-2*t*(n:ℝ)^2) := by ring
    _ ≤ Real.exp (t*(n:ℝ)^2)*Real.exp (-2*t*(n:ℝ)^2) := mul_le_mul_of_nonneg_right hne' (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Novikov.PathCalculus
