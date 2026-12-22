module

public import Novikov.WallSurgery.Tori.CobordismGlueFrameHalf

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Real
open scoped Manifold ContDiff ComplexConjugate

namespace Novikov.WallSurgery.Tori

variable {k : ℕ}

theorem seam_trace {C S s σ R R' ψ u v r : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hu1 : u < 7 / 40)
    (hv1 : v < 11 / 20) (hr : 0 < r) (hr2 : r ^ 2 = u ^ 2 + v ^ 2) (hC : C = u / r)
    (hS : S = v / r) (hs : s = 2 * u * v / r) (hσ : σ = (u ^ 2 - v ^ 2) / r) (hR : R = 1 - s / 2)
    (hR' : R' = 1 - 2 * u)
    (hψ : ψ = π * σ / 4 + arcsin (R * cos (π * σ / 4)) + π * v / 4) :
    0 < 2 * S * (2 * C ^ 2 + 1) * (R' * S ^ 3 / R) -
        (-(8 * C ^ 3 / (π * R))) * (R' * π * C * (2 * S ^ 2 + 1) / 4) ∧
      0 ≤ (2 * S * (2 * C ^ 2 + 1) + R' * S ^ 3 / R) * cos ψ +
        (R' * π * C * (2 * S ^ 2 + 1) / 4 - -(8 * C ^ 3 / (π * R))) * sin ψ := by
  have hp := pi_pos
  have hp3 := pi_gt_three
  have hp4 := pi_lt_d2
  have hur : u ≤ r := by
    have h : u ^ 2 ≤ r ^ 2 := by
      rw [hr2]
      exact le_add_of_nonneg_right (sq_nonneg _)
    exact (pow_le_pow_iff_left₀ hu hr.le two_ne_zero).1 h
  have hvr : v ≤ r := by
    have h : v ^ 2 ≤ r ^ 2 := by
      rw [hr2]
      exact le_add_of_nonneg_left (sq_nonneg _)
    exact (pow_le_pow_iff_left₀ hv hr.le two_ne_zero).1 h
  have hruv : r ≤ u + v := by
    have h : r ^ 2 ≤ (u + v) ^ 2 := by
      rw [hr2]
      nlinarith [mul_nonneg hu hv]
    exact (pow_le_pow_iff_left₀ hr.le (add_nonneg hu hv) two_ne_zero).1 h
  have hr58 : r ≤ 29 / 50 := by
    have h : r ^ 2 ≤ (29 / 50) ^ 2 := by
      rw [hr2]
      nlinarith
    exact (pow_le_pow_iff_left₀ hr.le (by norm_num) two_ne_zero).1 h
  have hC0 : 0 ≤ C := hC ▸ div_nonneg hu hr.le
  have hS0 : 0 ≤ S := hS ▸ div_nonneg hv hr.le
  have hCS : C ^ 2 + S ^ 2 = 1 := by
    rw [hC, hS, div_pow, div_pow, ← add_div, ← hr2, div_self (pow_ne_zero 2 hr.ne')]
  have huC : u = C * r := by
    rw [hC, div_mul_cancel₀ _ hr.ne']
  have hC1 : C ≤ 1 := hC ▸ (div_le_one hr).2 hur
  have hS1 : S ≤ 1 := hS ▸ (div_le_one hr).2 hvr
  have hs0 : 0 ≤ s := by
    rw [hs]
    exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two hu) hv) hr.le
  have hsu : s ≤ 2 * u := by
    rw [hs, div_le_iff₀ hr]
    exact mul_le_mul_of_nonneg_left hvr (mul_nonneg zero_le_two hu)
  have hR1 : R ≤ 1 := by linarith
  have hR0 : 33 / 40 ≤ R := by linarith
  have hRp : 0 < R := by linarith
  have hR'0 : 13 / 20 ≤ R' := by linarith
  have hR'p : 0 < R' := by linarith
  have hR'R : R' ≤ R := by linarith
  have hσr : |σ| ≤ r := by
    rw [hσ, abs_div, abs_of_pos hr, div_le_iff₀ hr, ← sq, hr2, abs_le]
    constructor <;> nlinarith [sq_nonneg u, sq_nonneg v]
  set φ := π * σ / 4 with hφ
  have hφa : |φ| ≤ 23 / 50 := by
    rw [hφ, abs_div, abs_mul, abs_of_pos hp, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h := mul_le_mul hp4.le (hσr.trans hr58) (abs_nonneg _) (by norm_num)
    linarith
  have hφ1 := (abs_le.1 hφa).1
  have hφ2 := (abs_le.1 hφa).2
  have hcos : 89 / 100 ≤ cos φ := by
    have h := one_sub_sq_div_two_le_cos (x := φ)
    have h' : φ ^ 2 ≤ (23 / 50) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hφa 2
    linarith
  have hcos1 := cos_le_one φ
  have hx0 : 73 / 100 ≤ R * cos φ := by
    have h := mul_le_mul hR0 hcos (by norm_num) hRp.le
    linarith
  have hx1 : R * cos φ ≤ 1 :=
    (mul_le_mul hR1 hcos1 (by linarith) zero_le_one).trans_eq (one_mul 1)
  set β := arcsin (R * cos φ) with hβ
  have hβx : R * cos φ ≤ β := by
    have h0 : 0 ≤ β := arcsin_nonneg.2 (by linarith)
    have h := sin_le h0
    rwa [hβ, sin_arcsin (by linarith) hx1] at h
  have hβφ : β ≤ π / 2 - |φ| := by
    have h1 : -(π / 2) ≤ π / 2 - |φ| := by linarith
    have h2 : π / 2 - |φ| ≤ π / 2 := by linarith [abs_nonneg φ]
    rw [hβ, arcsin_le_iff_le_sin ⟨by linarith, hx1⟩ ⟨h1, h2⟩, sin_pi_div_two_sub, cos_abs]
    exact mul_le_of_le_one_left (by linarith) hR1
  have hψ0 : 0 < ψ := by
    have : 0 ≤ π * v / 4 := by positivity
    linarith
  have hψ1 : ψ ≤ π / 2 + π * u / 4 := by
    rcases le_total v u with h | h
    · have h' : π * v / 4 ≤ π * u / 4 := by
        have := mul_le_mul_of_nonneg_left h hp.le
        linarith
      linarith [le_abs_self φ]
    have hσ0 : σ ≤ 0 := by
      rw [hσ]
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 (pow_le_pow_left₀ hu h 2)) hr.le
    have hφ0 : φ ≤ 0 := by
      rw [hφ]
      have := mul_nonpos_of_nonneg_of_nonpos hp.le hσ0
      linarith
    rw [abs_of_nonpos hφ0] at hβφ
    have key : 2 * σ + v ≤ u := by
      have e : σ * r = u ^ 2 - v ^ 2 := by rw [hσ, div_mul_cancel₀ _ hr.ne']
      have h1 : (2 * σ + v - u) * r ≤ 0 := by
        have h2 : (v - u) * (r - 2 * (u + v)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h) (by linarith)
        nlinarith
      by_contra h3
      exact absurd (mul_pos (show 0 < 2 * σ + v - u by linarith [not_le.1 h3]) hr)
        (not_lt.2 h1)
    have h4 := mul_le_mul_of_nonneg_left key hp.le
    rw [hφ] at hβφ
    linarith
  have hπu : π * u / 4 ≤ 69 / 500 := by
    have h := mul_le_mul hp4.le hu1.le hu (by norm_num)
    linarith
  have hsin : 0 ≤ sin ψ := sin_nonneg_of_nonneg_of_le_pi hψ0.le (by linarith)
  have hd0 : 0 ≤ R' * S ^ 3 / R := div_nonneg (mul_nonneg hR'p.le (pow_nonneg hS0 3)) hRp.le
  have ha0 : 0 ≤ 2 * S * (2 * C ^ 2 + 1) := by positivity
  have hc0 : 0 ≤ R' * π * C * (2 * S ^ 2 + 1) / 4 :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hR'p.le hp.le) hC0) (by positivity))
      zero_le_four
  have hb0 : 0 ≤ 8 * C ^ 3 / (π * R) :=
    div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hC0 3)) (mul_nonneg hp.le hRp.le)
  constructor
  · rw [neg_mul, sub_neg_eq_add]
    rcases hC0.eq_or_lt with h | h
    · have hS' : S = 1 := by
        rw [← h, zero_pow two_ne_zero, zero_add] at hCS
        exact (pow_eq_one_iff_of_nonneg hS0 two_ne_zero).1 hCS
      rw [hS', ← h]
      norm_num
      exact div_pos hR'p hRp
    · refine add_pos_of_nonneg_of_pos (mul_nonneg ha0 hd0) (mul_pos ?_ ?_)
      · exact div_pos (mul_pos (by norm_num) (pow_pos h 3)) (mul_pos hp hRp)
      · exact div_pos (mul_pos (mul_pos (mul_pos hR'p hp) h) (by positivity)) four_pos
  rw [sub_neg_eq_add]
  rcases le_or_gt 0 (cos ψ) with h | h
  · exact add_nonneg (mul_nonneg (add_nonneg ha0 hd0) h) (mul_nonneg (add_nonneg hc0 hb0) hsin)
  have hψ2 : π / 2 < ψ := by
    refine not_le.1 fun hle => not_le.2 h ?_
    exact cos_nonneg_of_mem_Icc ⟨by linarith, hle⟩
  have hChalf : 1 / 2 ≤ C := by
    rcases le_total v u with h' | h'
    · have h1 : (1 / 2 * r) ^ 2 ≤ u ^ 2 := by
        have h2 := pow_le_pow_left₀ hv h' 2
        nlinarith
      have h3 := (pow_le_pow_iff_left₀ (by positivity) hu two_ne_zero).1 h1
      rw [hC, le_div_iff₀ hr]
      exact h3
    have hσ0 : σ ≤ 0 := by
      rw [hσ]
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 (pow_le_pow_left₀ hu h' 2)) hr.le
    have hφ0 : φ ≤ 0 := by
      rw [hφ]
      have := mul_nonpos_of_nonneg_of_nonpos hp.le hσ0
      linarith
    rw [abs_of_nonpos hφ0] at hβφ
    have h1 : 0 < 2 * σ + v := by
      have h2 : 0 < π * (2 * σ + v) := by
        rw [hφ] at hβφ
        rw [hψ] at hψ2
        linarith
      exact pos_of_mul_pos_right h2 hp.le
    have e : σ * r = u ^ 2 - v ^ 2 := by rw [hσ, div_mul_cancel₀ _ hr.ne']
    have h3 : 2 * (v ^ 2 - u ^ 2) < r ^ 2 := by
      have h4 := mul_pos h1 hr
      have h5 := mul_le_mul_of_nonneg_right hvr hr.le
      nlinarith
    have h6 : (1 / 2 * r) ^ 2 ≤ u ^ 2 := by nlinarith
    have h7 := (pow_le_pow_iff_left₀ (by positivity) hu two_ne_zero).1 h6
    rw [hC, le_div_iff₀ hr]
    exact h7
  have hncos : -cos ψ ≤ 69 / 500 := by
    have h1 : -cos ψ = sin (ψ - π / 2) := by
      rw [sin_sub_pi_div_two]
    have h2 := sin_le (show 0 ≤ ψ - π / 2 by linarith)
    linarith
  have hsin1 : 99 / 100 ≤ sin ψ := by
    have h1 : sin ψ = cos (ψ - π / 2) := by rw [cos_sub_pi_div_two]
    have h2 := one_sub_sq_div_two_le_cos (x := ψ - π / 2)
    have h3 : (ψ - π / 2) ^ 2 ≤ (69 / 500) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith
  have had : 2 * S * (2 * C ^ 2 + 1) + R' * S ^ 3 / R ≤ 33 / 10 := by
    have h1 : R' * S ^ 3 / R ≤ S ^ 3 := by
      rw [div_le_iff₀ hRp, mul_comm (S ^ 3)]
      exact mul_le_mul_of_nonneg_right hR'R (pow_nonneg hS0 3)
    have e : 2 * S * (2 * C ^ 2 + 1) = 6 * S - 4 * S ^ 3 := by
      linear_combination 4 * S * hCS
    nlinarith [mul_nonneg (sq_nonneg (S - 4 / 5)) (add_nonneg hS0 (by norm_num : (0 : ℝ) ≤ 8 / 5))]
  have hcb : 55 / 100 ≤ R' * π * C * (2 * S ^ 2 + 1) / 4 + 8 * C ^ 3 / (π * R) := by
    have h1 : 24 / 100 ≤ R' * π * C * (2 * S ^ 2 + 1) / 4 := by
      have h2 : 13 / 20 * 3 * (1 / 2) * 1 ≤ R' * π * C * (2 * S ^ 2 + 1) :=
        mul_le_mul (mul_le_mul (mul_le_mul hR'0 hp3.le (by norm_num) hR'p.le) hChalf
          (by norm_num) (mul_nonneg hR'p.le hp.le)) (by linarith [sq_nonneg S]) zero_le_one
          (mul_nonneg (mul_nonneg hR'p.le hp.le) hC0)
      linarith
    have h3 : 31 / 100 ≤ 8 * C ^ 3 / (π * R) := by
      rw [le_div_iff₀ (mul_pos hp hRp)]
      have h4 : π * R ≤ 63 / 20 * 1 := mul_le_mul (by linarith) hR1 hRp.le (by norm_num)
      have h5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hChalf 3
      linarith
    linarith
  have h1 := mul_le_mul had hncos (by linarith) (by norm_num : (0 : ℝ) ≤ 33 / 10)
  have h2 := mul_le_mul hcb hsin1 (by norm_num) (add_nonneg hc0 hb0)
  linarith

end Novikov.WallSurgery.Tori
