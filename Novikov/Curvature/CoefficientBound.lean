module

public import Mathlib

@[expose] public section

open scoped BigOperators
open Filter

namespace Novikov

noncomputable section

theorem fixedCurvatureCoefficientBound (n k : ℝ) (hn : 0 < n) (hk : 0 ≤ k) :
    n ^ (3/4:ℝ) * k ^ (1/4:ℝ) ≤ n * (1+k/n) ^ (1/4:ℝ) := by
  have h : k ≤ n * (1+k/n) := by field_simp; linarith
  calc n^(3/4:ℝ) * k^(1/4:ℝ) ≤ n^(3/4:ℝ) * (n*(1+k/n))^(1/4:ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hk h (by norm_num)) (by positivity)
    _ = _ := by rw [Real.mul_rpow hn.le (by positivity), ← mul_assoc, ← Real.rpow_add hn]; norm_num

theorem timeCurvatureCoefficientBound (C ζ n : ℝ) (hC : 0 ≤ C) (hζ : 0 < ζ) (hn : 0 < n) (d : ℕ) :
    (C * n ^ (9/8:ℝ) * √(d:ℝ)) ^ d ≤
      ((C / ζ^2) * n ^ (-3/8:ℝ)) ^ d * ((ζ*n)^(2*d) * (1+2*(d:ℝ)/n)^((d:ℝ)/2)) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA : √(d:ℝ) ≤ √n * √(1+2*(d:ℝ)/n) := by
    rw [← Real.sqrt_mul hn.le]
    apply Real.sqrt_le_sqrt
    field_simp
    linarith
  have h : C * n^(9/8:ℝ) * √(d:ℝ) ≤
      ((C / ζ^2) * n^(-3/8:ℝ)) * ((ζ*n)^2 * √(1+2*(d:ℝ)/n)) := by
    refine (mul_le_mul_of_nonneg_left hA (by positivity)).trans_eq ?_
    have h1 : n^(9/8:ℝ) * √n = n^(13/8:ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn]; norm_num
    have h2 : n^(-3/8:ℝ) * n^2 = n^(13/8:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hn]; norm_num
    calc C*n^(9/8:ℝ) * (√n * √(1+2*(d:ℝ)/n)) = C*n^(13/8:ℝ) * √(1+2*(d:ℝ)/n) := by rw [← h1]; ring
      _ = _ := by rw [← h2]; field_simp
  have hpow := pow_le_pow_left₀ (show 0 ≤ C*n^(9/8:ℝ)*√(d:ℝ) by positivity) h d
  refine hpow.trans_eq ?_
  simp only [mul_pow, ← pow_mul, Real.sqrt_eq_rpow]
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ 1+2*(d:ℝ)/n)]
  congr 2
  ring_nf

theorem jumpProductExpBound (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ι : Type*} (I : Finset ι) (a : ι → ℝ), (∀ i ∈ I, 0 ≤ a i) →
      ∏ i ∈ I, (1+a i) ≤ C^I.card * Real.exp (κ/2 * ∑ i ∈ I, a i) := by
  let C := max 1 (2/κ)
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C, hC, fun {ι} I a ha => ?_⟩
  have h (i : ι) (hi : i ∈ I) : 1+a i ≤ C * Real.exp (κ/2 * a i) := by
    have hC0 : 0 ≤ C := zero_le_one.trans hC
    have hCκ : 1 ≤ C*κ/2 := by
      have h := mul_le_mul_of_nonneg_right (le_max_right 1 (2/κ)) hκ.le
      change 2/κ*κ ≤ C*κ at h
      rw [div_mul_cancel₀ _ hκ.ne'] at h
      linarith
    calc 1+a i ≤ C + a i := by linarith
      _ ≤ C*(1+κ/2*a i) := by nlinarith [mul_le_mul_of_nonneg_right hCκ (ha i hi)]
      _ ≤ C*Real.exp (κ/2*a i) := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (κ/2*a i)]) hC0
  calc ∏ i ∈ I, (1+a i) ≤ ∏ i ∈ I, (C*Real.exp (κ/2*a i)) :=
        Finset.prod_le_prod₀ (fun i hi => by linarith [ha i hi]) h
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum, Finset.mul_sum]

end
end Novikov
