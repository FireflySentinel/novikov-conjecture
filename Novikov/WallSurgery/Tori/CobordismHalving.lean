module

public import Novikov.WallSurgery.Tori.CobordismTarget
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Complex
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

variable {k n : ℕ}

def halfRoot (σ s : ℝ) : ℂ :=
  Complex.exp (Real.pi / 4 * I) * (Real.sqrt (Real.sqrt (σ ^ 2 + s ^ 2)) : ℂ) *
    ((s : ℂ) - σ * I) ^ (1 / 2 : ℂ)

def foldSig (σ β : ℝ) : ℝ := (β ^ 2 - σ ^ 2) / Real.sqrt (σ ^ 2 + β ^ 2)

def foldDep (σ β : ℝ) : ℝ := 2 * |σ| * β / Real.sqrt (σ ^ 2 + β ^ 2)

theorem exp_quarter_sq : Complex.exp (Real.pi / 4 * I) ^ 2 = I := by
  rw [← Complex.exp_nat_mul]
  have : ((2 : ℕ) : ℂ) * (Real.pi / 4 * I) = Real.pi / 2 * I := by push_cast; ring
  rw [this, Complex.exp_pi_div_two_mul_I]

theorem sqrtCpow_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  rw [one_div]
  exact_mod_cast Complex.cpow_nat_inv_pow z two_ne_zero

theorem halfRoot_sq (σ s : ℝ) :
    halfRoot σ s ^ 2 = Real.sqrt (σ ^ 2 + s ^ 2) * ((σ : ℂ) + s * I) := by
  rw [halfRoot, mul_pow, mul_pow, exp_quarter_sq, sqrtCpow_sq, ← Complex.ofReal_pow,
    Real.sq_sqrt (Real.sqrt_nonneg _)]
  linear_combination (-(Real.sqrt (σ ^ 2 + s ^ 2) : ℂ) * σ) * I_sq

theorem normSq_halfRoot (σ s : ℝ) :
    (halfRoot σ s).re ^ 2 + (halfRoot σ s).im ^ 2 = σ ^ 2 + s ^ 2 := by
  have h : ‖halfRoot σ s‖ ^ 2 = σ ^ 2 + s ^ 2 := by
    rw [← norm_pow, halfRoot_sq, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_add_mul_I,
      ← sq, Real.sq_sqrt (by positivity)]
  rw [← h, Complex.sq_norm, Complex.normSq_apply]
  ring

theorem halfRoot_re_sq_sub (σ s : ℝ) :
    (halfRoot σ s).re ^ 2 - (halfRoot σ s).im ^ 2 = Real.sqrt (σ ^ 2 + s ^ 2) * σ ∧
      2 * (halfRoot σ s).re * (halfRoot σ s).im = Real.sqrt (σ ^ 2 + s ^ 2) * s := by
  have h := halfRoot_sq σ s
  constructor
  · have h₁ := congrArg Complex.re h
    simp [sq] at h₁ ⊢
    linear_combination h₁
  · have h₂ := congrArg Complex.im h
    simp [sq] at h₂ ⊢
    linear_combination h₂

theorem foldSig_halfRoot (σ s : ℝ) :
    foldSig (-(halfRoot σ s).im) (halfRoot σ s).re = σ := by
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (σ ^ 2 + s ^ 2)) with h | h
  · have h0 : σ ^ 2 + s ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).1 h.symm
    have hσ : σ = 0 := by nlinarith [sq_nonneg σ, sq_nonneg s]
    have h1 := normSq_halfRoot σ s
    rw [h0] at h1
    have hi : (halfRoot σ s).im = 0 := by
      nlinarith [sq_nonneg (halfRoot σ s).re, sq_nonneg (halfRoot σ s).im]
    have hr : (halfRoot σ s).re = 0 := by
      nlinarith [sq_nonneg (halfRoot σ s).re, sq_nonneg (halfRoot σ s).im]
    rw [foldSig, hi, hr, hσ]
    norm_num
  · rw [foldSig, neg_sq, add_comm ((halfRoot σ s).im ^ 2), normSq_halfRoot,
      (halfRoot_re_sq_sub σ s).1, mul_div_cancel_left₀ _ h.ne']

theorem halfRoot_re_nonneg_and_im {σ s : ℝ} (hs : 0 ≤ s) :
    0 ≤ (halfRoot σ s).re ∧ 0 ≤ (halfRoot σ s).im := by
  set z : ℂ := (s : ℂ) - σ * I with hz
  set u : ℂ := z ^ (1 / 2 : ℂ) with hu
  have hure : 0 ≤ u.re := by
    rcases eq_or_ne z 0 with h | h
    · rw [hu, h, Complex.zero_cpow (by norm_num)]
      simp
    · rw [hu, Complex.cpow_def_of_ne_zero h, Complex.exp_re]
      refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ?_)
      have e : (Complex.log z * (1 / 2)).im = z.arg / 2 := by
        simp [Complex.mul_im, Complex.log_im, div_eq_mul_inv]
      rw [e]
      have h₁ := Complex.neg_pi_lt_arg z
      have h₂ := Complex.arg_le_pi z
      constructor <;> linarith
  have hsq : u ^ 2 = z := sqrtCpow_sq z
  have hre : u.re ^ 2 - u.im ^ 2 = s := by
    have h := congrArg Complex.re hsq
    simp [sq, hz] at h
    linear_combination h
  have habs : |u.im| ≤ u.re := by
    refine abs_le_of_sq_le_sq' ?_ hure |> fun h => abs_le.2 h
    nlinarith
  set q := Real.sqrt (Real.sqrt (σ ^ 2 + s ^ 2)) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hw : halfRoot σ s = ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + I) * q * u := by
    have hexp : Complex.exp (Real.pi / 4 * I) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + I) := by
      have e : (Real.pi : ℂ) / 4 * I = ((Real.pi / 4 : ℝ) : ℂ) * I := by push_cast; ring
      rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
        Real.sin_pi_div_four]
      ring
    rw [halfRoot, hexp]
  have hr : (halfRoot σ s).re = Real.sqrt 2 / 2 * q * (u.re - u.im) := by
    rw [hw]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have hi : (halfRoot σ s).im = Real.sqrt 2 / 2 * q * (u.re + u.im) := by
    rw [hw]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  obtain ⟨h₁, h₂⟩ := abs_le.1 habs
  have h0 : 0 ≤ Real.sqrt 2 / 2 * q := by positivity
  exact ⟨hr ▸ mul_nonneg h0 (by linarith), hi ▸ mul_nonneg h0 (by linarith)⟩

theorem foldDep_halfRoot (σ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    foldDep (-(halfRoot σ s).im) (halfRoot σ s).re = s := by
  obtain ⟨hr, hi⟩ := halfRoot_re_nonneg_and_im (σ := σ) hs
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (σ ^ 2 + s ^ 2)) with h | h
  · have h0 : σ ^ 2 + s ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).1 h.symm
    have hs0 : s = 0 := by nlinarith [sq_nonneg σ, sq_nonneg s]
    have h1 := normSq_halfRoot σ s
    rw [h0] at h1
    have hi0 : (halfRoot σ s).im = 0 := by
      nlinarith [sq_nonneg (halfRoot σ s).re, sq_nonneg (halfRoot σ s).im]
    rw [foldDep, hi0, hs0]
    norm_num
  · rw [foldDep, neg_sq, add_comm ((halfRoot σ s).im ^ 2), normSq_halfRoot, abs_neg,
      abs_of_nonneg hi, show 2 * (halfRoot σ s).im * (halfRoot σ s).re =
        Real.sqrt (σ ^ 2 + s ^ 2) * s by
          rw [← (halfRoot_re_sq_sub σ s).2]
          ring, mul_div_cancel_left₀ _ h.ne']

theorem halfRoot_fold {σ β : ℝ} (hσ : σ ≤ 0) (hβ : 0 ≤ β) :
    (halfRoot (foldSig σ β) (foldDep σ β)).re = β ∧
      (halfRoot (foldSig σ β) (foldDep σ β)).im = -σ := by
  set r := Real.sqrt (σ ^ 2 + β ^ 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = σ ^ 2 + β ^ 2 := Real.sq_sqrt (by positivity)
  have hmod : foldSig σ β ^ 2 + foldDep σ β ^ 2 = σ ^ 2 + β ^ 2 := by
    rcases eq_or_lt_of_le hr0 with h | h
    · have h0 : σ ^ 2 + β ^ 2 = 0 := by rw [← hr2, ← h]; ring
      rw [foldSig, foldDep, ← hr, ← h, h0]
      simp
    · rw [foldSig, foldDep, ← hr, div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 2 h.ne'),
        mul_pow, mul_pow, sq_abs, ← hr2]
      rw [show (β ^ 2 - σ ^ 2) ^ 2 + 2 ^ 2 * σ ^ 2 * β ^ 2 = (σ ^ 2 + β ^ 2) ^ 2 by ring, hr2]
      ring
  have hdep : 0 ≤ foldDep σ β := by
    rw [foldDep]
    exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) hβ) (Real.sqrt_nonneg _)
  obtain ⟨h₁, h₂⟩ := halfRoot_re_nonneg_and_im (σ := foldSig σ β) hdep
  have hn := normSq_halfRoot (foldSig σ β) (foldDep σ β)
  have hsub := (halfRoot_re_sq_sub (foldSig σ β) (foldDep σ β)).1
  rw [hmod] at hn hsub
  have e : r * foldSig σ β = β ^ 2 - σ ^ 2 := by
    rcases eq_or_lt_of_le hr0 with h | h
    · have h0 : σ ^ 2 + β ^ 2 = 0 := by rw [← hr2, ← h]; ring
      have hs0 : σ = 0 := by nlinarith [sq_nonneg σ, sq_nonneg β]
      have hb0 : β = 0 := by nlinarith [sq_nonneg σ, sq_nonneg β]
      simp [← h, hs0, hb0]
    · rw [foldSig, ← hr, mul_div_cancel₀ _ h.ne']
  rw [← hr, e] at hsub
  constructor
  · refine (sq_eq_sq₀ h₁ hβ).1 ?_
    linear_combination (hn + hsub) / 2
  · refine (sq_eq_sq₀ h₂ (neg_nonneg.2 hσ)).1 ?_
    linear_combination (hn - hsub) / 2

end Novikov.WallSurgery.Tori
