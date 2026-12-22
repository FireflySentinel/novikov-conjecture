module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Real
open scoped ContDiff

namespace Novikov.HomotopySphere.Framed.SumLemma

theorem smoothTransition_eq_sigmoid {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    smoothTransition x = sigmoid ((1 - x)⁻¹ - x⁻¹) := by
  have h1' : 0 < 1 - x := sub_pos.mpr h1
  have ha : expNegInvGlue x = exp (-x⁻¹) := by simp [expNegInvGlue, h0.not_ge]
  have hb : expNegInvGlue (1 - x) = exp (-(1 - x)⁻¹) := by simp [expNegInvGlue, h1'.not_ge]
  have e : exp (-((1 - x)⁻¹ - x⁻¹)) = exp (-(1 - x)⁻¹) / exp (-x⁻¹) := by
    rw [← exp_sub]
    congr 1
    ring
  have hne := (exp_pos (-x⁻¹)).ne'
  have hpos : 0 < exp (-x⁻¹) + exp (-(1 - x)⁻¹) := add_pos (exp_pos _) (exp_pos _)
  rw [smoothTransition, ha, hb, sigmoid_def, e]
  field_simp

theorem smoothTransition_hasDerivAt_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    ∃ d > 0, HasDerivAt smoothTransition d x := by
  have h1' : 0 < 1 - x := sub_pos.mpr h1
  have ht : HasDerivAt (fun y : ℝ => (1 - y)⁻¹ - y⁻¹) (((1 - x) ^ 2)⁻¹ + (x ^ 2)⁻¹) x := by
    have ha : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
    have hb : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
    have h := (ha.fun_inv h1'.ne').fun_sub (hb.fun_inv h0.ne')
    refine h.congr_deriv ?_
    ring
  have h := (hasDerivAt_sigmoid ((1 - x)⁻¹ - x⁻¹)).comp x ht
  have hd : 0 < sigmoid ((1 - x)⁻¹ - x⁻¹) * (1 - sigmoid ((1 - x)⁻¹ - x⁻¹)) *
      (((1 - x) ^ 2)⁻¹ + (x ^ 2)⁻¹) :=
    mul_pos (mul_pos (sigmoid_pos _) (sub_pos.mpr (sigmoid_lt_one _)))
      (add_pos (inv_pos.mpr (pow_pos h1' 2)) (inv_pos.mpr (pow_pos h0 2)))
  refine ⟨_, hd, h.congr_of_eventuallyEq ?_⟩
  filter_upwards [Ioo_mem_nhds h0 h1] with y hy
  exact smoothTransition_eq_sigmoid hy.1 hy.2

theorem smoothTransition_strictMonoOn : StrictMonoOn smoothTransition (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) smoothTransition.continuous.continuousOn
    fun x hx => ?_
  rw [interior_Icc] at hx
  obtain ⟨d, hd, h⟩ := smoothTransition_hasDerivAt_pos hx.1 hx.2
  rwa [h.deriv]

theorem smoothTransition_half : smoothTransition (1 / 2) = 1 / 2 := by
  have h : expNegInvGlue (1 / 2) ≠ 0 := (expNegInvGlue.pos_of_pos (by norm_num)).ne'
  rw [smoothTransition, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← two_mul]
  field_simp

def stepHeight (τ : ℝ) : ℝ := smoothTransition (5 * τ - 2)

def stepRadius (τ : ℝ) : ℝ := smoothTransition (20 * τ - 10)

def radius (l τ : ℝ) : ℝ := (1 - stepRadius τ) * (l * (1 - τ)) + stepRadius τ * τ

def height (h τ : ℝ) : ℝ := -h * (1 - stepHeight τ)

variable {l h τ v : ℝ}

theorem contDiff_radius (l : ℝ) : ContDiff ℝ ∞ (radius l) := by
  have hs : ContDiff ℝ ∞ stepRadius :=
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact ((contDiff_const.sub hs).mul (contDiff_const.mul (contDiff_const.sub contDiff_id))).add
    (hs.mul contDiff_id)

theorem contDiff_height (h : ℝ) : ContDiff ℝ ∞ (height h) := by
  have hs : ContDiff ℝ ∞ stepHeight :=
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact contDiff_const.mul (contDiff_const.sub hs)

theorem radius_of_le (hτ : τ ≤ 1 / 2) : radius l τ = l * (1 - τ) := by
  have : stepRadius τ = 0 := smoothTransition.zero_of_nonpos (by linarith)
  simp [radius, this]

theorem radius_of_ge (hτ : 11 / 20 ≤ τ) : radius l τ = τ := by
  have : stepRadius τ = 1 := smoothTransition.one_of_one_le (by linarith)
  simp [radius, this]

theorem height_of_le (hτ : τ ≤ 2 / 5) : height h τ = -h := by
  have : stepHeight τ = 0 := smoothTransition.zero_of_nonpos (by linarith)
  simp [height, this]

theorem height_of_ge (hτ : 3 / 5 ≤ τ) : height h τ = 0 := by
  have : stepHeight τ = 1 := smoothTransition.one_of_one_le (by linarith)
  simp [height, this]

theorem height_half (h : ℝ) : height h (1 / 2) = -(h / 2) := by
  have : stepHeight (1 / 2) = 1 / 2 := by
    rw [stepHeight, show (5 : ℝ) * (1 / 2) - 2 = 1 / 2 by norm_num, smoothTransition_half]
  rw [height, this]
  ring

theorem radius_pos (hl : 0 < l) (h0 : 0 < τ) (h1 : τ < 1) : 0 < radius l τ := by
  have ha : 0 < l * (1 - τ) := mul_pos hl (sub_pos.mpr h1)
  have hs0 : 0 ≤ stepRadius τ := smoothTransition.nonneg _
  have hs1 : stepRadius τ ≤ 1 := smoothTransition.le_one _
  rcases hs0.eq_or_lt with h | h
  · rw [radius, ← h]
    simpa using ha
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs1) ha.le) (mul_pos h h0)

theorem radius_le (hl1 : l ≤ 1 / 2) (h0 : 2 / 5 ≤ τ) (h1 : τ ≤ 3 / 5) :
    radius l τ ≤ 3 / 5 := by
  have hs0 : 0 ≤ stepRadius τ := smoothTransition.nonneg _
  have hs1 : stepRadius τ ≤ 1 := smoothTransition.le_one _
  have ha : l * (1 - τ) ≤ 3 / 5 :=
    (mul_le_mul hl1 (show 1 - τ ≤ 3 / 5 by linarith) (by linarith) (by norm_num)).trans
      (by norm_num)
  have h2 := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hs1)
  have h3 := mul_le_mul_of_nonneg_left h1 hs0
  unfold radius
  linarith

theorem height_monotone (hh : 0 ≤ h) : Monotone (height h) := fun a b hab => by
  have : stepHeight a ≤ stepHeight b := smoothTransition.monotone (by linarith)
  have := mul_le_mul_of_nonneg_left this hh
  unfold height
  linarith

theorem height_strictMonoOn (hh : 0 < h) : StrictMonoOn (height h) (Icc (2 / 5) (3 / 5)) := by
  intro a ha b hb hab
  have : stepHeight a < stepHeight b :=
    smoothTransition_strictMonoOn ⟨by linarith [ha.1], by linarith [ha.2]⟩
      ⟨by linarith [hb.1], by linarith [hb.2]⟩ (by linarith)
  have := mul_lt_mul_of_pos_left this hh
  unfold height
  linarith

theorem height_mem (hh : 0 ≤ h) (τ : ℝ) : height h τ ∈ Icc (-h) 0 := by
  have h0 : 0 ≤ stepHeight τ := smoothTransition.nonneg _
  have h1 : stepHeight τ ≤ 1 := smoothTransition.le_one _
  have h2 := mul_nonneg hh h0
  have h3 := mul_le_mul_of_nonneg_left h1 hh
  unfold height
  constructor <;> linarith

theorem deriv_height_pos (hh : 0 < h) (h0 : 2 / 5 < τ) (h1 : τ < 3 / 5) :
    0 < deriv (height h) τ := by
  obtain ⟨d, hd, hD⟩ := smoothTransition_hasDerivAt_pos (x := 5 * τ - 2) (by linarith)
    (by linarith)
  have h5 : HasDerivAt (fun τ : ℝ => 5 * τ - 2) 5 τ := by
    have h := ((hasDerivAt_id τ).const_mul 5).sub_const 2
    rwa [mul_one] at h
  have h : HasDerivAt (height h) (-h * -(d * 5)) τ := ((hD.comp τ h5).const_sub 1).const_mul (-h)
  rw [h.deriv, neg_mul_neg]
  exact mul_pos hh (mul_pos hd (by norm_num))

theorem deriv_radius_of_le (hτ : τ ≤ 2 / 5) : deriv (radius l) τ = -l := by
  have he : radius l =ᶠ[𝓝 τ] fun y => l * (1 - y) := by
    filter_upwards [Iio_mem_nhds (show τ < 1 / 2 by linarith)] with y hy
    exact radius_of_le (le_of_lt hy)
  rw [he.deriv_eq]
  have h := ((hasDerivAt_id τ).const_sub 1).const_mul l
  rw [mul_neg_one] at h
  exact h.deriv

theorem deriv_radius_of_ge (hτ : 3 / 5 ≤ τ) : deriv (radius l) τ = 1 := by
  have he : radius l =ᶠ[𝓝 τ] fun y => y := by
    filter_upwards [Ioi_mem_nhds (show 11 / 20 < τ by linarith)] with y hy
    exact radius_of_ge (le_of_lt hy)
  rw [he.deriv_eq]
  exact deriv_id τ

theorem deriv_height_of_le (hτ : τ ≤ 2 / 5) : deriv (height h) τ = 0 := by
  have hd := ((contDiff_height h).differentiable (by simp) τ).hasDerivAt
  have hc : HasDerivWithinAt (height h) 0 (Iic τ) τ :=
    (hasDerivWithinAt_const τ (Iic τ) (-h)).congr_of_mem
      (fun y hy => height_of_le (le_trans hy hτ)) self_mem_Iic
  exact (uniqueDiffWithinAt_Iic τ).eq_deriv _ hd.hasDerivWithinAt hc

theorem deriv_height_of_ge (hτ : 3 / 5 ≤ τ) : deriv (height h) τ = 0 := by
  have hd := ((contDiff_height h).differentiable (by simp) τ).hasDerivAt
  have hc : HasDerivWithinAt (height h) 0 (Ici τ) τ :=
    (hasDerivWithinAt_const τ (Ici τ) (0 : ℝ)).congr_of_mem
      (fun y hy => height_of_ge (le_trans hτ hy)) self_mem_Ici
  exact (uniqueDiffWithinAt_Ici τ).eq_deriv _ hd.hasDerivWithinAt hc

def speed (l h τ : ℝ) : ℝ := sqrt (deriv (radius l) τ ^ 2 + deriv (height h) τ ^ 2)

theorem speed_sq_pos (hl : 0 < l) (hh : 0 < h) (τ : ℝ) :
    0 < deriv (radius l) τ ^ 2 + deriv (height h) τ ^ 2 := by
  by_cases h1 : τ < 1 / 2
  · have he : radius l =ᶠ[𝓝 τ] fun y => l * (1 - y) := by
      filter_upwards [Iio_mem_nhds h1] with y hy
      exact radius_of_le (le_of_lt hy)
    have hd : deriv (radius l) τ = -l := by
      rw [he.deriv_eq]
      have h := ((hasDerivAt_id τ).const_sub 1).const_mul l
      rw [mul_neg_one] at h
      exact h.deriv
    rw [hd, neg_sq]
    exact add_pos_of_pos_of_nonneg (pow_pos hl 2) (sq_nonneg _)
  by_cases h2 : 11 / 20 < τ
  · have he : radius l =ᶠ[𝓝 τ] fun y => y := by
      filter_upwards [Ioi_mem_nhds h2] with y hy
      exact radius_of_ge (le_of_lt hy)
    have hd : deriv (radius l) τ = 1 := by
      rw [he.deriv_eq]
      exact deriv_id τ
    rw [hd]
    exact add_pos_of_pos_of_nonneg (pow_pos one_pos 2) (sq_nonneg _)
  exact add_pos_of_nonneg_of_pos (sq_nonneg _)
    (pow_pos (deriv_height_pos hh (by linarith) (by linarith)) 2)

theorem speed_pos (hl : 0 < l) (hh : 0 < h) (τ : ℝ) : 0 < speed l h τ :=
  sqrt_pos.mpr (speed_sq_pos hl hh τ)

theorem speed_sq (l h τ : ℝ) :
    speed l h τ ^ 2 = deriv (radius l) τ ^ 2 + deriv (height h) τ ^ 2 :=
  sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

def thicken (l h : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (radius l p.1 - p.2 * (deriv (height h) p.1 / speed l h p.1),
    height h p.1 + p.2 * (deriv (radius l) p.1 / speed l h p.1))

def profile (l h τ : ℝ) : ℝ × ℝ := (radius l τ, height h τ)

theorem thicken_zero (l h τ : ℝ) : thicken l h (τ, 0) = profile l h τ := by
  simp [thicken, profile]

theorem contDiff_thicken (hl : 0 < l) (hh : 0 < h) : ContDiff ℝ ∞ (thicken l h) := by
  have hr : ContDiff ℝ ∞ (deriv (radius l)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_radius l)).2
  have hz : ContDiff ℝ ∞ (deriv (height h)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_height h)).2
  have hs : ContDiff ℝ ∞ (speed l h) :=
    ((hr.pow 2).add (hz.pow 2)).sqrt fun τ => (speed_sq_pos hl hh τ).ne'
  have hne : ∀ τ, speed l h τ ≠ 0 := fun τ => (speed_pos hl hh τ).ne'
  exact (((contDiff_radius l).comp contDiff_fst).sub
      (contDiff_snd.mul ((hz.div hs hne).comp contDiff_fst))).prodMk
    (((contDiff_height h).comp contDiff_fst).add
      (contDiff_snd.mul ((hr.div hs hne).comp contDiff_fst)))

theorem thicken_of_le (hl : 0 < l) (hτ : τ ≤ 2 / 5) (v : ℝ) :
    thicken l h (τ, v) = (l * (1 - τ), -h - v) := by
  have hs : speed l h τ = l := by
    rw [speed, deriv_radius_of_le hτ, deriv_height_of_le hτ, neg_sq, zero_pow two_ne_zero,
      add_zero, sqrt_sq hl.le]
  simp only [thicken, hs, deriv_radius_of_le hτ, deriv_height_of_le hτ, height_of_le hτ,
    radius_of_le (show τ ≤ 1 / 2 by linarith), zero_div, mul_zero, sub_zero, neg_div,
    div_self hl.ne', mul_neg_one, ← sub_eq_add_neg]

theorem thicken_of_ge (hτ : 3 / 5 ≤ τ) (v : ℝ) : thicken l h (τ, v) = (τ, v) := by
  have hs : speed l h τ = 1 := by
    rw [speed, deriv_radius_of_ge hτ, deriv_height_of_ge hτ, one_pow, zero_pow two_ne_zero,
      add_zero, sqrt_one]
  simp only [thicken, hs, deriv_radius_of_ge hτ, deriv_height_of_ge hτ, height_of_ge hτ,
    radius_of_ge (show 11 / 20 ≤ τ by linarith), mul_zero, sub_zero, div_one, mul_one,
    zero_add]

theorem dist_thicken_profile_le (hl : 0 < l) (hh : 0 < h) (τ v : ℝ) :
    dist (thicken l h (τ, v)) (profile l h τ) ≤ |v| := by
  have hs := speed_pos hl hh τ
  have hb : ∀ a b : ℝ, a ^ 2 ≤ a ^ 2 + b ^ 2 := fun a b => le_add_of_nonneg_right (sq_nonneg _)
  have h1 : |deriv (height h) τ / speed l h τ| ≤ 1 := by
    rw [abs_div, abs_of_pos hs, div_le_one hs]
    exact abs_le_of_sq_le_sq (by rw [speed_sq, add_comm]; exact hb _ _) hs.le
  have h2 : |deriv (radius l) τ / speed l h τ| ≤ 1 := by
    rw [abs_div, abs_of_pos hs, div_le_one hs]
    exact abs_le_of_sq_le_sq (by rw [speed_sq]; exact hb _ _) hs.le
  rw [Prod.dist_eq, max_le_iff]
  constructor
  · simp only [thicken, profile, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) h1
  · simp only [thicken, profile, Real.dist_eq, add_sub_cancel_left, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) h2

theorem profile_injective (hl : 0 < l) (hh : 0 < h) : Injective (profile l h) := by
  intro a b hab
  obtain ⟨h1, h2⟩ := Prod.mk.inj hab
  have key : ∀ a b : ℝ, a ∈ Ioo (2 / 5 : ℝ) (3 / 5) → height h a = height h b → a = b := by
    intro a b ha e
    have hm := height_monotone hh.le
    have hs := height_strictMonoOn hh
    have hb : b ∈ Icc (2 / 5 : ℝ) (3 / 5) := by
      constructor
      · by_contra c
        have h1 : height h b ≤ height h (2 / 5) := hm (le_of_lt (not_le.mp c))
        have h2 : height h (2 / 5) < height h a :=
          hs (left_mem_Icc.mpr (by norm_num)) (Ioo_subset_Icc_self ha) ha.1
        linarith
      · by_contra c
        have h1 : height h (3 / 5) ≤ height h b := hm (le_of_lt (not_le.mp c))
        have h2 : height h a < height h (3 / 5) :=
          hs (Ioo_subset_Icc_self ha) (right_mem_Icc.mpr (by norm_num)) ha.2
        linarith
    exact hs.injOn (Ioo_subset_Icc_self ha) hb e
  by_cases ha : a ∈ Ioo (2 / 5 : ℝ) (3 / 5)
  · exact key a b ha h2
  by_cases hb : b ∈ Ioo (2 / 5 : ℝ) (3 / 5)
  · exact (key b a hb h2.symm).symm
  have out : ∀ x : ℝ, x ∉ Ioo (2 / 5 : ℝ) (3 / 5) → x ≤ 2 / 5 ∨ 3 / 5 ≤ x := fun x hx => by
    by_cases c : x ≤ 2 / 5
    · exact Or.inl c
    · exact Or.inr (le_of_not_gt fun d => hx ⟨not_le.mp c, d⟩)
  rcases out a ha with ha | ha <;> rcases out b hb with hb | hb
  · rw [radius_of_le (by linarith), radius_of_le (by linarith)] at h1
    have := mul_left_cancel₀ hl.ne' h1
    linarith
  · rw [height_of_le ha, height_of_ge hb] at h2
    linarith
  · rw [height_of_ge ha, height_of_le hb] at h2
    linarith
  · rwa [radius_of_ge (by linarith), radius_of_ge (by linarith)] at h1

theorem exists_thicken_localInverse (hl : 0 < l) (hh : 0 < h) (τ : ℝ) :
    ∃ (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)), (τ, 0) ∈ e.source ∧
      (e : ℝ × ℝ → ℝ × ℝ) = thicken l h ∧ ContDiffAt ℝ ∞ e.symm (thicken l h (τ, 0)) := by
  set a := deriv (radius l) τ with ha
  set b := deriv (height h) τ with hb
  set c := speed l h τ with hc
  have hcpos : 0 < c := speed_pos hl hh τ
  have hcsq : c ^ 2 = a ^ 2 + b ^ 2 := speed_sq l h τ
  have hsm := (contDiff_thicken hl hh).contDiffAt (x := (τ, (0 : ℝ)))
  have hr : ContDiff ℝ ∞ (deriv (radius l)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_radius l)).2
  have hz : ContDiff ℝ ∞ (deriv (height h)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_height h)).2
  have hs : ContDiff ℝ ∞ (speed l h) :=
    ((hr.pow 2).add (hz.pow 2)).sqrt fun τ => (speed_sq_pos hl hh τ).ne'
  set D := fderiv ℝ (thicken l h) (τ, 0) with hD
  have hfd : HasFDerivAt (thicken l h) D (τ, 0) :=
    (hsm.differentiableAt (by simp)).hasFDerivAt
  have hinl : D (1, 0) = (a, b) := by
    have h1 : HasDerivAt (fun x => thicken l h (x, 0)) (D (1, 0)) τ := by
      have hp : HasDerivAt (fun x : ℝ => (x, (0 : ℝ))) (1, 0) τ :=
        (hasDerivAt_id τ).prodMk (hasDerivAt_const τ (0 : ℝ))
      exact HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x, (0 : ℝ))) τ hfd hp
    have h2 : HasDerivAt (fun x => thicken l h (x, 0)) (a, b) τ := by
      have e : (fun x => thicken l h (x, 0)) = fun x => (radius l x, height h x) :=
        funext fun x => thicken_zero l h x
      rw [e]
      exact (((contDiff_radius l).differentiable (by simp) τ).hasDerivAt).prodMk
        (((contDiff_height h).differentiable (by simp) τ).hasDerivAt)
    exact h1.unique h2
  have hinr : D (0, 1) = (-(b / c), a / c) := by
    have h1 : HasDerivAt (fun x => thicken l h (τ, x)) (D (0, 1)) 0 := by
      have hp : HasDerivAt (fun x : ℝ => (τ, x)) (0, 1) 0 :=
        (hasDerivAt_const (0 : ℝ) τ).prodMk (hasDerivAt_id (0 : ℝ))
      exact HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (τ, x)) (0 : ℝ) hfd hp
    have h2 : HasDerivAt (fun x => thicken l h (τ, x)) (-(b / c), a / c) 0 := by
      have h3 := ((hasDerivAt_id (0 : ℝ)).mul_const (b / c)).const_sub (radius l τ)
      have h4 := ((hasDerivAt_id (0 : ℝ)).mul_const (a / c)).const_add (height h τ)
      rw [one_mul] at h3 h4
      exact h3.prodMk h4
    exact h1.unique h2
  have hDap : ∀ x y : ℝ, D (x, y) = (x * a - y * (b / c), x * b + y * (a / c)) := by
    intro x y
    have e : ((x, y) : ℝ × ℝ) = x • (1, 0) + y • (0, 1) := by simp
    rw [e, map_add, map_smul, map_smul, hinl, hinr]
    simp [sub_eq_add_neg]
  have hinj : Injective D := by
    refine (injective_iff_map_eq_zero D).mpr fun ⟨x, y⟩ hxy => ?_
    rw [hDap] at hxy
    obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
    have h1' : x * a * c - y * b = 0 := by
      have := congrArg (· * c) h1
      simp only [zero_mul] at this
      rw [sub_mul, mul_assoc y, div_mul_cancel₀ _ hcpos.ne'] at this
      exact this
    have h2' : x * b * c + y * a = 0 := by
      have := congrArg (· * c) h2
      simp only [zero_mul] at this
      rw [add_mul, mul_assoc y, div_mul_cancel₀ _ hcpos.ne'] at this
      exact this
    have hab : a ^ 2 + b ^ 2 ≠ 0 := (speed_sq_pos hl hh τ).ne'
    have hx : x = 0 := by
      have : x * c * (a ^ 2 + b ^ 2) = 0 := by linear_combination a * h1' + b * h2'
      rcases mul_eq_zero.mp this with h | h
      · exact (mul_eq_zero.mp h).resolve_right hcpos.ne'
      · exact absurd h hab
    have hy : y = 0 := by
      have : y * (a ^ 2 + b ^ 2) = 0 := by linear_combination a * h2' - b * h1'
      exact (mul_eq_zero.mp this).resolve_right hab
    rw [hx, hy]
    rfl
  let L := (LinearEquiv.ofInjectiveEndo D.toLinearMap hinj).toContinuousLinearEquiv
  have hL : HasFDerivAt (thicken l h) (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (τ, 0) := by
    have e : (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) = D := ContinuousLinearMap.ext fun _ => rfl
    rwa [e]
  refine ⟨hsm.toOpenPartialHomeomorph (thicken l h) hL (by simp),
    hsm.mem_toOpenPartialHomeomorph_source hL (by simp), rfl, ?_⟩
  exact hsm.to_localInverse hL (by simp)

def sigma (h s : ℝ) : ℝ := |s + h / 2| - h / 2

theorem sigma_of_ge {s : ℝ} (hs : -(h / 2) ≤ s) : sigma h s = s := by
  rw [sigma, abs_of_nonneg (by linarith)]
  ring

theorem sigma_of_le {s : ℝ} (hs : s ≤ -(h / 2)) : sigma h s = -(s + h) := by
  rw [sigma, abs_of_nonpos (by linarith)]
  ring

theorem sigma_nonpos_iff {s : ℝ} : sigma h s ≤ 0 ↔ s ∈ Icc (-h) 0 := by
  rw [sigma, sub_nonpos, abs_le, mem_Icc]
  constructor <;> intro hs <;> constructor <;> linarith [hs.1, hs.2]

theorem sigma_eq_zero {s : ℝ} (hs : sigma h s = 0) : s = 0 ∨ s = -h := by
  rcases le_total (-(h / 2)) s with c | c
  · rw [sigma_of_ge c] at hs
    exact Or.inl hs
  · rw [sigma_of_le c] at hs
    exact Or.inr (by linarith)

theorem continuous_sigma (h : ℝ) : Continuous (sigma h) := by
  unfold sigma
  fun_prop

theorem exists_heightInverse (hh : 0 < h) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ s, g s ∈ Icc (2 / 5 : ℝ) (3 / 5)) ∧
      (∀ s ∈ Icc (-h) 0, height h (g s) = s) ∧
      (∀ τ ∈ Icc (2 / 5 : ℝ) (3 / 5), g (height h τ) = τ) ∧
      (∀ s, s ≤ -h → g s = 2 / 5) ∧ ∀ s, 0 ≤ s → g s = 3 / 5 := by
  have hle : -h ≤ 0 := by linarith
  set f : Icc (2 / 5 : ℝ) (3 / 5) → Icc (-h) 0 := fun τ => ⟨height h τ, height_mem hh.le _⟩ with hf
  have hfc : Continuous f :=
    ((contDiff_height h).continuous.comp continuous_subtype_val).subtype_mk _
  have hinj : Injective f := fun a b e =>
    Subtype.ext ((height_strictMonoOn hh).injOn a.2 b.2 (congrArg Subtype.val e))
  have hsurj : Surjective f := by
    intro s
    have h := intermediate_value_Icc (show (2 / 5 : ℝ) ≤ 3 / 5 by norm_num)
      (contDiff_height h).continuous.continuousOn
    rw [height_of_le le_rfl, height_of_ge le_rfl] at h
    obtain ⟨τ, hτ, e⟩ := h s.2
    exact ⟨⟨τ, hτ⟩, Subtype.ext e⟩
  let E : Icc (2 / 5 : ℝ) (3 / 5) ≃ₜ Icc (-h) 0 :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) hfc
  set g : ℝ → ℝ := fun s => (E.symm (projIcc (-h) 0 hle s) : ℝ) with hg
  have h1 : ∀ s ∈ Icc (-h) 0, height h (g s) = s := by
    intro s hs
    have h := congrArg Subtype.val (E.apply_symm_apply (projIcc (-h) 0 hle s))
    rw [projIcc_of_mem hle hs] at h
    simp only [hg, projIcc_of_mem hle hs]
    exact h
  have h2 : ∀ τ ∈ Icc (2 / 5 : ℝ) (3 / 5), g (height h τ) = τ := fun τ hτ => by
    have hm := height_mem hh.le τ
    exact (height_strictMonoOn hh).injOn (E.symm _).2 hτ (h1 _ hm)
  refine ⟨g, continuous_subtype_val.comp (E.symm.continuous.comp continuous_projIcc),
    fun s => (E.symm _).2, h1, h2, fun s hs => ?_, fun s hs => ?_⟩
  · have e : g s = g (height h (2 / 5)) := by
      simp only [hg, height_of_le (h := h) le_rfl, projIcc_of_le_left hle hs,
        projIcc_left hle]
    rw [e, h2 _ (left_mem_Icc.mpr (by norm_num))]
  · have e : g s = g (height h (3 / 5)) := by
      simp only [hg, height_of_ge (h := h) le_rfl, projIcc_of_right_le hle hs,
        projIcc_right hle]
    rw [e, h2 _ (right_mem_Icc.mpr (by norm_num))]

theorem exists_neckFunction (hl : 0 < l) (hl1 : l ≤ 1 / 2) (hh : 0 < h) :
    ∃ r : ℝ → ℝ, Continuous r ∧ (∀ s, r s ≤ 3 / 5) ∧ (∀ s ≤ -(h / 2), r s ≤ 3 * l / 5) ∧
      (∀ τ, max (sigma h (height h τ)) (r (height h τ) - radius l τ) = 0) ∧
      ∀ ρ s, max (sigma h s) (r s - ρ) = 0 →
        (s = 0 ∧ 3 / 5 ≤ ρ) ∨ (s = -h ∧ 3 * l / 5 ≤ ρ) ∨
          ∃ τ ∈ Icc (2 / 5 : ℝ) (3 / 5), profile l h τ = (ρ, s) := by
  obtain ⟨g, hgc, hgm, hg1, hg2, hgl, hgr⟩ := exists_heightInverse hh
  set r : ℝ → ℝ := fun s => radius l (g s) with hr
  have hr0 : r (-h) = 3 * l / 5 := by
    simp only [hr, hgl _ le_rfl]
    rw [radius_of_le (by norm_num)]
    ring
  have hr1 : r 0 = 3 / 5 := by
    simp only [hr, hgr _ le_rfl]
    exact radius_of_ge (by norm_num)
  have hrτ : ∀ τ ∈ Icc (2 / 5 : ℝ) (3 / 5), r (height h τ) = radius l τ := fun τ hτ => by
    simp only [hr, hg2 τ hτ]
  refine ⟨r, (contDiff_radius l).continuous.comp hgc, fun s => ?_, fun s hs => ?_, fun τ => ?_,
    fun ρ s hz => ?_⟩
  · exact radius_le hl1 (hgm s).1 (hgm s).2
  · have hle : g s ≤ 1 / 2 := by
      by_cases c : s ≤ -h
      · rw [hgl s c]
        norm_num
      have hsm : s ∈ Icc (-h) 0 := ⟨(not_le.mp c).le, by linarith⟩
      refine le_of_not_gt fun d => ?_
      have h1 := height_strictMonoOn hh (show (1 / 2 : ℝ) ∈ Icc (2 / 5 : ℝ) (3 / 5) by
        constructor <;> norm_num) (hgm s) d
      rw [hg1 s hsm, height_half] at h1
      linarith
    simp only [hr]
    rw [radius_of_le hle]
    have := mul_le_mul_of_nonneg_left (show 1 - g s ≤ 3 / 5 by linarith [(hgm s).1]) hl.le
    linarith
  · by_cases c1 : τ ≤ 2 / 5
    · have e : sigma h (-h) = 0 := by
        rw [sigma_of_le (by linarith), neg_add_cancel, neg_zero]
      rw [height_of_le c1, hr0, e, radius_of_le (by linarith)]
      refine max_eq_left ?_
      have := mul_le_mul_of_nonneg_left (show 3 / 5 ≤ 1 - τ by linarith) hl.le
      linarith
    by_cases c2 : 3 / 5 ≤ τ
    · have e : sigma h 0 = 0 := sigma_of_ge (by linarith)
      rw [height_of_ge c2, hr1, e, radius_of_ge (by linarith)]
      exact max_eq_left (by linarith)
    have hτ : τ ∈ Icc (2 / 5 : ℝ) (3 / 5) := ⟨(not_le.mp c1).le, (not_le.mp c2).le⟩
    rw [hrτ τ hτ, sub_self]
    exact max_eq_right (sigma_nonpos_iff.mpr (height_mem hh.le τ))
  · have hs : sigma h s ≤ 0 := hz ▸ le_max_left _ _
    have hsm := sigma_nonpos_iff.mp hs
    have hrρ : r s - ρ ≤ 0 := hz ▸ le_max_right _ _
    rcases hs.eq_or_lt with c | c
    · rcases sigma_eq_zero c with e | e
      · rw [e, hr1] at hrρ
        exact Or.inl ⟨e, by linarith⟩
      · rw [e, hr0] at hrρ
        exact Or.inr (Or.inl ⟨e, by linarith⟩)
    · have h0 : r s - ρ = 0 := by
        rcases max_cases (sigma h s) (r s - ρ) with ⟨e, -⟩ | ⟨e, -⟩
        · rw [e] at hz
          exact absurd hz c.ne
        · exact e ▸ hz
      refine Or.inr (Or.inr ⟨g s, hgm s, ?_⟩)
      exact Prod.ext (sub_eq_zero.mp h0) (hg1 s hsm)

theorem exists_sign (hl : 0 < l) (hl1 : l ≤ 1 / 2) (hh : 0 < h) {r : ℝ → ℝ} (hr : Continuous r)
    (hr1 : ∀ s, r s ≤ 3 / 5)
    (hz : ∀ ρ s, max (sigma h s) (r s - ρ) = 0 →
      (s = 0 ∧ 3 / 5 ≤ ρ) ∨ (s = -h ∧ 3 * l / 5 ≤ ρ) ∨
        ∃ τ ∈ Icc (2 / 5 : ℝ) (3 / 5), profile l h τ = (ρ, s)) :
    ∃ δ > 0, ∀ τ ∈ Icc (3 / 10 : ℝ) (7 / 10), ∀ v : ℝ, |v| < δ →
      let q := thicken l h (τ, v)
      (0 < v → 0 < max (sigma h q.2) (r q.2 - q.1)) ∧
        (v < 0 → max (sigma h q.2) (r q.2 - q.1) < 0) := by
  set G : ℝ × ℝ → ℝ := fun q => max (sigma h q.2) (r q.2 - q.1) with hG
  have hGc : Continuous G := ((continuous_sigma h).comp continuous_snd).max
    ((hr.comp continuous_snd).sub continuous_fst)
  set T : Set (ℝ × ℝ) := {q | q.2 = 0 ∧ 3 / 4 ≤ q.1} ∪ {q | q.2 = -h ∧ 3 * l / 4 ≤ q.1} with hT
  have hTc : IsClosed T :=
    ((isClosed_eq continuous_snd continuous_const).inter
      (isClosed_le continuous_const continuous_fst)).union
    ((isClosed_eq continuous_snd continuous_const).inter
      (isClosed_le continuous_const continuous_fst))
  set K : Set (ℝ × ℝ) := profile l h '' Icc (3 / 10) (7 / 10) with hK
  have hpc : Continuous (profile l h) :=
    (contDiff_radius l).continuous.prodMk (contDiff_height h).continuous
  have hKc : IsCompact K := isCompact_Icc.image hpc
  have hKT : K ⊆ Tᶜ := by
    rintro _ ⟨τ, hτ, rfl⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · change height h τ = 0 at h1
      change 3 / 4 ≤ radius l τ at h2
      have hge : 3 / 5 ≤ τ := by
        refine le_of_not_gt fun c => ?_
        rcases le_or_gt τ (2 / 5) with d | d
        · rw [height_of_le d] at h1
          linarith
        · have := height_strictMonoOn hh ⟨d.le, c.le⟩ (right_mem_Icc.mpr (by norm_num)) c
          rw [h1, height_of_ge le_rfl] at this
          exact lt_irrefl _ this
      rw [radius_of_ge (by linarith)] at h2
      linarith [hτ.2]
    · change height h τ = -h at h1
      change 3 * l / 4 ≤ radius l τ at h2
      have hle : τ ≤ 2 / 5 := by
        refine le_of_not_gt fun c => ?_
        rcases lt_or_ge τ (3 / 5) with d | d
        · have := height_strictMonoOn hh (left_mem_Icc.mpr (by norm_num)) ⟨c.le, d.le⟩ c
          rw [h1, height_of_le le_rfl] at this
          exact lt_irrefl _ this
        · rw [height_of_ge d] at h1
          linarith
      rw [radius_of_le (by linarith)] at h2
      have := mul_le_mul_of_nonneg_left (show 1 - τ ≤ 7 / 10 by linarith [hτ.1]) hl.le
      linarith
  obtain ⟨δ₁, hδ₁, hthick⟩ := hKc.exists_thickening_subset_open hTc.isOpen_compl hKT
  set Z : Set (ℝ × ℝ) := Icc (1 / 4) (3 / 4) ×ˢ {0} with hZ
  have hZc : IsCompact Z := isCompact_Icc.prod isCompact_singleton
  have hinjZ : InjOn (thicken l h) Z := by
    rintro ⟨a, x⟩ ⟨-, hx⟩ ⟨b, y⟩ ⟨-, hy⟩ e
    rw [mem_singleton_iff] at hx hy
    subst hx hy
    rw [thicken_zero, thicken_zero] at e
    rw [profile_injective hl hh e]
  obtain ⟨U, hU, hZU, hinjU⟩ := hinjZ.exists_isOpen_superset hZc
    (fun x _ => (contDiff_thicken hl hh).continuous.continuousAt) fun p hp => by
      obtain ⟨e, he, hee, -⟩ := exists_thicken_localInverse hl hh p.1
      have hp0 : p = (p.1, 0) := Prod.ext rfl hp.2
      refine ⟨e.source, e.open_source.mem_nhds (hp0 ▸ he), hee ▸ e.injOn⟩
  obtain ⟨V, W, -, hW, hIV, h0W, hVW⟩ := generalized_tube_lemma (isCompact_Icc (a := (1 / 4 : ℝ))
    (b := 3 / 4)) (isCompact_singleton (x := (0 : ℝ))) hU hZU
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.isOpen_iff.mp hW 0 (h0W rfl)
  refine ⟨min (min δ₁ δ₂) (h / 2), by positivity, fun τ hτ v hv => ?_⟩
  have hδ : ∀ w : ℝ, |w| < min (min δ₁ δ₂) (h / 2) → ∀ x ∈ Icc (3 / 10 : ℝ) (7 / 10), w ≠ 0 →
      G (thicken l h (x, w)) ≠ 0 := by
    intro w hw x hx hw0 hG0
    have hw1 : |w| < δ₁ := hw.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hw2 : |w| < δ₂ := hw.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hnT : thicken l h (x, w) ∉ T := by
      refine hthick (mem_thickening_iff.mpr ⟨profile l h x, ⟨x, hx, rfl⟩, ?_⟩)
      exact (dist_thicken_profile_le hl hh x w).trans_lt hw1
    have hprof : ∃ y ∈ Icc (1 / 4 : ℝ) (3 / 4), profile l h y = thicken l h (x, w) := by
      rcases hz _ _ hG0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨y, hy, e⟩
      · have h3 : (thicken l h (x, w)).1 < 3 / 4 :=
          lt_of_not_ge fun c => hnT (Or.inl ⟨h1, c⟩)
        refine ⟨(thicken l h (x, w)).1, ⟨by linarith, h3.le⟩, ?_⟩
        refine Prod.ext (radius_of_ge (by linarith)) ?_
        exact (height_of_ge h2).trans h1.symm
      · have h3 : (thicken l h (x, w)).1 < 3 * l / 4 :=
          lt_of_not_ge fun c => hnT (Or.inr ⟨h1, c⟩)
        set q := (thicken l h (x, w)).1 with hq
        have ha : q / l < 3 / 4 := by
          rw [div_lt_iff₀ hl]
          linarith
        have hb : 3 / 5 ≤ q / l := by
          rw [le_div_iff₀ hl]
          linarith
        refine ⟨1 - q / l, ⟨by linarith, by linarith⟩, Prod.ext ?_ ?_⟩
        · change radius l (1 - q / l) = q
          rw [radius_of_le (by linarith), sub_sub_cancel, mul_div_cancel₀ _ hl.ne']
        · change height h (1 - q / l) = _
          rw [height_of_le (by linarith), h1]
      · exact ⟨y, ⟨by linarith [hy.1], by linarith [hy.2]⟩, e⟩
    obtain ⟨y, hy, e⟩ := hprof
    have h1 : ((x, w) : ℝ × ℝ) ∈ U :=
      hVW ⟨hIV ⟨by linarith [hx.1], by linarith [hx.2]⟩,
        hball (by rwa [mem_ball_zero_iff, Real.norm_eq_abs])⟩
    have h2 : ((y, 0) : ℝ × ℝ) ∈ U := hZU ⟨hy, rfl⟩
    have h3 := hinjU h1 h2 (by rw [← e, thicken_zero])
    exact hw0 (Prod.mk.inj h3).2
  have hvh : |v| < h / 2 := hv.trans_le (min_le_right _ _)
  have h65 : ∀ w : ℝ, thicken l h (13 / 20, w) = (13 / 20, w) := fun w =>
    thicken_of_ge (by norm_num) w
  have h65m : (13 / 20 : ℝ) ∈ Icc (3 / 10 : ℝ) (7 / 10) := by constructor <;> norm_num
  have hcont : Continuous fun p : ℝ × ℝ => G (thicken l h p) :=
    hGc.comp (contDiff_thicken hl hh).continuous
  have hmin : (0 : ℝ) < min (min δ₁ δ₂) (h / 2) := by positivity
  constructor
  · intro hv0
    set S : Set (ℝ × ℝ) := Icc (3 / 10) (7 / 10) ×ˢ Ioo 0 (min (min δ₁ δ₂) (h / 2)) with hS
    have hSc : IsPreconnected S := ((convex_Icc _ _).prod (convex_Ioo _ _)).isPreconnected
    have hvm : v ∈ Ioo 0 (min (min δ₁ δ₂) (h / 2)) := ⟨hv0, (le_abs_self v).trans_lt hv⟩
    refine lt_of_not_ge fun c : G (thicken l h (τ, v)) ≤ 0 => ?_
    have hpos : 0 ≤ G (thicken l h (13 / 20, v)) := by
      rw [h65]
      change 0 ≤ max (sigma h v) (r v - 13 / 20)
      rw [sigma_of_ge (by linarith)]
      exact hv0.le.trans (le_max_left _ _)
    obtain ⟨⟨x, w⟩, ⟨hx, hw⟩, h0⟩ := hSc.intermediate_value (a := (τ, v)) (b := (13 / 20, v))
      ⟨hτ, hvm⟩ ⟨h65m, hvm⟩ hcont.continuousOn ⟨c, hpos⟩
    exact hδ w (by rw [abs_of_pos hw.1]; exact hw.2) x hx hw.1.ne' h0
  · intro hv0
    set S : Set (ℝ × ℝ) := Icc (3 / 10) (7 / 10) ×ˢ Ioo (-(min (min δ₁ δ₂) (h / 2))) 0 with hS
    have hSc : IsPreconnected S := ((convex_Icc _ _).prod (convex_Ioo _ _)).isPreconnected
    have hvm : v ∈ Ioo (-(min (min δ₁ δ₂) (h / 2))) 0 := ⟨(abs_lt.mp hv).1, hv0⟩
    refine lt_of_not_ge fun c : 0 ≤ G (thicken l h (τ, v)) => ?_
    have hneg : G (thicken l h (13 / 20, v)) ≤ 0 := by
      rw [h65]
      change max (sigma h v) (r v - 13 / 20) ≤ 0
      rw [sigma_of_ge (by linarith [(abs_lt.mp hvh).1])]
      exact max_le hv0.le (by linarith [hr1 v])
    obtain ⟨⟨x, w⟩, ⟨hx, hw⟩, h0⟩ := hSc.intermediate_value (a := (13 / 20, v)) (b := (τ, v))
      ⟨h65m, hvm⟩ ⟨hτ, hvm⟩ hcont.continuousOn ⟨hneg, c⟩
    refine hδ w ?_ x hx hw.2.ne h0
    rw [abs_of_neg hw.2]
    linarith [hw.1]

end Novikov.HomotopySphere.Framed.SumLemma
