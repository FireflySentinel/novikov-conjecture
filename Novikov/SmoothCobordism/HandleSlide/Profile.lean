module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section

open Set Function Filter Topology Real
open scoped ContDiff

namespace Novikov.SmoothCobordism.HandleSlide

def innerBump : ContDiffBump (0 : ℝ) := ⟨7 / 2, 4, by norm_num, by norm_num⟩

def outerBump : ContDiffBump (0 : ℝ) := ⟨5, 6, by norm_num, by norm_num⟩

def baseSlope (x : ℝ) : ℝ := (1 - innerBump x) - innerBump x * cos x

def extraSlope (x : ℝ) : ℝ := (1 - innerBump x) * outerBump x

def correction : ℝ :=
  (6 - ∫ x in (0 : ℝ)..6, baseSlope x) / ∫ x in (0 : ℝ)..6, extraSlope x

def profileSlope (x : ℝ) : ℝ := baseSlope x + correction * extraSlope x

def profile (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, profileSlope t

theorem contDiff_baseSlope : ContDiff ℝ ∞ baseSlope :=
  (contDiff_const.sub innerBump.contDiff).sub (innerBump.contDiff.mul contDiff_cos)

theorem contDiff_extraSlope : ContDiff ℝ ∞ extraSlope :=
  (contDiff_const.sub innerBump.contDiff).mul outerBump.contDiff

theorem contDiff_profileSlope : ContDiff ℝ ∞ profileSlope :=
  contDiff_baseSlope.add (contDiff_const.mul contDiff_extraSlope)

theorem hasDerivAt_profile (x : ℝ) : HasDerivAt profile (profileSlope x) x :=
  have h := contDiff_profileSlope.continuous
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

theorem deriv_profile : deriv profile = profileSlope :=
  funext fun x => (hasDerivAt_profile x).deriv

theorem contDiff_profile : ContDiff ℝ ∞ profile := by
  refine contDiff_infty_iff_deriv.2 ⟨fun x => (hasDerivAt_profile x).differentiableAt, ?_⟩
  rw [deriv_profile]
  exact contDiff_profileSlope

theorem innerBump_eq_one {x : ℝ} (hx : |x| ≤ 7 / 2) : innerBump x = 1 :=
  innerBump.one_of_mem_closedBall (by simpa [innerBump] using hx)

theorem innerBump_eq_zero {x : ℝ} (hx : 4 ≤ |x|) : innerBump x = 0 :=
  innerBump.zero_of_le_dist (by simpa [innerBump] using hx)

theorem outerBump_eq_one {x : ℝ} (hx : |x| ≤ 5) : outerBump x = 1 :=
  outerBump.one_of_mem_closedBall (by simpa [outerBump] using hx)

theorem outerBump_eq_zero {x : ℝ} (hx : 6 ≤ |x|) : outerBump x = 0 :=
  outerBump.zero_of_le_dist (by simpa [outerBump] using hx)

theorem innerBump_neg (x : ℝ) : innerBump (-x) = innerBump x :=
  innerBump.neg x

theorem outerBump_neg (x : ℝ) : outerBump (-x) = outerBump x :=
  outerBump.neg x

theorem profileSlope_neg (x : ℝ) : profileSlope (-x) = profileSlope x := by
  simp only [profileSlope, baseSlope, extraSlope, innerBump_neg, outerBump_neg, cos_neg]

theorem profile_neg (x : ℝ) : profile (-x) = -profile x := by
  have h : ∫ t in (0 : ℝ)..x, profileSlope (-t) = ∫ t in -x..-(0 : ℝ), profileSlope t :=
    intervalIntegral.integral_comp_neg profileSlope
  simp only [profileSlope_neg, neg_zero] at h
  rw [profile, profile, h, intervalIntegral.integral_symm]

theorem extraSlope_nonneg (x : ℝ) : 0 ≤ extraSlope x :=
  mul_nonneg (sub_nonneg.2 innerBump.le_one) outerBump.nonneg

theorem integral_extraSlope_pos : 0 < ∫ x in (0 : ℝ)..6, extraSlope x := by
  refine intervalIntegral.integral_pos (by norm_num)
    contDiff_extraSlope.continuous.continuousOn (fun x _ => extraSlope_nonneg x)
    ⟨9 / 2, by constructor <;> norm_num, ?_⟩
  have h₁ : innerBump (9 / 2) = 0 := innerBump_eq_zero (by rw [abs_of_nonneg] <;> norm_num)
  have h₂ : outerBump (9 / 2) = 1 := outerBump_eq_one (by rw [abs_of_nonneg] <;> norm_num)
  simp [extraSlope, h₁, h₂]

theorem baseSlope_le_one (x : ℝ) : baseSlope x ≤ 1 := by
  have h : 0 ≤ innerBump x * (1 + cos x) :=
    mul_nonneg innerBump.nonneg (by linarith [neg_one_le_cos x])
  unfold baseSlope
  nlinarith

theorem correction_nonneg : 0 ≤ correction := by
  refine div_nonneg (sub_nonneg.2 ?_) integral_extraSlope_pos.le
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (f := baseSlope)
    (g := fun _ => (1 : ℝ)) (a := 0) (b := 6) (by norm_num)
    (contDiff_baseSlope.continuous.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) fun x _ => baseSlope_le_one x
  simpa using h

theorem profileSlope_pos {x : ℝ} (hx : π / 2 < |x|) : 0 < profileSlope x := by
  have h₁ : 0 ≤ correction * extraSlope x :=
    mul_nonneg correction_nonneg (extraSlope_nonneg x)
  have h₂ : 0 < baseSlope x := by
    unfold baseSlope
    rcases eq_or_ne (innerBump x) 0 with h | h
    · simp [h]
    have h₄ : |x| < 4 := not_le.1 fun hc => h (innerBump_eq_zero hc)
    have h₃ : cos x < 0 := by
      rw [← cos_abs]
      exact cos_neg_of_pi_div_two_lt_of_lt hx (by linarith [pi_gt_three])
    have h₅ : 0 < innerBump x := lt_of_le_of_ne innerBump.nonneg h.symm
    have h₆ := mul_neg_of_pos_of_neg h₅ h₃
    linarith [innerBump.le_one (x := x)]
  unfold profileSlope
  linarith

theorem profileSlope_of_abs_le {x : ℝ} (hx : |x| ≤ 7 / 2) : profileSlope x = -cos x := by
  simp [profileSlope, baseSlope, extraSlope, innerBump_eq_one hx]

theorem profileSlope_neg_of_abs_lt {x : ℝ} (hx : |x| < π / 2) : profileSlope x < 0 := by
  rw [profileSlope_of_abs_le (by linarith [pi_lt_d2]), neg_lt_zero]
  exact cos_pos_of_mem_Ioo (abs_lt.1 hx)

theorem profileSlope_eq_zero_iff (x : ℝ) : profileSlope x = 0 ↔ x = π / 2 ∨ x = -(π / 2) := by
  have h₀ : (0 : ℝ) ≤ π / 2 := by positivity
  constructor
  · intro h
    rcases lt_trichotomy |x| (π / 2) with hx | hx | hx
    · exact absurd h (profileSlope_neg_of_abs_lt hx).ne
    · exact (abs_eq h₀).1 hx
    · exact absurd h (profileSlope_pos hx).ne'
  · intro h
    have hx : |x| = π / 2 := (abs_eq h₀).2 h
    rw [profileSlope_of_abs_le (by linarith [pi_lt_d2]), ← cos_abs, hx, cos_pi_div_two, neg_zero]

theorem profileSlope_of_six_le {x : ℝ} (hx : 6 ≤ |x|) : profileSlope x = 1 := by
  have h₁ : innerBump x = 0 := innerBump_eq_zero (by linarith)
  simp [profileSlope, baseSlope, extraSlope, h₁, outerBump_eq_zero hx]

theorem profile_of_abs_le {x : ℝ} (hx : |x| ≤ 7 / 2) : profile x = -sin x := by
  have h : ∫ t in (0 : ℝ)..x, profileSlope t = ∫ t in (0 : ℝ)..x, -cos t := by
    refine intervalIntegral.integral_congr fun t ht => profileSlope_of_abs_le ?_
    have h' := abs_sub_left_of_mem_uIcc ht
    simp only [sub_zero] at h'
    exact h'.trans hx
  rw [profile, h, intervalIntegral.integral_neg, integral_cos, sin_zero, sub_zero]

theorem profile_six : profile 6 = 6 := by
  have h₁ := contDiff_baseSlope.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 6
  have h₂ := contDiff_extraSlope.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 6
  change ∫ x in (0 : ℝ)..6, (baseSlope x + correction * extraSlope x) = 6
  rw [intervalIntegral.integral_add h₁ (h₂.const_mul _), intervalIntegral.integral_const_mul,
    correction, div_mul_cancel₀ _ integral_extraSlope_pos.ne', add_sub_cancel]

theorem profile_of_six_le {x : ℝ} (hx : 6 ≤ x) : profile x = x := by
  have h := contDiff_profileSlope.continuous
  have h₁ : ∫ t in (6 : ℝ)..x, profileSlope t = ∫ _ in (6 : ℝ)..x, (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun t ht => profileSlope_of_six_le ?_
    rw [uIcc_of_le hx] at ht
    exact ht.1.trans (le_abs_self t)
  have h₂ := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (h.intervalIntegrable 0 6) (h.intervalIntegrable 6 x)
  have h₃ : ∫ t in (0 : ℝ)..6, profileSlope t = 6 := profile_six
  rw [profile, ← h₂, h₁, h₃]
  simp

theorem profile_of_six_le_abs {x : ℝ} (hx : 6 ≤ |x|) : profile x = x := by
  rcases le_abs.1 hx with h | h
  · exact profile_of_six_le h
  · rw [← neg_neg x, profile_neg, profile_of_six_le h]

theorem abs_profile_le {x : ℝ} (hx : |x| ≤ 6) : |profile x| ≤ 6 := by
  have key : ∀ y, 0 ≤ y → y ≤ 6 → |profile y| ≤ 6 := by
    intro y hy hy6
    have hcont := contDiff_profile.continuous
    rcases le_or_gt y (7 / 2) with h | h
    · rw [profile_of_abs_le (by rwa [abs_of_nonneg hy]), abs_neg]
      exact (abs_sin_le_one y).trans (by norm_num)
    have hmono : MonotoneOn profile (Ici (π / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici _) hcont.continuousOn
        (fun t _ => (hasDerivAt_profile t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [interior_Ici] at ht
      rw [deriv_profile]
      exact (profileSlope_pos (lt_of_lt_of_le ht (le_abs_self t))).le
    have h₁ : π / 2 ≤ 7 / 2 := by linarith [pi_lt_d2]
    have h₂ := hmono h₁ (h₁.trans h.le) h.le
    have h₃ := hmono (h₁.trans h.le) (h₁.trans (by norm_num : (7 : ℝ) / 2 ≤ 6)) hy6
    rw [profile_six] at h₃
    have h₄ : -1 ≤ profile (7 / 2) := by
      rw [profile_of_abs_le (by rw [abs_of_nonneg]; norm_num)]
      exact neg_le_neg (sin_le_one _)
    exact abs_le.2 ⟨by linarith, h₃⟩
  rcases le_or_gt 0 x with h | h
  · exact key x h ((le_abs_self x).trans hx)
  · have h' := key (-x) (by linarith) ((neg_le_abs x).trans hx)
    rwa [profile_neg, abs_neg] at h'

def blend (x : ℝ) : ℝ := smoothTransition (1 / 2 - x)

theorem contDiff_blend : ContDiff ℝ ∞ blend :=
  smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem blend_of_le {x : ℝ} (hx : x ≤ -(1 / 2)) : blend x = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem blend_of_ge {x : ℝ} (hx : 1 / 2 ≤ x) : blend x = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

def leftSpeed (x : ℝ) : ℝ := -(2 * tan ((x + π / 2) / 2))

def rightSpeed (x : ℝ) : ℝ := 2 * tan ((x - π / 2) / 2)

def speed (x : ℝ) : ℝ := blend x * leftSpeed x + (1 - blend x) * rightSpeed x

theorem rightSpeed_eq (x : ℝ) : rightSpeed x = leftSpeed (-x) := by
  have h : (x - π / 2) / 2 = -((-x + π / 2) / 2) := by ring
  rw [rightSpeed, leftSpeed, h, tan_neg, mul_neg]

theorem contDiffAt_leftSpeed {x : ℝ} (h₁ : -(9 / 2) < x) (h₂ : x < 3 / 2) :
    ContDiffAt ℝ ∞ leftSpeed x := by
  have hc : cos ((x + π / 2) / 2) ≠ 0 :=
    (cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_d2], by linarith [pi_gt_d2]⟩).ne'
  have h : ContDiffAt ℝ ∞ (fun y : ℝ => (y + π / 2) / 2) x :=
    (contDiffAt_id.add contDiffAt_const).div_const 2
  exact (contDiffAt_const.mul ((contDiffAt_tan.2 hc).comp x h)).neg

theorem contDiffAt_rightSpeed {x : ℝ} (h₁ : -(3 / 2) < x) (h₂ : x < 9 / 2) :
    ContDiffAt ℝ ∞ rightSpeed x := by
  rw [show rightSpeed = fun y => leftSpeed (-y) from funext rightSpeed_eq]
  exact (contDiffAt_leftSpeed (by linarith) (by linarith)).comp x contDiff_neg.contDiffAt

theorem contDiffAt_speed {x : ℝ} (hx : |x| < 9 / 2) : ContDiffAt ℝ ∞ speed x := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hx
  refine ContDiffAt.add ?_ ?_
  · rcases lt_or_ge x 1 with h | h
    · exact contDiff_blend.contDiffAt.mul (contDiffAt_leftSpeed h₁ (by linarith))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (by linarith : (1 : ℝ) / 2 < x)] with y hy
    rw [blend_of_ge hy.le, zero_mul]
  · rcases lt_or_ge (-1) x with h | h
    · exact (contDiffAt_const.sub contDiff_blend.contDiffAt).mul
        (contDiffAt_rightSpeed (by linarith) h₂)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (by linarith : x < -(1 / 2))] with y hy
    rw [blend_of_le hy.le, sub_self, zero_mul]

theorem speed_of_le {x : ℝ} (hx : x ≤ -(1 / 2)) : speed x = leftSpeed x := by
  rw [speed, blend_of_le hx, one_mul, sub_self, zero_mul, add_zero]

theorem speed_of_ge {x : ℝ} (hx : 1 / 2 ≤ x) : speed x = rightSpeed x := by
  rw [speed, blend_of_ge hx, zero_mul, sub_zero, one_mul, zero_add]

theorem leftSpeed_neg_of_mem {x : ℝ} (h₁ : -(π / 2) < x) (h₂ : x < π / 2) : leftSpeed x < 0 :=
  neg_neg_of_pos (mul_pos two_pos (tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)))

theorem leftSpeed_pos_of_mem {x : ℝ} (h₁ : -(9 / 2) < x) (h₂ : x < -(π / 2)) : 0 < leftSpeed x :=
  neg_pos.2 (mul_neg_of_pos_of_neg two_pos
    (tan_neg_of_neg_of_pi_div_two_lt (by linarith) (by linarith [pi_gt_d2])))

theorem speed_neg_of_abs_lt {x : ℝ} (hx : |x| < π / 2) : speed x < 0 := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hx
  have hl : leftSpeed x < 0 := leftSpeed_neg_of_mem h₁ h₂
  have hr : rightSpeed x < 0 := by
    rw [rightSpeed_eq]
    exact leftSpeed_neg_of_mem (by linarith) (by linarith)
  have h₃ : 0 ≤ blend x := smoothTransition.nonneg _
  have h₄ : blend x ≤ 1 := smoothTransition.le_one _
  rcases h₃.eq_or_lt with h | h
  · rw [speed, ← h]
    simpa using hr
  · have h₅ := mul_neg_of_pos_of_neg h hl
    have h₆ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h₄) hr.le
    unfold speed
    linarith

theorem speed_pos_of_lt {x : ℝ} (h₁ : π / 2 < |x|) (h₂ : |x| < 9 / 2) : 0 < speed x := by
  have h₃ := pi_gt_three
  rcases lt_abs.1 h₁ with h | h
  · rw [speed_of_ge (by linarith), rightSpeed_eq]
    exact leftSpeed_pos_of_mem (by linarith [(le_abs_self x).trans_lt h₂]) (by linarith)
  · rw [speed_of_le (by linarith)]
    exact leftSpeed_pos_of_mem (by linarith [(neg_le_abs x).trans_lt h₂]) (by linarith)

theorem profileSlope_mul_speed_nonneg {x : ℝ} (hx : |x| < 9 / 2) :
    0 ≤ profileSlope x * speed x := by
  rcases lt_trichotomy |x| (π / 2) with h | h | h
  · exact (mul_pos_of_neg_of_neg (profileSlope_neg_of_abs_lt h) (speed_neg_of_abs_lt h)).le
  · have h₀ : profileSlope x = 0 :=
      (profileSlope_eq_zero_iff x).2 ((abs_eq (by positivity)).1 h)
    rw [h₀, zero_mul]
  · exact (mul_pos (profileSlope_pos h) (speed_pos_of_lt h hx)).le

def leftCoord (x : ℝ) : ℝ := √2 * sin ((x + π / 2) / 2)

def leftInv (u : ℝ) : ℝ := 2 * arcsin (u / √2) - π / 2

theorem contDiff_leftCoord : ContDiff ℝ ∞ leftCoord :=
  contDiff_const.mul (contDiff_sin.comp ((contDiff_id.add contDiff_const).div_const 2))

theorem sqrt_two_gt : (7 : ℝ) / 5 < √2 := by
  rw [lt_sqrt (by norm_num)]
  norm_num

theorem abs_div_sqrt_two_lt {u : ℝ} (hu : |u| < 7 / 5) : |u / √2| < 1 := by
  have h : 0 < √2 := sqrt_pos.2 two_pos
  rw [abs_div, abs_of_pos h, div_lt_one h]
  exact hu.trans sqrt_two_gt

theorem contDiffAt_leftInv {u : ℝ} (hu : |u| < 7 / 5) : ContDiffAt ℝ ∞ leftInv u := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 (abs_div_sqrt_two_lt hu)
  have h : ContDiffAt ℝ ∞ (fun v : ℝ => v / √2) u := contDiffAt_id.div_const _
  exact (contDiffAt_const.mul
    ((contDiffAt_arcsin h₁.ne' h₂.ne).comp u h)).sub contDiffAt_const

theorem leftCoord_leftInv {u : ℝ} (hu : |u| ≤ 7 / 5) : leftCoord (leftInv u) = u := by
  have h : 0 < √2 := sqrt_pos.2 two_pos
  have h' : |u / √2| ≤ 1 := by
    rw [abs_div, abs_of_pos h, div_le_one h]
    exact hu.trans sqrt_two_gt.le
  obtain ⟨h₁, h₂⟩ := abs_le.1 h'
  have e : (leftInv u + π / 2) / 2 = arcsin (u / √2) := by
    unfold leftInv
    ring
  rw [leftCoord, e, sin_arcsin h₁ h₂, mul_div_cancel₀ _ h.ne']

theorem leftInv_leftCoord {x : ℝ} (h₁ : -(3 * π / 2) ≤ x) (h₂ : x ≤ π / 2) :
    leftInv (leftCoord x) = x := by
  have h : 0 < √2 := sqrt_pos.2 two_pos
  have hp := pi_pos
  rw [leftInv, leftCoord, mul_div_cancel_left₀ _ h.ne',
    arcsin_sin (by linarith) (by linarith)]
  ring

theorem leftCoord_sq (x : ℝ) : leftCoord x ^ 2 = 1 + sin x := by
  have h : sin ((x + π / 2) / 2) ^ 2 = 1 / 2 - cos (x + π / 2) / 2 := by
    rw [sin_sq_eq_half_sub]
    ring_nf
  rw [leftCoord, mul_pow, sq_sqrt two_pos.le, h, cos_add_pi_div_two]
  ring

theorem hasDerivAt_leftCoord (x : ℝ) :
    HasDerivAt leftCoord (√2 * (cos ((x + π / 2) / 2) / 2)) x := by
  have h : HasDerivAt (fun y : ℝ => (y + π / 2) / 2) (1 / 2) x :=
    ((hasDerivAt_id x).add_const _).div_const 2
  have h' := (h.sin).const_mul √2
  refine h'.congr_deriv ?_
  ring

theorem deriv_leftCoord_mul_leftSpeed {x : ℝ} (hc : cos ((x + π / 2) / 2) ≠ 0) :
    √2 * (cos ((x + π / 2) / 2) / 2) * leftSpeed x = -leftCoord x := by
  rw [leftSpeed, leftCoord, tan_eq_sin_div_cos]
  field_simp
  rw [mul_div_cancel_left₀ _ (by ring_nf; ring_nf at hc; exact hc)]

end Novikov.SmoothCobordism.HandleSlide
