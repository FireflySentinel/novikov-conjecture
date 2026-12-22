module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology
open scoped ContDiff

namespace Novikov.WallSurgery.Odd

universe u

section Squeeze

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem deriv_expNegInvGlue_mul_le (x : ℝ) : deriv expNegInvGlue x * (x + 1) ^ 2 ≤ 2 := by
  rcases lt_trichotomy x 0 with h | h | h
  · have e : expNegInvGlue =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [eventually_lt_nhds h] with y hy
      exact expNegInvGlue.zero_of_nonpos hy.le
    rw [e.deriv_eq, deriv_const, zero_mul]
    norm_num
  · have hmin : IsLocalMin expNegInvGlue x := Eventually.of_forall fun y => by
      rw [h, expNegInvGlue.zero_of_nonpos le_rfl]
      exact expNegInvGlue.nonneg y
    rw [hmin.deriv_eq_zero, zero_mul]
    norm_num
  · have e : expNegInvGlue =ᶠ[𝓝 x] fun y => Real.exp (-y⁻¹) := by
      filter_upwards [eventually_gt_nhds h] with y hy
      exact ite_eq_right hy.not_ge
    have d : HasDerivAt (fun y : ℝ => Real.exp (-y⁻¹)) (Real.exp (-x⁻¹) * (x ^ 2)⁻¹) x := by
      have h₁ := ((hasDerivAt_inv h.ne').neg).exp
      rw [neg_neg] at h₁
      exact h₁
    rw [e.deriv_eq, d.deriv, Real.exp_neg]
    set t := x⁻¹ with ht
    have ht0 : 0 < t := inv_pos.2 h
    have hq := Real.quadratic_le_exp_of_nonneg ht0.le
    have e₁ : (x ^ 2)⁻¹ * (x + 1) ^ 2 = (1 + t) ^ 2 := by
      rw [ht]
      field_simp
    rw [mul_assoc, e₁, inv_mul_le_iff₀ (Real.exp_pos t)]
    nlinarith

def squeezeWeight (u : ℝ) : ℝ := 1 + expNegInvGlue (u - 1) * u / 9

theorem squeezeWeight_pos {u : ℝ} (hu : 0 ≤ u) : 0 < squeezeWeight u := by
  have := mul_nonneg (expNegInvGlue.nonneg (u - 1)) hu
  unfold squeezeWeight
  linarith

theorem contDiff_squeezeWeight : ContDiff ℝ ∞ squeezeWeight :=
  contDiff_const.add (((expNegInvGlue.contDiff.comp
    (contDiff_id.sub contDiff_const)).mul contDiff_id).div_const 9)

theorem hasDerivAt_squeezeWeight (u : ℝ) : HasDerivAt squeezeWeight
    ((deriv expNegInvGlue (u - 1) * u + expNegInvGlue (u - 1)) / 9) u := by
  have h₁ : HasDerivAt expNegInvGlue (deriv expNegInvGlue (u - 1)) (u - 1) :=
    ((expNegInvGlue.contDiff (n := 1)).differentiable (by simp)).differentiableAt.hasDerivAt
  have h₂ := h₁.comp u ((hasDerivAt_id u).sub_const 1)
  have h₃ := ((h₂.mul (hasDerivAt_id u)).div_const 9).const_add 1
  refine h₃.congr_deriv ?_
  change (deriv expNegInvGlue (u - 1) * 1 * u + expNegInvGlue (u - 1) * 1) / 9 = _
  ring

theorem strictMonoOn_tubeSqueeze : StrictMonoOn (fun u => u / squeezeWeight u) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ fun u hu => ?_
  · exact continuousOn_id.div contDiff_squeezeWeight.continuous.continuousOn fun u hu =>
      (squeezeWeight_pos hu).ne'
  · rw [interior_Ici] at hu
    have hw := squeezeWeight_pos (le_of_lt hu)
    have d := (hasDerivAt_id u).div (hasDerivAt_squeezeWeight u) hw.ne'
    have e : deriv (fun u => u / squeezeWeight u) u = (1 * squeezeWeight u -
        u * ((deriv expNegInvGlue (u - 1) * u + expNegInvGlue (u - 1)) / 9)) /
          squeezeWeight u ^ 2 := d.deriv
    rw [e]
    refine div_pos ?_ (pow_pos hw 2)
    have h := deriv_expNegInvGlue_mul_le (u - 1)
    rw [sub_add_cancel] at h
    unfold squeezeWeight
    nlinarith

def tubeSqueeze (w : E) : E := (Real.sqrt (squeezeWeight (‖w‖ ^ 2)))⁻¹ • w

theorem tubeSqueeze_of_norm_le {w : E} (h : ‖w‖ ≤ 1) : tubeSqueeze w = w := by
  have h₁ : squeezeWeight (‖w‖ ^ 2) = 1 := by
    have : ‖w‖ ^ 2 - 1 ≤ 0 := by nlinarith [norm_nonneg w]
    unfold squeezeWeight
    rw [expNegInvGlue.zero_of_nonpos this, zero_mul, zero_div, add_zero]
  rw [tubeSqueeze, h₁, Real.sqrt_one, inv_one, one_smul]

theorem norm_tubeSqueeze_sq (w : E) : ‖tubeSqueeze w‖ ^ 2 = ‖w‖ ^ 2 / squeezeWeight (‖w‖ ^ 2) := by
  have hw := squeezeWeight_pos (sq_nonneg ‖w‖)
  rw [tubeSqueeze, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    inv_pow, Real.sq_sqrt hw.le, inv_mul_eq_div]

theorem norm_tubeSqueeze_lt (w : E) : ‖tubeSqueeze w‖ < 4 := by
  have hw := squeezeWeight_pos (sq_nonneg ‖w‖)
  have h : ‖tubeSqueeze w‖ ^ 2 < 16 := by
    rw [norm_tubeSqueeze_sq, div_lt_iff₀ hw]
    set u := ‖w‖ ^ 2 with hu
    have hu0 : 0 ≤ u := sq_nonneg _
    rcases lt_or_ge u 16 with h | h
    · have := mul_nonneg (expNegInvGlue.nonneg (u - 1)) hu0
      unfold squeezeWeight
      linarith
    · have he : 9 / 16 < expNegInvGlue (u - 1) := by
        have h₁ : expNegInvGlue (u - 1) = Real.exp (-(u - 1)⁻¹) :=
          ite_eq_right (by linarith : ¬u - 1 ≤ 0)
        have h₂ := Real.add_one_le_exp (-(u - 1)⁻¹)
        have h₃ : (u - 1)⁻¹ ≤ 1 / 15 := by
          rw [one_div]
          exact inv_anti₀ (by norm_num) (by linarith)
        rw [h₁]
        linarith
      have := mul_lt_mul_of_pos_right he (show (0 : ℝ) < u by linarith)
      unfold squeezeWeight
      linarith
  nlinarith [norm_nonneg (tubeSqueeze w)]

theorem two_le_norm_tubeSqueeze {w : E} (h : 3 ≤ ‖w‖) : 2 ≤ ‖tubeSqueeze w‖ := by
  have hw := squeezeWeight_pos (sq_nonneg ‖w‖)
  have h₁ : 4 ≤ ‖tubeSqueeze w‖ ^ 2 := by
    rw [norm_tubeSqueeze_sq, le_div_iff₀ hw]
    have hu : 9 ≤ ‖w‖ ^ 2 := by nlinarith
    have he : expNegInvGlue (‖w‖ ^ 2 - 1) ≤ 1 := by
      have e : expNegInvGlue (‖w‖ ^ 2 - 1) = Real.exp (-(‖w‖ ^ 2 - 1)⁻¹) :=
        ite_eq_right (by linarith : ¬‖w‖ ^ 2 - 1 ≤ 0)
      rw [e, Real.exp_le_one_iff, neg_nonpos]
      exact inv_nonneg.2 (by linarith)
    have := mul_le_mul_of_nonneg_right he (sq_nonneg ‖w‖)
    unfold squeezeWeight
    linarith
  nlinarith [norm_nonneg (tubeSqueeze w)]

theorem injective_tubeSqueeze : Injective (tubeSqueeze (E := E)) := by
  intro v w h
  have hn : ‖v‖ ^ 2 = ‖w‖ ^ 2 := by
    refine strictMonoOn_tubeSqueeze.injOn (sq_nonneg ‖v‖) (sq_nonneg ‖w‖) ?_
    rw [← norm_tubeSqueeze_sq, ← norm_tubeSqueeze_sq, h]
  unfold tubeSqueeze at h
  rw [hn] at h
  exact smul_right_injective E (inv_ne_zero
    (Real.sqrt_pos.2 (squeezeWeight_pos (sq_nonneg _))).ne') h

theorem contDiff_tubeSqueeze : ContDiff ℝ ∞ (tubeSqueeze (E := E)) := by
  have h : ContDiff ℝ ∞ fun w : E => squeezeWeight (‖w‖ ^ 2) :=
    contDiff_squeezeWeight.comp (contDiff_id.norm_sq ℝ)
  exact ((h.sqrt fun w => (squeezeWeight_pos (sq_nonneg _)).ne').inv fun w =>
    (Real.sqrt_pos.2 (squeezeWeight_pos (sq_nonneg _))).ne').smul contDiff_id

theorem injective_fderiv_tubeSqueeze (w : E) : Injective (fderiv ℝ (tubeSqueeze (E := E)) w) := by
  have hu0 : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
  set u := ‖w‖ ^ 2 with hu
  have hw := squeezeWeight_pos hu0
  have hs : 0 < Real.sqrt (squeezeWeight u) := Real.sqrt_pos.2 hw
  set D := (deriv expNegInvGlue (u - 1) * u + expNegInvGlue (u - 1)) / 9 with hD
  set δ := -(D / (2 * Real.sqrt (squeezeWeight u))) / Real.sqrt (squeezeWeight u) ^ 2 with hδ
  have df : HasDerivAt (fun x => (Real.sqrt (squeezeWeight x))⁻¹) δ u :=
    ((hasDerivAt_squeezeWeight u).sqrt hw.ne').inv hs.ne'
  have dn : HasFDerivAt (fun x : E => ‖x‖ ^ 2) (2 • innerSL ℝ w) w :=
    (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  have d := (HasDerivAt.comp_hasFDerivAt (f := fun x : E => ‖x‖ ^ 2) w df dn).smul
    (hasFDerivAt_id w)
  have e : fderiv ℝ (tubeSqueeze (E := E)) w = _ := d.fderiv
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [e] at hv
  change (Real.sqrt (squeezeWeight u))⁻¹ • v + (δ • (2 • innerSL ℝ w) v) • w = 0 at hv
  have h2 : (2 • innerSL ℝ w) v = 2 * inner ℝ w v := by
    change 2 • (innerSL ℝ w v) = _
    rw [innerSL_apply_apply, two_nsmul, two_mul]
  rw [h2, smul_eq_mul] at hv
  have h3 := congrArg (fun z => inner ℝ w z) hv
  simp only [inner_add_right, inner_smul_right, inner_zero_right,
    real_inner_self_eq_norm_sq, ← hu] at h3
  have hkey : (Real.sqrt (squeezeWeight u))⁻¹ + δ * (2 * u) =
      (squeezeWeight u - u * D) / Real.sqrt (squeezeWeight u) ^ 3 := by
    rw [hδ]
    have h := Real.sq_sqrt hw.le
    field_simp
    rw [h]
    ring
  have hpos : 0 < squeezeWeight u - u * D := by
    have h := deriv_expNegInvGlue_mul_le (u - 1)
    rw [sub_add_cancel] at h
    rw [hD]
    unfold squeezeWeight
    nlinarith
  have h4 : inner ℝ w v * ((Real.sqrt (squeezeWeight u))⁻¹ + δ * (2 * u)) = 0 := by
    linear_combination h3
  have h5 : inner ℝ w v = (0 : ℝ) := by
    refine (mul_eq_zero.1 h4).resolve_right ?_
    rw [hkey]
    exact (div_pos hpos (pow_pos hs 3)).ne'
  rw [h5, mul_zero, mul_zero, zero_smul, add_zero] at hv
  exact (smul_eq_zero.1 hv).resolve_left (inv_ne_zero hs.ne')

end Squeeze

end Novikov.WallSurgery.Odd
