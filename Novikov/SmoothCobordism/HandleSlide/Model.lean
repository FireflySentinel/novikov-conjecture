module

public import Novikov.SmoothCobordism.HandleSlide.Profile
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

noncomputable section

open Set Function Filter Topology Real
open scoped ContDiff RealInnerProductSpace

namespace Novikov.SmoothCobordism.HandleSlide

theorem deriv_eq_zero_of_eventually_const {g : ℝ → ℝ} {x c : ℝ} (h : ∀ᶠ y in 𝓝 x, g y = c) :
    deriv g x = 0 := by
  have h' : g =ᶠ[𝓝 x] fun _ => c := h
  rw [h'.deriv_eq, deriv_const]

theorem exists_abs_deriv_le {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {r : ℝ}
    (h : ∀ x, r < |x| → deriv g x = 0) : ∃ C : ℝ, 1 ≤ C ∧ ∀ x, |deriv g x| ≤ C := by
  have hc : Continuous (deriv g) := hg.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -|r|) (b := |r|)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 1, le_max_right _ _, fun x => ?_⟩
  rcases le_or_gt |x| |r| with hx | hx
  · exact (hC x (abs_le.1 hx)).trans (le_max_left _ _)
  · rw [h x ((le_abs_self r).trans_lt hx), abs_zero]
    exact le_trans zero_le_one (le_max_right _ _)

def ramp (L t : ℝ) : ℝ := smoothTransition (2 - t / L)

def plateau (x : ℝ) : ℝ := smoothTransition (2 - x ^ 2)

theorem contDiff_ramp (L : ℝ) : ContDiff ℝ ∞ (ramp L) :=
  smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const L))

theorem contDiff_plateau : ContDiff ℝ ∞ plateau :=
  smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

theorem ramp_of_le {L t : ℝ} (hL : 0 < L) (ht : t ≤ L) : ramp L t = 1 := by
  refine smoothTransition.one_of_one_le ?_
  have h : t / L ≤ 1 := (div_le_one hL).2 ht
  linarith

theorem ramp_of_ge {L t : ℝ} (hL : 0 < L) (ht : 2 * L ≤ t) : ramp L t = 0 := by
  refine smoothTransition.zero_of_nonpos ?_
  have h : 2 ≤ t / L := (le_div_iff₀ hL).2 ht
  linarith

theorem plateau_of_le {x : ℝ} (hx : |x| ≤ 1) : plateau x = 1 := by
  refine smoothTransition.one_of_one_le ?_
  have h : x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one x).2 hx
  linarith

theorem plateau_of_ge {x : ℝ} (hx : 2 ≤ |x|) : plateau x = 0 := by
  refine smoothTransition.zero_of_nonpos ?_
  have h : (2 : ℝ) ^ 2 ≤ |x| ^ 2 := pow_le_pow_left₀ (by norm_num) hx 2
  rw [sq_abs] at h
  linarith

theorem exists_abs_deriv_smoothTransition_le :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x, |deriv smoothTransition x| ≤ C := by
  refine exists_abs_deriv_le smoothTransition.contDiff (r := 1) fun x hx => ?_
  rcases lt_abs.1 hx with h | h
  · exact deriv_eq_zero_of_eventually_const (c := 1) <|
      (eventually_gt_nhds h).mono fun _ hy => smoothTransition.one_of_one_le hy.le
  · exact deriv_eq_zero_of_eventually_const (c := 0) <|
      (eventually_lt_nhds (show x < 0 by linarith)).mono
        fun _ hy => smoothTransition.zero_of_nonpos hy.le

theorem deriv_plateau_of_lt {x : ℝ} (hx : |x| < 1) : deriv plateau x = 0 :=
  deriv_eq_zero_of_eventually_const (c := 1) <|
    (continuous_abs.continuousAt.eventually (eventually_lt_nhds hx)).mono
      fun _ h => plateau_of_le h.le

theorem deriv_plateau_of_gt {x : ℝ} (hx : 2 < |x|) : deriv plateau x = 0 :=
  deriv_eq_zero_of_eventually_const (c := 0) <|
    (continuous_abs.continuousAt.eventually (eventually_gt_nhds hx)).mono
      fun _ h => plateau_of_ge h.le

theorem exists_abs_deriv_plateau_le : ∃ C : ℝ, 1 ≤ C ∧ ∀ x, |deriv plateau x| ≤ C :=
  exists_abs_deriv_le contDiff_plateau (r := 2) fun _ hx => deriv_plateau_of_gt hx

def shift (x : ℝ) : ℝ := profile x - x

theorem contDiff_shift : ContDiff ℝ ∞ shift := contDiff_profile.sub contDiff_id

theorem hasDerivAt_shift (x : ℝ) : HasDerivAt shift (profileSlope x - 1) x :=
  (hasDerivAt_profile x).sub (hasDerivAt_id x)

theorem shift_of_six_le {x : ℝ} (hx : 6 ≤ |x|) : shift x = 0 := by
  rw [shift, profile_of_six_le_abs hx, sub_self]

theorem abs_shift_le (x : ℝ) : |shift x| ≤ 12 := by
  rcases le_or_gt |x| 6 with hx | hx
  · have h₁ := abs_le.1 (abs_profile_le hx)
    have h₂ := abs_le.1 hx
    unfold shift
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [shift_of_six_le hx.le, abs_zero]
    norm_num

theorem exists_widths : ∃ L N : ℝ, 16 ≤ L ∧ 8 ≤ N ∧
    (∀ x t : ℝ, |shift x * deriv (ramp L) t| ≤ 1 / 2) ∧
    ∀ x t t' : ℝ, |t'| ≤ t → |deriv plateau (x / N) / N * (t' * ramp (2 * L) t)| ≤ 1 / 2 := by
  obtain ⟨C, hC, hCd⟩ := exists_abs_deriv_smoothTransition_le
  obtain ⟨D, hD, hDd⟩ := exists_abs_deriv_plateau_le
  set L : ℝ := max 16 (24 * C) with hL
  have hL16 : 16 ≤ L := le_max_left _ _
  have hL0 : 0 < L := by linarith
  set N : ℝ := max 8 (8 * L * D) with hN
  have hN8 : 8 ≤ N := le_max_left _ _
  have hN0 : 0 < N := by linarith
  refine ⟨L, N, hL16, hN8, fun x t => ?_, fun x t t' ht => ?_⟩
  · have h₁ : HasDerivAt (ramp L) (deriv smoothTransition (2 - t / L) * -(1 / L)) t :=
      HasDerivAt.comp (h₂ := smoothTransition) (h := fun t => 2 - t / L) t
        ((smoothTransition.contDiff.differentiable (n := 1) one_ne_zero) _).hasDerivAt
        (((hasDerivAt_id t).div_const L).const_sub 2)
    have h₂ : |deriv (ramp L) t| ≤ C / L := by
      rw [h₁.deriv, abs_mul, abs_neg, abs_of_pos (one_div_pos.2 hL0), mul_one_div]
      exact div_le_div_of_nonneg_right (hCd _) hL0.le
    rw [abs_mul]
    refine (mul_le_mul (abs_shift_le x) h₂ (abs_nonneg _) (by norm_num)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ hL0]
    have : 24 * C ≤ L := le_max_right _ _
    linarith
  · have ht0 : 0 ≤ t := (abs_nonneg _).trans ht
    have h₁ : |t' * ramp (2 * L) t| ≤ 4 * L := by
      rcases le_or_gt (4 * L) t with h | h
      · rw [ramp_of_ge (by linarith) (by linarith), mul_zero, abs_zero]
        linarith
      · rw [abs_mul]
        have h₂ : |ramp (2 * L) t| ≤ 1 := by
          rw [ramp, abs_of_nonneg (smoothTransition.nonneg _)]
          exact smoothTransition.le_one _
        exact (mul_le_mul (ht.trans h.le) h₂ (abs_nonneg _) (by linarith)).trans (mul_one _).le
    have h₂ : |deriv plateau (x / N) / N| ≤ D / N := by
      rw [abs_div, abs_of_pos hN0]
      exact div_le_div_of_nonneg_right (hDd _) hN0.le
    rw [abs_mul]
    refine (mul_le_mul h₂ h₁ (abs_nonneg _) (div_nonneg (by linarith) hN0.le)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hN0]
    have : 8 * L * D ≤ N := le_max_right _ _
    linarith

def widthL : ℝ := exists_widths.choose

def widthN : ℝ := exists_widths.choose_spec.choose

theorem sixteen_le_widthL : 16 ≤ widthL := exists_widths.choose_spec.choose_spec.1

theorem eight_le_widthN : 8 ≤ widthN := exists_widths.choose_spec.choose_spec.2.1

theorem abs_shift_mul_deriv_ramp (x t : ℝ) : |shift x * deriv (ramp widthL) t| ≤ 1 / 2 :=
  exists_widths.choose_spec.choose_spec.2.2.1 x t

theorem abs_deriv_plateau_mul (x t t' : ℝ) (h : |t'| ≤ t) :
    |deriv plateau (x / widthN) / widthN * (t' * ramp (2 * widthL) t)| ≤ 1 / 2 :=
  exists_widths.choose_spec.choose_spec.2.2.2 x t t' h

theorem widthL_pos : 0 < widthL := by linarith [sixteen_le_widthL]

theorem widthN_pos : 0 < widthN := by linarith [eight_le_widthN]

abbrev Model (a b : ℕ) := ℝ × (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))

variable {a b : ℕ}

def sqr (u : Model a b) : ℝ := ‖u.2.1‖ ^ 2 + ‖u.2.2‖ ^ 2

def diff (u : Model a b) : ℝ := ‖u.2.2‖ ^ 2 - ‖u.2.1‖ ^ 2

def gate (x : ℝ) : ℝ := plateau (x / widthN)

def value (u : Model a b) : ℝ :=
  u.1 + shift u.1 * ramp widthL (sqr u) + gate u.1 * diff u * ramp (2 * widthL) (sqr u)

def coeffA (u : Model a b) : ℝ :=
  1 + (profileSlope u.1 - 1) * ramp widthL (sqr u) +
    deriv plateau (u.1 / widthN) / widthN * diff u * ramp (2 * widthL) (sqr u)

def coeffC (u : Model a b) : ℝ :=
  shift u.1 * deriv (ramp widthL) (sqr u) +
    gate u.1 * diff u * deriv (ramp (2 * widthL)) (sqr u)

def coeffD (u : Model a b) : ℝ := gate u.1 * ramp (2 * widthL) (sqr u)

def coeffP (u : Model a b) : ℝ := coeffC u - coeffD u

def coeffQ (u : Model a b) : ℝ := coeffC u + coeffD u

theorem contDiff_sqr : ContDiff ℝ ∞ (sqr (a := a) (b := b)) :=
  ((contDiff_fst.comp contDiff_snd).norm_sq ℝ).add ((contDiff_snd.comp contDiff_snd).norm_sq ℝ)

theorem contDiff_diff : ContDiff ℝ ∞ (diff (a := a) (b := b)) :=
  ((contDiff_snd.comp contDiff_snd).norm_sq ℝ).sub ((contDiff_fst.comp contDiff_snd).norm_sq ℝ)

theorem contDiff_gate : ContDiff ℝ ∞ gate :=
  contDiff_plateau.comp (contDiff_id.div_const _)

theorem hasDerivAt_gate (x : ℝ) :
    HasDerivAt gate (deriv plateau (x / widthN) / widthN) x := by
  have h : HasDerivAt plateau (deriv plateau (x / widthN)) (x / widthN) :=
    ((contDiff_plateau.differentiable (by simp)) _).hasDerivAt
  have h' := h.comp x ((hasDerivAt_id x).div_const widthN)
  rw [mul_one_div] at h'
  exact h'

theorem contDiff_value : ContDiff ℝ ∞ (value (a := a) (b := b)) :=
  (contDiff_fst.add ((contDiff_shift.comp contDiff_fst).mul
    ((contDiff_ramp _).comp contDiff_sqr))).add
    (((contDiff_gate.comp contDiff_fst).mul contDiff_diff).mul
      ((contDiff_ramp _).comp contDiff_sqr))

def valueDeriv (u : Model a b) : Model a b →L[ℝ] ℝ :=
  coeffA u • ContinuousLinearMap.fst ℝ _ _ +
    (2 * coeffP u) • (innerSL ℝ u.2.1).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) +
    (2 * coeffQ u) • (innerSL ℝ u.2.2).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

theorem valueDeriv_apply (u v : Model a b) :
    valueDeriv u v =
      coeffA u * v.1 + 2 * coeffP u * ⟪u.2.1, v.2.1⟫ + 2 * coeffQ u * ⟪u.2.2, v.2.2⟫ :=
  rfl

theorem hasFDerivAt_value (u : Model a b) : HasFDerivAt value (valueDeriv u) u := by
  have hx : HasFDerivAt (fun v : Model a b => v.1) (ContinuousLinearMap.fst ℝ _ _) u :=
    hasFDerivAt_fst
  have hy : HasFDerivAt (fun v : Model a b => v.2.1)
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) u :=
    (hasFDerivAt_snd (p := u)).fst
  have hz : HasFDerivAt (fun v : Model a b => v.2.2)
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) u :=
    (hasFDerivAt_snd (p := u)).snd
  have hsq := hy.norm_sq.add hz.norm_sq
  have hdf := hz.norm_sq.sub hy.norm_sq
  have hr : ∀ L : ℝ, HasDerivAt (ramp L) (deriv (ramp L) (sqr u)) (sqr u) := fun L =>
    (((contDiff_ramp L).differentiable (by simp)) _).hasDerivAt
  have hsx := (hasDerivAt_shift u.1).comp_hasFDerivAt u hx
  have hgx := (hasDerivAt_gate u.1).comp_hasFDerivAt u hx
  have h₁ := (hr widthL).comp_hasFDerivAt u hsq
  have h₂ := (hr (2 * widthL)).comp_hasFDerivAt u hsq
  have h := (hx.add (hsx.mul h₁)).add ((hgx.mul hdf).mul h₂)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [valueDeriv_apply, coeffA, coeffP, coeffQ, coeffC, coeffD, sqr, diff, gate,
    comp_apply, Pi.sub_apply, Pi.mul_apply, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  ring

def gradient (u : Model a b) : Model a b :=
  (coeffA u, ((2 * coeffP u) • u.2.1, (2 * coeffQ u) • u.2.2))

theorem valueDeriv_gradient (u : Model a b) :
    valueDeriv u (gradient u) =
      coeffA u ^ 2 + 4 * coeffP u ^ 2 * ‖u.2.1‖ ^ 2 + 4 * coeffQ u ^ 2 * ‖u.2.2‖ ^ 2 := by
  simp only [valueDeriv_apply, gradient, real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

theorem contDiff_coeffA : ContDiff ℝ ∞ (coeffA (a := a) (b := b)) :=
  (contDiff_const.add (((contDiff_profileSlope.comp contDiff_fst).sub contDiff_const).mul
    ((contDiff_ramp _).comp contDiff_sqr))).add
    (((((contDiff_infty_iff_deriv.1 contDiff_plateau).2.comp
      (contDiff_fst.div_const _)).div_const _).mul contDiff_diff).mul
      ((contDiff_ramp _).comp contDiff_sqr))

theorem contDiff_coeffC : ContDiff ℝ ∞ (coeffC (a := a) (b := b)) :=
  ((contDiff_shift.comp contDiff_fst).mul
    ((contDiff_infty_iff_deriv.1 (contDiff_ramp _)).2.comp contDiff_sqr)).add
    (((contDiff_gate.comp contDiff_fst).mul contDiff_diff).mul
      ((contDiff_infty_iff_deriv.1 (contDiff_ramp _)).2.comp contDiff_sqr))

theorem contDiff_coeffD : ContDiff ℝ ∞ (coeffD (a := a) (b := b)) :=
  (contDiff_gate.comp contDiff_fst).mul ((contDiff_ramp _).comp contDiff_sqr)

theorem contDiff_gradient : ContDiff ℝ ∞ (gradient (a := a) (b := b)) :=
  contDiff_coeffA.prodMk
    (((contDiff_const.mul (contDiff_coeffC.sub contDiff_coeffD)).smul
      (contDiff_fst.comp contDiff_snd)).prodMk
      ((contDiff_const.mul (contDiff_coeffC.add contDiff_coeffD)).smul
        (contDiff_snd.comp contDiff_snd)))

theorem sqr_nonneg' (u : Model a b) : 0 ≤ sqr u := by
  unfold sqr
  positivity

theorem abs_diff_le (u : Model a b) : |diff u| ≤ sqr u := by
  unfold diff sqr
  exact abs_le.2 ⟨by linarith [sq_nonneg ‖u.2.2‖], by linarith [sq_nonneg ‖u.2.1‖]⟩

theorem gate_of_le {x : ℝ} (hx : |x| ≤ widthN) : gate x = 1 := by
  refine plateau_of_le ?_
  rw [abs_div, abs_of_pos widthN_pos]
  exact (div_le_one widthN_pos).2 hx

theorem gate_of_ge {x : ℝ} (hx : 2 * widthN ≤ |x|) : gate x = 0 := by
  refine plateau_of_ge ?_
  rw [abs_div, abs_of_pos widthN_pos]
  exact (le_div_iff₀ widthN_pos).2 hx

theorem deriv_ramp_of_lt {L t : ℝ} (hL : 0 < L) (ht : t < L) : deriv (ramp L) t = 0 :=
  deriv_eq_zero_of_eventually_const (c := 1) <|
    (eventually_lt_nhds ht).mono fun _ h => ramp_of_le hL h.le

theorem deriv_ramp_of_gt {L t : ℝ} (hL : 0 < L) (ht : 2 * L < t) : deriv (ramp L) t = 0 :=
  deriv_eq_zero_of_eventually_const (c := 0) <|
    (eventually_gt_nhds ht).mono fun _ h => ramp_of_ge hL h.le

theorem coeffs_of_small {u : Model a b} (hx : |u.1| < widthN) (ht : sqr u < widthL) :
    coeffA u = profileSlope u.1 ∧ coeffP u = -1 ∧ coeffQ u = 1 := by
  have hL := widthL_pos
  have h₁ : ramp widthL (sqr u) = 1 := ramp_of_le hL ht.le
  have h₂ : ramp (2 * widthL) (sqr u) = 1 := ramp_of_le (by linarith) (by linarith)
  have h₃ : deriv (ramp widthL) (sqr u) = 0 := deriv_ramp_of_lt hL ht
  have h₄ : deriv (ramp (2 * widthL)) (sqr u) = 0 := deriv_ramp_of_lt (by linarith) (by linarith)
  have h₅ : deriv plateau (u.1 / widthN) = 0 := by
    refine deriv_plateau_of_lt ?_
    rw [abs_div, abs_of_pos widthN_pos]
    exact (div_lt_one widthN_pos).2 hx
  have h₆ : gate u.1 = 1 := gate_of_le hx.le
  refine ⟨?_, ?_, ?_⟩
  · rw [coeffA, h₁, h₅, zero_div, zero_mul, zero_mul, add_zero, mul_one, add_sub_cancel]
  · rw [coeffP, coeffC, coeffD, h₂, h₃, h₄, h₆]
    ring
  · rw [coeffQ, coeffC, coeffD, h₂, h₃, h₄, h₆]
    ring

def pointLeft : Model a b := (-(π / 2), 0)

def pointRight : Model a b := (π / 2, 0)

theorem sqr_mk_zero (x : ℝ) : sqr ((x, 0) : Model a b) = 0 := by simp [sqr]

theorem coeffs_at_zero {x : ℝ} (hx : |x| < widthN) :
    coeffA ((x, 0) : Model a b) = profileSlope x :=
  (coeffs_of_small (u := ((x, 0) : Model a b)) hx (by
    rw [sqr_mk_zero]
    exact widthL_pos)).1

theorem valueDeriv_eq_zero_iff (u : Model a b) :
    valueDeriv u = 0 ↔ u = pointLeft ∨ u = pointRight := by
  have hpi : π / 2 < widthN := by linarith [pi_lt_d2, eight_le_widthN]
  have habs : |π / 2| = π / 2 := abs_of_pos (by positivity)
  constructor
  · intro h
    have h0 : coeffA u ^ 2 + 4 * coeffP u ^ 2 * ‖u.2.1‖ ^ 2 + 4 * coeffQ u ^ 2 * ‖u.2.2‖ ^ 2
        = 0 := by
      rw [← valueDeriv_gradient, h]
      rfl
    have n₁ : 0 ≤ 4 * coeffP u ^ 2 * ‖u.2.1‖ ^ 2 := by positivity
    have n₂ : 0 ≤ 4 * coeffQ u ^ 2 * ‖u.2.2‖ ^ 2 := by positivity
    have n₃ := sq_nonneg (coeffA u)
    have hA : coeffA u = 0 := by
      refine pow_eq_zero_iff two_ne_zero |>.1 ?_
      linarith
    have hP : coeffP u * ‖u.2.1‖ = 0 := by
      refine pow_eq_zero_iff two_ne_zero |>.1 ?_
      rw [mul_pow]
      linarith
    have hQ : coeffQ u * ‖u.2.2‖ = 0 := by
      refine pow_eq_zero_iff two_ne_zero |>.1 ?_
      rw [mul_pow]
      linarith
    have hne : (profileSlope u.1 - 1) * ramp widthL (sqr u) ≠ 0 := by
      intro h₀
      have h₁ := abs_deriv_plateau_mul u.1 (sqr u) (diff u) (abs_diff_le u)
      rw [coeffA, h₀, add_zero, mul_assoc] at hA
      have h₂ := (abs_le.1 h₁).1
      linarith
    have hx : |u.1| < 6 := by
      by_contra hc
      exact left_ne_zero_of_mul hne (by
        rw [profileSlope_of_six_le (not_lt.1 hc), sub_self])
    have ht : sqr u < 2 * widthL := by
      by_contra hc
      exact right_ne_zero_of_mul hne (ramp_of_ge widthL_pos (not_lt.1 hc))
    have hxN : |u.1| < widthN := by linarith [eight_le_widthN]
    have hL := widthL_pos
    have h₂ : ramp (2 * widthL) (sqr u) = 1 := ramp_of_le (by linarith) ht.le
    have h₄ : deriv (ramp (2 * widthL)) (sqr u) = 0 := deriv_ramp_of_lt (by linarith) ht
    have h₆ : gate u.1 = 1 := gate_of_le hxN.le
    have hb := abs_le.1 (abs_shift_mul_deriv_ramp u.1 (sqr u))
    have hP' : coeffP u = shift u.1 * deriv (ramp widthL) (sqr u) - 1 := by
      rw [coeffP, coeffC, coeffD, h₂, h₄, h₆]
      ring
    have hQ' : coeffQ u = shift u.1 * deriv (ramp widthL) (sqr u) + 1 := by
      rw [coeffQ, coeffC, coeffD, h₂, h₄, h₆]
      ring
    have hy : u.2.1 = 0 := norm_eq_zero.1 <|
      (mul_eq_zero.1 hP).resolve_left (by rw [hP']; intro; linarith)
    have hz : u.2.2 = 0 := norm_eq_zero.1 <|
      (mul_eq_zero.1 hQ).resolve_left (by rw [hQ']; intro; linarith)
    have hu : u = (u.1, 0) := Prod.ext rfl (Prod.ext hy hz)
    have hw : profileSlope u.1 = 0 := by
      rw [← coeffs_at_zero (a := a) (b := b) hxN, ← hu, hA]
    rcases (profileSlope_eq_zero_iff _).1 hw with h' | h'
    · exact Or.inr (by rw [hu, h']; rfl)
    · exact Or.inl (by rw [hu, h']; rfl)
  · have key : ∀ x : ℝ, x = π / 2 ∨ x = -(π / 2) → valueDeriv ((x, 0) : Model a b) = 0 := by
      intro x hx
      have hxN : |x| < widthN := by
        rcases hx with rfl | rfl
        · rwa [habs]
        · rwa [abs_neg, habs]
      have hA : coeffA ((x, 0) : Model a b) = 0 := by
        rw [coeffs_at_zero hxN]
        exact (profileSlope_eq_zero_iff x).2 hx
      refine ContinuousLinearMap.ext fun v => ?_
      simp [valueDeriv_apply, hA]
    rintro (rfl | rfl)
    · exact key _ (Or.inr rfl)
    · exact key _ (Or.inl rfl)

def cut (u : Model a b) : ℝ := innerBump u.1 * ramp 4 (sqr u)

def linear (u : Model a b) : Model a b := (speed u.1, (-u.2.1, u.2.2))

def field (u : Model a b) : Model a b := cut u • linear u + (1 - cut u) • gradient u

theorem contDiff_cut : ContDiff ℝ ∞ (cut (a := a) (b := b)) :=
  (innerBump.contDiff.comp contDiff_fst).mul ((contDiff_ramp _).comp contDiff_sqr)

theorem contDiff_field : ContDiff ℝ ∞ (field (a := a) (b := b)) := by
  refine ContDiff.add (contDiff_iff_contDiffAt.2 fun u => ?_)
    ((contDiff_const.sub contDiff_cut).smul contDiff_gradient)
  rcases lt_or_ge |u.1| (9 / 2) with h | h
  · exact contDiff_cut.contDiffAt.smul
      (((contDiffAt_speed h).comp u contDiffAt_fst).prodMk
        ((contDiff_fst.comp contDiff_snd).neg.prodMk
          (contDiff_snd.comp contDiff_snd)).contDiffAt)
  · refine (contDiffAt_const (c := (0 : Model a b))).congr_of_eventuallyEq ?_
    have h' : ∀ᶠ v : Model a b in 𝓝 u, 4 < |v.1| :=
      (continuous_abs.comp continuous_fst).continuousAt.eventually
        (eventually_gt_nhds (lt_of_lt_of_le (by norm_num) h))
    filter_upwards [h'] with v hv
    rw [cut, innerBump_eq_zero hv.le, zero_mul, zero_smul]

theorem cut_nonneg (u : Model a b) : 0 ≤ cut u :=
  mul_nonneg innerBump.nonneg (smoothTransition.nonneg _)

theorem cut_le_one (u : Model a b) : cut u ≤ 1 :=
  (mul_le_mul innerBump.le_one (smoothTransition.le_one _) (smoothTransition.nonneg _)
    zero_le_one).trans (mul_one 1).le

theorem cut_of_core {u : Model a b} (hx : |u.1| ≤ 7 / 2) (ht : sqr u ≤ 4) : cut u = 1 := by
  rw [cut, innerBump_eq_one hx, ramp_of_le (by norm_num) ht, one_mul]

theorem field_of_core {u : Model a b} (hx : |u.1| ≤ 7 / 2) (ht : sqr u ≤ 4) :
    field u = linear u := by
  rw [field, cut_of_core hx ht, one_smul, sub_self, zero_smul, add_zero]

theorem value_of_core {u : Model a b} (hx : |u.1| ≤ 7 / 2) (ht : sqr u ≤ 4) :
    value u = profile u.1 + diff u := by
  have hL := widthL_pos
  have h16 := sixteen_le_widthL
  rw [value, ramp_of_le hL (by linarith), ramp_of_le (by linarith) (by linarith),
    gate_of_le (by linarith [eight_le_widthN]), shift]
  ring

theorem valueDeriv_field_pos {u : Model a b} (hu : valueDeriv u ≠ 0) :
    0 < valueDeriv u (field u) := by
  have hgrad : 0 < valueDeriv u (gradient u) := by
    rw [valueDeriv_gradient]
    have n₁ : 0 ≤ 4 * coeffP u ^ 2 * ‖u.2.1‖ ^ 2 := by positivity
    have n₂ : 0 ≤ 4 * coeffQ u ^ 2 * ‖u.2.2‖ ^ 2 := by positivity
    have n₃ := sq_nonneg (coeffA u)
    refine lt_of_le_of_ne (by linarith) fun h => hu ?_
    have hA : coeffA u = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have hP : (coeffP u * ‖u.2.1‖) ^ 2 = 0 := by rw [mul_pow]; linarith
    have hQ : (coeffQ u * ‖u.2.2‖) ^ 2 = 0 := by rw [mul_pow]; linarith
    have h₁ : ∀ (c : ℝ) {m : ℕ} (w v : EuclideanSpace ℝ (Fin m)), (c * ‖w‖) ^ 2 = 0 →
        2 * c * ⟪w, v⟫ = 0 := by
      intro c m w v h₀
      rcases mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h₀) with h' | h'
      · rw [h', mul_zero, zero_mul]
      · rw [norm_eq_zero.1 h', inner_zero_left, mul_zero]
    refine ContinuousLinearMap.ext fun v => ?_
    rw [valueDeriv_apply, hA, h₁ _ _ _ hP, h₁ _ _ _ hQ, zero_mul, add_zero, add_zero]
    rfl
  have hsplit : valueDeriv u (field u) =
      cut u * valueDeriv u (linear u) + (1 - cut u) * valueDeriv u (gradient u) := by
    rw [field, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hsplit]
  rcases (cut_nonneg u).eq_or_lt with h | h
  · rw [← h]
    simpa using hgrad
  have hx : |u.1| < 4 := by
    by_contra hc
    exact h.ne' (by rw [cut, innerBump_eq_zero (not_lt.1 hc), zero_mul])
  have ht : sqr u < 8 := by
    by_contra hc
    exact h.ne' (by rw [cut, ramp_of_ge (by norm_num) (by linarith), mul_zero])
  obtain ⟨hA, hP, hQ⟩ := coeffs_of_small (u := u) (by linarith [eight_le_widthN])
    (by linarith [sixteen_le_widthL])
  have hlin : valueDeriv u (linear u) = profileSlope u.1 * speed u.1 + 2 * sqr u := by
    simp only [valueDeriv_apply, linear, hA, hP, hQ, inner_neg_right,
      real_inner_self_eq_norm_sq, sqr]
    ring
  have h₁ : 0 ≤ profileSlope u.1 * speed u.1 :=
    profileSlope_mul_speed_nonneg (by linarith)
  have hpos : 0 < valueDeriv u (linear u) := by
    rw [hlin]
    rcases (sqr_nonneg' u).eq_or_lt with h₀ | h₀
    swap
    · linarith
    have hy : u.2.1 = 0 := by
      refine norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
      have := sq_nonneg ‖u.2.2‖
      have := sq_nonneg ‖u.2.1‖
      unfold sqr at h₀
      linarith
    have hz : u.2.2 = 0 := by
      refine norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
      have := sq_nonneg ‖u.2.2‖
      have := sq_nonneg ‖u.2.1‖
      unfold sqr at h₀
      linarith
    have hux : u = (u.1, 0) := Prod.ext rfl (Prod.ext hy hz)
    have hne : |u.1| ≠ π / 2 := by
      intro hc
      refine hu ((valueDeriv_eq_zero_iff u).2 ?_)
      rcases (abs_eq (by positivity : (0 : ℝ) ≤ π / 2)).1 hc with h' | h'
      · exact Or.inr (by rw [hux, h']; rfl)
      · exact Or.inl (by rw [hux, h']; rfl)
    rcases lt_or_gt_of_ne hne with h' | h'
    · have := mul_pos_of_neg_of_neg (profileSlope_neg_of_abs_lt h') (speed_neg_of_abs_lt h')
      linarith
    · have := mul_pos (profileSlope_pos h') (speed_pos_of_lt h' (by linarith))
      linarith
  have h₂ := mul_pos h hpos
  have h₃ : 0 ≤ (1 - cut u) * valueDeriv u (gradient u) :=
    mul_nonneg (sub_nonneg.2 (cut_le_one u)) hgrad.le
  linarith

def support (a b : ℕ) : Set (Model a b) := {u | |u.1| ≤ 2 * widthN ∧ sqr u ≤ 4 * widthL}

theorem value_and_field_of_notMem_support {u : Model a b} (hu : u ∉ support a b) :
    value u = u.1 ∧ field u = (1, 0) := by
  have hL := widthL_pos
  have hL16 := sixteen_le_widthL
  have hN := eight_le_widthN
  have key : (6 < |u.1| ∧ gate u.1 = 0 ∧ deriv plateau (u.1 / widthN) / widthN *
        diff u * ramp (2 * widthL) (sqr u) = 0 ∧ cut u = 0) ∨ 4 * widthL < sqr u := by
    by_cases h : |u.1| ≤ 2 * widthN
    · exact Or.inr (not_le.1 fun hc => hu ⟨h, hc⟩)
    · have h' : 2 * widthN < |u.1| := not_le.1 h
      refine Or.inl ⟨by linarith, gate_of_ge h'.le, ?_, ?_⟩
      · have : deriv plateau (u.1 / widthN) = 0 := by
          refine deriv_plateau_of_gt ?_
          rw [abs_div, abs_of_pos widthN_pos]
          exact (lt_div_iff₀ widthN_pos).2 h'
        rw [this, zero_div, zero_mul, zero_mul]
      · rw [cut, innerBump_eq_zero (by linarith), zero_mul]
  have hfacts : shift u.1 * ramp widthL (sqr u) = 0 ∧
      gate u.1 * diff u * ramp (2 * widthL) (sqr u) = 0 ∧ coeffA u = 1 ∧ coeffC u = 0 ∧
      coeffD u = 0 ∧ cut u = 0 := by
    rcases key with ⟨hx, hg, hd, hc⟩ | ht
    · have h₁ : shift u.1 = 0 := shift_of_six_le hx.le
      have h₂ : profileSlope u.1 = 1 := profileSlope_of_six_le hx.le
      refine ⟨by rw [h₁, zero_mul], by rw [hg, zero_mul, zero_mul], ?_, ?_, ?_, hc⟩
      · rw [coeffA, hd, h₂, sub_self, zero_mul, add_zero, add_zero]
      · rw [coeffC, h₁, hg]
        ring
      · rw [coeffD, hg, zero_mul]
    · have h₁ : ramp widthL (sqr u) = 0 := ramp_of_ge hL (by linarith)
      have h₂ : ramp (2 * widthL) (sqr u) = 0 := ramp_of_ge (by linarith) (by linarith)
      have h₃ : deriv (ramp widthL) (sqr u) = 0 := deriv_ramp_of_gt hL (by linarith)
      have h₄ : deriv (ramp (2 * widthL)) (sqr u) = 0 :=
        deriv_ramp_of_gt (by linarith) (by linarith)
      refine ⟨by rw [h₁, mul_zero], by rw [h₂, mul_zero], ?_, ?_, ?_, ?_⟩
      · rw [coeffA, h₁, h₂, mul_zero, mul_zero, add_zero, add_zero]
      · rw [coeffC, h₃, h₄, mul_zero, mul_zero, add_zero]
      · rw [coeffD, h₂, mul_zero]
      · rw [cut, ramp_of_ge (by norm_num) (by linarith), mul_zero]
  obtain ⟨h₁, h₂, hA, hC, hD, hc⟩ := hfacts
  constructor
  · rw [value, h₁, h₂, add_zero, add_zero]
  · have hP : coeffP u = 0 := by rw [coeffP, hC, hD, sub_zero]
    have hQ : coeffQ u = 0 := by rw [coeffQ, hC, hD, add_zero]
    rw [field, hc, zero_smul, sub_zero, one_smul, zero_add, gradient, hA, hP, hQ, mul_zero,
      zero_smul, zero_smul]
    rfl

theorem isCompact_support : IsCompact (support a b) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le (continuous_abs.comp continuous_fst) continuous_const).inter
      (isClosed_le contDiff_sqr.continuous continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : Model a b))
      (r := max (2 * widthN) (√(4 * widthL)))).subset fun u hu => ?_
    have h₁ : ‖u.2.1‖ ^ 2 ≤ 4 * widthL :=
      le_trans (le_add_of_nonneg_right (sq_nonneg _)) hu.2
    have h₂ : ‖u.2.2‖ ^ 2 ≤ 4 * widthL :=
      le_trans (le_add_of_nonneg_left (sq_nonneg _)) hu.2
    rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs]
    exact max_le (hu.1.trans (le_max_left _ _))
      (max_le ((le_sqrt_of_sq_le h₁).trans (le_max_right _ _))
        ((le_sqrt_of_sq_le h₂).trans (le_max_right _ _)))

end Novikov.SmoothCobordism.HandleSlide
