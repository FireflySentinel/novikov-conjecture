module

public import Novikov.SmoothCobordism.HandleSlide.Model
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Real
open scoped ContDiff RealInnerProductSpace

namespace Novikov.SmoothCobordism.HandleSlide

def drift (x : ℝ) : ℝ := innerBump x * speed x

theorem contDiff_drift : ContDiff ℝ ∞ drift := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  rcases lt_or_ge |x| (9 / 2) with h | h
  · exact innerBump.contDiff.contDiffAt.mul (contDiffAt_speed h)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_abs.continuousAt.eventually
      (eventually_gt_nhds (lt_of_lt_of_le (by norm_num : (4 : ℝ) < 9 / 2) h))] with y hy
    rw [drift, innerBump_eq_zero hy.le, zero_mul]

theorem hasCompactSupport_drift : HasCompactSupport drift :=
  innerBump.hasCompactSupport.mul_right

theorem drift_eq_speed {x : ℝ} (hx : |x| ≤ 7 / 2) : drift x = speed x := by
  rw [drift, innerBump_eq_one hx, one_mul]

theorem drift_zeros : drift (-(π / 2)) = 0 ∧ drift (π / 2) = 0 := by
  have h : |π / 2| = π / 2 := abs_of_pos (by positivity)
  have hw : ∀ y : ℝ, |y| = π / 2 → drift y = 0 := by
    intro y hy
    have hy' : |y| ≤ 7 / 2 := by linarith [pi_lt_d2]
    have h₀ : speed y = 0 := by
      have h₃ := pi_pos
      rcases (abs_eq (by positivity : (0 : ℝ) ≤ π / 2)).1 hy with rfl | rfl
      · rw [speed_of_ge (by linarith [pi_gt_three]), rightSpeed, sub_self, zero_div, tan_zero,
          mul_zero]
      · rw [speed_of_le (by linarith [pi_gt_three]), leftSpeed, neg_add_cancel, zero_div,
          tan_zero, mul_zero, neg_zero]
    rw [drift_eq_speed hy', h₀]
  exact ⟨hw _ (by rw [abs_neg, h]), hw _ h⟩

theorem drift_of_four_le {x : ℝ} (hx : 4 ≤ |x|) : drift x = 0 := by
  rw [drift, innerBump_eq_zero hx, zero_mul]

theorem drift_neg_of_abs_lt {x : ℝ} (hx : |x| < π / 2) : drift x < 0 := by
  rw [drift_eq_speed (by linarith [pi_lt_d2])]
  exact speed_neg_of_abs_lt hx

theorem drift_pos_of_lt {x : ℝ} (h₁ : π / 2 < |x|) (h₂ : |x| < 4) : 0 < drift x := by
  refine mul_pos (innerBump.pos_of_mem_ball ?_) (speed_pos_of_lt h₁ (by linarith))
  simpa [innerBump] using h₂

theorem profile_neg_of_mem_Ioc {x : ℝ} (h₁ : 0 < x) (h₂ : x ≤ 7 / 2) (h₃ : x < π) :
    profile x < 0 := by
  rw [profile_of_abs_le (by rwa [abs_of_pos h₁]), neg_lt_zero]
  exact sin_pos_of_pos_of_lt_pi h₁ h₃

theorem profile_neg_of_lt_neg_pi {x : ℝ} (h : x < -π) : profile x < 0 := by
  have h₃ := pi_gt_three
  have h₄ := pi_lt_d2
  have key : ∀ y : ℝ, -(7 / 2) ≤ y → y < -π → profile y < 0 := by
    intro y hy hy'
    have e : |y| = -y := abs_of_neg (by linarith)
    rw [profile_of_abs_le (by rw [e]; linarith), ← sin_neg]
    have h₅ : sin (-y) = -sin (-y - π) := by rw [sin_sub_pi, neg_neg]
    rw [h₅, neg_lt_zero]
    exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rcases le_or_gt (-(7 / 2)) x with hx | hx
  · exact key x hx h
  have hmono : MonotoneOn profile (Iic (-(7 / 2))) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic _) contDiff_profile.continuous.continuousOn
      (fun t _ => (hasDerivAt_profile t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Iic, mem_Iio] at ht
    rw [deriv_profile]
    refine (profileSlope_pos ?_).le
    rw [abs_of_neg (by linarith)]
    linarith
  exact (hmono hx.le self_mem_Iic hx.le).trans_lt (key _ le_rfl (by linarith))

theorem mem_Icc_of_profile_nonneg {x : ℝ} (h₂ : x ≤ π / 2) (h : 0 ≤ profile x) :
    x ∈ Icc (-π) 0 := by
  have h₃ := pi_gt_three
  have h₄ := pi_lt_d2
  constructor
  · by_contra hc
    exact (profile_neg_of_lt_neg_pi (not_le.1 hc)).not_ge h
  · by_contra hc
    exact (profile_neg_of_mem_Ioc (not_le.1 hc) (by linarith) (by linarith)).not_ge h

theorem profile_le_one_of_mem {x : ℝ} (h : x ∈ Icc (-π) 0) : profile x ≤ 1 := by
  have h₄ := pi_lt_d2
  rw [profile_of_abs_le (by rw [abs_of_nonpos h.2]; linarith [h.1]), ← sin_neg]
  exact sin_le_one _

variable {n a b : ℕ}

def tail (u : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => u i.succ

def cons (t : ℝ) (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.cons t v)

theorem cons_zero (t : ℝ) (v : EuclideanSpace ℝ (Fin n)) : cons t v 0 = t := rfl

theorem tail_cons (t : ℝ) (v : EuclideanSpace ℝ (Fin n)) : tail (cons t v) = v := rfl

theorem cons_tail (u : EuclideanSpace ℝ (Fin (n + 1))) : cons (u 0) (tail u) = u := by
  ext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem norm_sq_cons (t : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖cons t v‖ ^ 2 = t ^ 2 + ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [cons]

theorem norm_sq_split (u : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖u‖ ^ 2 = u 0 ^ 2 + ‖tail u‖ ^ 2 := by
  rw [← norm_sq_cons, cons_tail]

theorem abs_head_le (u : EuclideanSpace ℝ (Fin (n + 1))) : |u 0| ≤ ‖u‖ := by
  have h := PiLp.norm_apply_le u 0
  rwa [Real.norm_eq_abs] at h

theorem contDiff_tail : ContDiff ℝ ∞ (tail (n := n)) :=
  (PiLp.contDiff_toLp).comp (contDiff_pi.2 fun i => (contDiff_piLp_apply 2 (i := i.succ)))

theorem contDiff_cons : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin n) => cons p.1 p.2 := by
  refine (PiLp.contDiff_toLp).comp (contDiff_pi.2 fun i => ?_)
  refine Fin.cases ?_ (fun j => ?_) i
  · exact contDiff_fst
  · exact (contDiff_piLp_apply 2 (i := j)).comp contDiff_snd

def rightCoord (x : ℝ) : ℝ := -leftCoord (-x)

def rightInv (u : ℝ) : ℝ := -leftInv (-u)

theorem contDiff_rightCoord : ContDiff ℝ ∞ rightCoord :=
  (contDiff_leftCoord.comp contDiff_neg).neg

theorem contDiffAt_rightInv {u : ℝ} (hu : |u| < 7 / 5) : ContDiffAt ℝ ∞ rightInv u :=
  ((contDiffAt_leftInv (by rwa [abs_neg])).comp u contDiff_neg.contDiffAt).neg

theorem rightCoord_rightInv {u : ℝ} (hu : |u| ≤ 7 / 5) : rightCoord (rightInv u) = u := by
  rw [rightCoord, rightInv, neg_neg, leftCoord_leftInv (by rwa [abs_neg]), neg_neg]

theorem rightInv_rightCoord {x : ℝ} (h₁ : -(π / 2) ≤ x) (h₂ : x ≤ 3 * π / 2) :
    rightInv (rightCoord x) = x := by
  rw [rightInv, rightCoord, neg_neg, leftInv_leftCoord (by linarith) (by linarith), neg_neg]

theorem abs_leftInv_add_le {u s c : ℝ} (hu : |u| ≤ s) (hc : 0 < c) (hc1 : c ≤ 1)
    (hs : s ≤ √2 * (c - c ^ 3 / 4)) : |leftInv u + π / 2| ≤ 2 * c := by
  have h2 : 0 < √2 := sqrt_pos.2 two_pos
  have hπ := pi_gt_three
  have hsin : c - c ^ 3 / 4 < sin c := by
    refine lt_of_le_of_lt ?_ (sin_gt_sub_cube hc)
    have := pow_pos hc 3
    linarith
  have hv : |u / √2| ≤ sin c := by
    rw [abs_div, abs_of_pos h2, div_le_iff₀ h2, mul_comm]
    exact (hu.trans hs).trans (mul_le_mul_of_nonneg_left hsin.le h2.le)
  obtain ⟨h₁, h₂⟩ := abs_le.1 hv
  have h₃ : arcsin (sin c) = c := arcsin_sin (by linarith) (by linarith)
  have h₄ : arcsin (u / √2) ≤ c := h₃ ▸ monotone_arcsin h₂
  have h₅ : -c ≤ arcsin (u / √2) := by
    have h₆ := monotone_arcsin h₁
    rwa [arcsin_neg, h₃] at h₆
  have e : leftInv u + π / 2 = 2 * arcsin (u / √2) := by
    unfold leftInv
    ring
  rw [e, abs_le]
  exact ⟨by linarith, by linarith⟩

theorem leftInv_mem_small {u : ℝ} (hu : |u| ≤ 1 / 4) : leftInv u ∈ Icc (-(13 / 5)) (-(1 / 2)) := by
  have h := abs_leftInv_add_le (c := 1 / 2) hu (by norm_num) (by norm_num)
    (by nlinarith [sqrt_two_gt])
  have h₁ := abs_le.1 h
  have h₂ := pi_gt_d2
  have h₃ := pi_lt_d2
  exact ⟨by linarith [h₁.1], by linarith [h₁.2]⟩

theorem leftInv_mem_tube {u : ℝ} (hu : |u| ≤ 101 / 100) : leftInv u ∈ Icc (-(7 / 2)) (1 / 2) := by
  have h := abs_leftInv_add_le (c := 9 / 10) hu (by norm_num) (by norm_num)
    (by nlinarith [sqrt_two_gt, sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sqrt_nonneg (2 : ℝ),
      show (707 : ℝ) / 500 < √2 by rw [lt_sqrt (by norm_num)]; norm_num])
  have h₁ := abs_le.1 h
  have h₂ := pi_gt_d2
  have h₃ := pi_lt_d2
  exact ⟨by linarith [h₁.1], by linarith [h₁.2]⟩

theorem leftInv_mem_unit {u : ℝ} (hu : |u| ≤ 1) : leftInv u ∈ Icc (-π) 0 := by
  have h2 : 0 < √2 := sqrt_pos.2 two_pos
  have hπ := pi_pos
  have hs : sin (π / 4) = 1 / √2 := by
    rw [sin_pi_div_four, div_eq_div_iff two_ne_zero h2.ne', one_mul,
      mul_self_sqrt two_pos.le]
  have hv : |u / √2| ≤ sin (π / 4) := by
    rw [hs, abs_div, abs_of_pos h2]
    exact div_le_div_of_nonneg_right hu h2.le
  obtain ⟨h₁, h₂⟩ := abs_le.1 hv
  have h₃ : arcsin (sin (π / 4)) = π / 4 := arcsin_sin (by linarith) (by linarith)
  have h₄ : arcsin (u / √2) ≤ π / 4 := h₃ ▸ monotone_arcsin h₂
  have h₅ : -(π / 4) ≤ arcsin (u / √2) := by
    have h₆ := monotone_arcsin h₁
    rwa [arcsin_neg, h₃] at h₆
  unfold leftInv
  exact ⟨by linarith, by linarith⟩

theorem leftInv_zero : leftInv 0 = -(π / 2) := by simp [leftInv]

theorem rightInv_zero : rightInv 0 = π / 2 := by rw [rightInv, neg_zero, leftInv_zero, neg_neg]

theorem hasDerivAt_leftInv_mul {u : ℝ} (hu : |u| ≤ 1 / 4) :
    HasDerivAt leftInv (deriv leftInv u) u ∧ deriv leftInv u * -u = speed (leftInv u) := by
  have hm := leftInv_mem_small hu
  have h₂ := pi_gt_d2
  have h₃ := pi_lt_d2
  have hd : HasDerivAt leftInv (deriv leftInv u) u :=
    ((contDiffAt_leftInv (lt_of_le_of_lt hu (by norm_num))).differentiableAt
      (by simp)).hasDerivAt
  refine ⟨hd, ?_⟩
  have hc : cos ((leftInv u + π / 2) / 2) ≠ 0 :=
    (cos_pos_of_mem_Ioo ⟨by linarith [hm.1], by linarith [hm.2]⟩).ne'
  have hid : (fun v => leftCoord (leftInv v)) =ᶠ[𝓝 u] id := by
    have h : ∀ᶠ v : ℝ in 𝓝 u, |v| < 7 / 5 :=
      continuous_abs.continuousAt.eventually
        (eventually_lt_nhds (lt_of_le_of_lt hu (by norm_num)))
    filter_upwards [h] with v hv using leftCoord_leftInv hv.le
  have h₁ := (hasDerivAt_leftCoord (leftInv u)).comp u hd
  have h₄ := h₁.unique ((hasDerivAt_id u).congr_of_eventuallyEq hid)
  have h₅ := deriv_leftCoord_mul_leftSpeed hc
  rw [leftCoord_leftInv (le_trans hu (by norm_num))] at h₅
  rw [speed_of_le hm.2, ← h₅, ← mul_assoc, mul_comm (deriv leftInv u), h₄, one_mul]

theorem hasDerivAt_rightInv_mul {u : ℝ} (hu : |u| ≤ 1 / 4) :
    HasDerivAt rightInv (deriv rightInv u) u ∧ deriv rightInv u * u = speed (rightInv u) := by
  have hu' : |-u| ≤ 1 / 4 := by rwa [abs_neg]
  obtain ⟨h₁, h₂⟩ := hasDerivAt_leftInv_mul hu'
  have hm := leftInv_mem_small hu'
  have hd : HasDerivAt rightInv (deriv leftInv (-u)) u := by
    have h₃ : HasDerivAt leftInv (deriv leftInv (-u)) (-u) := h₁
    exact (h₃.comp u (hasDerivAt_neg u)).neg.congr_deriv (by ring)
  refine ⟨hd.deriv.symm ▸ hd, ?_⟩
  have hge : 1 / 2 ≤ rightInv u := by
    have h₄ := hm.2
    unfold rightInv
    linarith
  rw [hd.deriv, speed_of_ge hge, rightSpeed_eq, rightInv, neg_neg, ← speed_of_le hm.2, ← h₂,
    neg_neg]

def leftMap (p : EuclideanSpace ℝ (Fin (a + 1)) × EuclideanSpace ℝ (Fin b)) : Model a b :=
  (leftInv (p.1 0), (tail p.1, p.2))

def leftBack (u : Model a b) : EuclideanSpace ℝ (Fin (a + 1)) × EuclideanSpace ℝ (Fin b) :=
  (cons (leftCoord u.1) u.2.1, u.2.2)

def rightMap (p : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin (b + 1))) : Model a b :=
  (rightInv (p.2 0), (p.1, tail p.2))

def rightBack (u : Model a b) : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin (b + 1)) :=
  (u.2.1, cons (rightCoord u.1) u.2.2)

theorem contDiffAt_leftMap {p : EuclideanSpace ℝ (Fin (a + 1)) × EuclideanSpace ℝ (Fin b)}
    (hp : |p.1 0| < 7 / 5) : ContDiffAt ℝ ∞ leftMap p :=
  ((contDiffAt_leftInv hp).comp p
      (((contDiff_piLp_apply 2 (i := (0 : Fin (a + 1)))).comp contDiff_fst).contDiffAt)).prodMk
    ((contDiff_tail.comp contDiff_fst).contDiffAt.prodMk contDiffAt_snd)

theorem contDiffAt_rightMap {p : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin (b + 1))}
    (hp : |p.2 0| < 7 / 5) : ContDiffAt ℝ ∞ rightMap p :=
  ((contDiffAt_rightInv hp).comp p
      (((contDiff_piLp_apply 2 (i := (0 : Fin (b + 1)))).comp contDiff_snd).contDiffAt)).prodMk
    (contDiffAt_fst.prodMk (contDiff_tail.comp contDiff_snd).contDiffAt)

theorem contDiff_leftBack : ContDiff ℝ ∞ (leftBack (a := a) (b := b)) :=
  (contDiff_cons.comp ((contDiff_leftCoord.comp contDiff_fst).prodMk
    (contDiff_fst.comp contDiff_snd))).prodMk (contDiff_snd.comp contDiff_snd)

theorem contDiff_rightBack : ContDiff ℝ ∞ (rightBack (a := a) (b := b)) :=
  (contDiff_fst.comp contDiff_snd).prodMk
    (contDiff_cons.comp ((contDiff_rightCoord.comp contDiff_fst).prodMk
      (contDiff_snd.comp contDiff_snd)))

theorem leftBack_leftMap {p : EuclideanSpace ℝ (Fin (a + 1)) × EuclideanSpace ℝ (Fin b)}
    (hp : |p.1 0| ≤ 7 / 5) : leftBack (leftMap p) = p := by
  simp only [leftBack, leftMap, leftCoord_leftInv hp, cons_tail]

theorem rightBack_rightMap {p : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin (b + 1))}
    (hp : |p.2 0| ≤ 7 / 5) : rightBack (rightMap p) = p := by
  simp only [rightBack, rightMap, rightCoord_rightInv hp, cons_tail]

theorem leftMap_leftBack {u : Model a b} (h₁ : -(3 * π / 2) ≤ u.1) (h₂ : u.1 ≤ π / 2) :
    leftMap (leftBack u) = u := by
  simp only [leftMap, leftBack, cons_zero, tail_cons, leftInv_leftCoord h₁ h₂]

theorem rightMap_rightBack {u : Model a b} (h₁ : -(π / 2) ≤ u.1) (h₂ : u.1 ≤ 3 * π / 2) :
    rightMap (rightBack u) = u := by
  simp only [rightMap, rightBack, cons_zero, tail_cons, rightInv_rightCoord h₁ h₂]

theorem leftMap_zero : leftMap (0 : EuclideanSpace ℝ (Fin (a + 1)) × EuclideanSpace ℝ (Fin b)) =
    pointLeft := by
  have h : tail (0 : EuclideanSpace ℝ (Fin (a + 1))) = 0 := rfl
  change (leftInv 0, (tail (0 : EuclideanSpace ℝ (Fin (a + 1))), (0 : EuclideanSpace ℝ (Fin b))))
    = pointLeft
  rw [leftInv_zero, h]
  rfl

theorem rightMap_zero : rightMap (0 : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin (b + 1))) =
    pointRight := by
  have h : tail (0 : EuclideanSpace ℝ (Fin (b + 1))) = 0 := rfl
  change (rightInv 0, ((0 : EuclideanSpace ℝ (Fin a)), tail (0 : EuclideanSpace ℝ (Fin (b + 1)))))
    = pointRight
  rw [rightInv_zero, h]
  rfl

theorem value_leftMap {p : EuclideanSpace ℝ (Fin (a + 1)) × EuclideanSpace ℝ (Fin b)}
    (hu : |p.1 0| ≤ 7 / 5) (hx : |leftInv (p.1 0)| ≤ 7 / 2) (ht : sqr (leftMap p) ≤ 4) :
    value (leftMap p) = 1 - ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  have h₁ : profile (leftInv (p.1 0)) = 1 - p.1 0 ^ 2 := by
    have h₂ := leftCoord_sq (leftInv (p.1 0))
    rw [leftCoord_leftInv hu] at h₂
    rw [profile_of_abs_le hx]
    linarith
  rw [value_of_core (u := leftMap p) hx ht, norm_sq_split p.1]
  change profile (leftInv (p.1 0)) + (‖p.2‖ ^ 2 - ‖tail p.1‖ ^ 2) = _
  rw [h₁]
  ring

theorem value_rightMap {p : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin (b + 1))}
    (hu : |p.2 0| ≤ 7 / 5) (hx : |rightInv (p.2 0)| ≤ 7 / 2) (ht : sqr (rightMap p) ≤ 4) :
    value (rightMap p) = -1 - ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  have h₁ : profile (rightInv (p.2 0)) = -1 + p.2 0 ^ 2 := by
    have h₂ := leftCoord_sq (leftInv (-p.2 0))
    rw [leftCoord_leftInv (by rwa [abs_neg]), neg_sq] at h₂
    rw [rightInv, profile_neg, profile_of_abs_le (by rwa [rightInv, abs_neg] at hx), neg_neg]
    linarith
  rw [value_of_core (u := rightMap p) hx ht, norm_sq_split p.2]
  change profile (rightInv (p.2 0)) + (‖tail p.2‖ ^ 2 - ‖p.1‖ ^ 2) = _
  rw [h₁]
  ring

def box (m n : ℕ) : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :=
  ball 0 (1 / 4) ×ˢ ball 0 (1 / 4)

theorem isOpen_box (m n : ℕ) : IsOpen (box m n) := isOpen_ball.prod isOpen_ball

theorem zero_mem_box (m n : ℕ) : (0 : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ∈
    box m n :=
  ⟨mem_ball_self (by norm_num), mem_ball_self (by norm_num)⟩

theorem mem_box_iff {m n : ℕ} {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)} :
    p ∈ box m n ↔ ‖p.1‖ < 1 / 4 ∧ ‖p.2‖ < 1 / 4 := by
  simp only [box, mem_prod, mem_ball_zero_iff]

theorem core_leftMap {p : EuclideanSpace ℝ (Fin (a + 1)) × EuclideanSpace ℝ (Fin b)}
    (hp : p ∈ box (a + 1) b) :
    |p.1 0| ≤ 1 / 4 ∧ |(leftMap p).1| ≤ 7 / 2 ∧ sqr (leftMap p) ≤ 4 := by
  obtain ⟨h₁, h₂⟩ := mem_box_iff.1 hp
  have hu : |p.1 0| ≤ 1 / 4 := (abs_head_le _).trans h₁.le
  have hm := leftInv_mem_small hu
  refine ⟨hu, abs_le.2 ⟨by change _ ≤ leftInv (p.1 0); linarith [hm.1],
    by change leftInv (p.1 0) ≤ _; linarith [hm.2]⟩, ?_⟩
  have h₃ := norm_sq_split p.1
  have h₄ := sq_nonneg (p.1 0)
  have h₅ := pow_le_pow_left₀ (norm_nonneg _) h₁.le 2
  have h₆ := pow_le_pow_left₀ (norm_nonneg _) h₂.le 2
  change ‖tail p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ 4
  nlinarith

theorem core_rightMap {p : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin (b + 1))}
    (hp : p ∈ box a (b + 1)) :
    |p.2 0| ≤ 1 / 4 ∧ |(rightMap p).1| ≤ 7 / 2 ∧ sqr (rightMap p) ≤ 4 := by
  obtain ⟨h₁, h₂⟩ := mem_box_iff.1 hp
  have hu : |p.2 0| ≤ 1 / 4 := (abs_head_le _).trans h₂.le
  have hm := leftInv_mem_small (u := -p.2 0) (by rwa [abs_neg])
  refine ⟨hu, abs_le.2 ⟨by change _ ≤ -leftInv (-p.2 0); linarith [hm.2],
    by change -leftInv (-p.2 0) ≤ _; linarith [hm.1]⟩, ?_⟩
  have h₃ := norm_sq_split p.2
  have h₄ := sq_nonneg (p.2 0)
  have h₅ := pow_le_pow_left₀ (norm_nonneg _) h₁.le 2
  have h₆ := pow_le_pow_left₀ (norm_nonneg _) h₂.le 2
  change ‖p.1‖ ^ 2 + ‖tail p.2‖ ^ 2 ≤ 4
  nlinarith

def tailL (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := tail
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def headL (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin (n + 1) => ℝ) 0

theorem fderiv_leftMap_apply {p v : EuclideanSpace ℝ (Fin (a + 1)) × EuclideanSpace ℝ (Fin b)}
    (hp : |p.1 0| < 7 / 5) :
    fderiv ℝ leftMap p v = (deriv leftInv (p.1 0) * v.1 0, (tail v.1, v.2)) := by
  have hd : HasDerivAt leftInv (deriv leftInv (p.1 0)) (headL a p.1) :=
    ((contDiffAt_leftInv hp).differentiableAt (by simp)).hasDerivAt
  have h₁ := hd.comp_hasFDerivAt p (((headL a).hasFDerivAt).comp p (hasFDerivAt_fst
    (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (a + 1))) (F := EuclideanSpace ℝ (Fin b))))
  have h₂ := ((tailL a).hasFDerivAt).comp p (hasFDerivAt_fst
    (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (a + 1))) (F := EuclideanSpace ℝ (Fin b)) (p := p))
  have h := h₁.prodMk (h₂.prodMk (hasFDerivAt_snd (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin (a + 1))) (F := EuclideanSpace ℝ (Fin b)) (p := p)))
  change HasFDerivAt leftMap _ p at h
  rw [h.fderiv]
  rfl

theorem fderiv_rightMap_apply {p v : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin (b + 1))}
    (hp : |p.2 0| < 7 / 5) :
    fderiv ℝ rightMap p v = (deriv rightInv (p.2 0) * v.2 0, (v.1, tail v.2)) := by
  have hd : HasDerivAt rightInv (deriv rightInv (p.2 0)) (headL b p.2) :=
    ((contDiffAt_rightInv hp).differentiableAt (by simp)).hasDerivAt
  have h₁ := hd.comp_hasFDerivAt p (((headL b).hasFDerivAt).comp p (hasFDerivAt_snd
    (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin a)) (F := EuclideanSpace ℝ (Fin (b + 1)))))
  have h₂ := ((tailL b).hasFDerivAt).comp p (hasFDerivAt_snd
    (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin a)) (F := EuclideanSpace ℝ (Fin (b + 1))) (p := p))
  have h := h₁.prodMk ((hasFDerivAt_fst (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin a)) (F := EuclideanSpace ℝ (Fin (b + 1))) (p := p)).prodMk h₂)
  change HasFDerivAt rightMap _ p at h
  rw [h.fderiv]
  rfl

theorem fderiv_leftMap_field {p : EuclideanSpace ℝ (Fin (a + 1)) × EuclideanSpace ℝ (Fin b)}
    (hp : p ∈ box (a + 1) b) : fderiv ℝ leftMap p (-p.1, p.2) = field (leftMap p) := by
  obtain ⟨hu, hx, ht⟩ := core_leftMap hp
  obtain ⟨-, hs⟩ := hasDerivAt_leftInv_mul hu
  rw [fderiv_leftMap_apply (lt_of_le_of_lt hu (by norm_num)), field_of_core (u := leftMap p) hx ht]
  exact Prod.ext hs rfl

theorem fderiv_rightMap_field {p : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin (b + 1))}
    (hp : p ∈ box a (b + 1)) : fderiv ℝ rightMap p (-p.1, p.2) = field (rightMap p) := by
  obtain ⟨hu, hx, ht⟩ := core_rightMap hp
  obtain ⟨-, hs⟩ := hasDerivAt_rightInv_mul hu
  rw [fderiv_rightMap_apply (lt_of_le_of_lt hu (by norm_num)),
    field_of_core (u := rightMap p) hx ht]
  exact Prod.ext hs rfl

end Novikov.SmoothCobordism.HandleSlide
