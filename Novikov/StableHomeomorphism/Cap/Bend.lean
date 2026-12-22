module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

noncomputable section

open Set Filter Topology Function Real
open scoped ContDiff

namespace Novikov.Cap

theorem smoothTransition_one_sub (x : ℝ) :
    smoothTransition (1 - x) = 1 - smoothTransition x := by
  have h := smoothTransition.pos_denom x
  rw [smoothTransition, smoothTransition, sub_sub_cancel,
    add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x), eq_sub_iff_add_eq, ← add_div,
    add_comm (expNegInvGlue (1 - x)), div_self h.ne']

theorem differentiable_smoothTransition : Differentiable ℝ smoothTransition :=
  (smoothTransition.contDiff (n := 1)).differentiable one_ne_zero

theorem deriv_smoothTransition_nonneg (x : ℝ) : 0 ≤ deriv smoothTransition x :=
  smoothTransition.monotone.deriv_nonneg

theorem deriv_smoothTransition_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    0 < deriv smoothTransition x := by
  have he : smoothTransition =ᶠ[𝓝 x] fun y => (1 + exp (y⁻¹ - (1 - y)⁻¹))⁻¹ := by
    filter_upwards [Ioo_mem_nhds h0 h1] with y hy
    have hy1 : 0 < 1 - y := sub_pos.2 hy.2
    rw [smoothTransition, expNegInvGlue, ite_eq_right hy.1.not_ge, expNegInvGlue,
      ite_eq_right hy1.not_ge]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [div_mul_eq_mul_div, div_eq_one_iff_eq (by positivity), mul_add, mul_one, ← exp_add]
    congr 2
    ring
  have hx1 : (1 - x) ≠ 0 := (sub_pos.2 h1).ne'
  have hd : HasDerivAt (fun y : ℝ => y⁻¹ - (1 - y)⁻¹)
      (-(x ^ 2)⁻¹ - -(-1) / (1 - x) ^ 2) x :=
    (hasDerivAt_inv h0.ne').sub (((hasDerivAt_id x).const_sub 1).inv hx1)
  have h : HasDerivAt (fun y : ℝ => (1 + exp (y⁻¹ - (1 - y)⁻¹))⁻¹)
      (-(exp (x⁻¹ - (1 - x)⁻¹) * (-(x ^ 2)⁻¹ - -(-1) / (1 - x) ^ 2)) /
        (1 + exp (x⁻¹ - (1 - x)⁻¹)) ^ 2) x :=
    ((hd.exp).const_add 1).inv (by positivity : 1 + exp (x⁻¹ - (1 - x)⁻¹) ≠ 0)
  rw [he.deriv_eq, h.deriv]
  refine div_pos (neg_pos.2 (mul_neg_of_pos_of_neg (exp_pos _) ?_)) (by positivity)
  have a : 0 < (x ^ 2)⁻¹ := by positivity
  have b : 0 < 1 / (1 - x) ^ 2 := by
    have := sub_pos.2 h1
    positivity
  rw [neg_neg]
  linarith

def rise (t : ℝ) : ℝ := 2 * smoothTransition (2 * t - 1 / 2) - 1

def tail (t : ℝ) : ℝ := t * smoothTransition (4 * t - 5 / 2)

def dip (t : ℝ) : ℝ := tail t + tail (1 - t)

def gate (x : ℝ) : ℝ := smoothTransition (4 * x - 2)

theorem contDiff_rise : ContDiff ℝ ∞ rise :=
  (contDiff_const.mul (smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))).sub contDiff_const

theorem contDiff_tail : ContDiff ℝ ∞ tail :=
  contDiff_id.mul (smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem contDiff_dip : ContDiff ℝ ∞ dip :=
  contDiff_tail.add (contDiff_tail.comp (contDiff_const.sub contDiff_id))

theorem contDiff_gate : ContDiff ℝ ∞ gate :=
  smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem rise_one_sub (t : ℝ) : rise (1 - t) = -rise t := by
  have h : 2 * (1 - t) - 1 / 2 = 1 - (2 * t - 1 / 2) := by ring
  rw [rise, rise, h, smoothTransition_one_sub]
  ring

theorem dip_one_sub (t : ℝ) : dip (1 - t) = dip t := by
  rw [dip, dip, sub_sub_cancel, add_comm]

theorem rise_of_ge {t : ℝ} (h : 3 / 4 ≤ t) : rise t = 1 := by
  rw [rise, smoothTransition.one_of_one_le (by linarith)]
  norm_num

theorem rise_half : rise (1 / 2) = 0 := by
  have h := rise_one_sub (1 / 2)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  linarith

theorem monotone_rise : Monotone rise := fun a b h => by
  have := smoothTransition.monotone (show 2 * a - 1 / 2 ≤ 2 * b - 1 / 2 by linarith)
  simp only [rise]
  linarith

theorem hasDerivAt_rise (t : ℝ) :
    HasDerivAt rise (2 * (deriv smoothTransition (2 * t - 1 / 2) * 2)) t := by
  have h : HasDerivAt (fun t : ℝ => 2 * t - 1 / 2) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const (1 / 2)
  exact (((differentiable_smoothTransition _).hasDerivAt.comp t h).const_mul 2).sub_const 1

theorem deriv_rise_pos {t : ℝ} (h0 : 1 / 4 < t) (h1 : t < 3 / 4) : 0 < deriv rise t := by
  rw [(hasDerivAt_rise t).deriv]
  have := deriv_smoothTransition_pos (x := 2 * t - 1 / 2) (by linarith) (by linarith)
  positivity

theorem deriv_rise_nonneg (t : ℝ) : 0 ≤ deriv rise t := monotone_rise.deriv_nonneg

theorem strictMonoOn_rise : StrictMonoOn rise (Icc (1 / 4) (3 / 4)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_rise.continuous.continuousOn
    fun t ht => by
      rw [interior_Icc] at ht
      exact deriv_rise_pos ht.1 ht.2

theorem rise_pos {t : ℝ} (h : 1 / 2 < t) : 0 < rise t := by
  have h1 : rise (1 / 2) < rise (min t (3 / 4)) :=
    strictMonoOn_rise (by norm_num) ⟨le_min (by linarith) (by norm_num), min_le_right _ _⟩
      (lt_min h (by norm_num))
  rw [rise_half] at h1
  exact h1.trans_le (monotone_rise (min_le_left _ _))

theorem rise_nonneg {t : ℝ} (h : 1 / 2 ≤ t) : 0 ≤ rise t :=
  rise_half ▸ monotone_rise h

theorem rise_le_one (t : ℝ) : rise t ≤ 1 := by
  have := smoothTransition.le_one (2 * t - 1 / 2)
  rw [rise]
  linarith

theorem tail_of_le {t : ℝ} (h : t ≤ 5 / 8) : tail t = 0 := by
  rw [tail, smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem tail_of_ge {t : ℝ} (h : 7 / 8 ≤ t) : tail t = t := by
  rw [tail, smoothTransition.one_of_one_le (by linarith), mul_one]

theorem tail_nonneg (t : ℝ) : 0 ≤ tail t := by
  rcases le_total t (5 / 8) with h | h
  · rw [tail_of_le h]
  · exact mul_nonneg (by linarith) (smoothTransition.nonneg _)

theorem tail_pos {t : ℝ} (h : 5 / 8 < t) : 0 < tail t :=
  mul_pos (by linarith) (smoothTransition.pos_of_pos (by linarith))

theorem tail_le {t : ℝ} (h : 0 ≤ t) : tail t ≤ t :=
  mul_le_of_le_one_right h (smoothTransition.le_one _)

theorem hasDerivAt_tail (t : ℝ) :
    HasDerivAt tail (1 * smoothTransition (4 * t - 5 / 2) +
      t * (deriv smoothTransition (4 * t - 5 / 2) * 4)) t := by
  have h : HasDerivAt (fun t : ℝ => 4 * t - 5 / 2) 4 t := by
    simpa using ((hasDerivAt_id t).const_mul (4 : ℝ)).sub_const (5 / 2)
  exact (hasDerivAt_id t).mul ((differentiable_smoothTransition _).hasDerivAt.comp t h)

theorem deriv_tail_of_le {t : ℝ} (h : t < 5 / 8) : deriv tail t = 0 := by
  have he : tail =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds h] with s hs using tail_of_le (le_of_lt hs)
  rw [he.deriv_eq, deriv_const]

theorem deriv_tail_pos {t : ℝ} (h : 5 / 8 < t) : 0 < deriv tail t := by
  rw [(hasDerivAt_tail t).deriv]
  have h1 : 0 < smoothTransition (4 * t - 5 / 2) := smoothTransition.pos_of_pos (by linarith)
  have h2 := deriv_smoothTransition_nonneg (4 * t - 5 / 2)
  have h3 : 0 ≤ t * (deriv smoothTransition (4 * t - 5 / 2) * 4) :=
    mul_nonneg (by linarith) (by positivity)
  linarith

theorem deriv_tail_nonneg (t : ℝ) : 0 ≤ deriv tail t := by
  rcases lt_or_ge t (5 / 8) with h | h
  · rw [deriv_tail_of_le h]
  · rw [(hasDerivAt_tail t).deriv]
    have h1 := smoothTransition.nonneg (4 * t - 5 / 2)
    have h2 := deriv_smoothTransition_nonneg (4 * t - 5 / 2)
    have h3 : 0 ≤ t * (deriv smoothTransition (4 * t - 5 / 2) * 4) :=
      mul_nonneg (by linarith) (by positivity)
    linarith

theorem monotone_tail : Monotone tail :=
  monotone_of_deriv_nonneg (contDiff_tail.differentiable (by simp)) deriv_tail_nonneg

theorem strictMonoOn_tail : StrictMonoOn tail (Ici (5 / 8)) :=
  strictMonoOn_of_deriv_pos (convex_Ici _) contDiff_tail.continuous.continuousOn
    fun t ht => by
      rw [interior_Ici] at ht
      exact deriv_tail_pos ht

theorem dip_nonneg (t : ℝ) : 0 ≤ dip t := add_nonneg (tail_nonneg _) (tail_nonneg _)

theorem dip_of_half_le {t : ℝ} (h : 1 / 2 ≤ t) : dip t = tail t := by
  rw [dip, tail_of_le (t := 1 - t) (by linarith), add_zero]

theorem dip_of_ge {t : ℝ} (h : 7 / 8 ≤ t) : dip t = t := by
  rw [dip_of_half_le (by linarith), tail_of_ge h]

theorem dip_half : dip (1 / 2) = 0 := by
  rw [dip_of_half_le le_rfl, tail_of_le (by norm_num)]

theorem dip_one : dip 1 = 1 := dip_of_ge (by norm_num)

theorem dip_le_of_mem {t : ℝ} (h0 : 1 / 4 ≤ t) (h1 : t ≤ 3 / 4) : dip t ≤ 3 / 8 := by
  have key : ∀ s : ℝ, 1 / 2 ≤ s → s ≤ 3 / 4 → dip s ≤ 3 / 8 := fun s hs0 hs1 => by
    rw [dip_of_half_le hs0]
    refine (monotone_tail hs1).trans ?_
    have h : smoothTransition (4 * (3 / 4) - 5 / 2) = 1 / 2 := by
      have h := smoothTransition_one_sub (1 / 2)
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
      rw [show (4 : ℝ) * (3 / 4) - 5 / 2 = 1 / 2 by norm_num]
      linarith
    rw [tail, h]
    norm_num
  rcases le_total (1 / 2) t with h | h
  · exact key t h h1
  · rw [← dip_one_sub]
    exact key _ (by linarith) (by linarith)

theorem deriv_dip_of_half_le {t : ℝ} (h : 1 / 2 ≤ t) : deriv dip t = deriv tail t := by
  have h1 : HasDerivAt (fun s => tail (1 - s)) (deriv tail (1 - t) * -1) t :=
    ((contDiff_tail.differentiable (by simp) _).hasDerivAt).comp t
      ((hasDerivAt_id t).const_sub 1)
  have h2 : HasDerivAt dip (deriv tail t + deriv tail (1 - t) * -1) t :=
    (contDiff_tail.differentiable (by simp) t).hasDerivAt.add h1
  rw [h2.deriv, deriv_tail_of_le (t := 1 - t) (by linarith), zero_mul, add_zero]

theorem deriv_dip_one_sub (t : ℝ) : deriv dip (1 - t) = -deriv dip t := by
  have h : HasDerivAt (fun s => dip (1 - s)) (deriv dip (1 - t) * -1) t :=
    ((contDiff_dip.differentiable (by simp) _).hasDerivAt).comp t
      ((hasDerivAt_id t).const_sub 1)
  have e : (fun s => dip (1 - s)) = dip := funext dip_one_sub
  rw [e] at h
  rw [h.deriv]
  ring

theorem deriv_dip_mul_rise_nonneg (t : ℝ) : 0 ≤ deriv dip t * rise t := by
  have key : ∀ s : ℝ, 1 / 2 ≤ s → 0 ≤ deriv dip s * rise s := fun s hs =>
    mul_nonneg (deriv_dip_of_half_le hs ▸ deriv_tail_nonneg s) (rise_nonneg hs)
  rcases le_total (1 / 2) t with h | h
  · exact key t h
  · have := key (1 - t) (by linarith)
    rwa [deriv_dip_one_sub, rise_one_sub, neg_mul_neg] at this

theorem deriv_dip_mul_rise_pos {t : ℝ} (ht : 3 / 4 ≤ t ∨ t ≤ 1 / 4) :
    0 < deriv dip t * rise t := by
  have key : ∀ s : ℝ, 3 / 4 ≤ s → 0 < deriv dip s * rise s := fun s hs => by
    rw [deriv_dip_of_half_le (by linarith), rise_of_ge hs, mul_one]
    exact deriv_tail_pos (by linarith)
  rcases ht with h | h
  · exact key t h
  · have := key (1 - t) (by linarith)
    rwa [deriv_dip_one_sub, rise_one_sub, neg_mul_neg] at this

theorem exists_bound_deriv_gate : ∃ B : ℝ, ∀ x, |deriv gate x| ≤ B := by
  have hc : Continuous (deriv gate) := contDiff_gate.continuous_deriv (by simp)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max B 0, fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hB x hx).trans (le_max_left _ _)
  · have h : deriv gate x = 0 := by
      rcases not_and_or.1 hx with h | h
      · have he : gate =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds (not_le.1 h)] with s hs
          exact smoothTransition.zero_of_nonpos (by
            have : s < 0 := hs
            linarith)
        rw [he.deriv_eq, deriv_const]
      · have he : gate =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds (not_le.1 h)] with s hs
          exact smoothTransition.one_of_one_le (by
            have : 1 < s := hs
            linarith)
        rw [he.deriv_eq, deriv_const]
    rw [h, abs_zero]
    exact le_max_right _ _

def bendScale : ℝ := (max exists_bound_deriv_gate.choose 0 + 5)⁻¹

theorem bendScale_pos : 0 < bendScale := by
  have := le_max_right exists_bound_deriv_gate.choose 0
  exact inv_pos.2 (by linarith)

theorem bendScale_lt : bendScale < 1 / 4 := by
  have := le_max_right exists_bound_deriv_gate.choose 0
  rw [bendScale, one_div]
  exact inv_strictAnti₀ (by norm_num) (by linarith)

theorem bendScale_mul_deriv_gate_lt (x : ℝ) : bendScale * |deriv gate x| < 1 := by
  have h := (exists_bound_deriv_gate.choose_spec x).trans (le_max_left _ 0)
  have h0 := le_max_right exists_bound_deriv_gate.choose 0
  rw [bendScale, inv_mul_eq_div, div_lt_one (by linarith)]
  linarith

theorem gate_of_le {x : ℝ} (h : x ≤ 1 / 2) : gate x = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem gate_of_ge {x : ℝ} (h : 3 / 4 ≤ x) : gate x = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem gate_le_one (x : ℝ) : gate x ≤ 1 := smoothTransition.le_one _

def bendWidth (t r : ℝ) : ℝ := dip t + bendScale * exp r * (1 - gate (dip t))

def bendHeight (K t r : ℝ) : ℝ := K / 2 - (K / 2 - r) * rise t

def bend (K : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (bendWidth p.1 p.2, bendHeight K p.1 p.2)

theorem contDiff_bend (K : ℝ) : ContDiff ℝ ∞ (bend K) :=
  ((contDiff_dip.comp contDiff_fst).add
    ((contDiff_const.mul contDiff_snd.exp).mul
      (contDiff_const.sub (contDiff_gate.comp (contDiff_dip.comp contDiff_fst))))).prodMk
    (contDiff_const.sub ((contDiff_const.sub contDiff_snd).mul (contDiff_rise.comp contDiff_fst)))

theorem bendWidth_one_sub (t r : ℝ) : bendWidth (1 - t) r = bendWidth t r := by
  rw [bendWidth, bendWidth, dip_one_sub]

theorem bendHeight_one_sub (K t r : ℝ) : bendHeight K (1 - t) r = K - bendHeight K t r := by
  rw [bendHeight, bendHeight, rise_one_sub]
  ring

theorem bend_of_ge (K : ℝ) {t : ℝ} (ht : 7 / 8 ≤ t) (r : ℝ) : bend K (t, r) = (t, r) := by
  refine Prod.ext ?_ ?_
  · change dip t + bendScale * exp r * (1 - gate (dip t)) = t
    rw [dip_of_ge ht, gate_of_ge (by linarith), sub_self, mul_zero, add_zero]
  · change K / 2 - (K / 2 - r) * rise t = r
    rw [rise_of_ge (by linarith)]
    ring

theorem dip_le_bendWidth (t r : ℝ) : dip t ≤ bendWidth t r := by
  have h : 0 ≤ bendScale * exp r * (1 - gate (dip t)) :=
    mul_nonneg (mul_pos bendScale_pos (exp_pos _)).le (sub_nonneg.2 (gate_le_one _))
  exact le_add_of_nonneg_right h

theorem bendWidth_pos (t r : ℝ) : 0 < bendWidth t r := by
  rcases (dip_nonneg t).eq_or_lt with h | h
  · rw [bendWidth, ← h, gate_of_le (by norm_num), sub_zero, mul_one, zero_add]
    exact mul_pos bendScale_pos (exp_pos _)
  · exact h.trans_le (dip_le_bendWidth t r)

theorem bendScale_mul_exp_lt {r : ℝ} (hr : r ≤ 0) : bendScale * exp r < 1 / 4 :=
  (mul_le_of_le_one_right bendScale_pos.le (exp_le_one_iff.2 hr)).trans_lt bendScale_lt

theorem dip_lt_one {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : dip t < 1 := by
  have key : ∀ s : ℝ, 1 / 2 ≤ s → s < 1 → dip s < 1 := fun s hs hs1 => by
    rw [dip_of_half_le hs]
    exact (tail_le (by linarith)).trans_lt hs1
  rcases le_total (1 / 2) t with h | h
  · exact key t h h1
  · rw [← dip_one_sub]
    exact key _ (by linarith) (by linarith)

theorem bendWidth_lt_one {t r : ℝ} (h0 : 0 < t) (h1 : t < 1) (hr : r ≤ 0) : bendWidth t r < 1 := by
  rcases le_total (3 / 4) (dip t) with h | h
  · rw [bendWidth, gate_of_ge h, sub_self, mul_zero, add_zero]
    exact dip_lt_one h0 h1
  · have h2 : bendScale * exp r * (1 - gate (dip t)) ≤ bendScale * exp r :=
      mul_le_of_le_one_right (mul_pos bendScale_pos (exp_pos _)).le
        (sub_le_self _ (smoothTransition.nonneg _))
    have h3 := bendScale_mul_exp_lt hr
    rw [bendWidth]
    linarith

def widthProfile (e x : ℝ) : ℝ := x + bendScale * e * (1 - gate x)

theorem strictMono_widthProfile {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) :
    StrictMono (widthProfile e) := by
  have hd : ∀ x, HasDerivAt (widthProfile e) (1 + bendScale * e * -deriv gate x) x := fun x =>
    (hasDerivAt_id x).add
      (((contDiff_gate.differentiable (by simp) x).hasDerivAt.const_sub 1).const_mul _)
  refine strictMono_of_deriv_pos fun x => ?_
  rw [(hd x).deriv]
  have h2 := bendScale_mul_deriv_gate_lt x
  have h3 : bendScale * e * deriv gate x ≤ bendScale * |deriv gate x| := by
    refine (mul_le_mul_of_nonneg_left (le_abs_self _)
      (mul_nonneg bendScale_pos.le h0)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right bendScale_pos.le h1) (abs_nonneg _)
  linarith

theorem injOn_bend {K : ℝ} (hK : 0 < K) : InjOn (bend K) {p : ℝ × ℝ | p.2 < 0} := by
  have main : ∀ t r t' r' : ℝ, r < 0 → r' < 0 → 1 / 2 ≤ t → t ≤ t' →
      bendWidth t r = bendWidth t' r' → bendHeight K t r = bendHeight K t' r' →
      t = t' ∧ r = r' := by
    intro t r t' r' hr hr' ht htt hw hu
    have hu' : (K / 2 - r) * rise t = (K / 2 - r') * rise t' := by
      simp only [bendHeight] at hu
      linarith
    have ha : 0 < K / 2 - r := by linarith
    have ha' : 0 < K / 2 - r' := by linarith
    rcases htt.eq_or_lt with rfl | hlt
    · refine ⟨rfl, ?_⟩
      rcases ht.eq_or_lt with rfl | h
      · simp only [bendWidth, dip_half, gate_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), sub_zero,
          mul_one, zero_add] at hw
        exact exp_injective (mul_left_cancel₀ bendScale_pos.ne' hw)
      · have := mul_right_cancel₀ (rise_pos h).ne' hu'
        linarith
    exfalso
    have ht' : 1 / 2 < t' := lt_of_le_of_lt ht hlt
    have h1 : 0 < rise t := by
      rcases ht.eq_or_lt with rfl | h
      · rw [rise_half, mul_zero] at hu'
        exact absurd hu' (mul_pos ha' (rise_pos ht')).ne
      · exact rise_pos h
    have h2 : r ≤ r' := by
      by_contra hc
      have h3 : (K / 2 - r) * rise t < (K / 2 - r') * rise t :=
        mul_lt_mul_of_pos_right (by linarith [not_le.1 hc]) h1
      have h4 : (K / 2 - r') * rise t ≤ (K / 2 - r') * rise t' :=
        mul_le_mul_of_nonneg_left (monotone_rise htt) ha'.le
      linarith
    have hd : dip t ≤ dip t' := by
      rw [dip_of_half_le ht, dip_of_half_le ht'.le]
      exact monotone_tail htt
    have hm : widthProfile (exp r') (dip t') = bendWidth t' r' := rfl
    have hA : bendWidth t r ≤ widthProfile (exp r') (dip t) := by
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (gate_le_one _)))
      exact mul_le_mul_of_nonneg_left (exp_le_exp.2 h2) bendScale_pos.le
    have hs := strictMono_widthProfile (exp_pos r').le (exp_le_one_iff.2 hr'.le)
    have hB : widthProfile (exp r') (dip t) ≤ widthProfile (exp r') (dip t') := hs.monotone hd
    have hde : dip t = dip t' := hs.injective (le_antisymm hB (by rw [hm, ← hw]; exact hA))
    have ht8 : t' ≤ 5 / 8 := by
      by_contra hc
      rw [dip_of_half_le ht, dip_of_half_le ht'.le] at hde
      rcases le_total t (5 / 8) with h | h
      · rw [tail_of_le h] at hde
        exact (tail_pos (not_le.1 hc)).ne hde
      · exact (strictMonoOn_tail h (not_le.1 hc).le hlt).ne hde
    have h5 : rise t < rise t' :=
      strictMonoOn_rise ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hlt
    have h6 : r < r' := by
      refine lt_of_le_of_ne h2 fun h => ?_
      rw [h] at hu'
      exact h5.ne (mul_left_cancel₀ ha'.ne' hu')
    have h7 : dip t = 0 := by rw [dip_of_half_le ht, tail_of_le (by linarith)]
    have h8 : dip t' = 0 := by rw [← hde, h7]
    simp only [bendWidth, h7, h8, gate_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), sub_zero,
      mul_one, zero_add] at hw
    exact h6.ne (exp_injective (mul_left_cancel₀ bendScale_pos.ne' hw))
  have half : ∀ t r t' r' : ℝ, r < 0 → r' < 0 → 1 / 2 ≤ t → 1 / 2 ≤ t' →
      bendWidth t r = bendWidth t' r' → bendHeight K t r = bendHeight K t' r' →
      t = t' ∧ r = r' := by
    intro t r t' r' hr hr' ht ht' hw hu
    rcases le_total t t' with h | h
    · exact main t r t' r' hr hr' ht h hw hu
    · obtain ⟨h1, h2⟩ := main t' r' t r hr' hr ht' h hw.symm hu.symm
      exact ⟨h1.symm, h2.symm⟩
  rintro ⟨t, r⟩ hr ⟨t', r'⟩ hr' h
  obtain ⟨hw, hu⟩ := Prod.mk.inj h
  have hr : r < 0 := hr
  have hr' : r' < 0 := hr'
  change bendWidth t r = bendWidth t' r' at hw
  change bendHeight K t r = bendHeight K t' r' at hu
  suffices t = t' ∧ r = r' by rw [this.1, this.2]
  have hsign : (K / 2 - r) * rise t = (K / 2 - r') * rise t' := by
    simp only [bendHeight] at hu
    linarith
  have ha : 0 < K / 2 - r := by linarith
  have ha' : 0 < K / 2 - r' := by linarith
  have neg : ∀ s : ℝ, s < 1 / 2 → rise s < 0 := fun s hs => by
    have := rise_pos (t := 1 - s) (by linarith)
    rw [rise_one_sub] at this
    linarith
  rcases le_or_gt (1 / 2) t with ht | ht <;> rcases le_or_gt (1 / 2) t' with ht' | ht'
  · exact half t r t' r' hr hr' ht ht' hw hu
  · have h1 := mul_nonneg ha.le (rise_nonneg ht)
    have h2 := mul_neg_of_pos_of_neg ha' (neg t' ht')
    linarith
  · have h1 := mul_nonneg ha'.le (rise_nonneg ht')
    have h2 := mul_neg_of_pos_of_neg ha (neg t ht)
    linarith
  · have h := half (1 - t) r (1 - t') r' hr hr' (by linarith) (by linarith)
      (by rw [bendWidth_one_sub, bendWidth_one_sub, hw])
      (by rw [bendHeight_one_sub, bendHeight_one_sub, hu])
    exact ⟨by linarith [h.1], h.2⟩

theorem injective_fderiv_bend {K : ℝ} (hK : 0 < K) {p : ℝ × ℝ} (hp : p.2 < 0) :
    Injective (fderiv ℝ (bend K) p) := by
  obtain ⟨t, r⟩ := p
  have hr : r < 0 := hp
  set wt : ℝ := deriv dip t * (1 - bendScale * exp r * deriv gate (dip t)) with hwt
  set wr : ℝ := bendScale * exp r * (1 - gate (dip t)) with hwr
  set ut : ℝ := -((K / 2 - r) * deriv rise t) with hut
  set ur : ℝ := rise t with hur
  have hD := ((contDiff_bend K).differentiable (by simp) (t, r)).hasFDerivAt
  have h1 : HasDerivAt (fun s => bend K (s, r)) (wt, ut) t := by
    have hd := (contDiff_dip.differentiable (by simp) t).hasDerivAt
    have hg := (contDiff_gate.differentiable (by simp) (dip t)).hasDerivAt
    have hA := hd.add (((hg.comp t hd).const_sub 1).const_mul (bendScale * exp r))
    have hB := ((contDiff_rise.differentiable (by simp) t).hasDerivAt.const_mul
      (K / 2 - r)).const_sub (K / 2)
    have e : wt = deriv dip t + bendScale * exp r * -(deriv gate (dip t) * deriv dip t) := by
      rw [hwt]
      ring
    rw [e]
    exact hA.prodMk hB
  have h2 : HasDerivAt (fun s => bend K (t, s)) (wr, ur) r := by
    have hA := (((hasDerivAt_exp r).const_mul bendScale).mul_const
      (1 - gate (dip t))).const_add (dip t)
    have hB := (((hasDerivAt_id r).const_sub (K / 2)).mul_const (rise t)).const_sub (K / 2)
    have e : ur = -(-1 * rise t) := by
      rw [hur]
      ring
    rw [e]
    exact hA.prodMk hB
  have h3 : HasDerivAt (fun s => bend K (s, r)) (fderiv ℝ (bend K) (t, r) (1, 0)) t :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, r)) t hD
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t r))
  have h4 : HasDerivAt (fun s => bend K (t, s)) (fderiv ℝ (bend K) (t, r) (0, 1)) r :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (t, s)) r hD
      ((hasDerivAt_const r t).prodMk (hasDerivAt_id r))
  have e1 : fderiv ℝ (bend K) (t, r) (1, 0) = (wt, ut) := h3.unique h1
  have e2 : fderiv ℝ (bend K) (t, r) (0, 1) = (wr, ur) := h4.unique h2
  have happ : ∀ a b : ℝ, fderiv ℝ (bend K) (t, r) (a, b) =
      (a * wt + b * wr, a * ut + b * ur) := by
    intro a b
    have h : ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) := by simp
    rw [h, map_add, map_smul, map_smul, e1, e2]
    rfl
  have hfac : 0 < 1 - bendScale * exp r * deriv gate (dip t) := by
    have h3 : bendScale * exp r * deriv gate (dip t) ≤ bendScale * |deriv gate (dip t)| := by
      refine (mul_le_mul_of_nonneg_left (le_abs_self _)
        (mul_nonneg bendScale_pos.le (exp_pos _).le)).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right bendScale_pos.le (exp_le_one_iff.2 hr.le)) (abs_nonneg _)
    linarith [bendScale_mul_deriv_gate_lt (dip t)]
  have hfirst : 0 ≤ wt * ur := by
    have h := mul_nonneg (deriv_dip_mul_rise_nonneg t) hfac.le
    rw [hwt, hur]
    linarith [h, mul_right_comm (deriv dip t)
      (1 - bendScale * exp r * deriv gate (dip t)) (rise t)]
  have ha : 0 < K / 2 - r := by linarith
  have hsecond : 0 ≤ -(wr * ut) := by
    have hwr0 : 0 ≤ wr :=
      mul_nonneg (mul_pos bendScale_pos (exp_pos _)).le (sub_nonneg.2 (gate_le_one _))
    rw [hut, mul_neg, neg_neg]
    exact mul_nonneg hwr0 (mul_nonneg ha.le (deriv_rise_nonneg t))
  have hdet : 0 < wt * ur - wr * ut := by
    by_cases h : 3 / 4 ≤ t ∨ t ≤ 1 / 4
    · have h3 := mul_pos (deriv_dip_mul_rise_pos h) hfac
      have h4 : 0 < wt * ur := by
        rw [hwt, hur]
        linarith [h3, mul_right_comm (deriv dip t)
          (1 - bendScale * exp r * deriv gate (dip t)) (rise t)]
      linarith
    · rw [not_or, not_le, not_le] at h
      have hg : gate (dip t) = 0 :=
        gate_of_le (by linarith [dip_le_of_mem h.2.le h.1.le])
      have hwr0 : 0 < wr := by
        rw [hwr, hg, sub_zero, mul_one]
        exact mul_pos bendScale_pos (exp_pos _)
      have h3 : 0 < -(wr * ut) := by
        rw [hut, mul_neg, neg_neg]
        exact mul_pos hwr0 (mul_pos ha (deriv_rise_pos h.2 h.1))
      linarith
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨a, b⟩ := v
  rw [happ] at hv
  obtain ⟨hv1, hv2⟩ := Prod.mk.inj hv
  have ha0 : a * (wt * ur - wr * ut) = 0 := by linear_combination ur * hv1 - wr * hv2
  have hb0 : b * (wt * ur - wr * ut) = 0 := by linear_combination wt * hv2 - ut * hv1
  exact Prod.ext ((mul_eq_zero.1 ha0).resolve_right hdet.ne')
    ((mul_eq_zero.1 hb0).resolve_right hdet.ne')

theorem exists_hasStrictFDerivAt_bend {K : ℝ} (hK : 0 < K) {p : ℝ × ℝ} (hp : p.2 < 0) :
    ∃ L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
      HasStrictFDerivAt (bend K) (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) p ∧
      HasFDerivAt (bend K) (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) p := by
  have h : HasStrictFDerivAt (bend K) (fderiv ℝ (bend K) p) p :=
    (contDiff_bend K).contDiffAt.hasStrictFDerivAt (by simp)
  set L := (LinearEquiv.ofInjectiveEndo (fderiv ℝ (bend K) p : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)
    (injective_fderiv_bend hK hp)).toContinuousLinearEquiv with hL
  have e : (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) = fderiv ℝ (bend K) p := by
    ext <;> rfl
  exact ⟨L, e ▸ h, e ▸ h.hasFDerivAt⟩

def bendChart {K : ℝ} (hK : 0 < K) : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((injOn_bend hK).toPartialEquiv (bend K) {p : ℝ × ℝ | p.2 < 0})
    (contDiff_bend K).continuous.continuousOn
    (by
      have ho : IsOpen {p : ℝ × ℝ | p.2 < 0} := isOpen_lt continuous_snd continuous_const
      intro U hU
      change IsOpen ({p : ℝ × ℝ | p.2 < 0}.domRestrict (bend K) '' U)
      have e : {p : ℝ × ℝ | p.2 < 0}.domRestrict (bend K) '' U =
          bend K '' (Subtype.val '' U) := by
        rw [← image_comp]
        rfl
      rw [e]
      have hV : IsOpen (Subtype.val '' U) := ho.isOpenMap_subtype_val U hU
      refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨p, hp, rfl⟩
      have hp2 : p.2 < 0 := by
        obtain ⟨q, -, rfl⟩ := hp
        exact q.2
      obtain ⟨L, hs, -⟩ := exists_hasStrictFDerivAt_bend hK hp2
      rw [← hs.map_nhds_eq_of_equiv]
      exact image_mem_map (hV.mem_nhds hp))
    (isOpen_lt continuous_snd continuous_const)

@[simp]
theorem bendChart_apply {K : ℝ} (hK : 0 < K) (p : ℝ × ℝ) : bendChart hK p = bend K p := rfl

@[simp]
theorem bendChart_source {K : ℝ} (hK : 0 < K) :
    (bendChart hK).source = {p : ℝ × ℝ | p.2 < 0} := rfl

theorem contDiffOn_bendChart_symm {K : ℝ} (hK : 0 < K) :
    ContDiffOn ℝ ∞ (bendChart hK).symm (bendChart hK).target := by
  intro q hq
  have hp := (bendChart hK).map_target hq
  obtain ⟨L, -, hd⟩ := exists_hasStrictFDerivAt_bend hK
    (show ((bendChart hK).symm q).2 < 0 from hp)
  exact ((bendChart hK).contDiffAt_symm hq hd (contDiff_bend K).contDiffAt).contDiffWithinAt

theorem fst_pos_of_mem_bendChart_target {K : ℝ} (hK : 0 < K) {q : ℝ × ℝ}
    (hq : q ∈ (bendChart hK).target) : 0 < q.1 := by
  have h := (bendChart hK).right_inv hq
  rw [← h]
  exact bendWidth_pos _ _

theorem exists_bend_eq_of_le {K : ℝ} (hK : 0 < K) {c w u : ℝ} (hc : c ≤ 0) (hw0 : 0 < w)
    (hw1 : w < 1) (hu : u ≤ K / 2) (h : u < c ∨ w < bendScale * exp c) :
    ∃ t r : ℝ, 0 < t ∧ t < 1 ∧ r < c ∧ bend K (t, r) = (w, u) := by
  have hbe : bendScale * exp c < 1 / 4 := bendScale_mul_exp_lt hc
  rcases hu.eq_or_lt with rfl | hu
  · have h' : w < bendScale * exp c := h.resolve_left (by linarith)
    set r := log (w / bendScale) with hr
    have her : exp r = w / bendScale := exp_log (div_pos hw0 bendScale_pos)
    have hrc : r < c := by
      rw [← exp_lt_exp, her, div_lt_iff₀ bendScale_pos, mul_comm]
      exact h'
    refine ⟨1 / 2, r, by norm_num, by norm_num, hrc, Prod.ext ?_ ?_⟩
    · change dip (1 / 2) + bendScale * exp r * (1 - gate (dip (1 / 2))) = w
      rw [dip_half, gate_of_le (by norm_num), sub_zero, mul_one, zero_add, her,
        mul_div_cancel₀ _ bendScale_pos.ne']
    · change K / 2 - (K / 2 - r) * rise (1 / 2) = K / 2
      rw [rise_half, mul_zero, sub_zero]
  set a := K / 2 - u with ha
  have ha0 : 0 < a := by linarith
  set ρ : ℝ → ℝ := fun t => K / 2 - a / rise t with hρ
  have hρmono : ∀ s t, 1 / 2 < s → s ≤ t → ρ s ≤ ρ t := fun s t hs hst => by
    have h1 : a / rise t ≤ a / rise s :=
      div_le_div_of_nonneg_left ha0.le (rise_pos hs) (monotone_rise hst)
    simp only [hρ]
    linarith
  set H : ℝ → ℝ := fun t => bendWidth t (ρ t) with hH
  have hHc : ContinuousOn H (Ioi (1 / 2)) := by
    have h1 : ContinuousOn ρ (Ioi (1 / 2)) :=
      continuousOn_const.sub (continuousOn_const.div contDiff_rise.continuous.continuousOn
        fun t ht => (rise_pos ht).ne')
    exact (contDiff_bend K).continuous.fst.comp_continuousOn (continuousOn_id.prodMk h1)
  set m := min (min c (log (w / bendScale))) 0 - 1 with hm
  have hm0 : m < 0 := by
    have := min_le_right (min c (log (w / bendScale))) 0
    linarith
  have hmc : m < c := by
    have h1 := min_le_left (min c (log (w / bendScale))) 0
    have h2 := min_le_left c (log (w / bendScale))
    linarith
  have hmw : bendScale * exp m < w := by
    have h1 := min_le_left (min c (log (w / bendScale))) 0
    have h2 := min_le_right c (log (w / bendScale))
    have h3 : m < log (w / bendScale) := by linarith
    have h4 := exp_lt_exp.2 h3
    rw [exp_log (div_pos hw0 bendScale_pos), lt_div_iff₀ bendScale_pos, mul_comm] at h4
    exact h4
  set α := min (rise (5 / 8)) (a / (K / 2 - m)) with hα
  have hα0 : 0 < α := lt_min (rise_pos (by norm_num)) (div_pos ha0 (by linarith))
  obtain ⟨t₀, ht₀, ht₀α⟩ : α ∈ rise '' Icc (1 / 2) (5 / 8) :=
    intermediate_value_Icc (by norm_num) contDiff_rise.continuous.continuousOn
      ⟨rise_half ▸ hα0.le, min_le_left _ _⟩
  have ht₀' : 1 / 2 < t₀ := by
    refine lt_of_le_of_ne ht₀.1 fun he => ?_
    rw [← he, rise_half] at ht₀α
    exact hα0.ne ht₀α
  have hρ₀ : ρ t₀ ≤ m := by
    have h1 : K / 2 - m ≤ a / α := by
      rw [le_div_iff₀ hα0, mul_comm, ← le_div_iff₀ (by linarith : (0 : ℝ) < K / 2 - m)]
      exact min_le_right _ _
    simp only [hρ, ht₀α]
    linarith
  have hH₀ : H t₀ < w := by
    have h1 : dip t₀ = 0 := by rw [dip_of_half_le ht₀'.le, tail_of_le ht₀.2]
    have h2 : H t₀ = bendScale * exp (ρ t₀) := by
      simp only [hH, bendWidth, h1, gate_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), sub_zero,
        mul_one, zero_add]
    rw [h2]
    exact (mul_le_mul_of_nonneg_left (exp_le_exp.2 hρ₀) bendScale_pos.le).trans_lt hmw
  have hH1 : H 1 = 1 := by
    simp only [hH, bendWidth, dip_one, gate_of_ge (by norm_num : (3 / 4 : ℝ) ≤ 1), sub_self,
      mul_zero, add_zero]
  have finish : ∀ t, 1 / 2 < t → t ≤ 1 → H t = w → ρ t < c →
      ∃ t r : ℝ, 0 < t ∧ t < 1 ∧ r < c ∧ bend K (t, r) = (w, u) := by
    intro t ht ht1 hHt hρt
    refine ⟨t, ρ t, by linarith, lt_of_le_of_ne ht1 fun he => ?_, hρt, Prod.ext hHt ?_⟩
    · rw [he, hH1] at hHt
      exact hw1.ne' hHt
    · change K / 2 - (K / 2 - (K / 2 - a / rise t)) * rise t = u
      rw [sub_sub_cancel, div_mul_cancel₀ _ (rise_pos ht).ne', ha, sub_sub_cancel]
  have hρ1 : ρ 1 = u := by
    simp only [hρ, rise_of_ge (by norm_num : (3 / 4 : ℝ) ≤ 1), div_one, ha, sub_sub_cancel]
  have hcont : ∀ t₁, 1 / 2 < t₁ → t₀ ≤ t₁ → w < H t₁ →
      ∃ t ∈ Icc t₀ t₁, H t = w := by
    intro t₁ _ h01 hw₁
    exact intermediate_value_Icc h01
      (hHc.mono fun s hs => lt_of_lt_of_le ht₀' hs.1) ⟨hH₀.le, hw₁.le⟩
  rcases lt_or_ge u c with huc | huc
  · have ht₀1 : t₀ ≤ 1 := by linarith [ht₀.2]
    obtain ⟨t, ht, htw⟩ := hcont 1 (by norm_num) ht₀1 (hH1.symm ▸ hw1)
    have ht' : 1 / 2 < t := lt_of_lt_of_le ht₀' ht.1
    exact finish t ht' ht.2 htw (((hρmono t 1 ht' ht.2).trans_eq hρ1).trans_lt huc)
  have h' : w < bendScale * exp c := h.resolve_left huc.not_gt
  have hac : a ≤ K / 2 - c := by linarith
  have hKc : 0 < K / 2 - c := by linarith
  obtain ⟨t₁, ht₁, ht₁α⟩ : a / (K / 2 - c) ∈ rise '' Icc (1 / 2) 1 := by
    refine intermediate_value_Icc (by norm_num) contDiff_rise.continuous.continuousOn
      ⟨rise_half ▸ (div_pos ha0 hKc).le, ?_⟩
    rw [rise_of_ge (by norm_num : (3 / 4 : ℝ) ≤ 1), div_le_one hKc]
    exact hac
  have ht₁' : 1 / 2 < t₁ := by
    refine lt_of_le_of_ne ht₁.1 fun he => ?_
    rw [← he, rise_half] at ht₁α
    exact (div_pos ha0 hKc).ne ht₁α
  have hρ₁ : ρ t₁ = c := by
    simp only [hρ, ht₁α]
    rw [div_div_cancel₀ ha0.ne', sub_sub_cancel]
  have h01 : t₀ ≤ t₁ := by
    by_contra hcon
    have h1 := hρmono t₁ t₀ ht₁' (not_le.1 hcon).le
    linarith
  have hH₁ : w < H t₁ := by
    refine h'.trans_le ?_
    change bendScale * exp c ≤ bendWidth t₁ (ρ t₁)
    rw [hρ₁]
    rcases le_total (dip t₁) (1 / 2) with hd | hd
    · rw [bendWidth, gate_of_le hd, sub_zero, mul_one]
      exact le_add_of_nonneg_left (dip_nonneg _)
    · exact le_trans (by linarith) (dip_le_bendWidth t₁ c)
  obtain ⟨t, ht, htw⟩ := hcont t₁ ht₁' h01 hH₁
  have ht' : 1 / 2 < t := lt_of_lt_of_le ht₀' ht.1
  refine finish t ht' (ht.2.trans ht₁.2) htw (lt_of_le_of_ne
    ((hρmono t t₁ ht' ht.2).trans_eq hρ₁) fun he => ?_)
  have h2 : H t₁ ≤ H t ∨ bendScale * exp c ≤ H t := by
    right
    change bendScale * exp c ≤ bendWidth t (ρ t)
    rw [he]
    rcases le_total (dip t) (1 / 2) with hd | hd
    · rw [bendWidth, gate_of_le hd, sub_zero, mul_one]
      exact le_add_of_nonneg_left (dip_nonneg _)
    · exact le_trans (by linarith) (dip_le_bendWidth t c)
  rcases h2 with h2 | h2 <;> linarith

theorem exists_bend_eq {K : ℝ} (hK : 0 < K) {c w u : ℝ} (hc : c ≤ 0) (hw0 : 0 < w)
    (hw1 : w < 1) (h : u < c ∨ K - c < u ∨ w < bendScale * exp c) :
    ∃ t r : ℝ, 0 < t ∧ t < 1 ∧ r < c ∧ bend K (t, r) = (w, u) := by
  rcases le_total u (K / 2) with hu | hu
  · refine exists_bend_eq_of_le hK hc hw0 hw1 hu ?_
    rcases h with h | h | h
    · exact Or.inl h
    · linarith
    · exact Or.inr h
  · have h' : K - u < c ∨ w < bendScale * exp c := by
      rcases h with h | h | h
      · linarith
      · exact Or.inl (by linarith)
      · exact Or.inr h
    obtain ⟨t, r, ht0, ht1, hr, he⟩ :=
      exists_bend_eq_of_le hK hc hw0 hw1 (u := K - u) (by linarith) h'
    obtain ⟨e1, e2⟩ := Prod.mk.inj he
    refine ⟨1 - t, r, by linarith, by linarith, hr, Prod.ext ?_ ?_⟩
    · change bendWidth (1 - t) r = w
      rw [bendWidth_one_sub, e1]
    · change bendHeight K (1 - t) r = u
      rw [bendHeight_one_sub, e2, sub_sub_cancel]

end Novikov.Cap
