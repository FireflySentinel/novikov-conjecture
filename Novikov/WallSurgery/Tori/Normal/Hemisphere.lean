module

public import Novikov.WallSurgery.Tori.Cobordism
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Real
open scoped Nat ContDiff NNReal

namespace Novikov.WallSurgery.Tori

theorem contDiff_tsum_mul_pow {c : ℕ → ℝ} {A : ℝ} (hc : ∀ m, |c m| ≤ A ^ m / m !) :
    ContDiff ℝ ∞ fun x : ℝ => ∑' m, c m * x ^ m := by
  set p := FormalMultilinearSeries.ofScalars ℝ c with hp
  have hr : p.radius = ⊤ := by
    refine p.radius_eq_top_of_summable_norm fun r => ?_
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
      (Real.summable_pow_div_factorial (A * r))
    rw [hp, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, mul_pow]
    calc |c m| * (r : ℝ) ^ m ≤ A ^ m / m ! * (r : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right (hc m) (by positivity)
      _ = A ^ m * (r : ℝ) ^ m / m ! := by ring
  have h := (p.hasFPowerSeriesOnBall (hr ▸ ENNReal.zero_lt_top)).analyticOnNhd
  have h' : AnalyticOnNhd ℝ p.sum univ := fun x _ => h x (by simp [hr])
  have e : p.sum = fun x : ℝ => ∑' m, c m * x ^ m := funext fun x => by
    change ∑' m, p m (fun _ => x) = _
    exact tsum_congr fun m => by
      rw [hp, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  rw [← e]
  exact contDiffOn_univ.1 (h'.contDiffOn uniqueDiffOn_univ)

def hemiCos (x : ℝ) : ℝ := ∑' m : ℕ, (-1) ^ m * (π / 2) ^ (2 * m) / (2 * m) ! * x ^ m

def hemiSin (x : ℝ) : ℝ := ∑' m : ℕ, (-1) ^ m * (π / 2) ^ (2 * m + 1) / (2 * m + 1) ! * x ^ m

theorem contDiff_hemiCos : ContDiff ℝ ∞ hemiCos := by
  refine contDiff_tsum_mul_pow (A := (π / 2) ^ 2) fun m => ?_
  rw [abs_div, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (by positivity), Nat.abs_cast,
    pow_mul]
  gcongr
  omega

theorem contDiff_hemiSin : ContDiff ℝ ∞ hemiSin := by
  have h : ContDiff ℝ ∞ fun x : ℝ =>
      ∑' m : ℕ, (-1) ^ m * (π / 2) ^ (2 * m) / (2 * m + 1) ! * x ^ m := by
    refine contDiff_tsum_mul_pow (A := (π / 2) ^ 2) fun m => ?_
    rw [abs_div, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (by positivity), Nat.abs_cast,
      pow_mul]
    gcongr
    omega
  have e : hemiSin = fun x => π / 2 *
      ∑' m : ℕ, (-1) ^ m * (π / 2) ^ (2 * m) / (2 * m + 1) ! * x ^ m := funext fun x => by
    rw [hemiSin, ← tsum_mul_left]
    exact tsum_congr fun m => by ring
  rw [e]
  exact contDiff_const.mul h

theorem hemiCos_sq (t : ℝ) : hemiCos (t ^ 2) = cos (π / 2 * t) := by
  rw [Real.cos_eq_tsum, hemiCos]
  exact tsum_congr fun m => by
    rw [mul_pow, pow_mul t]
    ring

theorem hemiSin_sq_mul (t : ℝ) : hemiSin (t ^ 2) * t = sin (π / 2 * t) := by
  rw [Real.sin_eq_tsum, hemiSin, ← tsum_mul_right]
  exact tsum_congr fun m => by
    rw [mul_pow, pow_succ t (2 * m), pow_mul t]
    ring

theorem hemiSin_zero : hemiSin 0 = π / 2 := by
  rw [hemiSin, tsum_eq_single 0 fun m hm => by rw [zero_pow hm, mul_zero]]
  simp

theorem hemiSin_pos {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) : 0 < hemiSin x := by
  rcases h₀.eq_or_lt with rfl | h
  · rw [hemiSin_zero]
    positivity
  have ht : 0 < √x := sqrt_pos.2 h
  have ht1 : √x ≤ 1 := by
    rw [sqrt_le_one]
    exact h₁
  have e := hemiSin_sq_mul (√x)
  rw [sq_sqrt h₀] at e
  refine pos_of_mul_pos_left (a := hemiSin x) (b := √x) ?_ ht.le
  rw [e]
  refine sin_pos_of_pos_of_lt_pi (by positivity) ?_
  nlinarith [pi_pos]

theorem hemiCos_sq_add {x : ℝ} (h : 0 ≤ x) : hemiCos x ^ 2 + x * hemiSin x ^ 2 = 1 := by
  have e₁ := hemiCos_sq (√x)
  have e₂ := hemiSin_sq_mul (√x)
  rw [sq_sqrt h] at e₁ e₂
  have e₃ : x * hemiSin x ^ 2 = (hemiSin x * √x) ^ 2 := by
    rw [mul_pow, sq_sqrt h, mul_comm]
  rw [e₃, e₁, e₂, cos_sq_add_sin_sq]

theorem deriv_hemiCos {x : ℝ} (h : 0 ≤ x) : deriv hemiCos x = -(π / 4) * hemiSin x := by
  have hc : Continuous (deriv hemiCos) := contDiff_hemiCos.continuous_deriv (by simp)
  have hs : Continuous fun x => -(π / 4) * hemiSin x :=
    continuous_const.mul contDiff_hemiSin.continuous
  have he : EqOn (deriv hemiCos) (fun x => -(π / 4) * hemiSin x) (Ioi 0) := by
    intro y hy
    have hy0 : (0 : ℝ) < y := hy
    have ht : 0 < √y := sqrt_pos.2 hy0
    have h₁ : hemiCos =ᶠ[𝓝 y] fun z => cos (π / 2 * √z) := by
      filter_upwards [Ioi_mem_nhds hy0] with z hz
      rw [← hemiCos_sq, sq_sqrt (le_of_lt hz)]
    have h₂ : HasDerivAt (fun z => cos (π / 2 * √z))
        (-sin (π / 2 * √y) * (π / 2 * (1 / (2 * √y)))) y :=
      ((hasDerivAt_sqrt hy0.ne').const_mul (π / 2)).cos
    rw [h₁.deriv_eq, h₂.deriv]
    have e := hemiSin_sq_mul (√y)
    rw [sq_sqrt hy0.le] at e
    rw [← e]
    field_simp
    ring
  have := he.closure hc hs
  rw [closure_Ioi] at this
  exact this h

variable {k : ℕ}

def hemiBall (s : ℝ) (v : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => hemiSin (‖v‖ ^ 2) * v i)
    (s * hemiCos (‖v‖ ^ 2)))

def initCoords : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin k => ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => PiLp.proj 2 (fun _ : Fin (k + 1) => ℝ) i.castSucc)

theorem initCoords_apply (x : EuclideanSpace ℝ (Fin (k + 1))) (i : Fin k) :
    initCoords x i = x i.castSucc := rfl

theorem initCoords_hemiBall (s : ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    initCoords (hemiBall s v) = hemiSin (‖v‖ ^ 2) • v :=
  PiLp.ext fun i => by
    rw [initCoords_apply]
    change Fin.snoc (α := fun _ => ℝ) (fun i => hemiSin (‖v‖ ^ 2) * v i) _ i.castSucc = _
    rw [Fin.snoc_castSucc]
    rfl

theorem hemiBall_last (s : ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    hemiBall s v (Fin.last k) = s * hemiCos (‖v‖ ^ 2) := by
  change Fin.snoc (α := fun _ => ℝ) (fun i => hemiSin (‖v‖ ^ 2) * v i) _ (Fin.last k) = _
  rw [Fin.snoc_last]

theorem norm_sq_eq_init_add_last (x : EuclideanSpace ℝ (Fin (k + 1))) :
    ‖x‖ ^ 2 = ‖initCoords x‖ ^ 2 + x (Fin.last k) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  rfl

theorem eq_of_initCoords_eq {x y : EuclideanSpace ℝ (Fin (k + 1))}
    (h : initCoords x = initCoords y) (hl : x (Fin.last k) = y (Fin.last k)) : x = y :=
  PiLp.ext fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hl
    · exact congrArg (fun z : EuclideanSpace ℝ (Fin k) => z j) h

theorem norm_hemiBall {s : ℝ} (hs : s ^ 2 = 1) (v : EuclideanSpace ℝ (Fin k)) :
    ‖hemiBall s v‖ = 1 := by
  have h : ‖hemiBall s v‖ ^ 2 = 1 := by
    rw [norm_sq_eq_init_add_last, initCoords_hemiBall, hemiBall_last, norm_smul, mul_pow, mul_pow,
      Real.norm_eq_abs, sq_abs, hs, one_mul, add_comm, mul_comm (hemiSin _ ^ 2)]
    exact hemiCos_sq_add (sq_nonneg _)
  exact (sq_eq_one_iff.1 h).resolve_right fun e => by
    have := norm_nonneg (hemiBall s v)
    linarith

theorem reflectedHemisphere_eq_hemiBall (v : EuclideanSpace ℝ (Fin k)) :
    reflectedHemisphere v = hemiBall (-1) v := by
  refine congrArg (WithLp.toLp 2) (congrArg₂ (Fin.snoc (α := fun _ => ℝ)) (funext fun i => ?_) ?_)
  · rcases eq_or_ne v 0 with rfl | h
    · simp
    rw [← hemiSin_sq_mul, mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 h)]
  · rw [hemiCos_sq, neg_one_mul]

theorem hemisphere_eq_hemiBall (v : EuclideanSpace ℝ (Fin k)) :
    hemisphere v = hemiBall 1 v := by
  refine congrArg (WithLp.toLp 2) (congrArg₂ (Fin.snoc (α := fun _ => ℝ)) (funext fun i => ?_) ?_)
  · rcases eq_or_ne v 0 with rfl | h
    · simp
    rw [← hemiSin_sq_mul, mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 h)]
  · rw [hemiCos_sq, one_mul]

theorem contDiff_hemiBall (s : ℝ) : ContDiff ℝ ∞ (hemiBall (k := k) s) := by
  refine (contDiff_piLp 2).2 fun i => ?_
  have hn : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin k) => ‖v‖ ^ 2 := contDiff_norm_sq ℝ
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [hemiBall, Fin.snoc_last]
    exact contDiff_const.mul (contDiff_hemiCos.comp hn)
  · simp only [hemiBall, Fin.snoc_castSucc]
    exact (contDiff_hemiSin.comp hn).mul (contDiff_piLp_apply 2)

theorem injective_fderiv_hemiBall {s : ℝ} (hs : s ≠ 0) {v : EuclideanSpace ℝ (Fin k)}
    (hv : ‖v‖ ≤ 1) : Injective (fderiv ℝ (hemiBall s) v) := by
  have h1 : ‖v‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hv
  have hS : 0 < hemiSin (‖v‖ ^ 2) := hemiSin_pos (sq_nonneg _) h1
  have hd : HasFDerivAt (hemiBall s) (fderiv ℝ (hemiBall s) v) v :=
    ((contDiff_hemiBall s).differentiable (by simp) v).hasFDerivAt
  have hn : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin k) => ‖v‖ ^ 2) (2 • innerSL ℝ v) v :=
    (hasStrictFDerivAt_norm_sq v).hasFDerivAt
  refine (injective_iff_map_eq_zero _).2 fun δ hδ => ?_
  have hc : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin k) => s * hemiCos (‖w‖ ^ 2))
      (s • (deriv hemiCos (‖v‖ ^ 2) • (2 • innerSL ℝ v))) v :=
    ((contDiff_hemiCos.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt v hn).const_mul s
  have hl : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin k) => s * hemiCos (‖w‖ ^ 2))
      ((PiLp.proj 2 (fun _ : Fin (k + 1) => ℝ) (Fin.last k)).comp (fderiv ℝ (hemiBall s) v)) v := by
    refine (((PiLp.proj 2 (fun _ : Fin (k + 1) => ℝ) (Fin.last k)).hasFDerivAt).comp v hd)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    exact (hemiBall_last s w).symm
  have hi : inner ℝ v δ = 0 := by
    have e := DFunLike.congr_fun (hc.unique hl) δ
    change s * (deriv hemiCos (‖v‖ ^ 2) * (2 • inner ℝ v δ)) =
      (fderiv ℝ (hemiBall s) v δ) (Fin.last k) at e
    rw [hδ, PiLp.zero_apply, deriv_hemiCos (sq_nonneg _), two_nsmul] at e
    have h2 : -(π / 4) * hemiSin (‖v‖ ^ 2) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.2 (by positivity)) hS.ne'
    rcases mul_eq_zero.1 e with e | e
    · exact absurd e hs
    rcases mul_eq_zero.1 e with e | e
    · exact absurd e h2
    linarith
  have hS' : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin k) => hemiSin (‖w‖ ^ 2))
      (deriv hemiSin (‖v‖ ^ 2) • (2 • innerSL ℝ v)) v :=
    (contDiff_hemiSin.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt v hn
  have hw : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin k) => hemiSin (‖w‖ ^ 2) • w)
      (initCoords.comp (fderiv ℝ (hemiBall s) v)) v := by
    refine ((initCoords (k := k)).hasFDerivAt.comp v hd).congr_of_eventuallyEq
      (Eventually.of_forall fun w => ?_)
    exact (initCoords_hemiBall s w).symm
  have e := DFunLike.congr_fun ((hS'.smul (hasFDerivAt_id v)).unique hw) δ
  change hemiSin (‖v‖ ^ 2) • δ + (deriv hemiSin (‖v‖ ^ 2) * (2 • inner ℝ v δ)) • v =
    initCoords (fderiv ℝ (hemiBall s) v δ) at e
  rw [hδ, map_zero, hi, smul_zero, mul_zero, zero_smul, add_zero] at e
  exact (smul_eq_zero.1 e).resolve_left hS.ne'

def discArcsin (x : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  (2 / π * arcsin ‖x‖ / ‖x‖) • x

theorem norm_discArcsin (x : EuclideanSpace ℝ (Fin k)) : ‖discArcsin x‖ = 2 / π * arcsin ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | h
  · simp [discArcsin]
  have ha : 0 ≤ arcsin ‖x‖ := arcsin_nonneg.2 (norm_nonneg _)
  rw [discArcsin, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 h)]

theorem norm_discArcsin_le (x : EuclideanSpace ℝ (Fin k)) : ‖discArcsin x‖ ≤ 1 := by
  rw [norm_discArcsin, div_mul_eq_mul_div, div_le_one pi_pos]
  linarith [arcsin_le_pi_div_two ‖x‖]

theorem continuous_discArcsin : Continuous (discArcsin (k := k)) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases eq_or_ne x 0 with rfl | h
  · have h0 : discArcsin (0 : EuclideanSpace ℝ (Fin k)) = 0 := by simp [discArcsin]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_discArcsin]
    have hc : Continuous fun y : EuclideanSpace ℝ (Fin k) => 2 / π * arcsin ‖y‖ :=
      continuous_const.mul (continuous_arcsin.comp continuous_norm)
    simpa using hc.tendsto 0
  · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 h
    exact (((continuousAt_const.mul (continuous_arcsin.comp continuous_norm).continuousAt).div
      continuous_norm.continuousAt hn).smul continuousAt_id)

theorem discArcsin_initCoords_hemiBall (s : ℝ) {v : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ ≤ 1) :
    discArcsin (initCoords (hemiBall s v)) = v := by
  rcases eq_or_ne v 0 with rfl | h
  · simp [initCoords_hemiBall, discArcsin]
  have h1 : ‖v‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hv
  have hS : 0 < hemiSin (‖v‖ ^ 2) := hemiSin_pos (sq_nonneg _) h1
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 h
  have e : ‖initCoords (hemiBall s v)‖ = sin (π / 2 * ‖v‖) := by
    rw [initCoords_hemiBall, norm_smul, Real.norm_of_nonneg hS.le, hemiSin_sq_mul]
  have ha : arcsin (sin (π / 2 * ‖v‖)) = π / 2 * ‖v‖ := by
    have h0 := norm_nonneg v
    refine arcsin_sin (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
  rw [discArcsin, e, ha, initCoords_hemiBall, smul_smul, ← hemiSin_sq_mul]
  have e2 : 2 / π * (π / 2 * ‖v‖) / (hemiSin (‖v‖ ^ 2) * ‖v‖) * hemiSin (‖v‖ ^ 2) = 1 := by
    field_simp
  rw [e2, one_smul]

theorem initCoords_hemiBall_discArcsin (s : ℝ) {x : EuclideanSpace ℝ (Fin k)} (hx : ‖x‖ ≤ 1) :
    initCoords (hemiBall s (discArcsin x)) = x := by
  rcases eq_or_ne x 0 with rfl | h
  · simp [initCoords_hemiBall, discArcsin]
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 h
  have ha : 0 < arcsin ‖x‖ := arcsin_pos.2 (norm_pos_iff.2 h)
  have e := hemiSin_sq_mul (2 / π * arcsin ‖x‖)
  have e1 : π / 2 * (2 / π * arcsin ‖x‖) = arcsin ‖x‖ := by field_simp
  rw [e1, sin_arcsin (by linarith [norm_nonneg x]) hx] at e
  rw [initCoords_hemiBall, norm_discArcsin, discArcsin, smul_smul]
  have e2 : hemiSin ((2 / π * arcsin ‖x‖) ^ 2) * (2 / π * arcsin ‖x‖ / ‖x‖) = 1 := by
    rw [← mul_div_assoc, e, div_self hn]
  rw [e2, one_smul]

theorem hemiCos_discArcsin (x : EuclideanSpace ℝ (Fin k)) :
    hemiCos (‖discArcsin x‖ ^ 2) = √(1 - ‖x‖ ^ 2) := by
  rw [hemiCos_sq, norm_discArcsin]
  have e1 : π / 2 * (2 / π * arcsin ‖x‖) = arcsin ‖x‖ := by field_simp
  rw [e1, cos_arcsin]

theorem injective_fderiv_initCoords_hemiBall {s : ℝ} (hs : s ^ 2 = 1) {v : EuclideanSpace ℝ (Fin k)}
    (hv : ‖v‖ < 1) : Injective (fderiv ℝ (fun w => initCoords (hemiBall s w)) v) := by
  have hd : HasFDerivAt (hemiBall s) (fderiv ℝ (hemiBall s) v) v :=
    ((contDiff_hemiBall s).differentiable (by simp) v).hasFDerivAt
  have hi : HasFDerivAt (fun w => initCoords (hemiBall s w))
      (initCoords.comp (fderiv ℝ (hemiBall s) v)) v := initCoords.hasFDerivAt.comp v hd
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  rw [hi.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun δ hδ => ?_
  refine (injective_iff_map_eq_zero _).1 (injective_fderiv_hemiBall hs0 hv.le) δ ?_
  set d := fderiv ℝ (hemiBall s) v δ with hd'
  have h0 : initCoords d = 0 := hδ
  have hn : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin k) => ‖hemiBall s w‖ ^ 2)
      (2 • (innerSL ℝ (hemiBall s v)).comp (fderiv ℝ (hemiBall s) v)) v := hd.norm_sq
  have hc : (fun w : EuclideanSpace ℝ (Fin k) => ‖hemiBall s w‖ ^ 2) = fun _ => 1 :=
    funext fun w => by rw [norm_hemiBall hs, one_pow]
  rw [hc] at hn
  have h1 : inner ℝ (hemiBall s v) d = 0 := by
    have e := DFunLike.congr_fun (hn.unique (hasFDerivAt_const (1 : ℝ) v)) δ
    change 2 • inner ℝ (hemiBall s v) d = 0 at e
    rw [two_nsmul] at e
    linarith
  have h2 : inner ℝ (hemiBall s v) d = hemiBall s v (Fin.last k) * d (Fin.last k) := by
    have h3 : ∀ j : Fin k, d j.castSucc = 0 := fun j =>
      congrArg (fun z : EuclideanSpace ℝ (Fin k) => z j) h0
    rw [PiLp.inner_apply, Fin.sum_univ_castSucc, Finset.sum_eq_zero fun j _ => by
      rw [h3, inner_zero_right], zero_add]
    exact (RCLike.inner_apply' _ _).trans (by rw [conj_trivial])
  have hC : hemiBall s v (Fin.last k) ≠ 0 := by
    rw [hemiBall_last, hemiCos_sq]
    refine mul_ne_zero hs0 (cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'
    · nlinarith [pi_pos, norm_nonneg v]
    · nlinarith [pi_pos]
  have h4 : d (Fin.last k) = 0 := by
    rw [h1] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left hC
  exact eq_of_initCoords_eq (by rw [h0, map_zero]) h4

theorem contDiffAt_discArcsin {x : EuclideanSpace ℝ (Fin k)} (hx : ‖x‖ < 1) :
    ContDiffAt ℝ ∞ discArcsin x := by
  set f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) :=
    fun w => initCoords (hemiBall 1 w) with hf
  set v := discArcsin x with hv
  have hv1 : ‖v‖ < 1 := by
    rw [hv, norm_discArcsin, div_mul_eq_mul_div, div_lt_one pi_pos]
    have h : arcsin ‖x‖ < π / 2 := arcsin_lt_pi_div_two.2 hx
    linarith
  have hfv : f v = x := initCoords_hemiBall_discArcsin 1 hx.le
  have hfs : ContDiffAt ℝ ∞ f v := initCoords.contDiff.contDiffAt.comp v (contDiff_hemiBall 1).contDiffAt
  have hinj : Injective (fderiv ℝ f v) := injective_fderiv_initCoords_hemiBall (one_pow 2) hv1
  have hbij : Bijective (fderiv ℝ f v) :=
    ⟨hinj, (LinearMap.injective_iff_surjective (f := (fderiv ℝ f v).toLinearMap)).1 hinj⟩
  set d := (LinearEquiv.ofBijective (fderiv ℝ f v).toLinearMap hbij).toContinuousLinearEquiv with hd
  have hd' : HasFDerivAt f (d : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) v :=
    (hfs.differentiableAt (by simp)).hasFDerivAt
  have hstrict := hfs.hasStrictFDerivAt' hd' (by simp)
  set ι := hfs.localInverse hd' (by simp) with hι
  have hιs : ContDiffAt ℝ ∞ ι (f v) := hfs.to_localInverse hd' (by simp)
  have hι0 : ι (f v) = v := hfs.localInverse_apply_image hd' (by simp)
  have hιr : ∀ᶠ z in 𝓝 (f v), f (ι z) = z := hstrict.eventually_right_inverse
  rw [hfv] at hιs hι0 hιr
  have hlt : ∀ᶠ z in 𝓝 x, ‖ι z‖ < 1 :=
    hιs.continuousAt.norm.eventually_lt_const (show ‖ι x‖ < 1 by rw [hι0]; exact hv1)
  refine hιs.congr_of_eventuallyEq ?_
  filter_upwards [hιr, hlt] with z h₁ h₂
  calc discArcsin z = discArcsin (f (ι z)) := by rw [h₁]
    _ = ι z := discArcsin_initCoords_hemiBall 1 h₂.le

end Novikov.WallSurgery.Tori
