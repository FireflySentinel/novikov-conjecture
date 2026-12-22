module

public import Novikov.WallSurgery.Immersion.CellStepFamily
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section

noncomputable section

open Set Function Metric Topology Novikov.WallSurgery.Smale Real
open scoped ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery

theorem exists_radialCompression (n : ℕ) : ∃ r : 𝔼 n → 𝔼 n, ContDiff ℝ ∞ r ∧
    (∀ x, ‖x‖ ≤ 1 / 2 → r x = x) ∧ (∀ x, ‖r x‖ < 1) ∧ ∀ x, Injective (fderiv ℝ r x) := by
  set lam : ℝ → ℝ := fun u => smoothTransition (4 * u - 1) with hlam
  set w : ℝ → ℝ := fun u => (1 - lam u) + lam u * (4 * (1 + u ^ 2))⁻¹ with hw
  have hlams : ContDiff ℝ ∞ lam :=
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hes : ContDiff ℝ ∞ fun u : ℝ => (4 * (1 + u ^ 2))⁻¹ :=
    (contDiff_const.mul (contDiff_const.add (contDiff_id.pow 2))).inv fun u => by positivity
  have hws : ContDiff ℝ ∞ w := (contDiff_const.sub hlams).add (hlams.mul hes)
  have hlam0 : ∀ u ≤ 1 / 4, lam u = 0 := fun u hu =>
    smoothTransition.zero_of_nonpos (by linarith)
  have hlam1 : ∀ u, 1 / 2 ≤ u → lam u = 1 := fun u hu =>
    smoothTransition.one_of_one_le (by linarith)
  have he1 : ∀ u : ℝ, (4 * (1 + u ^ 2))⁻¹ ≤ 1 := fun u =>
    inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg u])
  have he0 : ∀ u : ℝ, 0 < (4 * (1 + u ^ 2))⁻¹ := fun u => by positivity
  have hwpos : ∀ u, 0 < w u := fun u => by
    have h1 : 0 ≤ lam u := smoothTransition.nonneg _
    have h2 : lam u ≤ 1 := smoothTransition.le_one _
    rcases h1.lt_or_eq with h | h
    · have := mul_pos h (he0 u)
      simp only [hw]
      linarith
    · simp only [hw, ← h]
      norm_num
  have hw1 : ∀ u, w u ≤ 1 := fun u => by
    have h1 : 0 ≤ lam u := smoothTransition.nonneg _
    have := mul_le_mul_of_nonneg_left (he1 u) h1
    simp only [hw]
    linarith
  set g : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, w u with hg
  have hgd : ∀ s, HasDerivAt g (w s) s := fun s =>
    (hws.continuous.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hgs : ContDiff ℝ ∞ g := by
    refine contDiff_infty_iff_deriv.2 ⟨fun s => (hgd s).differentiableAt, ?_⟩
    rw [show deriv g = w from funext fun s => (hgd s).deriv]
    exact hws
  have hg0 : g 0 = 0 := intervalIntegral.integral_same
  have hgid : ∀ s ≤ 1 / 4, g s = s := fun s hs => by
    have h : ∀ u ∈ uIcc 0 s, w u = 1 := fun u hu => by
      have h4 : u ≤ 1 / 4 := hu.2.trans (max_le (by norm_num) hs)
      simp only [hw, hlam0 u h4]
      norm_num
    change ∫ u in (0 : ℝ)..s, w u = s
    rw [intervalIntegral.integral_congr h, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_one]
  have hgm : StrictMono g := strictMono_of_hasDerivAt_pos hgd hwpos
  have hghalf : ∀ s, s ≤ 1 / 2 → g s ≤ 1 / 2 := fun s hs => by
    refine (hgm.monotone hs).trans ?_
    have h : ∫ u in (0 : ℝ)..(1 / 2), w u ≤ ∫ _ in (0 : ℝ)..(1 / 2), (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by norm_num) (hws.continuous.intervalIntegrable _ _)
        intervalIntegrable_const fun u _ => hw1 u
    rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h
  have hg1 : ∀ s, g s < 1 := fun s => by
    rcases le_or_gt s (1 / 2) with hs | hs
    · exact (hghalf s hs).trans_lt (by norm_num)
    have h : g s - g (1 / 2) = arctan s / 4 - arctan (1 / 2) / 4 := by
      change (∫ u in (0 : ℝ)..s, w u) - (∫ u in (0 : ℝ)..(1 / 2), w u) = _
      rw [intervalIntegral.integral_interval_sub_left (hws.continuous.intervalIntegrable _ _)
        (hws.continuous.intervalIntegrable _ _)]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => arctan u / 4)
        (fun u hu => ?_) (hws.continuous.intervalIntegrable _ _)
      rw [uIcc_of_le hs.le] at hu
      have h1 : w u = 1 / (1 + u ^ 2) / 4 := by
        simp only [hw, hlam1 u hu.1]
        field_simp
        ring
      rw [h1]
      exact (hasDerivAt_arctan u).div_const 4
    have h2 := arctan_lt_pi_div_two s
    have h3 : 0 ≤ arctan (1 / 2) := arctan_nonneg.2 (by norm_num)
    have h4 := pi_le_four
    have h5 := hghalf (1 / 2) le_rfl
    linarith
  set Q : ℝ → ℝ := fun s => if s ≤ 1 / 8 then 1 else g s / s with hQ
  have hQ1 : ∀ s ≤ 1 / 4, Q s = 1 := fun s hs => by
    simp only [hQ]
    split_ifs with h
    · rfl
    · rw [hgid s hs, div_self]
      exact ne_of_gt (lt_trans (by norm_num) (not_le.1 h))
  have hsQ : ∀ s, s * Q s = g s := fun s => by
    rcases le_or_gt s (1 / 4) with h | h
    · rw [hQ1 s h, mul_one, hgid s h]
    · have h8 : ¬s ≤ 1 / 8 := by linarith
      simp only [hQ, ite_eq_right h8]
      rw [mul_div_cancel₀]
      linarith
  have hQpos : ∀ s, 0 < Q s := fun s => by
    rcases le_or_gt s (1 / 4) with h | h
    · rw [hQ1 s h]
      exact one_pos
    · have h8 : ¬s ≤ 1 / 8 := by linarith
      simp only [hQ, ite_eq_right h8]
      refine div_pos ?_ (by linarith)
      exact hg0 ▸ hgm (by linarith)
  have hQs : ContDiff ℝ ∞ Q := contDiff_iff_contDiffAt.2 fun s => by
    rcases lt_or_ge s (1 / 4) with h | h
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with u hu
      exact hQ1 u (le_of_lt hu)
    · refine (hgs.contDiffAt.div contDiffAt_id (show s ≠ 0 by linarith)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (show (1 : ℝ) / 8 < s by linarith)] with u hu
      exact ite_eq_right (not_le.2 hu)
  set f : ℝ → ℝ := fun s => √(Q s) with hf
  have hfs : ContDiff ℝ ∞ f := hQs.sqrt fun s => (hQpos s).ne'
  have hfpos : ∀ s, 0 < f s := fun s => sqrt_pos.2 (hQpos s)
  have hfd : ∀ s, HasDerivAt f (deriv f s) s := fun s =>
    (hfs.differentiable (by simp) s).hasDerivAt
  have hkey : ∀ s, f s + 2 * s * deriv f s ≠ 0 := fun s h => by
    have h1 : HasDerivAt (fun u => u * (f u * f u))
        (1 * (f s * f s) + s * (deriv f s * f s + f s * deriv f s)) s :=
      (hasDerivAt_id s).mul ((hfd s).mul (hfd s))
    have h2 : (fun u => u * (f u * f u)) = g := funext fun u => by
      rw [← hsQ u]
      exact congrArg (u * ·) (mul_self_sqrt (hQpos u).le)
    rw [h2] at h1
    have h3 := h1.unique (hgd s)
    have h4 : w s = f s * (f s + 2 * s * deriv f s) := by
      rw [← h3]
      ring
    rw [h, mul_zero] at h4
    exact (hwpos s).ne' h4
  refine ⟨fun x => f (‖x‖ ^ 2) • x, (hfs.comp (contDiff_norm_sq ℝ)).smul contDiff_id,
    fun x hx => ?_, fun x => ?_, fun x => ?_⟩
  · have h : ‖x‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg x]
    change √(Q (‖x‖ ^ 2)) • x = x
    rw [hQ1 _ h, sqrt_one, one_smul]
  · have h : ‖f (‖x‖ ^ 2) • x‖ ^ 2 < 1 := by
      rw [norm_smul, Real.norm_of_nonneg (hfpos _).le, mul_pow]
      change √(Q (‖x‖ ^ 2)) ^ 2 * ‖x‖ ^ 2 < 1
      rw [sq_sqrt (hQpos _).le, mul_comm, hsQ]
      exact hg1 _
    exact (sq_lt_one_iff₀ (norm_nonneg _)).1 h
  · have hd : HasFDerivAt (fun x : 𝔼 n => f (‖x‖ ^ 2) • x)
        (f (‖x‖ ^ 2) • ContinuousLinearMap.id ℝ (𝔼 n) +
          (deriv f (‖x‖ ^ 2) • (2 • innerSL ℝ x)).smulRight x) x :=
      ((hfd _).comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt).smul (hasFDerivAt_id x)
    rw [hd.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 : f (‖x‖ ^ 2) • v + (deriv f (‖x‖ ^ 2) * (2 * ⟪x, v⟫)) • x = 0 := by
      refine Eq.trans ?_ hv
      change _ = f (‖x‖ ^ 2) • v + (deriv f (‖x‖ ^ 2) * (2 • ⟪x, v⟫)) • x
      rw [nsmul_eq_mul, Nat.cast_ofNat]
    have h2 : ⟪x, v⟫ = 0 := by
      have h3 := congrArg (fun y => ⟪x, y⟫) h1
      simp only [inner_add_right, inner_smul_right, inner_zero_right,
        real_inner_self_eq_norm_sq] at h3
      have h4 : ⟪x, v⟫ * (f (‖x‖ ^ 2) + 2 * ‖x‖ ^ 2 * deriv f (‖x‖ ^ 2)) = 0 := by
        rw [← h3]
        ring
      exact (mul_eq_zero.1 h4).resolve_right (hkey _)
    rw [h2, mul_zero, mul_zero, zero_smul, add_zero] at h1
    exact (smul_eq_zero.1 h1).resolve_left (hfpos _).ne'

end Novikov.WallSurgery
