module

public import Novikov.WallSurgery.Immersion.Cell
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

noncomputable section

open Set Function Metric Module Topology Novikov.WallSurgery.Smale
open scoped ContDiff unitInterval

namespace Novikov.WallSurgery

variable {i n m : ℕ} {c B : ℝ}

def powerSum (m : ℕ) (y : 𝔼 i) : ℝ := ∑ j, y j ^ (2 * (m + 1))

def powerNorm (m : ℕ) (y : 𝔼 i) : ℝ := powerSum m y ^ ((2 * (m + 1) : ℝ)⁻¹)

theorem powerSum_nonneg (y : 𝔼 i) : 0 ≤ powerSum m y :=
  Finset.sum_nonneg fun _ _ => (even_two_mul (m + 1)).pow_nonneg _

theorem powerSum_pos {y : 𝔼 i} (hy : y ≠ 0) : 0 < powerSum m y := by
  obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := by
    by_contra h
    push Not at h
    exact hy (PiLp.ext h)
  exact Finset.sum_pos' (fun k _ => (even_two_mul (m + 1)).pow_nonneg _)
    ⟨j, Finset.mem_univ _, (even_two_mul (m + 1)).pow_pos hj⟩

theorem powerNorm_pos {y : 𝔼 i} (hy : y ≠ 0) : 0 < powerNorm m y :=
  Real.rpow_pos_of_pos (powerSum_pos hy) _

theorem powerNorm_pow (y : 𝔼 i) : powerNorm m y ^ (2 * (m + 1)) = powerSum m y := by
  have h : ((2 * (m + 1) : ℝ)⁻¹) = (((2 * (m + 1) : ℕ) : ℝ))⁻¹ := by push_cast; ring
  rw [powerNorm, h, Real.rpow_inv_natCast_pow (powerSum_nonneg y) (by omega)]

theorem abs_le_powerNorm (y : 𝔼 i) (j : Fin i) : |y j| ≤ powerNorm m y := by
  have h0 : 0 ≤ powerNorm (i := i) m y := Real.rpow_nonneg (powerSum_nonneg y) _
  refine (pow_le_pow_iff_left₀ (abs_nonneg _) h0 (show 2 * (m + 1) ≠ 0 by omega)).1 ?_
  rw [powerNorm_pow, (even_two_mul (m + 1)).pow_abs]
  exact Finset.single_le_sum (f := fun k => y k ^ (2 * (m + 1)))
    (fun k _ => (even_two_mul (m + 1)).pow_nonneg _) (Finset.mem_univ j)

theorem powerNorm_le {y : 𝔼 i} {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (h : ∀ j, |y j| ≤ a)
    (hi : (i : ℝ) ≤ r ^ (2 * (m + 1))) : powerNorm m y ≤ r * a := by
  have h0 : 0 ≤ powerNorm (i := i) m y := Real.rpow_nonneg (powerSum_nonneg y) _
  refine (pow_le_pow_iff_left₀ h0 (mul_nonneg hr ha) (show 2 * (m + 1) ≠ 0 by omega)).1 ?_
  rw [powerNorm_pow, mul_pow]
  refine le_trans (Finset.sum_le_card_nsmul _ _ (a ^ (2 * (m + 1))) fun j _ => ?_) ?_
  · rw [← (even_two_mul (m + 1)).pow_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h j) _
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hi (pow_nonneg ha _)

theorem powerNorm_le_norm (y : 𝔼 i) : powerNorm m y ≤ ‖y‖ := by
  have h0 : 0 ≤ powerNorm (i := i) m y := Real.rpow_nonneg (powerSum_nonneg y) _
  refine (pow_le_pow_iff_left₀ h0 (norm_nonneg _) (show 2 * (m + 1) ≠ 0 by omega)).1 ?_
  rw [powerNorm_pow]
  have h1 : ∀ j, y j ^ (2 * (m + 1)) ≤ y j ^ 2 * (‖y‖ ^ 2) ^ m := by
    intro j
    have h2 : y j ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (f := fun k => y k ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ j)
    rw [pow_mul, pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) h2 _) (sq_nonneg _)
  refine (Finset.sum_le_sum fun j _ => h1 j).trans_eq ?_
  rw [← Finset.sum_mul, ← EuclideanSpace.real_norm_sq_eq, ← pow_succ', ← pow_mul]

theorem powerNorm_smul {s : ℝ} (hs : 0 ≤ s) (y : 𝔼 i) :
    powerNorm m (s • y) = s * powerNorm m y := by
  have h0 : ∀ w : 𝔼 i, 0 ≤ powerNorm m w := fun w => Real.rpow_nonneg (powerSum_nonneg w) _
  refine (pow_left_inj₀ (h0 _) (mul_nonneg hs (h0 _)) (show 2 * (m + 1) ≠ 0 by omega)).1 ?_
  rw [mul_pow, powerNorm_pow, powerNorm_pow, powerSum, powerSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    change (s * y j) ^ (2 * (m + 1)) = _
    rw [mul_pow]

theorem contDiffAt_powerNorm {y : 𝔼 i} (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (powerNorm (i := i) m) y := by
  have h1 : ContDiff ℝ ∞ (powerSum (i := i) m) := by
    refine ContDiff.sum fun j _ => ?_
    exact (contDiff_euclidean.1 (contDiff_id (E := 𝔼 i)) j).pow _
  have h2 : ContDiffAt ℝ ∞ (powerSum (i := i) m) y := h1.contDiffAt
  exact h2.rpow_const_of_ne (powerSum_pos hy).ne'

def cubeStep (t : ℝ) : ℝ := radialStep (2 * t)

theorem contDiff_cubeStep : ContDiff ℝ ∞ cubeStep :=
  (contDiff_radialStep (n := ⊤)).comp (contDiff_const.mul contDiff_id)

theorem monotone_cubeStep : Monotone cubeStep := fun a b h => by
  have : Monotone radialStep := fun x y hxy =>
    Real.smoothTransition.monotone (by linarith)
  exact this (by linarith)

theorem exists_cubeStep_bound : ∃ B : ℝ, 0 < B ∧ ∀ t, 0 ≤ t → cubeStep t + t * deriv cubeStep t ≤ B := by
  have hc : Continuous (deriv cubeStep) := contDiff_cubeStep.continuous_deriv (by simp)
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (left_mem_Icc.2 zero_le_one))
  refine ⟨K + 1, by linarith, fun t ht => ?_⟩
  have h1 : cubeStep t ≤ 1 := (radialStep_mem_Icc _).2
  have h2 : t * deriv cubeStep t ≤ K := by
    rcases le_or_gt t 1 with h | h
    · have h3 := hK t ⟨ht, h⟩
      rw [Real.norm_eq_abs] at h3
      have h4 := abs_le.1 h3
      calc t * deriv cubeStep t ≤ t * K := mul_le_mul_of_nonneg_left h4.2 ht
        _ ≤ 1 * K := mul_le_mul_of_nonneg_right h hK0
        _ = K := one_mul K
    · have h3 : cubeStep =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds h] with s hs
        exact radialStep_of_ge (by linarith [mem_Ioi.1 hs])
      rw [h3.deriv_eq, deriv_const, mul_zero]
      exact hK0
  linarith

def cubeFactor (m : ℕ) (c : ℝ) (y : 𝔼 i) : ℝ :=
  1 + cubeStep ‖y‖ * (c * ‖y‖ / powerNorm m y - 1)

def cubeMap (m : ℕ) (c : ℝ) (y : 𝔼 i) : 𝔼 i := cubeFactor m c y • y

theorem cubeFactor_of_le {y : 𝔼 i} (hy : ‖y‖ ≤ 1 / 6) : cubeFactor m c y = 1 := by
  have h : cubeStep ‖y‖ = 0 := radialStep_of_le (by linarith)
  rw [cubeFactor, h, zero_mul, add_zero]

theorem cubeFactor_of_ge {y : 𝔼 i} (hy : 1 / 3 ≤ ‖y‖) :
    cubeFactor m c y = c * ‖y‖ / powerNorm m y := by
  have h : cubeStep ‖y‖ = 1 := radialStep_of_ge (by linarith)
  rw [cubeFactor, h, one_mul, add_sub_cancel]

theorem cubeFactor_pos (hc0 : 0 < c) (hc1 : c ≤ 1) (y : 𝔼 i) : 0 < cubeFactor m c y := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [cubeFactor_of_le (by simp)]
    exact one_pos
  have hp := powerNorm_pos (m := m) hy
  have h1 : c ≤ c * ‖y‖ / powerNorm m y := by
    rw [le_div_iff₀ hp]
    exact mul_le_mul_of_nonneg_left (powerNorm_le_norm y) hc0.le
  have h2 := (radialStep_mem_Icc (2 * ‖y‖)).1
  have h3 := (radialStep_mem_Icc (2 * ‖y‖)).2
  unfold cubeFactor cubeStep
  nlinarith

theorem contDiff_cubeMap : ContDiff ℝ ∞ (cubeMap (i := i) m c) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  rcases eq_or_ne y 0 with rfl | hy
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : 𝔼 i) (show (0 : ℝ) < 1 / 6 by norm_num)] with w hw
    change cubeFactor m c w • w = w
    rw [cubeFactor_of_le (mem_ball_zero_iff.1 hw).le, one_smul]
  have hn : ContDiffAt ℝ ∞ (fun y : 𝔼 i => ‖y‖) y := contDiffAt_id.norm ℝ hy
  have h : ContDiffAt ℝ ∞ (cubeFactor (i := i) m c) y :=
    contDiffAt_const.add ((contDiff_cubeStep.contDiffAt.comp y hn).mul
      (((contDiffAt_const.mul hn).div (contDiffAt_powerNorm hy) (powerNorm_pos hy).ne').sub
        contDiffAt_const))
  have h' : ContDiffAt ℝ ∞ (id : 𝔼 i → 𝔼 i) y := contDiffAt_id
  exact h.smul h'

theorem cubeFactor_ray {u : 𝔼 i} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 < t) :
    cubeFactor m c (t • u) = 1 + cubeStep t * (c / powerNorm m u - 1) := by
  have hn : ‖t • u‖ = t := by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg ht.le]
  rw [cubeFactor, hn, powerNorm_smul ht.le, show c * t / (t * powerNorm m u) =
    c / powerNorm m u from by rw [mul_comm c t, mul_div_mul_left _ _ ht.ne']]

theorem hasDerivAt_ray (a : ℝ) (t : ℝ) :
    HasDerivAt (fun s => s * (1 + cubeStep s * a))
      (1 + a * (cubeStep t + t * deriv cubeStep t)) t := by
  have h := (contDiff_cubeStep.differentiable (by simp) t).hasDerivAt
  refine ((hasDerivAt_id t).mul ((h.mul_const a).const_add 1)).congr_deriv ?_
  change 1 * (1 + cubeStep t * a) + t * (deriv cubeStep t * a) = _
  ring

theorem cubeRadial_deriv_pos (hc0 : 0 < c)
    (hB : ∀ t, 0 ≤ t → cubeStep t + t * deriv cubeStep t ≤ B) (hcB : (1 - c) * B < 1)
    {u : 𝔼 i} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    0 < 1 + (c / powerNorm m u - 1) * (cubeStep t + t * deriv cubeStep t) := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hu
    exact zero_ne_one hu
  have hp := powerNorm_pos (m := m) hu0
  have hp1 : powerNorm m u ≤ 1 := hu ▸ powerNorm_le_norm u
  have h1 : c ≤ c / powerNorm m u := by
    rw [le_div_iff₀ hp]
    exact mul_le_of_le_one_right hc0.le hp1
  have h2 : 0 ≤ cubeStep t + t * deriv cubeStep t :=
    add_nonneg (radialStep_mem_Icc _).1 (mul_nonneg ht monotone_cubeStep.deriv_nonneg)
  have h3 := hB t ht
  rcases le_or_gt 1 (c / powerNorm m u) with h | h
  · have := mul_nonneg (sub_nonneg.2 h) h2
    linarith
  have h4 : (1 - c / powerNorm m u) * (cubeStep t + t * deriv cubeStep t) ≤ (1 - c) * B :=
    mul_le_mul (by linarith) h3 h2 (by linarith)
  nlinarith

theorem injective_cubeMap (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hB : ∀ t, 0 ≤ t → cubeStep t + t * deriv cubeStep t ≤ B) (hcB : (1 - c) * B < 1) :
    Injective (cubeMap (i := i) m c) := by
  intro x y h
  have hf : ∀ w : 𝔼 i, cubeMap m c w = 0 → w = 0 := fun w hw =>
    (smul_eq_zero.1 hw).resolve_left (cubeFactor_pos hc0 hc1 w).ne'
  rcases eq_or_ne x 0 with hx | hx
  · have : cubeMap m c x = 0 := by rw [hx, cubeMap, smul_zero]
    rw [hx, hf y (h ▸ this)]
  have hy : y ≠ 0 := by
    intro hy
    exact hx (hf x (by rw [h, hy, cubeMap, smul_zero]))
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy
  obtain ⟨u, hu⟩ : ∃ u : 𝔼 i, u = ‖x‖⁻¹ • x := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : 𝔼 i, v = ‖y‖⁻¹ • y := ⟨_, rfl⟩
  have hu1 : ‖u‖ = 1 := by
    rw [hu]
    exact norm_smul_inv_norm (𝕜 := ℝ) hx
  have hv1 : ‖v‖ = 1 := by
    rw [hv]
    exact norm_smul_inv_norm (𝕜 := ℝ) hy
  have hxu : x = ‖x‖ • u := by rw [hu, smul_inv_smul₀ hxn.ne']
  have hyv : y = ‖y‖ • v := by rw [hv, smul_inv_smul₀ hyn.ne']
  have h1 : (cubeFactor m c x * ‖x‖) • u = (cubeFactor m c y * ‖y‖) • v := by
    rw [mul_smul, mul_smul, ← hxu, ← hyv]
    exact h
  have h2 := congrArg norm h1
  have hpx := mul_pos (cubeFactor_pos (m := m) hc0 hc1 x) hxn
  have hpy := mul_pos (cubeFactor_pos (m := m) hc0 hc1 y) hyn
  rw [norm_smul, norm_smul, hu1, hv1, mul_one, mul_one, Real.norm_of_nonneg hpx.le,
    Real.norm_of_nonneg hpy.le] at h2
  rw [h2] at h1
  have huv : u = v := smul_right_injective _ hpy.ne' h1
  have h3 : cubeFactor m c x = 1 + cubeStep ‖x‖ * (c / powerNorm m u - 1) := by
    conv_lhs => rw [hxu]
    exact cubeFactor_ray hu1 hxn
  have h4 : cubeFactor m c y = 1 + cubeStep ‖y‖ * (c / powerNorm m u - 1) := by
    conv_lhs => rw [hyv, ← huv]
    exact cubeFactor_ray hu1 hyn
  have hmono : StrictMonoOn (fun s => s * (1 + cubeStep s * (c / powerNorm m u - 1))) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (continuous_id.mul (continuous_const.add (contDiff_cubeStep.continuous.mul
        continuous_const))).continuousOn fun s hs => ?_
    rw [interior_Ici] at hs
    rw [(hasDerivAt_ray _ s).deriv]
    exact cubeRadial_deriv_pos hc0 hB hcB hu1 (le_of_lt hs)
  have h5 : ‖x‖ = ‖y‖ := by
    refine hmono.injOn (norm_nonneg x) (norm_nonneg y) ?_
    change ‖x‖ * (1 + cubeStep ‖x‖ * (c / powerNorm m u - 1)) =
      ‖y‖ * (1 + cubeStep ‖y‖ * (c / powerNorm m u - 1))
    rw [← h3, ← h4, mul_comm, h2, mul_comm]
  rw [hxu, hyv, h5, huv]

theorem surjective_cubeMap (hc0 : 0 < c) :
    Surjective (cubeMap (i := i) m c) := by
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · exact ⟨0, smul_zero _⟩
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  obtain ⟨u, hu⟩ : ∃ u : 𝔼 i, u = ‖z‖⁻¹ • z := ⟨_, rfl⟩
  have hu1 : ‖u‖ = 1 := by
    rw [hu]
    exact norm_smul_inv_norm (𝕜 := ℝ) hz
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu1
    exact zero_ne_one hu1
  have hp := powerNorm_pos (m := m) hu0
  set a := c / powerNorm m u - 1 with ha
  set f : ℝ → ℝ := fun s => s * (1 + cubeStep s * a) with hf
  have hfc : Continuous f := continuous_id.mul
    (continuous_const.add (contDiff_cubeStep.continuous.mul continuous_const))
  set T : ℝ := max 1 (‖z‖ * powerNorm m u / c) with hT
  have hT1 : 1 ≤ T := le_max_left _ _
  have hfT : ‖z‖ ≤ f T := by
    have h1 : cubeStep T = 1 := radialStep_of_ge (by linarith)
    have h2 : f T = T * (c / powerNorm m u) := by
      simp only [hf, h1, one_mul, ha, add_sub_cancel]
    rw [h2, ← mul_div_assoc, le_div_iff₀ hp]
    have h3 := le_max_right 1 (‖z‖ * powerNorm m u / c)
    rw [← hT, div_le_iff₀ hc0] at h3
    exact h3
  have h0 : f 0 = 0 := zero_mul _
  obtain ⟨t, ⟨ht0, -⟩, ht⟩ := intermediate_value_Icc (zero_le_one.trans hT1) hfc.continuousOn
    (show ‖z‖ ∈ Icc (f 0) (f T) from ⟨by rw [h0]; exact hzn.le, hfT⟩)
  have htpos : 0 < t := by
    refine lt_of_le_of_ne ht0 fun h => ?_
    rw [← h, h0] at ht
    exact hzn.ne ht
  refine ⟨t • u, ?_⟩
  change cubeFactor m c (t • u) • (t • u) = z
  rw [cubeFactor_ray hu1 htpos, smul_smul, mul_comm, ← ha]
  change f t • u = z
  rw [ht, hu, smul_inv_smul₀ hzn.ne']

theorem injective_fderiv_cubeMap (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hB : ∀ t, 0 ≤ t → cubeStep t + t * deriv cubeStep t ≤ B) (hcB : (1 - c) * B < 1)
    (y : 𝔼 i) : Injective (fderiv ℝ (cubeMap (i := i) m c) y) := by
  rcases eq_or_ne y 0 with rfl | hy
  · have h : cubeMap (i := i) m c =ᶠ[𝓝 0] id := by
      filter_upwards [ball_mem_nhds (0 : 𝔼 i) (show (0 : ℝ) < 1 / 6 by norm_num)] with w hw
      change cubeFactor m c w • w = w
      rw [cubeFactor_of_le (mem_ball_zero_iff.1 hw).le, one_smul]
    rw [h.fderiv_eq, fderiv_id]
    exact injective_id
  have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy
  obtain ⟨u, hu⟩ : ∃ u : 𝔼 i, u = ‖y‖⁻¹ • y := ⟨_, rfl⟩
  have hu1 : ‖u‖ = 1 := by
    rw [hu]
    exact norm_smul_inv_norm (𝕜 := ℝ) hy
  have hyu : ‖y‖ • u = y := by rw [hu, smul_inv_smul₀ hyn.ne']
  have hF : DifferentiableAt ℝ (cubeFactor (i := i) m c) y := by
    have hn : ContDiffAt ℝ ∞ (fun y : 𝔼 i => ‖y‖) y := contDiffAt_id.norm ℝ hy
    exact (contDiffAt_const.add ((contDiff_cubeStep.contDiffAt.comp y hn).mul
      (((contDiffAt_const.mul hn).div (contDiffAt_powerNorm hy) (powerNorm_pos hy).ne').sub
        contDiffAt_const)) : ContDiffAt ℝ ∞ (cubeFactor m c) y).differentiableAt (by simp)
  have hD : ∀ v, fderiv ℝ (cubeMap (i := i) m c) y v =
      cubeFactor m c y • v + fderiv ℝ (cubeFactor m c) y v • y := by
    intro v
    have h : HasFDerivAt (cubeMap (i := i) m c) (cubeFactor m c y • ContinuousLinearMap.id ℝ (𝔼 i)
        + (fderiv ℝ (cubeFactor m c) y).smulRight y) y := hF.hasFDerivAt.smul (hasFDerivAt_id y)
    rw [h.fderiv]
    rfl
  have hrad : cubeFactor m c y + fderiv ℝ (cubeFactor m c) y y ≠ 0 := by
    have h1 : HasDerivAt (fun s : ℝ => s * cubeFactor m c (s • u))
        (1 * cubeFactor m c (‖y‖ • u) + ‖y‖ * fderiv ℝ (cubeFactor m c) y u) ‖y‖ := by
      have h2 : HasDerivAt (fun s : ℝ => s • u) ((1 : ℝ) • u) ‖y‖ := (hasDerivAt_id _).smul_const u
      have h3 : HasFDerivAt (cubeFactor m c) (fderiv ℝ (cubeFactor m c) y) (‖y‖ • u) := by
        rw [hyu]
        exact hF.hasFDerivAt
      have h4 := h3.comp_hasDerivAt ‖y‖ h2
      rw [one_smul] at h4
      exact (hasDerivAt_id ‖y‖).mul h4
    have h5 : (fun s : ℝ => s * cubeFactor m c (s • u)) =ᶠ[𝓝 ‖y‖]
        fun s => s * (1 + cubeStep s * (c / powerNorm m u - 1)) := by
      filter_upwards [Ioi_mem_nhds hyn] with s hs
      rw [cubeFactor_ray hu1 (mem_Ioi.1 hs)]
    have h6 := h1.unique ((hasDerivAt_ray (c / powerNorm m u - 1) ‖y‖).congr_of_eventuallyEq
      h5)
    have h7 : fderiv ℝ (cubeFactor m c) y y = ‖y‖ * fderiv ℝ (cubeFactor m c) y u := by
      conv_lhs => arg 2; rw [← hyu]
      rw [map_smul, smul_eq_mul]
    rw [one_mul, hyu] at h6
    rw [h7, h6]
    exact (cubeRadial_deriv_pos hc0 hB hcB hu1 hyn.le).ne'
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [hD] at hv
  have hpos := cubeFactor_pos (m := m) hc0 hc1 y
  have h1 : v = (-(fderiv ℝ (cubeFactor m c) y v) / cubeFactor m c y) • y := by
    have h2 : cubeFactor m c y • v = -(fderiv ℝ (cubeFactor m c) y v) • y := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left hv
    have h3 := congrArg (fun z => (cubeFactor m c y)⁻¹ • z) h2
    simp only [inv_smul_smul₀ hpos.ne', smul_smul] at h3
    rw [div_eq_inv_mul]
    exact h3
  set a := -(fderiv ℝ (cubeFactor m c) y v) / cubeFactor m c y with ha
  have h4 : a * (cubeFactor m c y + fderiv ℝ (cubeFactor m c) y y) = 0 := by
    have h5 : fderiv ℝ (cubeFactor m c) y v = a * fderiv ℝ (cubeFactor m c) y y := by
      conv_lhs => rw [h1]
      rw [map_smul, smul_eq_mul]
    have h6 : a * cubeFactor m c y = -(fderiv ℝ (cubeFactor m c) y v) :=
      div_mul_cancel₀ _ hpos.ne'
    linear_combination h6 - h5
  rw [h1, (mul_eq_zero.1 h4).resolve_right hrad, zero_smul]

theorem powerNorm_cubeMap {y : 𝔼 i} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    powerNorm m (cubeMap m c y) = cubeFactor m c y * powerNorm m y :=
  powerNorm_smul (cubeFactor_pos hc0 hc1 y).le y

theorem powerNorm_cubeMap_of_one_le {y : 𝔼 i} (hc0 : 0 < c) (hy : 1 ≤ ‖y‖) :
    powerNorm m (cubeMap m c y) = c * ‖y‖ := by
  have h : y ≠ 0 := by
    intro h
    rw [h, norm_zero] at hy
    exact absurd hy (by norm_num)
  have hf : cubeFactor m c y = c * ‖y‖ / powerNorm m y := cubeFactor_of_ge (by linarith)
  have hp := powerNorm_pos (m := m) h
  have h0 : 0 ≤ cubeFactor m c y := by
    rw [hf]
    exact div_nonneg (mul_nonneg hc0.le (norm_nonneg _)) hp.le
  rw [cubeMap, powerNorm_smul h0, hf, div_mul_cancel₀ _ hp.ne']

theorem powerNorm_cubeMap_sphere {y : 𝔼 i} (hc : 1 / 2 ≤ c) (hy : ‖y‖ = 1) :
    powerNorm m (cubeMap m c y) = c := by
  rw [powerNorm_cubeMap_of_one_le (by linarith) hy.ge, hy, mul_one]

theorem powerNorm_cubeMap_le {y : 𝔼 i} (hc : 1 / 2 ≤ c) (hc1 : c ≤ 1) (hy : ‖y‖ ≤ 1) :
    powerNorm m (cubeMap m c y) ≤ c := by
  have hc0 : 0 < c := by linarith
  rw [powerNorm_cubeMap hc0 hc1]
  rcases eq_or_ne y 0 with rfl | h
  · have h1 : powerNorm (i := i) m 0 = 0 :=
      le_antisymm ((powerNorm_le_norm 0).trans_eq norm_zero)
        (Real.rpow_nonneg (powerSum_nonneg _) _)
    rw [h1, mul_zero]
    exact hc0.le
  have hp := powerNorm_pos (m := m) h
  have hpy := powerNorm_le_norm (m := m) y
  rcases le_or_gt (1 / 3) ‖y‖ with h3 | h3
  · rw [cubeFactor_of_ge h3, div_mul_cancel₀ _ hp.ne']
    exact mul_le_of_le_one_right hc0.le hy
  have h4 := (radialStep_mem_Icc (2 * ‖y‖)).1
  have h5 := (radialStep_mem_Icc (2 * ‖y‖)).2
  have h6 : cubeFactor m c y * powerNorm m y =
      (1 - cubeStep ‖y‖) * powerNorm m y + cubeStep ‖y‖ * (c * ‖y‖) := by
    rw [cubeFactor]
    field_simp
    ring
  have h7 : c * ‖y‖ ≤ c := mul_le_of_le_one_right hc0.le hy
  rw [h6]
  calc (1 - cubeStep ‖y‖) * powerNorm m y + cubeStep ‖y‖ * (c * ‖y‖)
      ≤ (1 - cubeStep ‖y‖) * c + cubeStep ‖y‖ * c :=
        add_le_add (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 h5))
          (mul_le_mul_of_nonneg_left h7 h4)
    _ = c := by ring

theorem exists_coord_ge {r : ℝ} {z : 𝔼 i} (hc0 : 0 < c) (hr : 0 < r)
    (hm : (i : ℝ) ≤ r ^ (2 * (m + 1))) (hz : c ≤ powerNorm m z) : ∃ k, c / r ≤ |z k| := by
  by_contra h
  push Not at h
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have h1 : z = 0 := Subsingleton.elim _ _
    have h2 : powerNorm (i := 0) m 0 = 0 :=
      le_antisymm ((powerNorm_le_norm 0).trans_eq norm_zero)
        (Real.rpow_nonneg (powerSum_nonneg _) _)
    rw [h1, h2] at hz
    linarith
  have : Nonempty (Fin i) := ⟨⟨0, hi⟩⟩
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun k => |z k|) Finset.univ_nonempty
  have h1 := powerNorm_le (m := m) (y := z) (abs_nonneg (z k)) hr.le
    (fun j => hk j (Finset.mem_univ _)) hm
  have h2 : r * |z k| < c := by
    have h3 := mul_lt_mul_of_pos_left (h k) hr
    rwa [mul_div_cancel₀ _ hr.ne'] at h3
  linarith

theorem exists_contDiff_inverse {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {f : X → X} (hf : ContDiff ℝ ∞ f) (hb : Bijective f)
    (hd : ∀ x, Injective (fderiv ℝ f x)) :
    ∃ g : X → X, ContDiff ℝ ∞ g ∧ LeftInverse g f ∧ RightInverse g f := by
  have : CompleteSpace X := FiniteDimensional.complete ℝ X
  set e := Equiv.ofBijective f hb with he
  refine ⟨e.symm, ?_, e.symm_apply_apply, e.apply_symm_apply⟩
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  obtain ⟨x, rfl⟩ := hb.2 z
  set L : X ≃L[ℝ] X := (LinearEquiv.ofBijective (fderiv ℝ f x : X →ₗ[ℝ] X)
    ⟨hd x, (LinearMap.injective_iff_surjective (f := (fderiv ℝ f x : X →ₗ[ℝ] X))).1
      (hd x)⟩).toContinuousLinearEquiv with hL
  have hfd : HasFDerivAt f (L : X →L[ℝ] X) x :=
    (hf.differentiable (by simp) x).hasFDerivAt
  have hfx : ContDiffAt ℝ ∞ f x := hf.contDiffAt
  have h1 := hfx.to_localInverse hfd (by simp)
  have hs := hfx.hasStrictFDerivAt' hfd (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have h3 : ∀ᶠ w in 𝓝 (f x), f (hfx.localInverse hfd (by simp) w) = w :=
    hs.eventually_right_inverse
  refine h1.congr_of_eventuallyEq (h3.mono fun w hw => ?_)
  refine e.symm_apply_eq.2 ?_
  exact hw.symm

end Novikov.WallSurgery
