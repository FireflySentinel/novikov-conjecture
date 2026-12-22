module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

noncomputable section

open Set MeasureTheory intervalIntegral
open scoped ContDiff Topology

namespace Novikov.WallSurgery.Smale

def plateau (s : ℝ) : ℝ := Real.smoothTransition (10 * s) * Real.smoothTransition (10 * (1 - s))

theorem contDiff_plateau : ContDiff ℝ ∞ plateau :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

theorem plateau_nonneg (s : ℝ) : 0 ≤ plateau s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem plateau_le_one (s : ℝ) : plateau s ≤ 1 :=
  (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
    (Real.smoothTransition.le_one _)

theorem plateau_of_nonpos {s : ℝ} (hs : s ≤ 0) : plateau s = 0 := by
  rw [plateau, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

theorem plateau_of_one_le {s : ℝ} (hs : 1 ≤ s) : plateau s = 0 := by
  rw [plateau, Real.smoothTransition.zero_of_nonpos (x := 10 * (1 - s)) (by linarith), mul_zero]

theorem plateau_of_mem {s : ℝ} (hs : s ∈ Icc (1 / 10 : ℝ) (9 / 10)) : plateau s = 1 := by
  rw [plateau, Real.smoothTransition.one_of_one_le (by linarith [hs.1]),
    Real.smoothTransition.one_of_one_le (by linarith [hs.2]), one_mul]

theorem intervalIntegrable_plateau (a b : ℝ) : IntervalIntegrable plateau volume a b :=
  contDiff_plateau.continuous.intervalIntegrable a b

def plateauMass : ℝ := ∫ s in (0 : ℝ)..1, plateau s

theorem le_plateauMass : 4 / 5 ≤ plateauMass := by
  have h1 : ∫ _ in (1 / 10 : ℝ)..(9 / 10), (1 : ℝ) = 4 / 5 := by
    rw [intervalIntegral.integral_const]
    norm_num
  have h2 : ∫ _ in (1 / 10 : ℝ)..(9 / 10), (1 : ℝ) =
      ∫ s in (1 / 10 : ℝ)..(9 / 10), plateau s := by
    refine integral_congr fun s hs => ?_
    rw [uIcc_of_le (by norm_num)] at hs
    exact (plateau_of_mem hs).symm
  rw [← h1, h2]
  exact integral_mono_interval (by norm_num) (by norm_num) (by norm_num)
    (Filter.Eventually.of_forall plateau_nonneg) (intervalIntegrable_plateau 0 1)

theorem plateauMass_pos : 0 < plateauMass := lt_of_lt_of_le (by norm_num) le_plateauMass

def steadyStep (s : ℝ) : ℝ := (∫ r in (0 : ℝ)..s, plateau r) / plateauMass

theorem hasDerivAt_steadyStep (s : ℝ) : HasDerivAt steadyStep (plateau s / plateauMass) s :=
  (contDiff_plateau.continuous.integral_hasStrictDerivAt 0 s).hasDerivAt.div_const _

theorem deriv_steadyStep : deriv steadyStep = fun s => plateau s / plateauMass :=
  funext fun s => (hasDerivAt_steadyStep s).deriv

theorem contDiff_steadyStep : ContDiff ℝ ∞ steadyStep := by
  refine contDiff_infty_iff_deriv.2 ⟨fun s => (hasDerivAt_steadyStep s).differentiableAt, ?_⟩
  rw [deriv_steadyStep]
  exact contDiff_plateau.div_const _

theorem monotone_steadyStep : Monotone steadyStep :=
  monotone_of_deriv_nonneg (fun s => (hasDerivAt_steadyStep s).differentiableAt) fun s => by
    rw [deriv_steadyStep]
    exact div_nonneg (plateau_nonneg s) plateauMass_pos.le

theorem steadyStep_of_nonpos {s : ℝ} (hs : s ≤ 0) : steadyStep s = 0 := by
  have h : ∫ r in (0 : ℝ)..s, plateau r = ∫ _ in (0 : ℝ)..s, (0 : ℝ) := by
    refine integral_congr fun r hr => ?_
    rw [uIcc_of_ge hs] at hr
    exact plateau_of_nonpos hr.2
  rw [steadyStep, h, intervalIntegral.integral_zero, zero_div]

theorem steadyStep_one : steadyStep 1 = 1 := div_self plateauMass_pos.ne'

theorem steadyStep_mem_Icc {s : ℝ} (hs : s ≤ 1) : steadyStep s ∈ Icc (0 : ℝ) 1 := by
  refine ⟨?_, (monotone_steadyStep hs).trans_eq steadyStep_one⟩
  rcases le_total s 0 with h | h
  · exact (steadyStep_of_nonpos h).ge
  · exact (steadyStep_of_nonpos le_rfl).ge.trans (monotone_steadyStep h)

def innerPoint (t₀ : ℝ) : ℝ := t₀ + 1 / 3 * (1 - t₀)

def cutoffAlpha (t₀ t : ℝ) : ℝ := steadyStep ((t - innerPoint t₀) / (1 - innerPoint t₀))

def cutoffBeta (t₀ t : ℝ) : ℝ :=
  10 * Real.smoothTransition ((t - t₀) / (innerPoint t₀ - t₀)) * (1 - cutoffAlpha t₀ t)

variable {t₀ t : ℝ}

theorem contDiff_cutoffAlpha : ContDiff ℝ ∞ (cutoffAlpha t₀) :=
  contDiff_steadyStep.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem contDiff_cutoffBeta : ContDiff ℝ ∞ (cutoffBeta t₀) :=
  (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))).mul (contDiff_const.sub contDiff_cutoffAlpha)

theorem cutoffAlpha_of_le (h₀ : t₀ < 1) (ht : t ≤ innerPoint t₀) : cutoffAlpha t₀ t = 0 := by
  refine steadyStep_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) ?_)
  rw [innerPoint]
  linarith

theorem cutoffAlpha_one (h₀ : t₀ < 1) : cutoffAlpha t₀ 1 = 1 := by
  have h : 1 - innerPoint t₀ ≠ 0 := by
    rw [innerPoint]
    intro h
    linarith
  rw [cutoffAlpha, div_self h, steadyStep_one]

theorem cutoffAlpha_mem_Icc (h₀ : t₀ < 1) (ht : t ≤ 1) : cutoffAlpha t₀ t ∈ Icc (0 : ℝ) 1 := by
  have h : 0 < 1 - innerPoint t₀ := by
    rw [innerPoint]
    linarith
  exact steadyStep_mem_Icc ((div_le_one h).2 (by linarith))

theorem hasDerivAt_cutoffAlpha :
    HasDerivAt (cutoffAlpha t₀)
      (plateau ((t - innerPoint t₀) / (1 - innerPoint t₀)) / plateauMass *
        (1 / (1 - innerPoint t₀))) t :=
  (hasDerivAt_steadyStep _).comp t (((hasDerivAt_id t).sub_const _).div_const _)

theorem deriv_cutoffAlpha_one (h₀ : t₀ < 1) : deriv (cutoffAlpha t₀) 1 = 0 := by
  have h : 1 - innerPoint t₀ ≠ 0 := by
    rw [innerPoint]
    intro h
    linarith
  rw [hasDerivAt_cutoffAlpha.deriv, div_self h, plateau_of_one_le le_rfl, zero_div, zero_mul]

theorem deriv_cutoffAlpha_nonneg (h₀ : t₀ < 1) : 0 ≤ deriv (cutoffAlpha t₀) t := by
  have h : 0 ≤ 1 - innerPoint t₀ := by
    rw [innerPoint]
    linarith
  rw [hasDerivAt_cutoffAlpha.deriv]
  exact mul_nonneg (div_nonneg (plateau_nonneg _) plateauMass_pos.le) (one_div_nonneg.2 h)

theorem abs_deriv_cutoffAlpha_lt (h₀ : t₀ < 1) : |deriv (cutoffAlpha t₀) t| < 2 / (1 - t₀) := by
  have h : 0 < 1 - t₀ := by linarith
  have he : 1 - innerPoint t₀ = 2 / 3 * (1 - t₀) := by
    rw [innerPoint]
    ring
  rw [abs_of_nonneg (deriv_cutoffAlpha_nonneg h₀), hasDerivAt_cutoffAlpha.deriv]
  have h1 : plateau ((t - innerPoint t₀) / (1 - innerPoint t₀)) / plateauMass ≤ 5 / 4 := by
    rw [div_le_iff₀ plateauMass_pos]
    linarith [plateau_le_one ((t - innerPoint t₀) / (1 - innerPoint t₀)), le_plateauMass]
  refine (mul_le_mul_of_nonneg_right h1 (one_div_nonneg.2 (by rw [he]; positivity))).trans_lt ?_
  rw [he, mul_one_div, div_lt_div_iff₀ (by positivity) h]
  linarith

theorem cutoffBeta_of_le (h₀ : t₀ < 1) (ht : t ≤ t₀) : cutoffBeta t₀ t = 0 := by
  have h : 0 ≤ innerPoint t₀ - t₀ := by
    rw [innerPoint]
    linarith
  rw [cutoffBeta, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) h), mul_zero, zero_mul]

theorem cutoffBeta_eq_of_le (h₀ : t₀ < 1) (ht : innerPoint t₀ ≤ t) :
    cutoffBeta t₀ t = 10 * (1 - cutoffAlpha t₀ t) := by
  have h : 0 < innerPoint t₀ - t₀ := by
    rw [innerPoint]
    linarith
  rw [cutoffBeta, Real.smoothTransition.one_of_one_le ((one_le_div h).2 (by linarith)), mul_one]

theorem cutoffBeta_one (h₀ : t₀ < 1) : cutoffBeta t₀ 1 = 0 := by
  have h : innerPoint t₀ ≤ 1 := by
    rw [innerPoint]
    linarith
  rw [cutoffBeta_eq_of_le h₀ h, cutoffAlpha_one h₀, sub_self, mul_zero]

theorem deriv_cutoffBeta_one (h₀ : t₀ < 1) : deriv (cutoffBeta t₀) 1 = 0 := by
  have h : innerPoint t₀ < 1 := by
    rw [innerPoint]
    linarith
  have he : cutoffBeta t₀ =ᶠ[𝓝 1] fun s => 10 * (1 - cutoffAlpha t₀ s) := by
    filter_upwards [Ioi_mem_nhds h] with s hs
    exact cutoffBeta_eq_of_le h₀ (le_of_lt hs)
  have hd : HasDerivAt (fun s => 10 * (1 - cutoffAlpha t₀ s))
      (10 * -deriv (cutoffAlpha t₀) 1) 1 :=
    ((hasDerivAt_cutoffAlpha.differentiableAt.hasDerivAt).const_sub 1).const_mul 10
  rw [he.deriv_eq, hd.deriv, deriv_cutoffAlpha_one h₀, neg_zero, mul_zero]

theorem deriv_cutoffAlpha_of_lt (h₀ : t₀ < 1) (ht : t < innerPoint t₀) :
    deriv (cutoffAlpha t₀) t = 0 := by
  have he : cutoffAlpha t₀ =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact cutoffAlpha_of_le h₀ (le_of_lt hs)
  rw [he.deriv_eq, deriv_const]

theorem abs_cutoffBeta_le (h₀ : t₀ < 1) (ht : t ≤ 1) : |cutoffBeta t₀ t| ≤ 20 := by
  have ha := cutoffAlpha_mem_Icc h₀ ht
  have hs0 := Real.smoothTransition.nonneg ((t - t₀) / (innerPoint t₀ - t₀))
  have hs1 := Real.smoothTransition.le_one ((t - t₀) / (innerPoint t₀ - t₀))
  rw [cutoffBeta, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs0) (by linarith [ha.2]))]
  have := mul_le_mul hs1 (by linarith [ha.1] : 1 - cutoffAlpha t₀ t ≤ 1)
    (by linarith [ha.2]) zero_le_one
  linarith

theorem le_abs_deriv_cutoffBeta (h₀ : t₀ < 1) (ht : innerPoint t₀ ≤ t) :
    10 * |deriv (cutoffAlpha t₀) t| ≤ |deriv (cutoffBeta t₀) t| := by
  have hd : ∀ s, HasDerivAt (fun s => 10 * (1 - cutoffAlpha t₀ s))
      (10 * -deriv (cutoffAlpha t₀) s) s := fun s =>
    ((hasDerivAt_cutoffAlpha.differentiableAt.hasDerivAt).const_sub 1).const_mul 10
  have he : deriv (cutoffBeta t₀) t = 10 * -deriv (cutoffAlpha t₀) t := by
    have hb : DifferentiableAt ℝ (cutoffBeta t₀) t :=
      (contDiff_cutoffBeta.differentiable (by simp)) t
    have hu : UniqueDiffWithinAt ℝ (Ici (innerPoint t₀)) t := uniqueDiffOn_Ici _ t ht
    have h1 : derivWithin (cutoffBeta t₀) (Ici (innerPoint t₀)) t =
        10 * -deriv (cutoffAlpha t₀) t := by
      have h2 : EqOn (cutoffBeta t₀) (fun s => 10 * (1 - cutoffAlpha t₀ s))
          (Ici (innerPoint t₀)) := fun s hs => cutoffBeta_eq_of_le h₀ hs
      rw [derivWithin_congr h2 (h2 ht)]
      exact (hd t).hasDerivWithinAt.derivWithin hu
    rw [← h1, hb.derivWithin hu]
  rw [he, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)]

end Novikov.WallSurgery.Smale
