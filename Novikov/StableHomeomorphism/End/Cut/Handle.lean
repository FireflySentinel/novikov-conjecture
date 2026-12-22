module

public import Novikov.StableHomeomorphism.End.Cut.Defs
public import Novikov.StableHomeomorphism.End.Cut.Level
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

@[expose] public section

noncomputable section

open Set Function Topology Metric Filter
open Novikov.SmoothCobordism
open scoped Manifold ContDiff unitInterval

namespace Novikov.EndCollar

universe u

abbrev HandleSpace (k l : ℕ) := EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)

def handleProfile (t : ℝ) : ℝ := 2 * Real.exp 1 * expNegInvGlue (1 - t)

def handleDefect {k l : ℕ} (p : HandleSpace k l) : ℝ := ‖p.1‖ ^ 2 + handleProfile (‖p.2‖ ^ 2)

def handleHeight (r : ℝ) : ℝ := if 0 < r then 1 - 1 / (1 + Real.log 2 - Real.log r) else 1

theorem handleProfile_nonneg (t : ℝ) : 0 ≤ handleProfile t :=
  mul_nonneg (by positivity) (expNegInvGlue.nonneg _)

theorem handleProfile_eq_zero {t : ℝ} : handleProfile t = 0 ↔ 1 ≤ t := by
  have h : (2 : ℝ) * Real.exp 1 ≠ 0 := by positivity
  rw [handleProfile, mul_eq_zero, or_iff_right h, expNegInvGlue.zero_iff_nonpos, sub_nonpos]

theorem handleProfile_of_lt {t : ℝ} (h : t < 1) :
    handleProfile t = 2 * Real.exp (1 - (1 - t)⁻¹) := by
  have h' : ¬1 - t ≤ 0 := not_le.2 (sub_pos.2 h)
  rw [handleProfile, expNegInvGlue, ite_eq_right h', sub_eq_add_neg 1 (1 - t)⁻¹, Real.exp_add]
  ring

theorem handleProfile_zero : handleProfile 0 = 2 := by
  rw [handleProfile_of_lt one_pos, sub_zero, inv_one, sub_self, Real.exp_zero, mul_one]

theorem strictAntiOn_handleProfile : StrictAntiOn handleProfile (Iic 1) := by
  intro s _ t (ht : t ≤ 1) hst
  have hs : s < 1 := hst.trans_le ht
  rcases ht.lt_or_eq with h | h
  · rw [handleProfile_of_lt hs, handleProfile_of_lt h]
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (sub_lt_sub_left ?_ 1)) two_pos
    exact inv_strictAnti₀ (sub_pos.2 h) (sub_lt_sub_left hst 1)
  · rw [handleProfile_eq_zero.2 h.ge, handleProfile_of_lt hs]
    positivity

theorem antitone_handleProfile : Antitone handleProfile := fun s t h => by
  by_cases ht : t ≤ 1
  · exact strictAntiOn_handleProfile.antitoneOn (h.trans ht) ht h
  · rw [handleProfile_eq_zero.2 (le_of_not_ge ht)]
    exact handleProfile_nonneg s

theorem contDiff_handleProfile : ContDiff ℝ ∞ handleProfile :=
  contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

theorem hasDerivAt_handleProfile {t : ℝ} (h : t < 1) :
    HasDerivAt handleProfile (handleProfile t * -((1 - t) ^ 2)⁻¹) t := by
  have h0 : (1 : ℝ) - t ≠ 0 := (sub_pos.2 h).ne'
  have h1 : HasDerivAt (fun t : ℝ => 1 - (1 - t)⁻¹) (-((1 - t) ^ 2)⁻¹) t := by
    have h4 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := (hasDerivAt_id t).const_sub 1
    have h2 := (h4.inv h0).const_sub 1
    refine h2.congr_deriv ?_
    change -(-(-1) / (1 - t) ^ 2) = -((1 - t) ^ 2)⁻¹
    rw [neg_neg, one_div]
  have h3 := h1.exp.const_mul 2
  refine (h3.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [handleProfile_of_lt h]
    ring
  · filter_upwards [Iio_mem_nhds h] with x hx using handleProfile_of_lt hx

theorem handleHeight_of_pos {r : ℝ} (h : 0 < r) :
    handleHeight r = 1 - 1 / (1 + Real.log 2 - Real.log r) := ite_eq_left h

theorem handleHeight_of_nonpos {r : ℝ} (h : r ≤ 0) : handleHeight r = 1 := ite_eq_right h.not_gt

theorem handleHeight_denominator {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) :
    1 < 1 + Real.log 2 - Real.log r := by
  have h2 := Real.log_pos one_lt_two
  have h3 := Real.log_nonpos h0.le h1
  linarith

theorem handleHeight_mem {r : ℝ} (hr : r ≤ 1) : handleHeight r ∈ Ioc (0 : ℝ) 1 := by
  rcases le_or_gt r 0 with h | h
  · rw [handleHeight_of_nonpos h]
    exact ⟨one_pos, le_rfl⟩
  · have hD := handleHeight_denominator h hr
    have h1 : 1 / (1 + Real.log 2 - Real.log r) < 1 := (div_lt_one (one_pos.trans hD)).2 hD
    have h2 : 0 < 1 / (1 + Real.log 2 - Real.log r) := one_div_pos.2 (one_pos.trans hD)
    rw [handleHeight_of_pos h]
    exact ⟨by linarith, by linarith⟩

theorem handleProfile_le_iff {r t : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    handleProfile t ≤ r ↔ handleHeight r ≤ t := by
  rcases hr.1.lt_or_eq with h | h
  · have hD := handleHeight_denominator h hr.2
    have hD0 := one_pos.trans hD
    rw [handleHeight_of_pos h]
    rcases lt_or_ge t 1 with ht | ht
    · have ht0 : 0 < 1 - t := sub_pos.2 ht
      rw [handleProfile_of_lt ht, ← le_div_iff₀' two_pos,
        ← Real.le_log_iff_exp_le (div_pos h two_pos), Real.log_div h.ne' two_ne_zero]
      have key : 1 + Real.log 2 - Real.log r ≤ (1 - t)⁻¹ ↔
          1 - t ≤ 1 / (1 + Real.log 2 - Real.log r) := by
        rw [one_div]
        exact le_inv_comm₀ hD0 ht0
      constructor
      · intro h'
        have := key.1 (by linarith)
        linarith
      · intro h'
        have := key.2 (by linarith)
        linarith
    · have h1 : 0 < 1 / (1 + Real.log 2 - Real.log r) := one_div_pos.2 hD0
      rw [handleProfile_eq_zero.2 ht]
      exact iff_of_true h.le (by linarith)
  · rw [← h, handleHeight_of_nonpos le_rfl, ← handleProfile_eq_zero]
    exact ⟨fun h' => le_antisymm h' (handleProfile_nonneg t), fun h' => h'.le⟩

theorem handleProfile_height {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    handleProfile (handleHeight r) = r := by
  rcases hr.1.lt_or_eq with h | h
  · have hD := handleHeight_denominator h hr.2
    have h1 : handleHeight r < 1 := by
      rw [handleHeight_of_pos h]
      have := one_div_pos.2 (one_pos.trans hD)
      linarith
    rw [handleProfile_of_lt h1, handleHeight_of_pos h, sub_sub_cancel, one_div, inv_inv,
      show 1 - (1 + Real.log 2 - Real.log r) = Real.log r - Real.log 2 by ring, Real.exp_sub,
      Real.exp_log h, Real.exp_log two_pos]
    ring
  · rw [← h, handleHeight_of_nonpos le_rfl, handleProfile_eq_zero]

theorem handleProfile_eq_iff {r t : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (ht : t ≤ 1) :
    handleProfile t = r ↔ t = handleHeight r := by
  refine ⟨fun h => ?_, fun h => h ▸ handleProfile_height hr⟩
  exact strictAntiOn_handleProfile.injOn ht (handleHeight_mem hr.2).2
    (h.trans (handleProfile_height hr).symm)

theorem continuousOn_handleHeight : ContinuousOn handleHeight (Iic 1) := by
  intro r (hr : r ≤ 1)
  refine ContinuousAt.continuousWithinAt ?_
  rcases lt_trichotomy r 0 with h | h | h
  · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds h] with x hx using (handleHeight_of_nonpos (le_of_lt hx)).symm
  · subst h
    rw [ContinuousAt, handleHeight_of_nonpos le_rfl, ← nhdsLE_sup_nhdsGT (0 : ℝ), Filter.tendsto_sup]
    refine ⟨tendsto_const_nhds.congr' ?_, ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with x hx using (handleHeight_of_nonpos hx).symm
    · have h1 : Tendsto (fun x => 1 + Real.log 2 + -Real.log x) (𝓝[>] (0 : ℝ)) atTop :=
        tendsto_atTop_add_const_left _ _
          (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
      have h2 : Tendsto (fun x => 1 - (1 + Real.log 2 + -Real.log x)⁻¹) (𝓝[>] (0 : ℝ))
          (𝓝 (1 - 0)) := tendsto_const_nhds.sub h1.inv_tendsto_atTop
      rw [sub_zero] at h2
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      rw [handleHeight_of_pos hx, one_div, ← sub_eq_add_neg]
  · have hD := handleHeight_denominator h hr
    have h1 : ContinuousAt (fun x => 1 - 1 / (1 + Real.log 2 - Real.log x)) r :=
      continuousAt_const.sub (continuousAt_const.div
        (continuousAt_const.sub (Real.continuousAt_log h.ne'))
        (one_pos.trans hD).ne')
    refine h1.congr ?_
    filter_upwards [Ioi_mem_nhds h] with x hx using (handleHeight_of_pos hx).symm

theorem continuous_handleDefect {k l : ℕ} : Continuous (handleDefect (k := k) (l := l)) :=
  (continuous_fst.norm.pow 2).add
    (contDiff_handleProfile.continuous.comp (continuous_snd.norm.pow 2))

theorem norm_fst_le_of_handleDefect_le {k l : ℕ} {p : HandleSpace k l} (h : handleDefect p ≤ 1) :
    ‖p.1‖ ≤ 1 := by
  have h1 := handleProfile_nonneg (‖p.2‖ ^ 2)
  unfold handleDefect at h
  nlinarith [norm_nonneg p.1]

theorem norm_snd_lt_of_one_lt_handleDefect {k l : ℕ} {p : HandleSpace k l} (h : ‖p.1‖ ≤ 1)
    (h' : 1 < handleDefect p) : ‖p.2‖ < 1 := by
  by_contra hn
  have h0 : handleProfile (‖p.2‖ ^ 2) = 0 :=
    handleProfile_eq_zero.2 (by nlinarith [not_lt.1 hn])
  unfold handleDefect at h'
  nlinarith [norm_nonneg p.1]

theorem interior_handleDefect_le {k l : ℕ} :
    interior {p : HandleSpace k l | handleDefect p ≤ 1} = {p | handleDefect p < 1} := by
  refine Subset.antisymm (fun p hp => ?_) (interior_maximal
    (fun p (hp : handleDefect p < 1) => show handleDefect p ≤ 1 from hp.le)
    (isOpen_lt continuous_handleDefect continuous_const))
  have hle : handleDefect p ≤ 1 :=
    interior_subset (s := {p : HandleSpace k l | handleDefect p ≤ 1}) hp
  refine lt_of_le_of_ne hle fun h1 => ?_
  have hnhds := mem_interior_iff_mem_nhds.1 hp
  rcases eq_or_ne p.1 0 with hx | hx
  · have h2 : handleProfile (‖p.2‖ ^ 2) = 1 := by
      simpa [handleDefect, hx] using h1
    have h3 : ‖p.2‖ ^ 2 < 1 := by
      by_contra hn
      rw [handleProfile_eq_zero.2 (not_lt.1 hn)] at h2
      exact zero_ne_one h2
    have h4 : 0 < ‖p.2‖ ^ 2 := by
      refine lt_of_le_of_ne (sq_nonneg _) fun h => ?_
      rw [← h, handleProfile_zero] at h2
      norm_num at h2
    have hγ : Tendsto (fun h : ℝ => ((p.1, h • p.2) : HandleSpace k l)) (𝓝[<] 1) (𝓝 p) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have : Continuous fun h : ℝ => ((p.1, h • p.2) : HandleSpace k l) :=
        continuous_const.prodMk (continuous_id.smul continuous_const)
      simpa using this.tendsto 1
    obtain ⟨t, ht, ht1, ht0⟩ := ((hγ.eventually hnhds).and
      (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (Ioi_mem_nhds one_pos)))).exists
    change t < 1 at ht1
    change 0 < t at ht0
    have h5 : ‖t • p.2‖ ^ 2 < ‖p.2‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht0.le, mul_pow]
      exact mul_lt_of_lt_one_left h4 (pow_lt_one₀ ht0.le ht1 two_ne_zero)
    have h6 := strictAntiOn_handleProfile (h5.trans h3).le h3.le h5
    change ‖p.1‖ ^ 2 + handleProfile (‖t • p.2‖ ^ 2) ≤ 1 at ht
    rw [hx, norm_zero] at ht
    linarith
  · have hγ : Tendsto (fun h : ℝ => ((h • p.1, p.2) : HandleSpace k l)) (𝓝[>] 1) (𝓝 p) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have : Continuous fun h : ℝ => ((h • p.1, p.2) : HandleSpace k l) :=
        (continuous_id.smul continuous_const).prodMk continuous_const
      simpa using this.tendsto 1
    obtain ⟨t, ht, ht1⟩ := ((hγ.eventually hnhds).and eventually_mem_nhdsWithin).exists
    change 1 < t at ht1
    have h4 : 0 < ‖p.1‖ ^ 2 := pow_pos (norm_pos_iff.2 hx) 2
    have h5 : ‖p.1‖ ^ 2 < ‖t • p.1‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (one_pos.trans ht1).le, mul_pow]
      exact lt_mul_of_one_lt_left h4 (one_lt_pow₀ ht1 two_ne_zero)
    change ‖t • p.1‖ ^ 2 + handleProfile (‖p.2‖ ^ 2) ≤ 1 at ht
    unfold handleDefect at h1
    linarith

theorem frontier_handleDefect_le {k l : ℕ} :
    frontier {p : HandleSpace k l | handleDefect p ≤ 1} = {p | handleDefect p = 1} := by
  rw [(isClosed_le continuous_handleDefect continuous_const).frontier_eq,
    interior_handleDefect_le]
  exact Set.ext fun p => ⟨fun h => le_antisymm h.1 (not_lt.1 h.2),
    fun h => ⟨le_of_eq (α := ℝ) h, not_lt.2 (ge_of_eq (α := ℝ) h)⟩⟩

variable {m k l : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (Fin (m + 2) → ℝ) W]
  [IsManifold (closedModel (m + 2)) ∞ W] {φ : HandleSpace k l → W}

def handleCore (φ : HandleSpace k l → W) : Set W := φ '' (closedBall 0 1 ×ˢ {0})

def handleRemoved (φ : HandleSpace k l → W) : Set W := φ '' {p | 1 < handleDefect p}

theorem mfderiv_eq_zero_of_isLocalMin {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℝ) M] {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) f x) (h : IsLocalMin f x) :
    mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) f x = 0 := by
  set e := chartAt (Fin n → ℝ) x with he
  have hx : x ∈ e.source := mem_chart_source _ x
  have hmin : IsLocalMin (f ∘ e.symm) (e x) := by
    have h' : IsLocalMin f (e.symm (e x)) := by rwa [e.left_inv hx]
    exact h'.comp_continuous (e.continuousAt_symm (e.map_source hx))
  rw [hf.mfderiv]
  change fderivWithin ℝ (f ∘ e.symm) (range (id : (Fin n → ℝ) → Fin n → ℝ)) (e x) = 0
  rw [range_id, fderivWithin_univ]
  exact hmin.fderiv_eq_zero

omit [IsManifold (closedModel (m + 2)) ∞ W] in
theorem interior_nonneg_of_regular {f : W → ℝ}
    (hf : ContMDiff (closedModel (m + 2)) 𝓘(ℝ) ∞ f)
    (hreg : ∀ x, f x = 0 → mfderiv (closedModel (m + 2)) 𝓘(ℝ) f x ≠ 0) :
    interior {x | 0 ≤ f x} = {x | 0 < f x} := by
  refine Subset.antisymm (fun x hx => ?_) (interior_maximal
    (fun x (hx : 0 < f x) => show 0 ≤ f x from hx.le)
    (isOpen_lt continuous_const hf.continuous))
  have hle : 0 ≤ f x := interior_subset (s := {x | 0 ≤ f x}) hx
  refine lt_of_le_of_ne hle fun h0 => hreg x h0.symm ?_
  refine mfderiv_eq_zero_of_isLocalMin (hf.mdifferentiableAt (by simp)) ?_
  filter_upwards [mem_interior_iff_mem_nhds.1 hx] with y (hy : 0 ≤ f y)
  rwa [← h0]

omit [IsManifold (closedModel (m + 2)) ∞ W] in
theorem frontier_nonneg_of_regular {f : W → ℝ}
    (hf : ContMDiff (closedModel (m + 2)) 𝓘(ℝ) ∞ f)
    (hreg : ∀ x, f x = 0 → mfderiv (closedModel (m + 2)) 𝓘(ℝ) f x ≠ 0) :
    frontier {x | 0 ≤ f x} = f ⁻¹' {0} := by
  rw [(isClosed_le continuous_const hf.continuous).frontier_eq,
    interior_nonneg_of_regular hf hreg]
  exact Set.ext fun x => ⟨fun h => le_antisymm (not_lt.1 h.2) h.1,
    fun (h : f x = 0) => ⟨ge_of_eq (α := ℝ) h, not_lt.2 (le_of_eq (α := ℝ) h)⟩⟩

def signStep (t : ℝ) : ℝ :=
  (⟨1 / 2, 1, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)) t * t +
    (1 - (⟨1 / 2, 1, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)) t) *
      (if 0 ≤ t then 1 else -1)

theorem signStep_of_abs_le {t : ℝ} (h : |t| ≤ 1 / 2) : signStep t = t := by
  rw [signStep, ContDiffBump.one_of_mem_closedBall _ (by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    exact h), one_mul, sub_self, zero_mul, add_zero]

theorem signStep_of_one_le_abs {t : ℝ} (h : 1 ≤ |t|) : signStep t = if 0 ≤ t then 1 else -1 := by
  rw [signStep, ContDiffBump.zero_of_le_dist _ (by
    rw [dist_zero_right, Real.norm_eq_abs]
    exact h), zero_mul, zero_add, sub_zero, one_mul]

theorem contDiff_signStep : ContDiff ℝ ∞ signStep := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  by_cases h : |t| < 1 / 2
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds h] with u hu
    exact signStep_of_abs_le (le_of_lt hu)
  · have ht : t ≠ 0 := fun h0 => h (by rw [h0, abs_zero]; norm_num)
    have hs : ContDiffAt ℝ ∞ (fun t : ℝ => if 0 ≤ t then (1 : ℝ) else -1) t := by
      rcases ht.lt_or_gt with h0 | h0
      · refine (contDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds h0] with u (hu : u < 0)
        exact ite_eq_right hu.not_ge
      · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds h0] with u (hu : 0 < u)
        exact ite_eq_left hu.le
    have hb : ContDiffAt ℝ ∞ (⟨1 / 2, 1, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)) t :=
      ContDiffBump.contDiffAt _
    exact (hb.mul contDiffAt_id).add ((contDiffAt_const.sub hb).mul hs)

theorem signStep_nonneg (t : ℝ) : 0 ≤ signStep t ↔ 0 ≤ t := by
  set b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩ with hb
  have h0 : 0 ≤ b t := b.nonneg
  have h1 : b t ≤ 1 := b.le_one
  change 0 ≤ b t * t + (1 - b t) * (if 0 ≤ t then 1 else -1) ↔ 0 ≤ t
  refine ⟨fun h => le_of_not_gt fun ht => ?_, fun ht => ?_⟩
  · rw [ite_eq_right ht.not_ge] at h
    rcases h0.lt_or_eq with hb0 | hb0
    · have := mul_neg_of_pos_of_neg hb0 ht
      linarith
    · rw [← hb0] at h
      linarith
  · rw [ite_eq_left ht, mul_one]
    have := mul_nonneg h0 ht
    linarith

theorem signStep_eq_zero {t : ℝ} (h : signStep t = 0) : t = 0 := by
  have ht : 0 ≤ t := (signStep_nonneg t).1 h.ge
  rcases ht.lt_or_eq with ht' | ht'
  · set b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩ with hb
    have h0 : 0 ≤ b t := b.nonneg
    have h1 : b t ≤ 1 := b.le_one
    change b t * t + (1 - b t) * (if 0 ≤ t then 1 else -1) = 0 at h
    rw [ite_eq_left ht, mul_one] at h
    rcases h0.lt_or_eq with hb0 | hb0
    · have := mul_pos hb0 ht'
      linarith
    · rw [← hb0] at h
      linarith
  · exact ht'.symm

omit [IsManifold (closedModel (m + 2)) ∞ W] in
theorem Cut.exists_defining [T2Space W] (c : Cut m W) :
    ∃ f : W → ℝ, ContMDiff (closedModel (m + 2)) 𝓘(ℝ) ∞ f ∧ c.side = {x | 0 ≤ f x} ∧
      ∀ x, f x = 0 → mfderiv (closedModel (m + 2)) 𝓘(ℝ) f x ≠ 0 := by
  classical
  set out : W → ℝ := fun x => if x ∈ c.side then 1 else -1 with hout
  set f : W → ℝ := Function.extend c.map (fun q => signStep q.2) out with hfdef
  have hinj : Injective c.map := c.smooth.isOpenEmbedding.injective
  have hin : ∀ q, f (c.map q) = signStep q.2 := fun q => hinj.extend_apply _ _ _
  have hfar : ∀ x ∉ c.map '' (univ ×ˢ Icc (-1 : ℝ) 1), f x = out x := by
    intro x hx
    by_cases h : x ∈ range c.map
    · obtain ⟨q, rfl⟩ := h
      have hq : 1 ≤ |q.2| := by
        by_contra hn
        have := abs_lt.1 (not_le.1 hn)
        exact hx ⟨q, ⟨mem_univ _, this.1.le, this.2.le⟩, rfl⟩
      rw [hin, signStep_of_one_le_abs hq]
      have hm : c.map q ∈ c.side ↔ 0 ≤ q.2 := c.mem_side q.1 q.2
      change (if 0 ≤ q.2 then (1 : ℝ) else -1) = if c.map q ∈ c.side then 1 else -1
      by_cases h0 : 0 ≤ q.2
      · rw [ite_eq_left h0, ite_eq_left (hm.2 h0)]
      · rw [ite_eq_right h0, ite_eq_right (mt hm.1 h0)]
    · exact Function.extend_apply' _ _ _ h
  have hK : IsClosed (c.map '' (univ ×ˢ Icc (-1 : ℝ) 1)) :=
    ((isCompact_univ.prod isCompact_Icc).image c.smooth.isOpenEmbedding.continuous).isClosed
  have hlocal : ∀ q : c.S × ℝ, ∃ g : W → c.S × ℝ,
      ContMDiffAt (closedModel (m + 2)) ((closedModel (m + 1)).prod 𝓘(ℝ)) ∞ g (c.map q) ∧
        ∀ᶠ y in 𝓝 (c.map q), f y = signStep (g y).2 := fun q => by
    have h := c.smooth.isLocalDiffeomorph q
    refine ⟨h.localInverse, h.contMDiffAt_localInverse, ?_⟩
    filter_upwards [h.localInverse_eventuallyEq_right] with y hy
    change c.map (h.localInverse y) = y at hy
    rw [← hin, hy]
  have hsm : ContMDiff (closedModel (m + 2)) 𝓘(ℝ) ∞ f := fun x => by
    by_cases h : x ∈ range c.map
    · obtain ⟨q, rfl⟩ := h
      obtain ⟨g, hg, he⟩ := hlocal q
      have h1 : ContMDiffAt (closedModel (m + 2)) 𝓘(ℝ) ∞ (fun y => signStep (g y).2) (c.map q) :=
        contDiff_signStep.contMDiff.contMDiffAt.comp _ (contMDiffAt_snd.comp _ hg)
      exact h1.congr_of_eventuallyEq he
    · have hxK : x ∉ c.map '' (univ ×ˢ Icc (-1 : ℝ) 1) := fun ⟨q, _, hq⟩ => h ⟨q, hq⟩
      have hxl : x ∉ frontier c.side := by
        rw [c.frontier_side]
        rintro ⟨s, rfl⟩
        exact h ⟨_, rfl⟩
      have hconst : ∀ᶠ y in 𝓝 x, out y = out x := by
        by_cases hxs : x ∈ c.side
        · have hxi : x ∈ interior c.side := by
            by_contra hn
            exact hxl ⟨subset_closure hxs, hn⟩
          filter_upwards [mem_interior_iff_mem_nhds.1 hxi] with y hy
          change (if y ∈ c.side then (1 : ℝ) else -1) = if x ∈ c.side then 1 else -1
          rw [ite_eq_left hy, ite_eq_left hxs]
        · filter_upwards [c.isClosed.isOpen_compl.mem_nhds hxs] with y (hy : y ∉ c.side)
          change (if y ∈ c.side then (1 : ℝ) else -1) = if x ∈ c.side then 1 else -1
          rw [ite_eq_right hy, ite_eq_right hxs]
      refine (contMDiffAt_const (c := out x)).congr_of_eventuallyEq ?_
      filter_upwards [hK.isOpen_compl.mem_nhds hxK, hconst] with y hy hy'
      exact (hfar y hy).trans hy'
  refine ⟨f, hsm, ?_, fun x hx => ?_⟩
  · ext x
    change x ∈ c.side ↔ 0 ≤ f x
    by_cases h : x ∈ range c.map
    · obtain ⟨q, rfl⟩ := h
      rw [hin, signStep_nonneg]
      exact c.mem_side q.1 q.2
    · rw [show f x = out x from Function.extend_apply' _ _ _ h]
      change x ∈ c.side ↔ 0 ≤ if x ∈ c.side then (1 : ℝ) else -1
      by_cases hxs : x ∈ c.side
      · rw [ite_eq_left hxs]
        exact iff_of_true hxs zero_le_one
      · rw [ite_eq_right hxs]
        exact iff_of_false hxs (by norm_num)
  · have h : x ∈ range c.map := by
      by_contra h
      rw [show f x = out x from Function.extend_apply' _ _ _ h] at hx
      change (if x ∈ c.side then (1 : ℝ) else -1) = 0 at hx
      split at hx <;> norm_num at hx
    obtain ⟨⟨s, t⟩, rfl⟩ := h
    rw [hin] at hx
    obtain rfl : t = 0 := signStep_eq_zero hx
    intro h0
    have hline : MDifferentiableAt 𝓘(ℝ) ((closedModel (m + 1)).prod 𝓘(ℝ))
        (fun t : ℝ => ((s, t) : c.S × ℝ)) 0 :=
      (contMDiff_const.prodMk contMDiff_id :
        ContMDiff 𝓘(ℝ) ((closedModel (m + 1)).prod 𝓘(ℝ)) ∞ _).mdifferentiableAt (by simp)
    have hmap : MDifferentiableAt 𝓘(ℝ) (closedModel (m + 2))
        (fun t : ℝ => c.map (s, t)) 0 :=
      (c.smooth.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp)).comp 0 hline
    have h1 := (hsm.mdifferentiableAt (x := c.map (s, 0)) (by simp)).hasMFDerivAt.comp (0 : ℝ)
      hmap.hasMFDerivAt
    rw [h0, ContinuousLinearMap.zero_comp] at h1
    have h2 : HasFDerivAt (f ∘ fun t : ℝ => c.map (s, t)) (0 : ℝ →L[ℝ] ℝ) 0 :=
      hasMFDerivAt_iff_hasFDerivAt.1 h1
    have h3 : (f ∘ fun t : ℝ => c.map (s, t)) =ᶠ[𝓝 (0 : ℝ)] id := by
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)]
        with t ht
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at ht
      change f (c.map (s, t)) = t
      rw [hin]
      exact signStep_of_abs_le ht
    have h4 := (h2.congr_of_eventuallyEq h3.symm).unique (hasFDerivAt_id (0 : ℝ))
    exact zero_ne_one (α := ℝ) (DFunLike.congr_fun h4 1)

def handleCut (t : ℝ) : ℝ := Real.smoothTransition ((9 - t) / 5)

theorem handleCut_of_le {t : ℝ} (h : t ≤ 4) : handleCut t = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)

theorem handleCut_of_ge {t : ℝ} (h : 9 ≤ t) : handleCut t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by rw [div_le_iff₀ (by norm_num)]; linarith)

theorem handleCut_mem (t : ℝ) : handleCut t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem contDiff_handleCut : ContDiff ℝ ∞ handleCut :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const 5)

omit [IsManifold (closedModel (m + 2)) ∞ W] in
theorem surjective_mfderiv_of_smoothOpenEmbedding
    (hφ : IsSmoothOpenEmbedding 𝓘(ℝ, HandleSpace k l) (closedModel (m + 2)) φ)
    (p : HandleSpace k l) :
    Surjective (mfderiv 𝓘(ℝ, HandleSpace k l) (closedModel (m + 2)) φ p) :=
  ((hφ.isLocalDiffeomorph p).mfderivToContinuousLinearEquiv (by simp)).surjective

theorem sign_convex {a b β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) (hp : 0 < a ↔ 0 < b)
    (hz : a = 0 ↔ b = 0) :
    (0 ≤ a + β * (b - a) ↔ 0 ≤ b) ∧ (a + β * (b - a) = 0 ↔ b = 0) := by
  have e : a + β * (b - a) = (1 - β) * a + β * b := by ring
  rw [e]
  rcases lt_trichotomy b 0 with hb | hb | hb
  · have ha : a < 0 := by
      rcases lt_trichotomy a 0 with h | h | h
      · exact h
      · exact absurd (hz.1 h) hb.ne
      · exact absurd (hp.1 h) hb.le.not_gt
    have h : (1 - β) * a + β * b < 0 := by
      rcases hβ.2.lt_or_eq with h1 | h1
      · have := mul_neg_of_pos_of_neg (sub_pos.2 h1) ha
        have := mul_nonpos_of_nonneg_of_nonpos hβ.1 hb.le
        linarith
      · rw [h1]
        linarith
    exact ⟨iff_of_false h.not_ge hb.not_ge, iff_of_false h.ne hb.ne⟩
  · have ha : a = 0 := hz.2 hb
    rw [ha, hb]
    simp
  · have ha : 0 < a := hp.2 hb
    have h : 0 < (1 - β) * a + β * b := by
      rcases hβ.2.lt_or_eq with h1 | h1
      · have := mul_pos (sub_pos.2 h1) ha
        have := mul_nonneg hβ.1 hb.le
        linarith
      · rw [h1]
        linarith
    exact ⟨iff_of_true h.le hb.le, iff_of_false h.ne' hb.ne'⟩

theorem fderiv_radial_neg {F : HandleSpace k l → ℝ} (hF : ContDiff ℝ ∞ F)
    (hF1 : ∀ p, 0 ≤ F p ↔ ‖p.1‖ ≤ 1) (hF0 : ∀ p, F p = 0 ↔ ‖p.1‖ = 1) {p : HandleSpace k l}
    (hp : ‖p.1‖ = 1) (hd : fderiv ℝ F p ≠ 0) : fderiv ℝ F p (p.1, 0) < 0 := by
  obtain ⟨x, y⟩ := p
  change ‖x‖ = 1 at hp
  have hD : HasFDerivAt F (fderiv ℝ F (x, y)) (x, y) :=
    (hF.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  change fderiv ℝ F (x, y) (x, 0) < 0
  refine lt_of_le_of_ne ?_ fun h0 => hd ?_
  · have h := (hD.hasLineDerivAt (x, 0)).tendsto_slope_zero_right
    refine le_of_tendsto h ?_
    filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
    have h1 : F ((x, y) + t • ((x, 0) : HandleSpace k l)) < 0 := by
      refine lt_of_not_ge fun h => ?_
      have h2 := (hF1 _).1 h
      change ‖x + t • x‖ ≤ 1 at h2
      rw [show x + t • x = (1 + t) • x by rw [add_smul, one_smul], norm_smul, hp, mul_one,
        Real.norm_of_nonneg (by linarith)] at h2
      linarith
    have h3 : F (x, y) = 0 := (hF0 _).2 hp
    rw [h3, sub_zero, smul_eq_mul]
    exact (mul_neg_of_pos_of_neg (inv_pos.2 ht) h1).le
  · have tangent : ∀ (w : EuclideanSpace ℝ (Fin k)) (u : EuclideanSpace ℝ (Fin l)),
        inner ℝ x w = 0 → fderiv ℝ F (x, y) (w, u) = 0 := by
      intro w u hw
      set N : ℝ → ℝ := fun h => (Real.sqrt (1 + h ^ 2 * ‖w‖ ^ 2))⁻¹ with hN
      set γ : ℝ → HandleSpace k l := fun h => (N h • (x + h • w), y + h • u) with hγ
      have hnorm : ∀ h : ℝ, ‖x + h • w‖ = Real.sqrt (1 + h ^ 2 * ‖w‖ ^ 2) := fun h => by
        rw [← Real.sqrt_sq (norm_nonneg (x + h • w)), norm_add_sq_real, inner_smul_right, hw,
          hp, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        ring_nf
      have hpos : ∀ h : ℝ, 0 < Real.sqrt (1 + h ^ 2 * ‖w‖ ^ 2) := fun h =>
        Real.sqrt_pos.2 (by positivity)
      have hzero : ∀ h, F (γ h) = 0 := fun h => by
        refine (hF0 _).2 ?_
        change ‖N h • (x + h • w)‖ = 1
        rw [norm_smul, hnorm, Real.norm_of_nonneg (inv_nonneg.2 (hpos h).le),
          inv_mul_cancel₀ (hpos h).ne']
      have hN0 : HasDerivAt N 0 0 := by
        have h1 : HasDerivAt (fun h : ℝ => 1 + h ^ 2 * ‖w‖ ^ 2) 0 0 := by
          have h2 := ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖w‖ ^ 2)).const_add 1
          exact h2.congr_deriv (by simp)
        have h3 := (h1.sqrt (by simp)).inv (hpos 0).ne'
        exact h3.congr_deriv (by simp)
      have hlin : HasDerivAt (fun h : ℝ => x + h • w) w 0 := by
        have := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
        simpa using this
      have hliny : HasDerivAt (fun h : ℝ => y + h • u) u 0 := by
        have := ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add y
        simpa using this
      have hγ0 : γ 0 = (x, y) := by
        simp [hγ, hN]
      have hγd : HasDerivAt γ (w, u) 0 := by
        have h := hN0.smul hlin
        refine (h.congr_deriv ?_).prodMk hliny
        simp [hN]
      have h1 : HasDerivAt (F ∘ γ) (fderiv ℝ F (x, y) (w, u)) 0 := by
        rw [← hγ0] at hD ⊢
        exact hD.comp_hasDerivAt 0 hγd
      have h2 : HasDerivAt (F ∘ γ) 0 0 := by
        rw [show F ∘ γ = fun _ => 0 from funext hzero]
        exact hasDerivAt_const 0 0
      exact h1.unique h2
    refine ContinuousLinearMap.ext fun v => ?_
    set a : ℝ := inner ℝ x v.1 with ha
    have horth : inner ℝ x (v.1 - a • x) = 0 := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hp, ← ha]
      ring
    have hv : v = a • ((x, 0) : HandleSpace k l) + (v.1 - a • x, v.2) := by
      refine Prod.ext ?_ ?_
      · change v.1 = a • x + (v.1 - a • x)
        rw [add_sub_cancel]
      · change v.2 = a • (0 : EuclideanSpace ℝ (Fin l)) + v.2
        rw [smul_zero, zero_add]
    rw [hv, map_add, map_smul, h0, smul_zero, tangent _ _ horth, add_zero]
    rfl

theorem fderiv_handleDefect_ne_zero {p : HandleSpace k l} (hp : handleDefect p = 1)
    (hy : ‖p.2‖ ^ 2 < 1) : fderiv ℝ (fun q : HandleSpace k l => 1 - handleDefect q) p ≠ 0 := by
  intro h0
  have hG : ContDiff ℝ ∞ fun q : HandleSpace k l => 1 - handleDefect q :=
    contDiff_const.sub (((contDiff_norm_sq ℝ).comp contDiff_fst).add
      (contDiff_handleProfile.comp ((contDiff_norm_sq ℝ).comp contDiff_snd)))
  have hD : HasFDerivAt (fun q : HandleSpace k l => 1 - handleDefect q) 0 p :=
    h0 ▸ (hG.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨x, y⟩ := p
  change ‖y‖ ^ 2 < 1 at hy
  rcases eq_or_ne x 0 with hx | hx
  · have h2 : handleProfile (‖y‖ ^ 2) = 1 := by
      simpa [handleDefect, hx] using hp
    have h4 : 0 < ‖y‖ ^ 2 := by
      refine lt_of_le_of_ne (sq_nonneg _) fun h => ?_
      rw [← h, handleProfile_zero] at h2
      norm_num at h2
    have hγ : HasDerivAt (fun h : ℝ => ((x, h • y) : HandleSpace k l)) (0, y) 1 := by
      have h5 : HasDerivAt (fun h : ℝ => h • y) y 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).smul_const y
      exact (hasDerivAt_const (1 : ℝ) x).prodMk h5
    have h1 : HasDerivAt (fun h : ℝ => 1 - handleDefect ((x, h • y) : HandleSpace k l)) 0 1 := by
      have h5 : HasFDerivAt (fun q : HandleSpace k l => 1 - handleDefect q)
          (0 : HandleSpace k l →L[ℝ] ℝ)
          ((fun h : ℝ => ((x, h • y) : HandleSpace k l)) 1) := by
        simpa only [one_smul] using hD
      exact h5.comp_hasDerivAt 1 hγ
    have h6 : HasDerivAt (fun h : ℝ => 1 - handleDefect ((x, h • y) : HandleSpace k l))
        (-(handleProfile (‖y‖ ^ 2) * -((1 - ‖y‖ ^ 2) ^ 2)⁻¹ * (2 * ‖y‖ ^ 2))) 1 := by
      have h7 : HasDerivAt (fun h : ℝ => h ^ 2 * ‖y‖ ^ 2) (2 * ‖y‖ ^ 2) 1 := by
        simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (‖y‖ ^ 2)
      have h8 : HasDerivAt handleProfile
          (handleProfile (‖y‖ ^ 2) * -((1 - ‖y‖ ^ 2) ^ 2)⁻¹) ((1 : ℝ) ^ 2 * ‖y‖ ^ 2) := by
        rw [one_pow, one_mul]
        exact hasDerivAt_handleProfile hy
      have h9 := (h8.comp 1 h7).const_sub 1
      refine h9.congr_of_eventuallyEq (Eventually.of_forall fun h => ?_)
      change 1 - (‖x‖ ^ 2 + handleProfile (‖h • y‖ ^ 2)) =
        1 - handleProfile (h ^ 2 * ‖y‖ ^ 2)
      rw [hx, norm_zero, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    have h10 := h6.unique h1
    rw [h2, one_mul, neg_eq_zero, mul_eq_zero, neg_eq_zero, inv_eq_zero] at h10
    have h11 : (1 - ‖y‖ ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_pos.2 hy).ne'
    exact h10.elim h11 (mul_ne_zero two_ne_zero h4.ne')
  · have hγ : HasDerivAt (fun h : ℝ => ((h • x, y) : HandleSpace k l)) (x, 0) 1 := by
      have h5 : HasDerivAt (fun h : ℝ => h • x) x 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
      exact h5.prodMk (hasDerivAt_const (1 : ℝ) y)
    have h1 : HasDerivAt (fun h : ℝ => 1 - handleDefect ((h • x, y) : HandleSpace k l)) 0 1 := by
      have h5 : HasFDerivAt (fun q : HandleSpace k l => 1 - handleDefect q)
          (0 : HandleSpace k l →L[ℝ] ℝ)
          ((fun h : ℝ => ((h • x, y) : HandleSpace k l)) 1) := by
        simpa only [one_smul] using hD
      exact h5.comp_hasDerivAt 1 hγ
    have h6 : HasDerivAt (fun h : ℝ => 1 - handleDefect ((h • x, y) : HandleSpace k l))
        (-(2 * ‖x‖ ^ 2)) 1 := by
      have h7 : HasDerivAt (fun h : ℝ => h ^ 2 * ‖x‖ ^ 2) (2 * ‖x‖ ^ 2) 1 := by
        simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (‖x‖ ^ 2)
      have h9 := (h7.add_const (handleProfile (‖y‖ ^ 2))).const_sub 1
      refine h9.congr_of_eventuallyEq (Eventually.of_forall fun h => ?_)
      change 1 - (‖h • x‖ ^ 2 + handleProfile (‖y‖ ^ 2)) =
        1 - (h ^ 2 * ‖x‖ ^ 2 + handleProfile (‖y‖ ^ 2))
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h10 := h6.unique h1
    have h11 : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.2 hx) 2
    linarith

omit [IsManifold (closedModel (m + 2)) ∞ W] in
theorem exists_handle_function [T2Space W] {f : W → ℝ}
    (hf : ContMDiff (closedModel (m + 2)) 𝓘(ℝ) ∞ f)
    (hreg : ∀ x, f x = 0 → mfderiv (closedModel (m + 2)) 𝓘(ℝ) f x ≠ 0)
    (hφ : IsSmoothOpenEmbedding 𝓘(ℝ, HandleSpace k l) (closedModel (m + 2)) φ)
    (h : φ ⁻¹' {x | 0 ≤ f x} = closedBall 0 1 ×ˢ univ) :
    ∃ g : W → ℝ, ContMDiff (closedModel (m + 2)) 𝓘(ℝ) ∞ g ∧
      (∀ x, g x = 0 → mfderiv (closedModel (m + 2)) 𝓘(ℝ) g x ≠ 0) ∧
      {x | 0 ≤ g x} = {x | 0 ≤ f x} \ handleRemoved φ ∧
      g ⁻¹' {0} ⊆ f ⁻¹' {0} ∪ φ '' (closedBall 0 3 ×ˢ closedBall 0 3) := by
  set F : HandleSpace k l → ℝ := f ∘ φ with hF
  have hφs : ContMDiff 𝓘(ℝ, HandleSpace k l) (closedModel (m + 2)) ∞ φ :=
    hφ.isLocalDiffeomorph.contMDiff
  have hinj : Injective φ := hφ.isOpenEmbedding.injective
  have hFs : ContDiff ℝ ∞ F := contMDiff_iff_contDiff.1 (hf.comp hφs)
  have hF1 : ∀ p, 0 ≤ F p ↔ ‖p.1‖ ≤ 1 := fun p => by
    have h1 := Set.ext_iff.1 h p
    change 0 ≤ F p ↔ p.1 ∈ closedBall 0 1 ∧ p.2 ∈ univ at h1
    rw [h1, mem_closedBall_zero_iff]
    exact and_iff_left (mem_univ _)
  have hdF : ∀ p, F p = 0 → fderiv ℝ F p ≠ 0 := fun p hp h0 => by
    refine hreg (φ p) hp (ContinuousLinearMap.ext fun v => ?_)
    obtain ⟨u, hu⟩ := surjective_mfderiv_of_smoothOpenEmbedding hφ p v
    have h1 := mfderiv_comp p (hf.mdifferentiableAt (by simp)) (hφs.mdifferentiableAt (by simp))
      (g := f) (f := φ)
    have h2 := DFunLike.congr_fun h1 u
    rw [mfderiv_eq_fderiv] at h2
    change fderiv ℝ F p u = mfderiv (closedModel (m + 2)) 𝓘(ℝ) f (φ p)
      (mfderiv 𝓘(ℝ, HandleSpace k l) (closedModel (m + 2)) φ p u) at h2
    rw [h0, hu] at h2
    exact h2.symm
  have hF0 : ∀ p, F p = 0 ↔ ‖p.1‖ = 1 := fun p => by
    constructor
    · intro hp
      refine le_antisymm ((hF1 p).1 hp.ge) (le_of_not_gt fun hlt => hdF p hp ?_)
      refine IsLocalMin.fderiv_eq_zero ?_
      filter_upwards [(isOpen_lt continuous_fst.norm continuous_const).mem_nhds hlt]
        with q (hq : ‖q.1‖ < 1)
      rw [hp]
      exact (hF1 q).2 hq.le
    · intro hp
      refine le_antisymm (le_of_not_gt fun hlt => ?_) ((hF1 p).2 hp.le)
      have hγ : Tendsto (fun t : ℝ => ((t • p.1, p.2) : HandleSpace k l)) (𝓝[>] 1) (𝓝 p) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds ?_
        have : Continuous fun t : ℝ => ((t • p.1, p.2) : HandleSpace k l) :=
          (continuous_id.smul continuous_const).prodMk continuous_const
        simpa using this.tendsto 1
      obtain ⟨t, ht, ht1⟩ := ((hγ.eventually
        ((isOpen_lt continuous_const hFs.continuous).mem_nhds hlt)).and
        eventually_mem_nhdsWithin).exists
      change 1 < t at ht1
      have h2 := (hF1 _).1 (le_of_lt ht)
      change ‖t • p.1‖ ≤ 1 at h2
      rw [norm_smul, hp, mul_one, Real.norm_of_nonneg (one_pos.trans ht1).le] at h2
      exact not_le.2 ht1 h2
  set G : HandleSpace k l → ℝ := fun p => 1 - handleDefect p with hG
  set β : HandleSpace k l → ℝ := fun p => handleCut (‖p.1‖ ^ 2) * handleCut (‖p.2‖ ^ 2) with hβ
  set F' : HandleSpace k l → ℝ := fun p => F p + β p * (G p - F p) with hF'
  have hGs : ContDiff ℝ ∞ G :=
    contDiff_const.sub (((contDiff_norm_sq ℝ).comp contDiff_fst).add
      (contDiff_handleProfile.comp ((contDiff_norm_sq ℝ).comp contDiff_snd)))
  have hβs : ContDiff ℝ ∞ β :=
    (contDiff_handleCut.comp ((contDiff_norm_sq ℝ).comp contDiff_fst)).mul
      (contDiff_handleCut.comp ((contDiff_norm_sq ℝ).comp contDiff_snd))
  have hF's : ContDiff ℝ ∞ F' := hFs.add (hβs.mul (hGs.sub hFs))
  have hβm : ∀ p, β p ∈ Icc (0 : ℝ) 1 := fun p =>
    ⟨mul_nonneg (handleCut_mem _).1 (handleCut_mem _).1,
      (mul_le_of_le_one_left (handleCut_mem _).1 (handleCut_mem _).2).trans (handleCut_mem _).2⟩
  have hsign : ∀ p, (0 ≤ F' p ↔ 0 ≤ G p) ∧ (F' p = 0 ↔ G p = 0) := fun p => by
    by_cases hy : 1 ≤ ‖p.2‖ ^ 2
    · have hGp : G p = 1 - ‖p.1‖ ^ 2 := by
        change 1 - (‖p.1‖ ^ 2 + handleProfile (‖p.2‖ ^ 2)) = _
        rw [handleProfile_eq_zero.2 hy, add_zero]
      have hn := norm_nonneg p.1
      have hz : F p = 0 ↔ G p = 0 := by
        rw [hF0, hGp, sub_eq_zero, eq_comm (a := (1 : ℝ)), pow_eq_one_iff_of_nonneg hn two_ne_zero]
      refine sign_convex (hβm p) ?_ hz
      have h1 : 0 ≤ F p ↔ 0 ≤ G p := by
        rw [hF1, hGp, sub_nonneg, pow_le_one_iff_of_nonneg hn two_ne_zero]
      rw [lt_iff_le_and_ne, lt_iff_le_and_ne, h1, ne_comm, Ne, hz, ← Ne, ne_comm]
    · have hy' : ‖p.2‖ ^ 2 < 1 := not_le.1 hy
      have hβy : β p = handleCut (‖p.1‖ ^ 2) := by
        change _ * handleCut (‖p.2‖ ^ 2) = _
        rw [handleCut_of_le (by linarith : ‖p.2‖ ^ 2 ≤ 4), mul_one]
      by_cases hx : ‖p.1‖ ^ 2 ≤ 4
      · have h1 : F' p = G p := by
          change F p + β p * (G p - F p) = G p
          rw [hβy, handleCut_of_le hx]
          ring
        rw [h1]
        exact ⟨Iff.rfl, Iff.rfl⟩
      · have h1 : 1 < ‖p.1‖ := by nlinarith [norm_nonneg p.1]
        have hFn : F p < 0 := lt_of_not_ge fun h => not_le.2 h1 ((hF1 p).1 h)
        have hGn : G p < 0 := by
          have := handleProfile_nonneg (‖p.2‖ ^ 2)
          change 1 - (‖p.1‖ ^ 2 + handleProfile (‖p.2‖ ^ 2)) < 0
          linarith [not_le.1 hx]
        exact sign_convex (hβm p) (iff_of_false hFn.le.not_gt hGn.le.not_gt)
          (iff_of_false hFn.ne hGn.ne)
  set g : W → ℝ := Function.extend φ F' f with hg
  have hgin : ∀ p, g (φ p) = F' p := fun p => hinj.extend_apply _ _ _
  set K : Set W := φ '' (closedBall 0 3 ×ˢ closedBall 0 3) with hK
  have hKc : IsClosed K :=
    (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image
      hφ.isOpenEmbedding.continuous).isClosed
  have hfar : ∀ x ∉ K, g x = f x := fun x hx => by
    by_cases hr : x ∈ range φ
    · obtain ⟨p, rfl⟩ := hr
      have hβ0 : β p = 0 := by
        by_contra hne
        refine hx ⟨p, ⟨?_, ?_⟩, rfl⟩
        · rw [mem_closedBall_zero_iff]
          by_contra hn
          refine hne ?_
          change handleCut (‖p.1‖ ^ 2) * _ = 0
          rw [handleCut_of_ge (by nlinarith [not_le.1 hn]), zero_mul]
        · rw [mem_closedBall_zero_iff]
          by_contra hn
          refine hne ?_
          change _ * handleCut (‖p.2‖ ^ 2) = 0
          rw [handleCut_of_ge (show 9 ≤ ‖p.2‖ ^ 2 by nlinarith [not_le.1 hn]), mul_zero]
      rw [hgin]
      change F p + β p * (G p - F p) = F p
      rw [hβ0, zero_mul, add_zero]
    · exact Function.extend_apply' _ _ _ hr
  have hfar' : ∀ x ∉ K, g =ᶠ[𝓝 x] f := fun x hx => by
    filter_upwards [hKc.isOpen_compl.mem_nhds hx] with y hy using hfar y hy
  have hgs : ContMDiff (closedModel (m + 2)) 𝓘(ℝ) ∞ g := fun x => by
    by_cases hr : x ∈ range φ
    · obtain ⟨p, rfl⟩ := hr
      have hd := hφ.isLocalDiffeomorph p
      have h1 : ContMDiffAt (closedModel (m + 2)) 𝓘(ℝ) ∞ (F' ∘ hd.localInverse) (φ p) :=
        hF's.contMDiff.contMDiffAt.comp _ hd.contMDiffAt_localInverse
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hd.localInverse_eventuallyEq_right] with y hy
      change φ (hd.localInverse y) = y at hy
      change g y = F' (hd.localInverse y)
      rw [← hgin, hy]
    · have hx : x ∉ K := fun ⟨p, _, hp⟩ => hr ⟨p, hp⟩
      exact hf.contMDiffAt.congr_of_eventuallyEq (hfar' x hx)
  have hset : {x | 0 ≤ g x} = {x | 0 ≤ f x} \ handleRemoved φ := by
    ext x
    change 0 ≤ g x ↔ 0 ≤ f x ∧ x ∉ handleRemoved φ
    by_cases hr : x ∈ range φ
    · obtain ⟨p, rfl⟩ := hr
      have hmem : φ p ∈ handleRemoved φ ↔ 1 < handleDefect p := hinj.mem_set_image
      rw [hgin, hmem, (hsign p).1, not_lt]
      change 0 ≤ 1 - handleDefect p ↔ 0 ≤ F p ∧ handleDefect p ≤ 1
      rw [sub_nonneg, hF1]
      exact ⟨fun h => ⟨norm_fst_le_of_handleDefect_le h, h⟩, fun h => h.2⟩
    · have hx : x ∉ K := fun ⟨p, _, hp⟩ => hr ⟨p, hp⟩
      have hm : x ∉ handleRemoved φ := fun ⟨p, _, hp⟩ => hr ⟨p, hp⟩
      rw [hfar x hx]
      exact (and_iff_left hm).symm
  refine ⟨g, hgs, fun x hx h0 => ?_, hset, fun x (hx : g x = 0) => ?_⟩
  · by_cases hr : x ∈ range φ
    · obtain ⟨p, rfl⟩ := hr
      rw [hgin] at hx
      have hGp : G p = 0 := (hsign p).2.1 hx
      have hdef : handleDefect p = 1 := (sub_eq_zero.1 hGp).symm
      have hF'0 : fderiv ℝ F' p = 0 := by
        have h1 := mfderiv_comp p (hgs.mdifferentiableAt (by simp))
          (hφs.mdifferentiableAt (by simp)) (g := g) (f := φ)
        rw [h0, ContinuousLinearMap.zero_comp, show g ∘ φ = F' from funext hgin,
          mfderiv_eq_fderiv] at h1
        exact h1
      by_cases hy : ‖p.2‖ ^ 2 < 1
      · have hx1 : ‖p.1‖ ≤ 1 := norm_fst_le_of_handleDefect_le hdef.le
        have hev : F' =ᶠ[𝓝 p] G := by
          have h1 : ∀ᶠ q in 𝓝 p, ‖q.1‖ ^ 2 < 4 := (isOpen_lt (continuous_fst.norm.pow 2)
            continuous_const).mem_nhds
              (show ‖p.1‖ ^ 2 < 4 by
                nlinarith [mul_le_mul hx1 hx1 (norm_nonneg p.1) zero_le_one])
          have h2 : ∀ᶠ q in 𝓝 p, ‖q.2‖ ^ 2 < 4 := (isOpen_lt (continuous_snd.norm.pow 2)
            continuous_const).mem_nhds (show ‖p.2‖ ^ 2 < 4 by linarith)
          filter_upwards [h1, h2] with q hq1 hq2
          change F q + handleCut (‖q.1‖ ^ 2) * handleCut (‖q.2‖ ^ 2) * (G q - F q) = G q
          rw [handleCut_of_le hq1.le, handleCut_of_le hq2.le]
          ring
        rw [hev.fderiv_eq] at hF'0
        exact fderiv_handleDefect_ne_zero hdef hy hF'0
      · have hy' : 1 ≤ ‖p.2‖ ^ 2 := not_lt.1 hy
        have hx1 : ‖p.1‖ = 1 := by
          unfold handleDefect at hdef
          rw [handleProfile_eq_zero.2 hy', add_zero,
            pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at hdef
          exact hdef
        have hFp : F p = 0 := (hF0 p).2 hx1
        have hneg := fderiv_radial_neg hFs hF1 hF0 hx1 (hdF p hFp)
        have hDF : HasFDerivAt F (fderiv ℝ F p) p :=
          (hFs.contDiffAt.differentiableAt (by simp)).hasFDerivAt
        have hDG : HasFDerivAt G (fderiv ℝ G p) p :=
          (hGs.contDiffAt.differentiableAt (by simp)).hasFDerivAt
        have hDβ : HasFDerivAt β (fderiv ℝ β p) p :=
          (hβs.contDiffAt.differentiableAt (by simp)).hasFDerivAt
        have hDF' := hDF.add (hDβ.mul (hDG.sub hDF))
        have hGv : fderiv ℝ G p (p.1, 0) = -2 := by
          have hγ : HasDerivAt (fun t : ℝ => ((t • p.1, p.2) : HandleSpace k l)) (p.1, 0) 1 := by
            have h5 : HasDerivAt (fun t : ℝ => t • p.1) p.1 1 := by
              simpa using (hasDerivAt_id (1 : ℝ)).smul_const p.1
            exact h5.prodMk (hasDerivAt_const (1 : ℝ) p.2)
          have h1 : HasDerivAt (fun t : ℝ => G (t • p.1, p.2)) (fderiv ℝ G p (p.1, 0)) 1 := by
            have h5 : HasFDerivAt G (fderiv ℝ G p)
                ((fun t : ℝ => ((t • p.1, p.2) : HandleSpace k l)) 1) := by
              simpa only [one_smul] using hDG
            exact h5.comp_hasDerivAt 1 hγ
          have h2 : HasDerivAt (fun t : ℝ => G (t • p.1, p.2)) (-2) 1 := by
            have h7 : HasDerivAt (fun t : ℝ => t ^ 2) 2 1 := by
              simpa using hasDerivAt_pow 2 (1 : ℝ)
            refine (h7.const_sub 1).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
            change 1 - (‖t • p.1‖ ^ 2 + handleProfile (‖p.2‖ ^ 2)) = 1 - t ^ 2
            rw [handleProfile_eq_zero.2 hy', add_zero, norm_smul, hx1, mul_one, Real.norm_eq_abs,
              sq_abs]
          exact h1.unique h2
        have h3 := DFunLike.congr_fun (hDF'.fderiv.symm.trans hF'0) ((p.1, 0) : HandleSpace k l)
        change fderiv ℝ F p (p.1, 0) + (β p * (fderiv ℝ G p (p.1, 0) - fderiv ℝ F p (p.1, 0)) +
          (G p - F p) * fderiv ℝ β p (p.1, 0)) = 0 at h3
        rw [hGp, hFp, sub_zero, zero_mul, add_zero, hGv] at h3
        have h4 := hβm p
        rcases h4.2.lt_or_eq with h5 | h5
        · have h6 := mul_neg_of_pos_of_neg (sub_pos.2 h5) hneg
          nlinarith [h4.1]
        · rw [h5] at h3
          linarith
    · have hx' : x ∉ K := fun ⟨p, _, hp⟩ => hr ⟨p, hp⟩
      rw [(hfar' x hx').mfderiv_eq] at h0
      rw [hfar x hx'] at hx
      exact hreg x hx h0
  · by_cases hxK : x ∈ K
    · exact Or.inr hxK
    · exact Or.inl (show f x = 0 by rw [← hfar x hxK]; exact hx)

theorem Cut.exists_of_function [T2Space W] [SecondCountableTopology W] {g : W → ℝ}
    (hg : ContMDiff (closedModel (m + 2)) 𝓘(ℝ) ∞ g)
    (hreg : ∀ x, g x = 0 → mfderiv (closedModel (m + 2)) 𝓘(ℝ) g x ≠ 0)
    (hcpt : IsCompact (g ⁻¹' {0})) : ∃ c : Cut m W, c.side = {x | 0 ≤ g x} := by
  obtain ⟨S, β, hβ, hpre, hfr⟩ := exists_bicollar_level hg 0 hreg hcpt
  exact ⟨⟨S, β, hβ, {x | 0 ≤ g x}, isClosed_le continuous_const hg.continuous, hpre, hfr⟩, rfl⟩

omit [IsManifold (closedModel (m + 2)) ∞ W] in
theorem Cut.isCompact_level (c : Cut m W) : IsCompact c.level :=
  isCompact_range c.continuous_level

theorem Cut.exists_removeHandle [T2Space W] [SecondCountableTopology W] (c : Cut m W)
    (hφ : IsSmoothOpenEmbedding 𝓘(ℝ, HandleSpace k l) (closedModel (m + 2)) φ)
    (hside : φ ⁻¹' c.side = closedBall 0 1 ×ˢ univ) :
    ∃ c' : Cut m W, c'.side = c.side \ handleRemoved φ := by
  obtain ⟨f, hf, hfs, hreg⟩ := c.exists_defining
  have hz : f ⁻¹' {0} = c.level := by
    rw [← frontier_nonneg_of_regular hf hreg, ← hfs, c.frontier_side]
    rfl
  obtain ⟨g, hg, hgreg, hgs, hgz⟩ := exists_handle_function hf hreg hφ (hfs ▸ hside)
  have hcpt : IsCompact (g ⁻¹' {0}) := by
    refine IsCompact.of_isClosed_subset (c.isCompact_level.union
      (((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) 3).prod
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin l)) 3)).image
          hφ.isOpenEmbedding.continuous)) (isClosed_singleton.preimage hg.continuous) ?_
    rw [← hz]
    exact hgz
  obtain ⟨c', hc'⟩ := Cut.exists_of_function hg hgreg hcpt
  exact ⟨c', by rw [hc', hgs, hfs]⟩

theorem Cut.exists_addHandle [T2Space W] [SecondCountableTopology W] (c : Cut m W)
    (hφ : IsSmoothOpenEmbedding 𝓘(ℝ, HandleSpace k l) (closedModel (m + 2)) φ)
    (hcoside : φ ⁻¹' c.coside = closedBall 0 1 ×ˢ univ) :
    ∃ c' : Cut m W, c'.coside = c.coside \ handleRemoved φ := by
  obtain ⟨f, hf, hfs, hreg⟩ := c.exists_defining
  have hz : f ⁻¹' {0} = c.level := by
    rw [← frontier_nonneg_of_regular hf hreg, ← hfs, c.frontier_side]
    rfl
  have hnf : ContMDiff (closedModel (m + 2)) 𝓘(ℝ) ∞ fun x => -f x := hf.neg
  have hnreg : ∀ x, -f x = 0 → mfderiv (closedModel (m + 2)) 𝓘(ℝ) (fun x => -f x) x ≠ 0 := by
    intro x hx h
    have h1 : -mfderiv (closedModel (m + 2)) 𝓘(ℝ) f x = 0 := mfderiv_neg.symm.trans h
    exact hreg x (neg_eq_zero.1 hx) (neg_eq_zero.1 h1)
  have hcos : c.coside = {x | 0 ≤ -f x} := by
    change (interior c.side)ᶜ = _
    rw [hfs, interior_nonneg_of_regular hf hreg]
    exact Set.ext fun x => (not_lt (α := ℝ)).trans neg_nonneg.symm
  obtain ⟨g, hg, hgreg, hgs, hgz⟩ := exists_handle_function hnf hnreg hφ (hcos ▸ hcoside)
  have hng : ContMDiff (closedModel (m + 2)) 𝓘(ℝ) ∞ fun x => -g x := hg.neg
  have hngreg : ∀ x, -g x = 0 → mfderiv (closedModel (m + 2)) 𝓘(ℝ) (fun x => -g x) x ≠ 0 := by
    intro x hx h
    have h1 : -mfderiv (closedModel (m + 2)) 𝓘(ℝ) g x = 0 := mfderiv_neg.symm.trans h
    exact hgreg x (neg_eq_zero.1 hx) (neg_eq_zero.1 h1)
  have hcpt : IsCompact ((fun x => -g x) ⁻¹' {0}) := by
    refine IsCompact.of_isClosed_subset (c.isCompact_level.union
      (((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) 3).prod
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin l)) 3)).image
          hφ.isOpenEmbedding.continuous)) (isClosed_singleton.preimage hng.continuous)
      fun x (hx : -g x = 0) => ?_
    rcases hgz (show g x = 0 from neg_eq_zero.1 hx) with h | h
    · refine Or.inl (hz ▸ ?_)
      exact neg_eq_zero.1 (show -f x = 0 from h)
    · exact Or.inr h
  obtain ⟨c', hc'⟩ := Cut.exists_of_function hng hngreg hcpt
  refine ⟨c', ?_⟩
  change (interior c'.side)ᶜ = _
  rw [hc', interior_nonneg_of_regular hng hngreg, hcos, ← hgs]
  exact Set.ext fun x => (not_lt (α := ℝ)).trans neg_nonpos

omit [IsManifold (closedModel (m + 2)) ∞ W] in
theorem isOpen_handleRemoved
    (hφ : IsSmoothOpenEmbedding 𝓘(ℝ, HandleSpace k l) (closedModel (m + 2)) φ) :
    IsOpen (handleRemoved φ) :=
  hφ.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_const continuous_handleDefect)

theorem isCompact_handleBox (hφ : Continuous φ) (a b : ℝ) :
    IsCompact (φ '' (closedBall 0 a ×ˢ closedBall 0 b)) :=
  ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image hφ

omit [TopologicalSpace W] [ChartedSpace (Fin (m + 2) → ℝ) W]
  [IsManifold (closedModel (m + 2)) ∞ W] in
theorem mem_of_preimage_handle {A : Set W} (h : φ ⁻¹' A = closedBall 0 1 ×ˢ univ)
    (p : HandleSpace k l) : φ p ∈ A ↔ ‖p.1‖ ≤ 1 := by
  have h1 := Set.ext_iff.1 h p
  change φ p ∈ A ↔ p.1 ∈ closedBall 0 1 ∧ p.2 ∈ univ at h1
  rw [h1, mem_closedBall_zero_iff]
  exact and_iff_left (mem_univ _)

theorem continuousOn_of_two_closed {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {C D : Set X} (hC : IsClosed C) (hD : IsClosed D) (hcov : C ∪ D = univ)
    (hfC : ContinuousOn f C) (hfD : ContinuousOn f D) : Continuous f := by
  have h := hfC.union_of_isClosed hfD hC hD
  rwa [hcov, continuousOn_univ] at h

omit [IsManifold (closedModel (m + 2)) ∞ W] in
theorem exists_handle_side_retraction {A : Set W}
    (hφ : IsSmoothOpenEmbedding 𝓘(ℝ, HandleSpace k l) (closedModel (m + 2)) φ)
    (h : φ ⁻¹' A = closedBall 0 1 ×ˢ univ) [T2Space W] :
    ∃ D : C((A \ handleCore φ : Set W) × I, (A \ handleCore φ : Set W)),
      (∀ x : (A \ handleCore φ : Set W), D (x, 0) = x) ∧
        (∀ x, (D (x, 1) : W) ∈ A \ handleRemoved φ) ∧
        ∀ x : (A \ handleCore φ : Set W), (x : W) ∈ A \ handleRemoved φ →
          ∀ t, D (x, t) = x := by
  classical
  have hmem := mem_of_preimage_handle h
  have hinj : Injective φ := hφ.isOpenEmbedding.injective
  set e := hφ.isOpenEmbedding.toOpenPartialHomeomorph φ with he
  have hsymm : ∀ p, e.symm (φ p) = p := fun p =>
    hφ.isOpenEmbedding.toOpenPartialHomeomorph_left_inv
  set H : HandleSpace k l → ℝ := fun p => Real.sqrt (handleHeight (1 - ‖p.1‖ ^ 2)) with hH
  set ρ : HandleSpace k l → ℝ := fun p => max ‖p.2‖ (H p) / ‖p.2‖ with hρ
  set M : HandleSpace k l × I → HandleSpace k l := fun q =>
    (q.1.1, (1 - (q.2 : ℝ) + q.2 * ρ q.1) • q.1.2) with hM
  have hsq : ∀ p : HandleSpace k l, ‖p.1‖ ≤ 1 → 1 - ‖p.1‖ ^ 2 ∈ Icc (0 : ℝ) 1 :=
    fun p hp => ⟨by nlinarith [norm_nonneg p.1, mul_le_mul hp hp (norm_nonneg p.1) zero_le_one],
      by linarith [sq_nonneg ‖p.1‖]⟩
  have hρ1 : ∀ p : HandleSpace k l, p.2 ≠ 0 → 1 ≤ ρ p := fun p hp =>
    (one_le_div (norm_pos_iff.2 hp)).2 (le_max_left _ _)
  have hscale : ∀ (p : HandleSpace k l) (t : I), p.2 ≠ 0 → 1 ≤ 1 - (t : ℝ) + t * ρ p := by
    intro p t hp
    nlinarith [hρ1 p hp, t.2.1]
  have hid : ∀ p : HandleSpace k l, ‖p.1‖ ≤ 1 → p.2 ≠ 0 → handleDefect p ≤ 1 → ∀ t, M (p, t) = p := by
    intro p hp hy hd t
    have h1 : handleHeight (1 - ‖p.1‖ ^ 2) ≤ ‖p.2‖ ^ 2 := by
      refine (handleProfile_le_iff (hsq p hp)).1 ?_
      unfold handleDefect at hd
      linarith
    have h2 : H p ≤ ‖p.2‖ := by
      rw [← Real.sqrt_sq (norm_nonneg p.2)]
      exact Real.sqrt_le_sqrt h1
    have h3 : ρ p = 1 := by
      change max ‖p.2‖ (H p) / ‖p.2‖ = 1
      rw [max_eq_left h2, div_self (norm_ne_zero_iff.2 hy)]
    change ((p.1, (1 - (t : ℝ) + t * ρ p) • p.2) : HandleSpace k l) = p
    rw [h3, mul_one, sub_add_cancel, one_smul]
  have hdata : ∀ x ∈ A \ handleCore φ, ∀ p, φ p = x → ‖p.1‖ ≤ 1 ∧ p.2 ≠ 0 := by
    intro x hx p hp
    have h1 : ‖p.1‖ ≤ 1 := (hmem p).1 (hp ▸ hx.1)
    refine ⟨h1, fun h0 => hx.2 ⟨p, ⟨mem_closedBall_zero_iff.2 h1, h0⟩, hp⟩⟩
  have hrem : ∀ x ∈ handleRemoved φ, φ (e.symm x) = x := by
    rintro _ ⟨p, _, rfl⟩
    rw [hsymm]
  set G : W × I → W := fun q =>
    if q.1 ∈ handleRemoved φ then φ (M (e.symm q.1, q.2)) else q.1 with hG
  have hGbox : ∀ p : HandleSpace k l, φ p ∈ A \ handleCore φ → ∀ t, G (φ p, t) = φ (M (p, t)) := by
    intro p hp t
    obtain ⟨h1, h2⟩ := hdata _ hp p rfl
    by_cases hr : φ p ∈ handleRemoved φ
    · change ite _ _ _ = _
      rw [ite_eq_left hr, hsymm]
    · have hd : handleDefect p ≤ 1 := not_lt.1 fun hd => hr ⟨p, hd, rfl⟩
      change ite _ _ _ = _
      rw [ite_eq_right hr, hid p h1 h2 hd]
  have hGA : ∀ x ∈ A \ handleCore φ, ∀ t, G (x, t) ∈ A \ handleCore φ := by
    intro x hx t
    by_cases hr : x ∈ handleRemoved φ
    · obtain ⟨p, _, rfl⟩ := hr
      obtain ⟨h1, h2⟩ := hdata _ hx p rfl
      rw [hGbox p hx]
      refine ⟨(hmem _).2 h1, fun ⟨q, hq, hqe⟩ => ?_⟩
      have h3 := hinj hqe
      have h4 : (M (p, t)).2 = 0 := by
        rw [← h3]
        exact hq.2
      change (1 - (t : ℝ) + t * ρ p) • p.2 = 0 at h4
      exact (smul_eq_zero.1 h4).elim (one_pos.trans_le (hscale p t h2)).ne' h2
    · change (ite _ _ _ : W) ∈ _
      rw [ite_eq_right hr]
      exact hx
  set C₁ : Set ((A \ handleCore φ : Set W) × I) :=
    (fun q => (q.1 : W)) ⁻¹' (φ '' (closedBall 0 1 ×ˢ closedBall 0 1)) with hC₁
  set C₂ : Set ((A \ handleCore φ : Set W) × I) :=
    (fun q => (q.1 : W)) ⁻¹' (handleRemoved φ)ᶜ with hC₂
  have hval : Continuous fun q : (A \ handleCore φ : Set W) × I => (q.1 : W) :=
    continuous_subtype_val.comp continuous_fst
  have hcov : C₁ ∪ C₂ = univ := by
    refine eq_univ_of_forall fun q => ?_
    by_cases hr : (q.1 : W) ∈ handleRemoved φ
    · obtain ⟨p, hd, hp⟩ := hr
      have h1 := (hdata _ q.1.2 p hp).1
      have h2 := norm_snd_lt_of_one_lt_handleDefect h1 hd
      exact Or.inl ⟨p, ⟨mem_closedBall_zero_iff.2 h1, mem_closedBall_zero_iff.2 h2.le⟩, hp⟩
    · exact Or.inr hr
  have hcont : Continuous fun q : (A \ handleCore φ : Set W) × I => G ((q.1 : W), q.2) := by
    refine continuousOn_of_two_closed (C := C₁) (D := C₂)
      ((isCompact_handleBox hφ.isOpenEmbedding.continuous 1 1).isClosed.preimage hval)
      ((isOpen_handleRemoved hφ).isClosed_compl.preimage hval) hcov ?_ ?_
    · have h1 : ContinuousOn (fun q : (A \ handleCore φ : Set W) × I => e.symm (q.1 : W)) C₁ := by
        refine e.continuousOn_symm.comp hval.continuousOn fun q hq => ?_
        obtain ⟨p, _, hp⟩ := hq
        change φ p = (q.1 : W) at hp
        rw [← hp]
        exact e.map_source (mem_univ p)
      have h2 : ∀ q ∈ C₁, ‖(e.symm (q.1 : W)).1‖ ≤ 1 ∧ (e.symm (q.1 : W)).2 ≠ 0 := by
        rintro q ⟨p, _, hp⟩
        change φ p = (q.1 : W) at hp
        rw [← hp, hsymm]
        exact hdata _ q.1.2 p hp
      have h3 : ContinuousOn (fun q : (A \ handleCore φ : Set W) × I => H (e.symm (q.1 : W))) C₁ :=
        (continuousOn_handleHeight.comp
          (continuousOn_const.sub ((h1.fst.norm).pow 2))
          fun q _ => show 1 - ‖(e.symm (q.1 : W)).1‖ ^ 2 ≤ 1 by
            linarith [sq_nonneg ‖(e.symm (q.1 : W)).1‖]).sqrt
      have h4 : ContinuousOn (fun q : (A \ handleCore φ : Set W) × I => ρ (e.symm (q.1 : W))) C₁ :=
        (continuous_max.comp_continuousOn (h1.snd.norm.prodMk h3)).div h1.snd.norm fun q hq => norm_ne_zero_iff.2 (h2 q hq).2
      have h5 : ContinuousOn (fun q : (A \ handleCore φ : Set W) × I => (q.2 : ℝ)) C₁ :=
        (continuous_subtype_val.comp continuous_snd).continuousOn
      have h6 : ContinuousOn (fun q : (A \ handleCore φ : Set W) × I =>
          M (e.symm (q.1 : W), q.2)) C₁ :=
        h1.fst.prodMk (((continuousOn_const.sub h5).add (h5.mul h4)).smul h1.snd)
      refine (hφ.isOpenEmbedding.continuous.comp_continuousOn h6).congr fun q hq => ?_
      obtain ⟨p, _, hp⟩ := hq
      change φ p = (q.1 : W) at hp
      change G ((q.1 : W), q.2) = φ (M (e.symm (q.1 : W), q.2))
      rw [← hp, hsymm]
      exact hGbox p (hp ▸ q.1.2) _
    · refine hval.continuousOn.congr fun q hq => ?_
      exact ite_eq_right hq
  refine ⟨⟨fun q => ⟨G ((q.1 : W), q.2), hGA _ q.1.2 _⟩, hcont.subtype_mk _⟩, fun x => ?_,
    fun x => ?_, fun x hx t => ?_⟩
  · refine Subtype.ext ?_
    change G ((x : W), 0) = x
    by_cases hr : (x : W) ∈ handleRemoved φ
    · change ite _ _ _ = _
      rw [ite_eq_left hr]
      have h1 : M (e.symm (x : W), 0) = e.symm (x : W) := by
        change ((_, (1 - ((0 : I) : ℝ) + ((0 : I) : ℝ) * ρ (e.symm (x : W))) •
          (e.symm (x : W)).2) : HandleSpace k l) = _
        rw [Set.Icc.coe_zero, zero_mul, sub_zero, add_zero, one_smul]
      rw [h1, hrem _ hr]
    · exact ite_eq_right hr
  · change G ((x : W), 1) ∈ A \ handleRemoved φ
    by_cases hr : (x : W) ∈ handleRemoved φ
    · obtain ⟨p, _, hp⟩ := hr
      have hx : φ p ∈ A \ handleCore φ := hp ▸ x.2
      obtain ⟨h1, h2⟩ := hdata _ hx p rfl
      rw [← hp, hGbox p hx]
      refine ⟨(hmem _).2 h1, fun ⟨q, hq, hqe⟩ => ?_⟩
      rw [hinj hqe] at hq
      refine not_lt.2 ?_ (show 1 < handleDefect (M (p, 1)) from hq)
      have h3 : ‖(M (p, 1)).2‖ = max ‖p.2‖ (H p) := by
        change ‖(1 - ((1 : I) : ℝ) + ((1 : I) : ℝ) * ρ p) • p.2‖ = _
        rw [Set.Icc.coe_one, one_mul, sub_self, zero_add, norm_smul,
          Real.norm_of_nonneg (zero_le_one.trans (hρ1 p h2))]
        exact div_mul_cancel₀ _ (norm_ne_zero_iff.2 h2)
      have h4 : handleHeight (1 - ‖p.1‖ ^ 2) ≤ ‖(M (p, 1)).2‖ ^ 2 := by
        have h5 := (handleHeight_mem (hsq p h1).2).1
        rw [h3, ← Real.sq_sqrt h5.le]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
      have h6 := (handleProfile_le_iff (hsq p h1)).2 h4
      change ‖p.1‖ ^ 2 + handleProfile (‖(M (p, 1)).2‖ ^ 2) ≤ 1
      linarith
    · change (ite _ _ _ : W) ∈ _
      rw [ite_eq_right hr]
      exact ⟨x.2.1, hr⟩
  · exact Subtype.ext (ite_eq_right hx.2)

omit [IsManifold (closedModel (m + 2)) ∞ W] in
theorem preimage_interior_removeHandle {A : Set W}
    (hφ : IsSmoothOpenEmbedding 𝓘(ℝ, HandleSpace k l) (closedModel (m + 2)) φ)
    (h : φ ⁻¹' A = closedBall 0 1 ×ˢ univ) :
    φ ⁻¹' (A \ handleRemoved φ) = {p | handleDefect p ≤ 1} ∧
      φ ⁻¹' interior (A \ handleRemoved φ) = {p | handleDefect p < 1} := by
  have h1 : φ ⁻¹' (A \ handleRemoved φ) = {p | handleDefect p ≤ 1} := by
    ext p
    have hr : φ p ∈ handleRemoved φ ↔ 1 < handleDefect p :=
      hφ.isOpenEmbedding.injective.mem_set_image
    change φ p ∈ A ∧ φ p ∉ handleRemoved φ ↔ handleDefect p ≤ 1
    rw [mem_of_preimage_handle h, hr, not_lt]
    exact ⟨fun h => h.2, fun h => ⟨norm_fst_le_of_handleDefect_le h, h⟩⟩
  refine ⟨h1, ?_⟩
  rw [hφ.isOpenEmbedding.isOpenMap.preimage_interior_eq_interior_preimage
    hφ.isOpenEmbedding.continuous, h1, interior_handleDefect_le]

omit [IsManifold (closedModel (m + 2)) ∞ W] in
theorem exists_handle_coside_retraction {A : Set W}
    (hφ : IsSmoothOpenEmbedding 𝓘(ℝ, HandleSpace k l) (closedModel (m + 2)) φ)
    (h : φ ⁻¹' A = closedBall 0 1 ×ˢ univ) [T2Space W] :
    ∃ D : C(((interior (A \ handleRemoved φ))ᶜ : Set W) × I,
        ((interior (A \ handleRemoved φ))ᶜ : Set W)),
      (∀ x : ((interior (A \ handleRemoved φ))ᶜ : Set W), D (x, 0) = x) ∧
        (∀ x, (D (x, 1) : W) ∈ (interior A)ᶜ ∪ handleCore φ) ∧
        ∀ x : ((interior (A \ handleRemoved φ))ᶜ : Set W),
          (x : W) ∈ (interior A)ᶜ ∪ handleCore φ → ∀ t, D (x, t) = x := by
  classical
  have hinj : Injective φ := hφ.isOpenEmbedding.injective
  set e := hφ.isOpenEmbedding.toOpenPartialHomeomorph φ with he
  have hsymm : ∀ p, e.symm (φ p) = p := fun p =>
    hφ.isOpenEmbedding.toOpenPartialHomeomorph_left_inv
  set B : Set W := (interior (A \ handleRemoved φ))ᶜ with hB
  have hBm : ∀ p, φ p ∈ B ↔ 1 ≤ handleDefect p := fun p => by
    have h1 := Set.ext_iff.1 (preimage_interior_removeHandle hφ h).2 p
    change φ p ∈ interior (A \ handleRemoved φ) ↔ handleDefect p < 1 at h1
    change φ p ∉ interior (A \ handleRemoved φ) ↔ _
    rw [h1, not_lt]
  have hAi : ∀ p, φ p ∈ interior A ↔ ‖p.1‖ < 1 := fun p => by
    have h1 : φ ⁻¹' interior A = ball 0 1 ×ˢ univ := by
      rw [hφ.isOpenEmbedding.isOpenMap.preimage_interior_eq_interior_preimage
        hφ.isOpenEmbedding.continuous, h, interior_prod_eq, interior_univ,
        interior_closedBall _ one_ne_zero]
    have h2 := Set.ext_iff.1 h1 p
    change φ p ∈ interior A ↔ p.1 ∈ ball 0 1 ∧ p.2 ∈ univ at h2
    rw [h2, mem_ball_zero_iff]
    exact and_iff_left (mem_univ _)
  set μ : HandleSpace k l → ℝ := fun p => 2 / max (2 - ‖p.2‖) (2 * ‖p.1‖) with hμ
  set ν : HandleSpace k l → ℝ := fun p => max 0 (2 - μ p * (2 - ‖p.2‖)) with hν
  set Z : HandleSpace k l → EuclideanSpace ℝ (Fin l) := fun p => (ν p / ‖p.2‖) • p.2 with hZ
  set M : HandleSpace k l × I → HandleSpace k l := fun q =>
    ((1 - (q.2 : ℝ) + q.2 * μ q.1) • q.1.1, (1 - (q.2 : ℝ)) • q.1.2 + (q.2 : ℝ) • Z q.1) with hM
  set Box : Set (HandleSpace k l) := {p | ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1} with hBox
  have hden : ∀ p ∈ Box, 1 ≤ max (2 - ‖p.2‖) (2 * ‖p.1‖) := fun p hp =>
    le_max_of_le_left (by linarith [hp.2])
  have hμ1 : ∀ p ∈ Box, 1 ≤ μ p := fun p hp => by
    refine (one_le_div (one_pos.trans_le (hden p hp))).2 (max_le ?_ ?_)
    · linarith [norm_nonneg p.2]
    · linarith [hp.1]
  have hν0 : ∀ p, 0 ≤ ν p := fun p => le_max_left _ _
  have hνs : ∀ p ∈ Box, ν p ≤ ‖p.2‖ := fun p hp => by
    refine max_le (norm_nonneg _) ?_
    have h1 : (2 - ‖p.2‖) * 1 ≤ (2 - ‖p.2‖) * μ p :=
      mul_le_mul_of_nonneg_left (hμ1 p hp) (by linarith [hp.2])
    linarith
  have hZn : ∀ p ∈ Box, ‖Z p‖ = ν p := fun p hp => by
    change ‖(ν p / ‖p.2‖) • p.2‖ = ν p
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hν0 p) (norm_nonneg _))]
    rcases eq_or_ne p.2 0 with h0 | h0
    · have h1 : ν p = 0 :=
        le_antisymm (by simpa [h0] using hνs p hp) (hν0 p)
      rw [h1, zero_div, zero_mul]
    · exact div_mul_cancel₀ _ (norm_ne_zero_iff.2 h0)
  have hZself : ∀ p : HandleSpace k l, ν p = ‖p.2‖ → Z p = p.2 := fun p hp => by
    change (ν p / ‖p.2‖) • p.2 = p.2
    rcases eq_or_ne p.2 0 with h0 | h0
    · rw [h0, smul_zero]
    · rw [hp, div_self (norm_ne_zero_iff.2 h0), one_smul]
  have hMid : ∀ p, μ p = 1 → Z p = p.2 → ∀ t, M (p, t) = p := by
    intro p h1 h2 t
    change (((1 - (t : ℝ) + t * μ p) • p.1, (1 - (t : ℝ)) • p.2 + (t : ℝ) • Z p) :
      HandleSpace k l) = p
    rw [h1, h2, mul_one, sub_add_cancel, one_smul, ← add_smul, sub_add_cancel, one_smul]
  have hrim : ∀ p ∈ Box, ‖p.1‖ = 1 → ∀ t, M (p, t) = p := by
    intro p hp h1 t
    have h2 : μ p = 1 := by
      change 2 / max (2 - ‖p.2‖) (2 * ‖p.1‖) = 1
      rw [h1, mul_one, max_eq_right (by linarith [norm_nonneg p.2]), div_self two_ne_zero]
    refine hMid p h2 (hZself p ?_) t
    change max 0 (2 - μ p * (2 - ‖p.2‖)) = ‖p.2‖
    rw [h2, one_mul, sub_sub_cancel, max_eq_right (norm_nonneg _)]
  have hedge : ∀ p ∈ Box, 1 ≤ handleDefect p → (‖p.1‖ = 1 ∨ ‖p.2‖ = 1) → ‖p.1‖ = 1 := by
    rintro p hp hd (h1 | h1)
    · exact h1
    · have h0 : handleProfile (‖p.2‖ ^ 2) = 0 := handleProfile_eq_zero.2 (by rw [h1, one_pow])
      unfold handleDefect at hd
      rw [h0, add_zero] at hd
      refine le_antisymm hp.1 (le_of_not_gt fun h2 => not_lt.2 hd ?_)
      exact pow_lt_one₀ (norm_nonneg _) h2 two_ne_zero
  have hZc : ContinuousOn Z Box := by
    intro p hp
    have hμc : ContinuousWithinAt μ Box p :=
      (continuousAt_const.div ((continuousAt_const.sub continuous_snd.norm.continuousAt).max
        (continuousAt_const.mul continuous_fst.norm.continuousAt))
        (one_pos.trans_le (hden p hp)).ne').continuousWithinAt
    have hνc : ContinuousWithinAt ν Box p :=
      continuousWithinAt_const.max (continuousWithinAt_const.sub
        (hμc.mul (continuousWithinAt_const.sub continuous_snd.norm.continuousWithinAt)))
    rcases eq_or_ne p.2 0 with h0 | h0
    · have h1 : Z p = 0 := by
        change (ν p / ‖p.2‖) • p.2 = 0
        rw [h0, smul_zero]
      rw [ContinuousWithinAt, h1]
      refine squeeze_zero_norm' (a := fun q : HandleSpace k l => ‖q.2‖) ?_ ?_
      · filter_upwards [eventually_mem_nhdsWithin] with q hq
        rw [hZn q hq]
        exact hνs q hq
      · have := (continuous_snd.norm.continuousWithinAt (s := Box) (x := p))
        rw [ContinuousWithinAt, h0, norm_zero] at this
        exact this
    · exact (hνc.div continuous_snd.norm.continuousWithinAt (norm_ne_zero_iff.2 h0)).smul
        continuous_snd.continuousWithinAt
  set C₁ : Set (B × I) := (fun q => (q.1 : W)) ⁻¹' (φ '' Box) with hC₁
  set C₂ : Set (B × I) := (fun q => (q.1 : W)) ⁻¹' (φ '' (ball 0 1 ×ˢ ball 0 1))ᶜ with hC₂
  have hval : Continuous fun q : B × I => (q.1 : W) := continuous_subtype_val.comp continuous_fst
  have hBoxc : IsCompact Box := by
    have h1 : Box = closedBall 0 1 ×ˢ closedBall 0 1 := by
      ext p
      change _ ∧ _ ↔ p.1 ∈ closedBall 0 1 ∧ p.2 ∈ closedBall 0 1
      rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff]
    rw [h1]
    exact (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hopen : IsOpen (φ '' (ball 0 1 ×ˢ ball 0 1)) :=
    hφ.isOpenEmbedding.isOpenMap _ (isOpen_ball.prod isOpen_ball)
  have hsub : φ '' (ball 0 1 ×ˢ ball 0 1) ⊆ φ '' Box := image_mono fun p hp =>
    ⟨(mem_ball_zero_iff.1 hp.1).le, (mem_ball_zero_iff.1 hp.2).le⟩
  have hcov : C₁ ∪ C₂ = univ := by
    refine eq_univ_of_forall fun q => ?_
    by_cases hr : (q.1 : W) ∈ φ '' (ball 0 1 ×ˢ ball 0 1)
    · exact Or.inl (hsub hr)
    · exact Or.inr hr
  set G : W × I → W := fun q =>
    if q.1 ∈ φ '' (ball 0 1 ×ˢ ball 0 1) then φ (M (e.symm q.1, q.2)) else q.1 with hG
  have hGbox : ∀ p ∈ Box, φ p ∈ B → ∀ t, G (φ p, t) = φ (M (p, t)) := by
    intro p hp hpB t
    by_cases hr : φ p ∈ φ '' (ball 0 1 ×ˢ ball 0 1)
    · change ite _ _ _ = _
      rw [ite_eq_left hr, hsymm]
    · have h1 : ‖p.1‖ = 1 ∨ ‖p.2‖ = 1 := by
        by_contra hn
        rw [not_or] at hn
        exact hr ⟨p, ⟨mem_ball_zero_iff.2 (lt_of_le_of_ne hp.1 hn.1),
          mem_ball_zero_iff.2 (lt_of_le_of_ne hp.2 hn.2)⟩, rfl⟩
      change ite _ _ _ = _
      rw [ite_eq_right hr, hrim p hp (hedge p hp ((hBm p).1 hpB) h1)]
  have hMB : ∀ p ∈ Box, φ p ∈ B → ∀ t, φ (M (p, t)) ∈ B := by
    intro p hp hpB t
    refine (hBm _).2 (((hBm p).1 hpB).trans ?_)
    have h1 : ‖p.1‖ ≤ ‖(M (p, t)).1‖ := by
      change ‖p.1‖ ≤ ‖(1 - (t : ℝ) + t * μ p) • p.1‖
      have h2 : 1 ≤ 1 - (t : ℝ) + t * μ p := by nlinarith [hμ1 p hp, t.2.1]
      rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans h2)]
      exact le_mul_of_one_le_left (norm_nonneg _) h2
    have h3 : ‖(M (p, t)).2‖ ≤ ‖p.2‖ := by
      change ‖(1 - (t : ℝ)) • p.2 + (t : ℝ) • Z p‖ ≤ ‖p.2‖
      have h4 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg h4, Real.norm_of_nonneg t.2.1, hZn p hp]
      have := mul_le_mul_of_nonneg_left (hνs p hp) t.2.1
      linarith
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1 2)
      (antitone_handleProfile (pow_le_pow_left₀ (norm_nonneg _) h3 2))
  have hout : ∀ x ∈ B, x ∉ φ '' Box → x ∉ interior A := by
    intro x hx hn hi
    refine hx (mem_interior.2 ⟨interior A ∩ (φ '' Box)ᶜ, fun y hy => ?_,
      isOpen_interior.inter ?_, hi, hn⟩)
    · refine ⟨interior_subset hy.1, fun ⟨p, hd, hp⟩ => hy.2 ?_⟩
      have h1 : ‖p.1‖ ≤ 1 := (mem_of_preimage_handle h p).1 (hp ▸ interior_subset hy.1)
      exact ⟨p, ⟨h1, (norm_snd_lt_of_one_lt_handleDefect h1 hd).le⟩, hp⟩
    · exact (hBoxc.image hφ.isOpenEmbedding.continuous).isClosed.isOpen_compl
  have hGB : ∀ x ∈ B, ∀ t, G (x, t) ∈ B := by
    intro x hx t
    by_cases hr : x ∈ φ '' (ball 0 1 ×ˢ ball 0 1)
    · obtain ⟨p, hp, rfl⟩ := hr
      have hpb : p ∈ Box := ⟨(mem_ball_zero_iff.1 hp.1).le, (mem_ball_zero_iff.1 hp.2).le⟩
      rw [hGbox p hpb hx]
      exact hMB p hpb hx t
    · change (ite _ _ _ : W) ∈ _
      rw [ite_eq_right hr]
      exact hx
  have hcont : Continuous fun q : B × I => G ((q.1 : W), q.2) := by
    refine continuousOn_of_two_closed (C := C₁) (D := C₂)
      ((hBoxc.image hφ.isOpenEmbedding.continuous).isClosed.preimage hval)
      (hopen.isClosed_compl.preimage hval) hcov ?_ ?_
    · have h1 : ContinuousOn (fun q : B × I => e.symm (q.1 : W)) C₁ := by
        refine e.continuousOn_symm.comp hval.continuousOn fun q hq => ?_
        obtain ⟨p, _, hp⟩ := hq
        change φ p = (q.1 : W) at hp
        rw [← hp]
        exact e.map_source (mem_univ p)
      have h2 : MapsTo (fun q : B × I => e.symm (q.1 : W)) C₁ Box := by
        rintro q ⟨p, hp, hpq⟩
        change φ p = (q.1 : W) at hpq
        change e.symm (q.1 : W) ∈ Box
        rwa [← hpq, hsymm]
      have h3 : ContinuousOn (fun q : B × I => μ (e.symm (q.1 : W))) C₁ :=
        continuousOn_const.div (continuous_max.comp_continuousOn
          ((continuousOn_const.sub h1.snd.norm).prodMk (continuousOn_const.mul h1.fst.norm)))
          fun q hq => (one_pos.trans_le (hden _ (h2 hq))).ne'
      have h4 : ContinuousOn (fun q : B × I => Z (e.symm (q.1 : W))) C₁ := hZc.comp h1 h2
      have h5 : ContinuousOn (fun q : B × I => (q.2 : ℝ)) C₁ :=
        (continuous_subtype_val.comp continuous_snd).continuousOn
      have h6 : ContinuousOn (fun q : B × I => M (e.symm (q.1 : W), q.2)) C₁ :=
        (((continuousOn_const.sub h5).add (h5.mul h3)).smul h1.fst).prodMk
          (((continuousOn_const.sub h5).smul h1.snd).add (h5.smul h4))
      refine (hφ.isOpenEmbedding.continuous.comp_continuousOn h6).congr fun q hq => ?_
      obtain ⟨p, hp, hpq⟩ := hq
      change φ p = (q.1 : W) at hpq
      change G ((q.1 : W), q.2) = φ (M (e.symm (q.1 : W), q.2))
      rw [← hpq, hsymm]
      exact hGbox p hp (hpq ▸ q.1.2) _
    · refine hval.continuousOn.congr fun q hq => ?_
      exact ite_eq_right hq
  refine ⟨⟨fun q => ⟨G ((q.1 : W), q.2), hGB _ q.1.2 _⟩, hcont.subtype_mk _⟩, fun x => ?_,
    fun x => ?_, fun x hx t => ?_⟩
  · refine Subtype.ext ?_
    change G ((x : W), 0) = x
    by_cases hr : (x : W) ∈ φ '' (ball 0 1 ×ˢ ball 0 1)
    · obtain ⟨p, hp, hpx⟩ := hr
      have hpb : p ∈ Box := ⟨(mem_ball_zero_iff.1 hp.1).le, (mem_ball_zero_iff.1 hp.2).le⟩
      rw [← hpx, hGbox p hpb (hpx ▸ x.2)]
      have h1 : M (p, 0) = p := by
        change (((1 - ((0 : I) : ℝ) + ((0 : I) : ℝ) * μ p) • p.1,
          (1 - ((0 : I) : ℝ)) • p.2 + ((0 : I) : ℝ) • Z p) : HandleSpace k l) = p
        rw [Set.Icc.coe_zero, zero_mul, sub_zero, add_zero, one_smul, zero_smul, add_zero,
          one_smul]
      rw [h1]
    · exact ite_eq_right hr
  · change G ((x : W), 1) ∈ (interior A)ᶜ ∪ handleCore φ
    by_cases hxb : (x : W) ∈ φ '' Box
    · obtain ⟨p, hp, hpx⟩ := hxb
      rw [← hpx, hGbox p hp (hpx ▸ x.2)]
      have h1 : M (p, 1) = (μ p • p.1, Z p) := by
        change (((1 - ((1 : I) : ℝ) + ((1 : I) : ℝ) * μ p) • p.1,
          (1 - ((1 : I) : ℝ)) • p.2 + ((1 : I) : ℝ) • Z p) : HandleSpace k l) = _
        rw [Set.Icc.coe_one, one_mul, sub_self, zero_add, zero_smul, zero_add, one_smul]
      have h2 : ‖μ p • p.1‖ = μ p * ‖p.1‖ := by
        rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans (hμ1 p hp))]
      have hD := one_pos.trans_le (hden p hp)
      rw [h1]
      rcases le_total (2 - ‖p.2‖) (2 * ‖p.1‖) with h3 | h3
      · have h4 : μ p * ‖p.1‖ = 1 := by
          change 2 / max (2 - ‖p.2‖) (2 * ‖p.1‖) * ‖p.1‖ = 1
          rw [max_eq_right h3]
          rw [max_eq_right h3] at hD
          rw [div_mul_eq_mul_div, div_self hD.ne']
        refine Or.inl fun hi => ?_
        have h5 := (hAi _).1 hi
        change ‖μ p • p.1‖ < 1 at h5
        rw [h2, h4] at h5
        exact lt_irrefl _ h5
      · have h4 : μ p * (2 - ‖p.2‖) = 2 := by
          change 2 / max (2 - ‖p.2‖) (2 * ‖p.1‖) * (2 - ‖p.2‖) = 2
          rw [max_eq_left h3]
          rw [max_eq_left h3] at hD
          exact div_mul_cancel₀ _ hD.ne'
        have h5 : Z p = 0 := by
          refine norm_eq_zero.1 ?_
          rw [hZn p hp]
          change max 0 (2 - μ p * (2 - ‖p.2‖)) = 0
          rw [h4, sub_self, max_self]
        refine Or.inr ⟨(μ p • p.1, Z p), ⟨?_, h5⟩, rfl⟩
        refine mem_closedBall_zero_iff.2 ?_
        rw [h2]
        have h6 : μ p * (2 * ‖p.1‖) ≤ μ p * (2 - ‖p.2‖) :=
          mul_le_mul_of_nonneg_left h3 (zero_le_one.trans (hμ1 p hp))
        nlinarith
    · have h1 : G ((x : W), 1) = x := ite_eq_right fun hr => hxb (hsub hr)
      rw [h1]
      exact Or.inl (hout _ x.2 hxb)
  · refine Subtype.ext ?_
    change G ((x : W), t) = x
    by_cases hr : (x : W) ∈ φ '' (ball 0 1 ×ˢ ball 0 1)
    · obtain ⟨p, hp, hpx⟩ := hr
      have hpb : p ∈ Box := ⟨(mem_ball_zero_iff.1 hp.1).le, (mem_ball_zero_iff.1 hp.2).le⟩
      rw [← hpx, hGbox p hpb (hpx ▸ x.2)]
      have h0 : p.2 = 0 := by
        rcases hx with hx | ⟨q, hq, hqx⟩
        · exact absurd ((hAi p).2 (mem_ball_zero_iff.1 hp.1)) (hpx ▸ hx)
        · rw [hinj (hqx.trans hpx.symm)] at hq
          exact hq.2
      have h1 : μ p = 1 := by
        change 2 / max (2 - ‖p.2‖) (2 * ‖p.1‖) = 1
        rw [h0, norm_zero, sub_zero, max_eq_left (by linarith [hpb.1]), div_self two_ne_zero]
      have h2 : Z p = p.2 := by
        refine hZself p ?_
        change max 0 (2 - μ p * (2 - ‖p.2‖)) = ‖p.2‖
        rw [h1, h0, norm_zero, one_mul, sub_zero, sub_self, max_self]
      rw [hMid p h1 h2]
    · exact ite_eq_right hr

omit [IsManifold (closedModel (m + 2)) ∞ W] in
theorem frontier_removeHandle {A : Set W} [T2Space W]
    (hφ : IsSmoothOpenEmbedding 𝓘(ℝ, HandleSpace k l) (closedModel (m + 2)) φ)
    (h : φ ⁻¹' A = closedBall 0 1 ×ˢ univ) :
    frontier (A \ handleRemoved φ) = frontier A \ φ '' (sphere 0 1 ×ˢ ball 0 1) ∪
      φ '' {p | ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ^ 2 = handleHeight (1 - ‖p.1‖ ^ 2)} := by
  have hinj : Injective φ := hφ.isOpenEmbedding.injective
  have hopen := hφ.isOpenEmbedding.isOpenMap
  have hcont := hφ.isOpenEmbedding.continuous
  have hsq : ∀ p : HandleSpace k l, ‖p.1‖ ≤ 1 → 1 - ‖p.1‖ ^ 2 ∈ Icc (0 : ℝ) 1 :=
    fun p hp => ⟨by nlinarith [norm_nonneg p.1, mul_le_mul hp hp (norm_nonneg p.1) zero_le_one],
      by linarith [sq_nonneg ‖p.1‖]⟩
  have hfrA : ∀ p, φ p ∈ frontier A ↔ ‖p.1‖ = 1 := fun p => by
    have h1 := hopen.preimage_frontier_eq_frontier_preimage hcont A
    rw [h, frontier_prod_univ_eq, frontier_closedBall _ one_ne_zero] at h1
    have h2 := Set.ext_iff.1 h1 p
    change φ p ∈ frontier A ↔ p.1 ∈ sphere 0 1 ∧ p.2 ∈ univ at h2
    rw [h2, mem_sphere_zero_iff_norm]
    exact and_iff_left (mem_univ _)
  have hfrB : ∀ p, φ p ∈ frontier (A \ handleRemoved φ) ↔ handleDefect p = 1 := fun p => by
    have h1 := hopen.preimage_frontier_eq_frontier_preimage hcont (A \ handleRemoved φ)
    rw [(preimage_interior_removeHandle hφ h).1, frontier_handleDefect_le] at h1
    exact Set.ext_iff.1 h1 p
  have key : ∀ p : HandleSpace k l, handleDefect p = 1 ↔
      (‖p.1‖ = 1 ∧ 1 ≤ ‖p.2‖) ∨ (‖p.1‖ ≤ 1 ∧ ‖p.2‖ ^ 2 = handleHeight (1 - ‖p.1‖ ^ 2)) := by
    intro p
    constructor
    · intro hd
      have hx : ‖p.1‖ ≤ 1 := norm_fst_le_of_handleDefect_le hd.le
      rcases le_or_gt 1 ‖p.2‖ with hy | hy
      · refine Or.inl ⟨?_, hy⟩
        unfold handleDefect at hd
        rw [handleProfile_eq_zero.2 (one_le_pow₀ hy), add_zero,
          pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at hd
        exact hd
      · refine Or.inr ⟨hx, (handleProfile_eq_iff (hsq p hx)
          (pow_le_one₀ (norm_nonneg _) hy.le)).1 ?_⟩
        unfold handleDefect at hd
        linarith
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · unfold handleDefect
        rw [handleProfile_eq_zero.2 (one_le_pow₀ hy), add_zero, hx, one_pow]
      · unfold handleDefect
        rw [hy, handleProfile_height (hsq p hx)]
        ring
  ext x
  by_cases hr : x ∈ range φ
  · obtain ⟨p, rfl⟩ := hr
    have h1 : φ p ∈ φ '' (sphere 0 1 ×ˢ ball 0 1) ↔ ‖p.1‖ = 1 ∧ ‖p.2‖ < 1 := by
      rw [hinj.mem_set_image, mem_prod, mem_sphere_zero_iff_norm, mem_ball_zero_iff]
    have h2 : φ p ∈ φ '' {p | ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ^ 2 = handleHeight (1 - ‖p.1‖ ^ 2)} ↔
        ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ^ 2 = handleHeight (1 - ‖p.1‖ ^ 2) := hinj.mem_set_image
    rw [hfrB, key, mem_union, Set.mem_sdiff, hfrA, h1, h2]
    refine or_congr_left ⟨fun h => ⟨h.1, fun h' => not_lt.2 h.2 h'.2⟩,
      fun h => ⟨h.1, le_of_not_gt fun h' => h.2 ⟨h.1, h'⟩⟩⟩
  · set K : Set W := φ '' (closedBall 0 1 ×ˢ closedBall 0 1) with hK
    have hKc : IsClosed K := (isCompact_handleBox hcont 1 1).isClosed
    have hxK : x ∈ Kᶜ := fun ⟨p, _, hp⟩ => hr ⟨p, hp⟩
    have hsame : (A \ handleRemoved φ) ∩ Kᶜ = A ∩ Kᶜ := by
      refine Subset.antisymm (fun y hy => ⟨hy.1.1, hy.2⟩) fun y hy => ⟨⟨hy.1, ?_⟩, hy.2⟩
      rintro ⟨p, hd, rfl⟩
      have h1 : ‖p.1‖ ≤ 1 := (mem_of_preimage_handle h p).1 hy.1
      exact hy.2 ⟨p, ⟨mem_closedBall_zero_iff.2 h1,
        mem_closedBall_zero_iff.2 (norm_snd_lt_of_one_lt_handleDefect h1 hd).le⟩, rfl⟩
    have h1 : x ∈ frontier (A \ handleRemoved φ) ↔ x ∈ frontier A := by
      have e1 := Set.ext_iff.1 (frontier_inter_open_inter (s := A \ handleRemoved φ)
        hKc.isOpen_compl) x
      have e2 := Set.ext_iff.1 (frontier_inter_open_inter (s := A) hKc.isOpen_compl) x
      rw [hsame] at e1
      exact ⟨fun hf => (e2.1 (e1.2 ⟨hf, hxK⟩)).1, fun hf => (e1.1 (e2.2 ⟨hf, hxK⟩)).1⟩
    have h2 : x ∉ φ '' (sphere 0 1 ×ˢ ball 0 1) := fun ⟨p, _, hp⟩ => hr ⟨p, hp⟩
    have h3 : x ∉ φ '' {p | ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ^ 2 = handleHeight (1 - ‖p.1‖ ^ 2)} :=
      fun ⟨p, _, hp⟩ => hr ⟨p, hp⟩
    rw [h1, mem_union, Set.mem_sdiff]
    exact ⟨fun hf => Or.inl ⟨hf, h2⟩, fun hf => hf.elim And.left fun hf => absurd hf h3⟩

omit [IsManifold (closedModel (m + 2)) ∞ W] in
theorem Cut.IsEnd.removeHandle {p : W → ℝ} {r : ℝ} {c c' : Cut m W} (hc : c.IsEnd p r)
    (hp : Continuous p) (hφ : Continuous φ) (h : c'.side = c.side \ handleRemoved φ)
    (hside : φ ⁻¹' c.side = closedBall 0 1 ×ˢ univ) : c'.IsEnd p r := by
  obtain ⟨hr, b, hb⟩ := hc
  refine ⟨fun x hx => hr (h ▸ hx : x ∈ c.side \ handleRemoved φ).1, ?_⟩
  obtain ⟨M, hM⟩ := ((isCompact_handleBox hφ 1 1).image hp).bddAbove
  refine ⟨max b (M + 1), fun x (hx : max b (M + 1) ≤ p x) => ?_⟩
  rw [h]
  have hxs : x ∈ c.side := hb (le_trans (le_max_left _ _) hx)
  refine ⟨hxs, fun ⟨q, hd, hq⟩ => ?_⟩
  have h1 : ‖q.1‖ ≤ 1 := (mem_of_preimage_handle hside q).1 (hq ▸ hxs)
  have h2 : p x ≤ M := hM (mem_image_of_mem p ⟨q, ⟨mem_closedBall_zero_iff.2 h1,
    mem_closedBall_zero_iff.2 (norm_snd_lt_of_one_lt_handleDefect h1 hd).le⟩, hq⟩)
  linarith [le_trans (le_max_right _ _) hx]

omit [IsManifold (closedModel (m + 2)) ∞ W] in
theorem Cut.side_subset_closure_interior (c : Cut m W) : c.side ⊆ closure (interior c.side) := by
  intro x hx
  by_cases h : x ∈ interior c.side
  · exact subset_closure h
  · have hl : x ∈ frontier c.side := ⟨subset_closure hx, h⟩
    rw [c.frontier_side] at hl
    obtain ⟨s, rfl⟩ := hl
    have h0 : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by
      rw [closure_Ioi]
      exact self_mem_Ici
    refine map_mem_closure (s := Ioi (0 : ℝ)) (f := fun t : ℝ => c.map (s, t))
      (c.smooth.isOpenEmbedding.continuous.comp (continuous_const.prodMk continuous_id)) h0
      fun t ht => (c.mem_interior_side s t).2 ht

omit [IsManifold (closedModel (m + 2)) ∞ W] in
theorem Cut.IsEnd.addHandle {p : W → ℝ} {r : ℝ} {c c' : Cut m W} (hc : c.IsEnd p r)
    (hφ : Continuous φ) (h : c'.coside = c.coside \ handleRemoved φ)
    (hcoside : φ ⁻¹' c.coside = closedBall 0 1 ×ˢ univ)
    (hbox : φ '' (closedBall 0 1 ×ˢ closedBall 0 1) ⊆ {x | r ≤ p x}) [T2Space W] :
    c'.IsEnd p r := by
  obtain ⟨hr, b, hb⟩ := hc
  have hi : interior c.side ⊆ interior c'.side := fun x hx => by
    by_contra hn
    exact (h ▸ hn : x ∈ c.coside \ handleRemoved φ).1 hx
  have hsub : c.side ⊆ c'.side :=
    c.side_subset_closure_interior.trans
      (closure_minimal (hi.trans interior_subset) c'.isClosed)
  refine ⟨fun x hx => ?_, b, fun x hxb => hsub (hb hxb)⟩
  by_cases hxK : x ∈ φ '' (closedBall 0 1 ×ˢ closedBall 0 1)
  · exact hbox hxK
  refine hr (by_contra fun hxs => ?_)
  have hV : IsOpen (c.sideᶜ ∩ (φ '' (closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin l)) 1))ᶜ) :=
    c.isClosed.isOpen_compl.inter (isCompact_handleBox hφ 1 1).isClosed.isOpen_compl
  obtain ⟨y, hyV, hy⟩ := mem_closure_iff.1 (c'.side_subset_closure_interior hx) _ hV ⟨hxs, hxK⟩
  have hyc : y ∈ c.coside := fun hy' => hyV.1 (interior_subset hy')
  have hyr : y ∉ handleRemoved φ := by
    rintro ⟨q, hd, rfl⟩
    have h1 : ‖q.1‖ ≤ 1 := (mem_of_preimage_handle hcoside q).1 hyc
    exact hyV.2 ⟨q, ⟨mem_closedBall_zero_iff.2 h1,
      mem_closedBall_zero_iff.2 (norm_snd_lt_of_one_lt_handleDefect h1 hd).le⟩, rfl⟩
  exact (h.symm ▸ ⟨hyc, hyr⟩ : y ∈ c'.coside) hy

end Novikov.EndCollar
