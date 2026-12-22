module

public import Novikov.SmoothCobordism.Whitney.LocalEmbedding
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Whitney

namespace Planar

def slope (x : ℝ) : ℝ := 1 - 2 * Real.smoothTransition (x + 1 / 2)

theorem contDiff_slope : ContDiff ℝ ∞ slope :=
  contDiff_const.sub (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)))

theorem smoothTransition_add_one_sub (t : ℝ) :
    Real.smoothTransition t + Real.smoothTransition (1 - t) = 1 := by
  have h := Real.smoothTransition.pos_denom t
  rw [Real.smoothTransition, Real.smoothTransition, sub_sub_cancel,
    add_comm (expNegInvGlue (1 - t)), ← add_div, div_self h.ne']

theorem slope_neg (x : ℝ) : slope (-x) = -slope x := by
  have h := smoothTransition_add_one_sub (x + 1 / 2)
  have h1 : (1 : ℝ) - (x + 1 / 2) = -x + 1 / 2 := by ring
  rw [h1] at h
  rw [slope, slope]
  linarith

theorem slope_of_le {x : ℝ} (hx : x ≤ -(1 / 2)) : slope x = 1 := by
  rw [slope, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, sub_zero]

theorem slope_of_ge {x : ℝ} (hx : 1 / 2 ≤ x) : slope x = -1 := by
  rw [slope, Real.smoothTransition.one_of_one_le (by linarith)]
  norm_num

theorem antitone_slope : Antitone slope := fun x y hxy => by
  have h := Real.smoothTransition.monotone (show x + 1 / 2 ≤ y + 1 / 2 by linarith)
  rw [slope, slope]
  linarith

def height (x : ℝ) : ℝ := ∫ t in (-1 : ℝ)..x, slope t

theorem hasDerivAt_height (x : ℝ) : HasDerivAt height (slope x) x :=
  (contDiff_slope.continuous.integral_hasStrictDerivAt (-1) x).hasDerivAt

theorem contDiff_height : ContDiff ℝ ∞ height := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (hasDerivAt_height x).differentiableAt, ?_⟩
  have : deriv height = slope := funext fun x => (hasDerivAt_height x).deriv
  rw [this]
  exact contDiff_slope

theorem height_neg_one : height (-1) = 0 := intervalIntegral.integral_same

theorem height_one : height 1 = 0 := by
  have h : (∫ t in (-1 : ℝ)..1, slope t) = ∫ t in (-1 : ℝ)..1, slope (-t) := by
    rw [intervalIntegral.integral_comp_neg, neg_neg]
  simp only [slope_neg, intervalIntegral.integral_neg] at h
  change (∫ t in (-1 : ℝ)..1, slope t) = 0
  linarith

theorem height_of_le {x : ℝ} (hx : x ≤ -(1 / 2)) : height x = 1 + x := by
  have he : EqOn slope (fun _ => (1 : ℝ)) (uIcc (-1) x) := by
    intro t ht
    refine slope_of_le ?_
    exact ht.2.trans (max_le (by norm_num) hx)
  rw [height, intervalIntegral.integral_congr he, intervalIntegral.integral_const, smul_eq_mul,
    mul_one, sub_neg_eq_add, add_comm]

theorem height_of_ge {x : ℝ} (hx : 1 / 2 ≤ x) : height x = 1 - x := by
  have hc := contDiff_slope.continuous
  have he : EqOn slope (fun _ => (-1 : ℝ)) (uIcc 1 x) := by
    intro t ht
    refine slope_of_ge ?_
    exact (le_min (by norm_num) hx).trans ht.1
  have h : height x = height 1 + ∫ t in (1 : ℝ)..x, slope t :=
    (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)).symm
  rw [h, height_one, intervalIntegral.integral_congr he, intervalIntegral.integral_const,
    smul_eq_mul]
  ring

theorem concaveOn_height : ConcaveOn ℝ univ height := by
  refine Antitone.concaveOn_univ_of_deriv (contDiff_height.differentiable (by simp)) ?_
  have : deriv height = slope := funext fun x => (hasDerivAt_height x).deriv
  rw [this]
  exact antitone_slope

theorem height_pos {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 < height x := by
  rcases le_or_gt x (-(1 / 2)) with h1 | h1
  · rw [height_of_le h1]
    linarith [hx.1]
  rcases le_or_gt (1 / 2) x with h2 | h2
  · rw [height_of_ge h2]
    linarith [hx.2]
  have h := concaveOn_height.min_le_of_mem_Icc (mem_univ (-(1 / 2) : ℝ)) (mem_univ (1 / 2 : ℝ))
    (show x ∈ Icc (-(1 / 2) : ℝ) (1 / 2) from ⟨h1.le, h2.le⟩)
  rw [height_of_le le_rfl, height_of_ge le_rfl] at h
  exact lt_of_lt_of_le (by norm_num) h

theorem height_neg_of_lt {x : ℝ} (hx : x < -1) : height x < 0 := by
  rw [height_of_le (by linarith)]
  linarith

theorem height_neg_of_gt {x : ℝ} (hx : 1 < x) : height x < 0 := by
  rw [height_of_ge (by linarith)]
  linarith

def middle : ContDiffBump (0 : ℝ) := ⟨3 / 4, 7 / 8, by norm_num, by norm_num⟩

def lift' (x : ℝ) : ℝ := middle x

theorem contDiff_lift' : ContDiff ℝ ∞ lift' := middle.contDiff

theorem lift'_nonneg (x : ℝ) : 0 ≤ lift' x := middle.nonneg

theorem lift'_of_abs_le {x : ℝ} (hx : |x| ≤ 3 / 4) : lift' x = 1 :=
  middle.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    exact hx)

theorem lift'_of_le_abs {x : ℝ} (hx : 7 / 8 ≤ |x|) : lift' x = 0 := by
  refine middle.zero_of_le_dist ?_
  rw [dist_zero_right, Real.norm_eq_abs]
  exact hx

theorem lift'_add_sq_slope_pos (x : ℝ) : 0 < lift' x + slope x ^ 2 := by
  rcases le_or_gt |x| (3 / 4) with h | h
  · rw [lift'_of_abs_le h]
    positivity
  have h1 : slope x ^ 2 = 1 := by
    rcases lt_abs.mp h with h | h
    · rw [slope_of_ge (by linarith)]
      norm_num
    · rw [slope_of_le (by linarith)]
      norm_num
  rw [h1]
  linarith [lift'_nonneg x]

def lower (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + p.2 * slope p.1, p.2)

def upper (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + p.2 * slope p.1, height p.1 - p.2 * lift' p.1)

theorem contDiff_lower : ContDiff ℝ ∞ lower :=
  (contDiff_fst.add (contDiff_snd.mul (contDiff_slope.comp contDiff_fst))).prodMk contDiff_snd

theorem contDiff_upper : ContDiff ℝ ∞ upper :=
  (contDiff_fst.add (contDiff_snd.mul (contDiff_slope.comp contDiff_fst))).prodMk
    ((contDiff_height.comp contDiff_fst).sub
      (contDiff_snd.mul (contDiff_lift'.comp contDiff_fst)))

theorem lower_zero (x : ℝ) : lower (x, 0) = (x, 0) := by
  simp [lower]

theorem upper_zero (x : ℝ) : upper (x, 0) = (x, height x) := by
  simp [upper]

theorem hasFDerivAt_lower_apply (x : ℝ) (v : ℝ × ℝ) :
    fderiv ℝ lower (x, 0) v = (v.1 + v.2 * slope x, v.2) := by
  have hs : HasFDerivAt (fun p : ℝ × ℝ => slope p.1)
      (fderiv ℝ (fun p : ℝ × ℝ => slope p.1) (x, 0)) (x, 0) :=
    ((contDiff_slope.comp contDiff_fst).differentiable (show ∞ ≠ 0 by simp) _).hasFDerivAt
  have h : HasFDerivAt lower _ (x, 0) :=
    (hasFDerivAt_fst.add ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((x, 0) : ℝ × ℝ))).mul hs)).prodMk
      (hasFDerivAt_snd (𝕜 := ℝ))
  rw [h.fderiv]
  refine Prod.ext ?_ rfl
  change v.1 + ((0 : ℝ) * fderiv ℝ (fun p : ℝ × ℝ => slope p.1) (x, 0) v + slope x * v.2) =
    v.1 + v.2 * slope x
  rw [zero_mul, zero_add, mul_comm]

theorem hasFDerivAt_upper_apply (x : ℝ) (v : ℝ × ℝ) :
    fderiv ℝ upper (x, 0) v =
      (v.1 + v.2 * slope x, v.1 * slope x - v.2 * lift' x) := by
  have hs : HasFDerivAt (fun p : ℝ × ℝ => slope p.1)
      (fderiv ℝ (fun p : ℝ × ℝ => slope p.1) (x, 0)) (x, 0) :=
    ((contDiff_slope.comp contDiff_fst).differentiable (show ∞ ≠ 0 by simp) _).hasFDerivAt
  have hl : HasFDerivAt (fun p : ℝ × ℝ => lift' p.1)
      (fderiv ℝ (fun p : ℝ × ℝ => lift' p.1) (x, 0)) (x, 0) :=
    ((contDiff_lift'.comp contDiff_fst).differentiable (show ∞ ≠ 0 by simp) _).hasFDerivAt
  have hh := HasFDerivAt.comp (x, (0 : ℝ)) (g := height) (f := Prod.fst)
    (hasDerivAt_height x).hasFDerivAt (hasFDerivAt_fst (𝕜 := ℝ))
  have h : HasFDerivAt upper _ (x, 0) :=
    (hasFDerivAt_fst.add ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((x, 0) : ℝ × ℝ))).mul hs)).prodMk
      (hh.sub ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((x, 0) : ℝ × ℝ))).mul hl))
  rw [h.fderiv]
  refine Prod.ext ?_ ?_
  · change v.1 + ((0 : ℝ) * fderiv ℝ (fun p : ℝ × ℝ => slope p.1) (x, 0) v + slope x * v.2) =
      v.1 + v.2 * slope x
    rw [zero_mul, zero_add, mul_comm]
  · change v.1 * slope x - ((0 : ℝ) * fderiv ℝ (fun p : ℝ × ℝ => lift' p.1) (x, 0) v +
      lift' x * v.2) = v.1 * slope x - v.2 * lift' x
    rw [zero_mul, zero_add, mul_comm (lift' x)]

theorem injective_fderiv_lower (x : ℝ) : Injective (fderiv ℝ lower (x, 0)) := by
  refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
  rw [hasFDerivAt_lower_apply] at hv
  obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.mp hv
  rw [h2, zero_mul, add_zero] at h1
  exact Prod.ext h1 h2

theorem injective_fderiv_upper (x : ℝ) : Injective (fderiv ℝ upper (x, 0)) := by
  refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
  rw [hasFDerivAt_upper_apply] at hv
  obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.mp hv
  have h3 : v.2 * (lift' x + slope x ^ 2) = 0 := by
    have e1 : v.1 = -(v.2 * slope x) := eq_neg_of_add_eq_zero_left h1
    rw [e1] at h2
    linear_combination -h2
  have h4 : v.2 = 0 := (mul_eq_zero.mp h3).resolve_right (lift'_add_sq_slope_pos x).ne'
  rw [h4, zero_mul, add_zero] at h1
  exact Prod.ext h1 h4

theorem exists_chart_of_thickening {f : ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f)
    (hi : InjOn (fun x => f (x, 0)) (Icc (-1) 1))
    (hd : ∀ x ∈ Icc (-1 : ℝ) 1, Injective (fderiv ℝ f (x, 0))) :
    ∃ (W : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ × ℝ), Icc (-1 : ℝ) 1 ×ˢ {0} ⊆ W ∧
      IsChartEmbedding (EV := ℝ × ℝ) f g W := by
  obtain ⟨W, g, hKW, -, hW⟩ := exists_chartEmbedding (E := ℝ × ℝ) (EV := ℝ × ℝ) (V := ℝ × ℝ)
    (f := f) (U := univ) (K := Icc (-1 : ℝ) 1 ×ˢ {0}) isOpen_univ hf.contMDiff.contMDiffOn rfl
    (isCompact_Icc.prod isCompact_singleton) (subset_univ _)
    (fun p hp q hq h => by
      obtain ⟨x, w⟩ := p
      obtain ⟨y, w'⟩ := q
      obtain rfl : w = 0 := hp.2
      obtain rfl : w' = 0 := hq.2
      exact Prod.ext (hi hp.1 hq.1 h) rfl)
    (fun p hp => by
      obtain ⟨x, w⟩ := p
      obtain rfl : w = 0 := hp.2
      rw [mfderiv_eq_fderiv]
      exact hd x hp.1)
  exact ⟨W, g, hKW, hW⟩

def base : Set (ℝ × ℝ) := {u | 0 ≤ u.2 ∧ u.2 ≤ height u.1}

theorem base_subset : base ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 2 := by
  rintro ⟨x, y⟩ ⟨h0, h1⟩
  dsimp only at h0 h1
  have hx : x ∈ Icc (-1 : ℝ) 1 := by
    constructor
    · by_contra h
      linarith [height_neg_of_lt (not_le.mp h)]
    · by_contra h
      linarith [height_neg_of_gt (not_le.mp h)]
  have hle : height x ≤ 2 := by
    rcases le_or_gt x (-(1 / 2)) with h2 | h2
    · rw [height_of_le h2]
      linarith
    have h3 : height x ≤ height (-(1 / 2)) + (x - -(1 / 2)) * 1 := by
      have hb : ∀ t ∈ Icc (-(1 / 2) : ℝ) x, ‖slope t‖ ≤ 1 := by
        intro t _
        rw [Real.norm_eq_abs, abs_le, slope]
        have a := Real.smoothTransition.nonneg (t + 1 / 2)
        have b := Real.smoothTransition.le_one (t + 1 / 2)
        constructor <;> linarith
      have h4 := (convex_Icc (-(1 / 2) : ℝ) x).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := height) (f' := slope) (fun t _ => (hasDerivAt_height t).hasDerivWithinAt) hb
        (left_mem_Icc.mpr h2.le) (right_mem_Icc.mpr h2.le)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h2.le)] at h4
      linarith [le_abs_self (height x - height (-(1 / 2)))]
    rw [height_of_le le_rfl] at h3
    linarith [hx.2]
  exact ⟨hx, h0, h1.trans hle⟩

theorem isClosed_base : IsClosed base :=
  (isClosed_le continuous_const continuous_snd).inter
    (isClosed_le continuous_snd (contDiff_height.continuous.comp continuous_fst))

theorem isCompact_base : IsCompact base :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_base base_subset

theorem convex_base : Convex ℝ base := by
  intro p hp q hq a b ha hb hab
  refine ⟨?_, ?_⟩
  · change 0 ≤ a * p.2 + b * q.2
    exact add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1)
  · change a * p.2 + b * q.2 ≤ height (a * p.1 + b * q.1)
    have h := concaveOn_height.2 (mem_univ p.1) (mem_univ q.1) ha hb hab
    simp only [smul_eq_mul] at h
    exact (add_le_add (mul_le_mul_of_nonneg_left hp.2 ha)
      (mul_le_mul_of_nonneg_left hq.2 hb)).trans h

def factor (x : ℝ) : ℝ :=
  if x ≤ -(3 / 4) then (1 - x)⁻¹ else if 3 / 4 ≤ x then (1 + x)⁻¹ else height x / (1 - x ^ 2)

theorem factor_eq_left {x : ℝ} (hx : x < -(1 / 2)) : factor x = (1 - x)⁻¹ := by
  unfold factor
  split_ifs with h1 h2
  · rfl
  · linarith
  · rw [height_of_le hx.le]
    have h3 : 1 - x ≠ 0 := by linarith
    have h4 : 1 + x ≠ 0 := by
      intro h
      exact h1 (by linarith)
    have h5 : 1 - x ^ 2 = (1 + x) * (1 - x) := by ring
    rw [h5, div_mul_eq_div_div, div_self h4, one_div]

theorem factor_eq_right {x : ℝ} (hx : 1 / 2 < x) : factor x = (1 + x)⁻¹ := by
  unfold factor
  split_ifs with h1 h2
  · linarith
  · rfl
  · rw [height_of_ge hx.le]
    have h3 : 1 + x ≠ 0 := by linarith
    have h4 : 1 - x ≠ 0 := by
      intro h
      exact h2 (by linarith)
    have h5 : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
    rw [h5, div_mul_eq_div_div, div_self h4, one_div]

theorem factor_eq_middle {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    factor x = height x / (1 - x ^ 2) := by
  have h5 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  unfold factor
  split_ifs with h1 h2
  · rw [height_of_le (by linarith)]
    have h3 : 1 - x ≠ 0 := by linarith [hx.2]
    have h4 : 1 + x ≠ 0 := by linarith [hx.1]
    have e : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
    rw [e, div_mul_eq_div_div_swap, div_self h4, one_div]
  · rw [height_of_ge (by linarith)]
    have h3 : 1 + x ≠ 0 := by linarith [hx.1]
    have h4 : 1 - x ≠ 0 := by linarith [hx.2]
    have e : 1 - x ^ 2 = (1 + x) * (1 - x) := by ring
    rw [e, div_mul_eq_div_div_swap, div_self h4, one_div]
  · rfl

theorem height_eq_factor (x : ℝ) : height x = factor x * (1 - x ^ 2) := by
  rcases lt_or_ge x (-(3 / 4)) with h | h
  · rw [factor_eq_left (by linarith), height_of_le (by linarith)]
    have h3 : 1 - x ≠ 0 := by linarith
    field_simp
    ring
  rcases lt_or_ge (3 / 4) x with h' | h'
  · rw [factor_eq_right (by linarith), height_of_ge (by linarith)]
    have h3 : 1 + x ≠ 0 := by linarith
    field_simp
    ring
  have hx : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h5 : 1 - x ^ 2 ≠ 0 := by
    have : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    exact this.ne'
  rw [factor_eq_middle hx, div_mul_cancel₀ _ h5]

theorem factor_pos (x : ℝ) : 0 < factor x := by
  rcases lt_or_ge x (-(3 / 4)) with h | h
  · rw [factor_eq_left (by linarith)]
    exact inv_pos.mpr (by linarith)
  rcases lt_or_ge (3 / 4) x with h' | h'
  · rw [factor_eq_right (by linarith)]
    exact inv_pos.mpr (by linarith)
  have hx : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [factor_eq_middle hx]
  exact div_pos (height_pos hx) (by nlinarith [hx.1, hx.2])

theorem contDiff_factor : ContDiff ℝ ∞ factor := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  rcases lt_or_ge x (-(5 / 8)) with h | h
  · have h1 : ContDiffAt ℝ ∞ (fun t : ℝ => (1 - t)⁻¹) x :=
      (contDiffAt_const.sub contDiffAt_id).inv (by
        change (1 : ℝ) - x ≠ 0
        linarith)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (show x < -(1 / 2) by linarith)] with t ht
    exact factor_eq_left ht
  rcases lt_or_ge (5 / 8) x with h' | h'
  · have h1 : ContDiffAt ℝ ∞ (fun t : ℝ => (1 + t)⁻¹) x :=
      (contDiffAt_const.add contDiffAt_id).inv (by
        change (1 : ℝ) + x ≠ 0
        linarith)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show 1 / 2 < x by linarith)] with t ht
    exact factor_eq_right ht
  have hx : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h1 : ContDiffAt ℝ ∞ (fun t : ℝ => height t / (1 - t ^ 2)) x :=
    contDiff_height.contDiffAt.div (contDiffAt_const.sub (contDiffAt_id.pow 2)) (by
      change (1 : ℝ) - x ^ 2 ≠ 0
      have : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      exact this.ne')
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
  exact factor_eq_middle ht

def straighten (u : ℝ × ℝ) : ℝ × ℝ := (u.1, u.2 * factor u.1)

def unstraighten (u : ℝ × ℝ) : ℝ × ℝ := (u.1, u.2 / factor u.1)

theorem contDiff_straighten : ContDiff ℝ ∞ straighten :=
  contDiff_fst.prodMk (contDiff_snd.mul (contDiff_factor.comp contDiff_fst))

theorem contDiff_unstraighten : ContDiff ℝ ∞ unstraighten :=
  contDiff_fst.prodMk (contDiff_snd.div (contDiff_factor.comp contDiff_fst)
    fun u => (factor_pos u.1).ne')

theorem straighten_unstraighten (u : ℝ × ℝ) : straighten (unstraighten u) = u :=
  Prod.ext rfl (div_mul_cancel₀ _ (factor_pos u.1).ne')

theorem unstraighten_straighten (u : ℝ × ℝ) : unstraighten (straighten u) = u :=
  Prod.ext rfl (mul_div_cancel_right₀ _ (factor_pos u.1).ne')

end Planar

end Novikov.SmoothCobordism.Whitney
