module

public import Novikov.StableHomeomorphism.End.Cut.Handle
public import Novikov.StableHomeomorphism.End.Simply.Exchange
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section

open Set Function Topology Filter Metric
open Novikov.SmoothCobordism
open scoped Manifold ContDiff

namespace Novikov.EndCollar

universe u

def collarWeight (t : ℝ) : ℝ :=
  Real.smoothTransition ((3 - t) / 2) * Real.smoothTransition ((3 + t) / 2)

theorem contDiff_collarWeight : ContDiff ℝ ∞ collarWeight :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const 2)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.add contDiff_id).div_const 2))

theorem continuous_collarWeight : Continuous collarWeight := contDiff_collarWeight.continuous

theorem collarWeight_nonneg (t : ℝ) : 0 ≤ collarWeight t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem collarWeight_of_abs_le {t : ℝ} (h : |t| ≤ 1) : collarWeight t = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [collarWeight, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem collarWeight_of_le_abs {t : ℝ} (h : 3 ≤ |t|) : collarWeight t = 0 := by
  rcases le_abs.1 h with h | h
  · rw [collarWeight, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [collarWeight,
      Real.smoothTransition.zero_of_nonpos (show (3 + t) / 2 ≤ 0 by linarith), mul_zero]

theorem collarWeight_neg (t : ℝ) : collarWeight (-t) = collarWeight t := by
  rw [collarWeight, collarWeight, mul_comm, sub_neg_eq_add, ← sub_eq_add_neg]

def collarProfile (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, collarWeight s

theorem hasDerivAt_collarProfile (t : ℝ) : HasDerivAt collarProfile (collarWeight t) t :=
  intervalIntegral.integral_hasDerivAt_right (continuous_collarWeight.intervalIntegrable 0 t)
    (continuous_collarWeight.stronglyMeasurableAtFilter _ _) continuous_collarWeight.continuousAt

theorem contDiff_collarProfile : ContDiff ℝ ∞ collarProfile := by
  refine contDiff_infty_iff_deriv.2
    ⟨fun t => (hasDerivAt_collarProfile t).differentiableAt, ?_⟩
  rw [show deriv collarProfile = collarWeight from
    funext fun t => (hasDerivAt_collarProfile t).deriv]
  exact contDiff_collarWeight

theorem monotone_collarProfile : Monotone collarProfile :=
  monotone_of_deriv_nonneg (fun t => (hasDerivAt_collarProfile t).differentiableAt) fun t => by
    rw [(hasDerivAt_collarProfile t).deriv]
    exact collarWeight_nonneg t

theorem collarProfile_of_abs_le {t : ℝ} (h : |t| ≤ 1) : collarProfile t = t := by
  have e : EqOn collarWeight (fun _ => 1) (uIcc 0 t) := fun s hs => by
    refine collarWeight_of_abs_le (le_trans ?_ h)
    simpa using abs_sub_left_of_mem_uIcc hs
  rw [collarProfile, intervalIntegral.integral_congr e, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_one]

theorem collarProfile_of_three_le {t : ℝ} (h : 3 ≤ t) : collarProfile t = collarProfile 3 := by
  have e : EqOn collarWeight (fun _ => 0) (uIcc 3 t) := fun s hs => by
    rw [uIcc_of_le h] at hs
    exact collarWeight_of_le_abs (le_trans hs.1 (le_abs_self s))
  rw [collarProfile, collarProfile, ← intervalIntegral.integral_add_adjacent_intervals
    (continuous_collarWeight.intervalIntegrable 0 3)
    (continuous_collarWeight.intervalIntegrable 3 t), intervalIntegral.integral_congr e,
    intervalIntegral.integral_zero, add_zero]

theorem collarProfile_neg (t : ℝ) : collarProfile (-t) = -collarProfile t := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := t) collarWeight
  simp only [collarWeight_neg, neg_zero] at h
  rw [collarProfile, collarProfile, h, intervalIntegral.integral_symm]

theorem one_le_collarProfile {t : ℝ} (h : 1 ≤ t) : 1 ≤ collarProfile t :=
  (collarProfile_of_abs_le (by simp : |(1 : ℝ)| ≤ 1)).symm.le.trans (monotone_collarProfile h)

theorem le_collarProfile_iff {a t : ℝ} (ha : |a| < 1) : a ≤ collarProfile t ↔ a ≤ t := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ha
  rcases le_or_gt 1 t with ht | ht
  · exact iff_of_true (h2.le.trans (one_le_collarProfile ht)) (h2.le.trans ht)
  rcases le_or_gt t (-1) with ht' | ht'
  · have h : collarProfile t ≤ -1 := by
      have := one_le_collarProfile (t := -t) (by linarith)
      rw [collarProfile_neg] at this
      linarith
    exact iff_of_false (by linarith) (by linarith)
  rw [collarProfile_of_abs_le (abs_le.2 ⟨ht'.le, ht.le⟩)]

theorem collarProfile_eq_iff {a t : ℝ} (ha : |a| < 1) : collarProfile t = a ↔ t = a := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ha
  constructor
  · intro h
    rcases le_or_gt 1 t with ht | ht
    · exact absurd (one_le_collarProfile ht) (by linarith)
    rcases le_or_gt t (-1) with ht' | ht'
    · have := one_le_collarProfile (t := -t) (by linarith)
      rw [collarProfile_neg] at this
      linarith
    rwa [collarProfile_of_abs_le (abs_le.2 ⟨ht'.le, ht.le⟩)] at h
  · rintro rfl
    exact collarProfile_of_abs_le ha.le

variable {m : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (Fin (m + 2) → ℝ) W]

namespace Cut

variable (c : Cut m W)

open Classical in
def defining (x : W) : ℝ :=
  if h : x ∈ range c.map then collarProfile (Classical.choose h).2
  else if x ∈ c.side then collarProfile 3 else -collarProfile 3

theorem defining_map (p : c.S × ℝ) : c.defining (c.map p) = collarProfile p.2 := by
  have h : c.map p ∈ range c.map := mem_range_self p
  rw [defining, dite_eq_left h,
    c.smooth.isOpenEmbedding.injective (Classical.choose_spec h)]

open Classical in
theorem defining_of_notMem {x : W} (h : x ∉ c.map '' (univ ×ˢ Icc (-4) 4)) :
    c.defining x = if x ∈ c.side then collarProfile 3 else -collarProfile 3 := by
  classical
  by_cases hx : x ∈ range c.map
  · obtain ⟨⟨s, t⟩, rfl⟩ := hx
    have ht : t < -4 ∨ 4 < t := by
      by_contra hc
      rw [not_or, not_lt, not_lt] at hc
      exact h ⟨(s, t), ⟨trivial, hc⟩, rfl⟩
    rw [defining_map]
    rcases ht with ht | ht
    · rw [ite_eq_right (fun hm => absurd ((c.mem_side s t).1 hm) (by linarith)),
        show t = -(-t) by ring, collarProfile_neg, collarProfile_of_three_le (by linarith)]
    · rw [ite_eq_left ((c.mem_side s t).2 (by linarith)),
        collarProfile_of_three_le (by linarith)]
  · exact dite_eq_right hx

theorem side_eq_defining : c.side = {x | 0 ≤ c.defining x} := by
  ext x
  by_cases hx : x ∈ range c.map
  · obtain ⟨⟨s, t⟩, rfl⟩ := hx
    rw [mem_ofPred_eq, defining_map, c.mem_side, le_collarProfile_iff (by simp)]
  have h3 : 0 < collarProfile 3 := one_pos.trans_le (one_le_collarProfile (by norm_num))
  classical
  rw [mem_ofPred_eq, defining, dite_eq_right hx]
  split_ifs with h
  · exact iff_of_true h h3.le
  · exact iff_of_false h (by linarith)

variable [T2Space W]

theorem contMDiff_defining : ContMDiff (closedModel (m + 2)) 𝓘(ℝ) ∞ c.defining := by
  intro x
  by_cases hx : x ∈ range c.map
  swap
  · have hcl : IsClosed (c.map '' (univ ×ˢ Icc (-4) 4)) :=
      ((isCompact_univ.prod isCompact_Icc).image c.smooth.isOpenEmbedding.continuous).isClosed
    have hx4 : x ∉ c.map '' (univ ×ˢ Icc (-4) 4) := fun h => hx (image_subset_range _ _ h)
    have hx0 : x ∉ frontier c.side := by
      rw [c.frontier_side]
      rintro ⟨s, rfl⟩
      exact hx (mem_range_self _)
    by_cases hs : x ∈ c.side
    · have hi : x ∈ interior c.side := by
        rw [c.isClosed.frontier_eq] at hx0
        exact not_not.1 fun h => hx0 ⟨hs, h⟩
      refine (contMDiffAt_const (c := collarProfile 3)).congr_of_eventuallyEq ?_
      filter_upwards [hcl.isOpen_compl.mem_nhds hx4, isOpen_interior.mem_nhds hi] with y hy hy'
      rw [c.defining_of_notMem hy, ite_eq_left (interior_subset hy')]
    · refine (contMDiffAt_const (c := -collarProfile 3)).congr_of_eventuallyEq ?_
      filter_upwards [hcl.isOpen_compl.mem_nhds hx4, c.isClosed.isOpen_compl.mem_nhds hs]
        with y hy hy'
      rw [c.defining_of_notMem hy, ite_eq_right hy']
  obtain ⟨p, rfl⟩ := hx
  have h := c.smooth.isLocalDiffeomorph p
  have hinv : ContMDiffAt (closedModel (m + 2)) ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) ∞
      h.localInverse (c.map p) := h.contMDiffAt_localInverse
  have h2 : ContMDiffAt (closedModel (m + 2)) 𝓘(ℝ) ∞
      (fun y => collarProfile (h.localInverse y).2) (c.map p) :=
    contDiff_collarProfile.contMDiff.contMDiffAt.comp _ (contMDiffAt_snd.comp _ hinv)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [h.localInverse_eventuallyEq_right] with y hy
  exact (congrArg c.defining hy).symm.trans (c.defining_map _)

theorem mfderiv_defining_ne_zero {x : W} (hx : c.defining x = 0) :
    mfderiv (closedModel (m + 2)) 𝓘(ℝ) c.defining x ≠ 0 := by
  have hr : x ∈ range c.map := by
    by_contra h
    have h3 : 0 < collarProfile 3 := one_pos.trans_le (one_le_collarProfile (by norm_num))
    classical
    rw [defining, dite_eq_right h] at hx
    split_ifs at hx <;> linarith
  obtain ⟨⟨s, t⟩, rfl⟩ := hr
  rw [defining_map, collarProfile_eq_iff (by simp)] at hx
  obtain rfl : t = 0 := hx
  intro h0
  have hcurve : HasDerivAt (fun t : ℝ => c.defining (c.map (s, t))) 1 0 := by
    have e : (fun t : ℝ => c.defining (c.map (s, t))) = collarProfile :=
      funext fun t => c.defining_map (s, t)
    rw [e]
    have h := hasDerivAt_collarProfile 0
    rwa [collarWeight_of_abs_le (by simp)] at h
  have hmap : MDifferentiableAt 𝓘(ℝ) (closedModel (m + 2)) (fun t : ℝ => c.map (s, t)) 0 :=
    ((c.smooth.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp)) (s, 0)).comp 0
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hf : MDifferentiableAt (closedModel (m + 2)) 𝓘(ℝ) c.defining (c.map (s, 0)) :=
    c.contMDiff_defining.mdifferentiable (by simp) _
  have h1 := mfderiv_comp (I := 𝓘(ℝ)) (I' := closedModel (m + 2)) (I'' := 𝓘(ℝ)) (0 : ℝ) hf hmap
  rw [h0, ContinuousLinearMap.zero_comp, mfderiv_eq_fderiv] at h1
  have h2 : HasDerivAt (fun t : ℝ => c.defining (c.map (s, t))) 0 0 := by
    have h3 : DifferentiableAt ℝ (fun t : ℝ => c.defining (c.map (s, t))) 0 :=
      mdifferentiableAt_iff_differentiableAt.1 (hf.comp 0 hmap)
    have h4 : fderiv ℝ (fun t : ℝ => c.defining (c.map (s, t))) 0 = (0 : ℝ →L[ℝ] ℝ) := h1
    have h5 := h3.hasFDerivAt
    rw [h4] at h5
    exact h5.hasDerivAt
  exact one_ne_zero (hcurve.unique h2)

end Cut

end Novikov.EndCollar
