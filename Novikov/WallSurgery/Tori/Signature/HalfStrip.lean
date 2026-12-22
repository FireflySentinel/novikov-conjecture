module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open Set Function Topology
open scoped unitInterval NNReal

namespace Novikov.WallSurgery.Tori

def seamTime (a r : ℝ) : ℝ := (a - r + √((a - r) ^ 2 + 2 * r)) / 2

theorem continuous_seamTime : Continuous fun p : ℝ × ℝ => seamTime p.1 p.2 := by
  unfold seamTime
  fun_prop

theorem seamTime_facts {a r : ℝ} (ha : a ≤ 1 / 2) (hr : 0 ≤ r) :
    0 ≤ seamTime a r ∧ seamTime a r ≤ 1 / 2 ∧ 0 ≤ seamTime a r + r - a ∧
      2 * (seamTime a r + r - a) * seamTime a r = r := by
  have h : 0 ≤ (a - r) ^ 2 + 2 * r := by positivity
  have hs := Real.sq_sqrt h
  have h₀ := Real.sqrt_nonneg ((a - r) ^ 2 + 2 * r)
  have h₁ : |a - r| ≤ √((a - r) ^ 2 + 2 * r) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have h₂ : √((a - r) ^ 2 + 2 * r) ≤ 1 - (a - r) := by
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    nlinarith
  have h₃ := neg_abs_le (a - r)
  have h₄ := le_abs_self (a - r)
  unfold seamTime
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  linear_combination hs / 2

theorem seamTime_apply {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    seamTime (t - s * (1 - 2 * t)) (2 * s * t) = t := by
  have e : (t - s * (1 - 2 * t) - 2 * s * t) ^ 2 + 2 * (2 * s * t) = (t + s) ^ 2 := by ring
  rw [seamTime, e, Real.sqrt_sq (add_nonneg ht hs)]
  ring

def halfStripForward (p : ℝ≥0 × I) : ℝ × ℝ≥0 :=
  ((p.2 : ℝ) + (p.1 : ℝ) * (2 * (p.2 : ℝ) - 1),
    Real.toNNReal (2 * (p.1 : ℝ) * min (p.2 : ℝ) (1 - (p.2 : ℝ))))

def halfStripBackward (q : ℝ × ℝ≥0) : ℝ≥0 × I :=
  if q.1 ≤ 1 / 2 then
    (Real.toNNReal (seamTime q.1 q.2 + q.2 - q.1),
      projIcc 0 1 zero_le_one (seamTime q.1 q.2))
  else
    (Real.toNNReal (seamTime (1 - q.1) q.2 + q.2 - (1 - q.1)),
      projIcc 0 1 zero_le_one (1 - seamTime (1 - q.1) q.2))

theorem continuous_halfStripForward : Continuous halfStripForward := by
  have hs : Continuous fun p : ℝ≥0 × I => (p.1 : ℝ) := NNReal.continuous_coe.comp continuous_fst
  have ht : Continuous fun p : ℝ≥0 × I => (p.2 : ℝ) := continuous_subtype_val.comp continuous_snd
  exact (ht.add (hs.mul ((continuous_const.mul ht).sub continuous_const))).prodMk
    (continuous_real_toNNReal.comp
      ((continuous_const.mul hs).mul (ht.min (continuous_const.sub ht))))

theorem continuous_halfStripBackward : Continuous halfStripBackward := by
  have ha : Continuous fun q : ℝ × ℝ≥0 => q.1 := continuous_fst
  have hr : Continuous fun q : ℝ × ℝ≥0 => (q.2 : ℝ) := NNReal.continuous_coe.comp continuous_snd
  have hl : Continuous fun q : ℝ × ℝ≥0 => seamTime q.1 q.2 :=
    continuous_seamTime.comp (ha.prodMk hr)
  have hm : Continuous fun q : ℝ × ℝ≥0 => seamTime (1 - q.1) q.2 :=
    continuous_seamTime.comp ((continuous_const.sub ha).prodMk hr)
  refine continuous_if_le ha continuous_const (Continuous.continuousOn ?_)
    (Continuous.continuousOn ?_) fun q hq => ?_
  · exact (continuous_real_toNNReal.comp ((hl.add hr).sub ha)).prodMk (continuous_projIcc.comp hl)
  · exact (continuous_real_toNNReal.comp ((hm.add hr).sub (continuous_const.sub ha))).prodMk
      (continuous_projIcc.comp (continuous_const.sub hm))
  · have e : 1 - q.1 = q.1 := by
      rw [hq]
      norm_num
    have h₁ : seamTime q.1 q.2 = 1 / 2 := by
      have h : (q.1 - q.2) ^ 2 + 2 * (q.2 : ℝ) = (1 / 2 + q.2) ^ 2 := by
        rw [hq]
        ring
      have hp : (0 : ℝ) ≤ 1 / 2 + q.2 := by positivity
      rw [seamTime, h, Real.sqrt_sq hp, hq]
      ring
    rw [e, h₁]
    norm_num

theorem halfStripBackward_forward (p : ℝ≥0 × I) : halfStripBackward (halfStripForward p) = p := by
  obtain ⟨s, t⟩ := p
  have hs : (0 : ℝ) ≤ s := s.2
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hr : (0 : ℝ) ≤ 2 * (s : ℝ) * min (t : ℝ) (1 - t) :=
    mul_nonneg (mul_nonneg zero_le_two hs) (le_min ht0 (sub_nonneg.2 ht1))
  have hc : ((halfStripForward (s, t)).2 : ℝ) = 2 * (s : ℝ) * min (t : ℝ) (1 - t) :=
    Real.coe_toNNReal _ hr
  have hfst : (halfStripForward (s, t)).1 = (t : ℝ) + (s : ℝ) * (2 * (t : ℝ) - 1) := rfl
  rcases le_or_gt (t : ℝ) (1 / 2) with h | h
  · have hm : min (t : ℝ) (1 - t) = t := min_eq_left (by linarith)
    have hj : (halfStripForward (s, t)).1 = (t : ℝ) - s * (1 - 2 * t) := by
      rw [hfst]
      ring
    have hle : (halfStripForward (s, t)).1 ≤ 1 / 2 := by
      rw [hj]
      have := mul_nonneg hs (show (0 : ℝ) ≤ 1 - 2 * t by linarith)
      linarith
    have hT : seamTime (halfStripForward (s, t)).1 (halfStripForward (s, t)).2 = t := by
      rw [hj, hc, hm]
      exact seamTime_apply hs ht0
    unfold halfStripBackward
    rw [ite_eq_left hle, hT, hc, hm, hj]
    have e : (t : ℝ) + 2 * s * t - (t - s * (1 - 2 * t)) = s := by ring
    rw [e, Real.toNNReal_coe, projIcc_val]
  · have hm : min (t : ℝ) (1 - t) = 1 - t := min_eq_right (by linarith)
    have hj : 1 - (halfStripForward (s, t)).1 = (1 - (t : ℝ)) - s * (1 - 2 * (1 - t)) := by
      rw [hfst]
      ring
    have hle : ¬(halfStripForward (s, t)).1 ≤ 1 / 2 := by
      rw [hfst, not_le]
      have := mul_nonneg hs (show (0 : ℝ) ≤ 2 * t - 1 by linarith)
      linarith
    have hT : seamTime (1 - (halfStripForward (s, t)).1) (halfStripForward (s, t)).2 = 1 - t := by
      rw [hj, hc, hm]
      exact seamTime_apply hs (sub_nonneg.2 ht1)
    unfold halfStripBackward
    rw [ite_eq_right hle, hT, hc, hm, hj]
    have e : 1 - (t : ℝ) + 2 * s * (1 - t) - (1 - t - s * (1 - 2 * (1 - t))) = s := by ring
    rw [e, Real.toNNReal_coe, sub_sub_cancel, projIcc_val]

theorem halfStripForward_backward (q : ℝ × ℝ≥0) : halfStripForward (halfStripBackward q) = q := by
  obtain ⟨j, r⟩ := q
  have hr : (0 : ℝ) ≤ r := r.2
  unfold halfStripBackward
  split_ifs with h
  · change j ≤ 1 / 2 at h
    obtain ⟨h₀, h₁, h₂, h₃⟩ := seamTime_facts h hr
    have hT : seamTime j r ∈ Icc (0 : ℝ) 1 := ⟨h₀, by linarith⟩
    have hm : min (seamTime j r) (1 - seamTime j r) = seamTime j r := min_eq_left (by linarith)
    unfold halfStripForward
    simp only [projIcc_of_mem zero_le_one hT, Real.coe_toNNReal _ h₂, hm, h₃, Real.toNNReal_coe]
    refine Prod.ext ?_ rfl
    change seamTime j r + (seamTime j r + r - j) * (2 * seamTime j r - 1) = j
    linear_combination h₃
  · have h' : 1 - j ≤ 1 / 2 := by
      change ¬j ≤ 1 / 2 at h
      linarith
    obtain ⟨h₀, h₁, h₂, h₃⟩ := seamTime_facts h' hr
    have hT : 1 - seamTime (1 - j) r ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hm : min (1 - seamTime (1 - j) r) (1 - (1 - seamTime (1 - j) r)) =
        seamTime (1 - j) r := by
      rw [sub_sub_cancel]
      exact min_eq_right (by linarith)
    unfold halfStripForward
    simp only [projIcc_of_mem zero_le_one hT, Real.coe_toNNReal _ h₂, hm, h₃, Real.toNNReal_coe]
    refine Prod.ext ?_ rfl
    change 1 - seamTime (1 - j) r +
      (seamTime (1 - j) r + r - (1 - j)) * (2 * (1 - seamTime (1 - j) r) - 1) = j
    linear_combination -h₃

def halfStrip : ℝ≥0 × I ≃ₜ ℝ × ℝ≥0 where
  toFun := halfStripForward
  invFun := halfStripBackward
  left_inv := halfStripBackward_forward
  right_inv := halfStripForward_backward
  continuous_toFun := continuous_halfStripForward
  continuous_invFun := continuous_halfStripBackward

theorem halfStrip_zero (t : I) : halfStrip (0, t) = ((t : ℝ), 0) := by
  refine Prod.ext ?_ ?_
  · change (t : ℝ) + ((0 : ℝ≥0) : ℝ) * (2 * (t : ℝ) - 1) = t
    rw [NNReal.coe_zero, zero_mul, add_zero]
  · change Real.toNNReal (2 * ((0 : ℝ≥0) : ℝ) * min (t : ℝ) (1 - t)) = 0
    rw [NNReal.coe_zero, mul_zero, zero_mul, Real.toNNReal_zero]

theorem halfStrip_lower (s : ℝ≥0) : halfStrip (s, 0) = (-(s : ℝ), 0) := by
  refine Prod.ext ?_ ?_
  · change ((0 : I) : ℝ) + (s : ℝ) * (2 * ((0 : I) : ℝ) - 1) = -(s : ℝ)
    rw [Set.Icc.coe_zero]
    ring
  · change Real.toNNReal (2 * (s : ℝ) * min ((0 : I) : ℝ) (1 - ((0 : I) : ℝ))) = 0
    rw [Set.Icc.coe_zero, sub_zero, min_eq_left zero_le_one, mul_zero, Real.toNNReal_zero]

theorem halfStrip_upper (s : ℝ≥0) : halfStrip (s, 1) = (1 + (s : ℝ), 0) := by
  refine Prod.ext ?_ ?_
  · change ((1 : I) : ℝ) + (s : ℝ) * (2 * ((1 : I) : ℝ) - 1) = 1 + (s : ℝ)
    rw [Set.Icc.coe_one]
    ring
  · change Real.toNNReal (2 * (s : ℝ) * min ((1 : I) : ℝ) (1 - ((1 : I) : ℝ))) = 0
    rw [Set.Icc.coe_one, sub_self, min_eq_right zero_le_one, mul_zero, Real.toNNReal_zero]

theorem halfStrip_snd_eq_zero_iff (p : ℝ≥0 × I) :
    (halfStrip p).2 = 0 ↔ p.1 = 0 ∨ p.2 = 0 ∨ p.2 = 1 := by
  obtain ⟨s, t⟩ := p
  change Real.toNNReal (2 * (s : ℝ) * min (t : ℝ) (1 - t)) = 0 ↔ s = 0 ∨ t = 0 ∨ t = 1
  have hs : (0 : ℝ) ≤ s := s.2
  have ht : (0 : ℝ) ≤ min (t : ℝ) (1 - t) := le_min t.2.1 (sub_nonneg.2 t.2.2)
  rw [Real.toNNReal_eq_zero]
  constructor
  · intro h
    have e : 2 * (s : ℝ) * min (t : ℝ) (1 - t) = 0 :=
      le_antisymm h (mul_nonneg (mul_nonneg zero_le_two hs) ht)
    rcases mul_eq_zero.1 e with e | e
    · exact Or.inl (NNReal.coe_eq_zero.1 ((mul_eq_zero.1 e).resolve_left two_ne_zero))
    · rcases le_total (t : ℝ) (1 - t) with c | c
      · rw [min_eq_left c] at e
        exact Or.inr (Or.inl (Subtype.ext e))
      · rw [min_eq_right c] at e
        exact Or.inr (Or.inr (Subtype.ext (show (t : ℝ) = 1 by linarith)))
  · rintro (rfl | rfl | rfl)
    · rw [NNReal.coe_zero, mul_zero, zero_mul]
    · rw [Set.Icc.coe_zero, sub_zero, min_eq_left zero_le_one, mul_zero]
    · rw [Set.Icc.coe_one, sub_self, min_eq_right zero_le_one, mul_zero]

end Novikov.WallSurgery.Tori
