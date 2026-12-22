module

public import Novikov.WallSurgery.Tori.CobordismHalving

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

variable {k n : ℕ}

def ramp (t : ℝ) : ℝ := max 0 (min 1 t)

theorem ramp_mem (t : ℝ) : 0 ≤ ramp t ∧ ramp t ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem ramp_of_nonpos {t : ℝ} (h : t ≤ 0) : ramp t = 0 :=
  max_eq_left ((min_le_right _ _).trans h)

theorem ramp_of_one_le {t : ℝ} (h : 1 ≤ t) : ramp t = 1 := by
  rw [ramp, min_eq_left h, max_eq_right zero_le_one]

theorem continuous_ramp : Continuous ramp :=
  continuous_const.max (continuous_const.min continuous_id)

def cornerRadius (c : ℝ) (w : EuclideanSpace ℝ (Fin (k + 1))) : ℝ :=
  if ‖discX w‖ ≤ 1 / 8 then 1 else
    min 1 (max (Real.sqrt (merSig w ^ 2 + (merDep w / c) ^ 2)) (ramp (2 - 8 * ‖discX w‖)))

def halfPt (w : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin (k + 1)) :=
  merPt (merDir w) (-(halfRoot (merSig w) (merDep w)).im)
    (min (4 * (halfRoot (merSig w) (merDep w)).re) (19 / 10))

def squashPt (w : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => w i.castSucc)
    ((w (Fin.last k) - Real.sqrt (1 - ‖discX w‖ ^ 2)) / 2))

def pushScale (w : EuclideanSpace ℝ (Fin (k + 1))) : ℝ :=
  max 1 (2 / max (merDep w + 1) (4 * |merSig w|))

def pushOut (w : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin (k + 1)) :=
  if ‖discX w‖ ≤ 1 / 4 then w else
    merPt (merDir w) (pushScale w * merSig w) (pushScale w * (merDep w + 1) - 1)

def blendPt (w : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin (k + 1)) :=
  (1 - ramp (10 * cornerRadius 1 w - 6)) • halfPt w + ramp (10 * cornerRadius 1 w - 6) • squashPt w

def foldPt (w : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin (k + 1)) :=
  if cornerRadius 1 w ≤ 3 / 5 then halfPt w else pushOut (blendPt w)

def unfoldPt (w : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin (k + 1)) :=
  (1 - ramp (10 * cornerRadius 4 w - 6)) •
      merPt (merDir w) (foldSig (merSig w) (merDep w / 4)) (foldDep (merSig w) (merDep w / 4)) +
    ramp (10 * cornerRadius 4 w - 6) • w

def downPt (w : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => w i.castSucc) (-|w (Fin.last k)|))

theorem cos_eighth_gt : (3 : ℝ) / 4 < Real.cos (Real.pi / 8) := by
  rw [Real.cos_pi_div_eight]
  have h₁ : (7 : ℝ) / 5 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have h₂ : (3 : ℝ) / 2 < Real.sqrt (2 + Real.sqrt 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  linarith

theorem norm_discX_merPt_gt {v : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ = 1) {σ s : ℝ}
    (hσ : |σ| ≤ 1 / 2) (hs : s ≤ 1) : 1 / 4 < ‖discX (merPt v σ s)‖ := by
  rw [norm_discX_merPt hv (lt_of_le_of_lt hσ (by norm_num)) (lt_of_le_of_lt hs (by norm_num))]
  have hc : (3 : ℝ) / 4 < Real.cos (Real.pi * σ / 4) := by
    refine cos_eighth_gt.trans_le ?_
    rw [← Real.cos_abs (Real.pi * σ / 4)]
    have hp := Real.pi_pos
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
    rw [abs_div, abs_mul, abs_of_pos hp, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  nlinarith

theorem cornerRadius_merPt {v : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ = 1) {σ s c : ℝ}
    (hσ : |σ| ≤ 1 / 2) (hs : s ≤ 1) (h : Real.sqrt (σ ^ 2 + (s / c) ^ 2) ≤ 1) :
    cornerRadius c (merPt v σ s) = Real.sqrt (σ ^ 2 + (s / c) ^ 2) := by
  have hx := norm_discX_merPt_gt hv hσ hs
  have hσ' : |σ| < 2 := lt_of_le_of_lt hσ (by norm_num)
  have hs' : s < 2 := lt_of_le_of_lt hs (by norm_num)
  rw [cornerRadius, ite_eq_right (by linarith), merSig_merPt hv hσ' hs',
    merDep_merPt hv σ hs'.le, ramp_of_nonpos (by linarith),
    max_eq_left (Real.sqrt_nonneg _), min_eq_right h]

theorem abs_foldSig_le (σ β : ℝ) : |foldSig σ β| ≤ Real.sqrt (σ ^ 2 + β ^ 2) := by
  set r := Real.sqrt (σ ^ 2 + β ^ 2) with hr
  have hr2 : r ^ 2 = σ ^ 2 + β ^ 2 := Real.sq_sqrt (by positivity)
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (σ ^ 2 + β ^ 2)) with h | h
  · rw [foldSig, ← h, div_zero, abs_zero]
    exact Real.sqrt_nonneg _
  · rw [← hr] at h
    rw [foldSig, ← hr, abs_div, abs_of_pos h, div_le_iff₀ h, ← sq, hr2, abs_le]
    constructor <;> nlinarith

theorem abs_foldSig_lt {σ β c : ℝ} (hσ : |σ| < c) (hβ : 0 ≤ β) (hβc : β < c) :
    |foldSig σ β| < c := by
  set r := Real.sqrt (σ ^ 2 + β ^ 2) with hr
  have hr2 : r ^ 2 = σ ^ 2 + β ^ 2 := Real.sq_sqrt (by positivity)
  have hc : 0 < c := lt_of_le_of_lt (abs_nonneg _) hσ
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (σ ^ 2 + β ^ 2)) with h | h
  · rwa [foldSig, ← h, div_zero, abs_zero]
  · rw [← hr] at h
    have h₁ : |σ| ≤ r := by
      rw [← Real.sqrt_sq_eq_abs, hr]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have h₂ : β ≤ r := by
      rw [hr]
      exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
    rw [foldSig, ← hr, abs_div, abs_of_pos h, div_lt_iff₀ h, abs_lt]
    have h₃ := sq_abs σ
    have h₄ := abs_nonneg σ
    constructor <;> nlinarith

theorem foldDep_nonneg (σ : ℝ) {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ foldDep σ β :=
  div_nonneg (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) hβ) (Real.sqrt_nonneg _)

theorem foldDep_le (σ : ℝ) {β : ℝ} (hβ : 0 ≤ β) : foldDep σ β ≤ 2 * β := by
  set r := Real.sqrt (σ ^ 2 + β ^ 2) with hr
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (σ ^ 2 + β ^ 2)) with h | h
  · rw [foldDep, ← h, div_zero]
    linarith
  · rw [← hr] at h
    have h₁ : |σ| ≤ r := by
      rw [← Real.sqrt_sq_eq_abs, hr]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    rw [foldDep, ← hr, div_le_iff₀ h]
    nlinarith [abs_nonneg σ]

theorem sqrt_fold_le {σ s : ℝ} (hσ : |σ| ≤ 1 / 2) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.sqrt (σ ^ 2 + (s / 4) ^ 2) ≤ 3 / 5 := by
  rw [Real.sqrt_le_left (by norm_num)]
  have h := sq_le_sq' (abs_le.1 hσ).1 (abs_le.1 hσ).2
  nlinarith

theorem sqrt_fold_eq {σ β : ℝ} (hσ : σ ≤ 0) (hβ : 0 ≤ β) :
    Real.sqrt (foldSig σ β ^ 2 + (foldDep σ β / 1) ^ 2) = Real.sqrt (σ ^ 2 + β ^ 2) := by
  obtain ⟨h₁, h₂⟩ := halfRoot_fold hσ hβ
  have h := normSq_halfRoot (foldSig σ β) (foldDep σ β)
  rw [h₁, h₂, neg_sq] at h
  rw [div_one, ← h, add_comm]

theorem foldPt_merPt {v : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ = 1) {σ s : ℝ}
    (hσ : |σ| < 1 / 2) (hσ0 : σ ≤ 0) (hs : 0 ≤ s) (hs1 : s < 1) :
    foldPt (merPt v (foldSig σ (s / 4)) (foldDep σ (s / 4))) = merPt v σ s := by
  have hβ : 0 ≤ s / 4 := by linarith
  have hS : |foldSig σ (s / 4)| ≤ 1 / 2 :=
    (abs_foldSig_lt (c := 1 / 2) hσ hβ (by linarith)).le
  have hD : foldDep σ (s / 4) ≤ 1 := (foldDep_le σ hβ).trans (by linarith)
  have hS' : |foldSig σ (s / 4)| < 2 := lt_of_le_of_lt hS (by norm_num)
  have hD' : foldDep σ (s / 4) < 2 := lt_of_le_of_lt hD (by norm_num)
  have hrad := sqrt_fold_le hσ.le hs hs1.le
  have he := sqrt_fold_eq hσ0 hβ
  rw [foldPt, ite_eq_left (by
    rw [cornerRadius_merPt hv hS hD (by rw [he]; linarith), he]
    exact hrad), halfPt, merSig_merPt hv hS' hD', merDep_merPt hv _ hD'.le,
    merDir_merPt hv hS' hD', (halfRoot_fold hσ0 hβ).1, (halfRoot_fold hσ0 hβ).2, neg_neg,
    min_eq_left (by linarith), mul_div_cancel₀ s four_ne_zero]

theorem pushOut_ne_merPt {w : EuclideanSpace ℝ (Fin (k + 1))} (hw : ‖w‖ ≤ 1)
    {v : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ = 1) {σ s : ℝ} (hσ : |σ| < 1 / 2) (hs1 : s < 1) :
    pushOut w ≠ merPt v σ s := by
  intro h
  have hσ' : |σ| < 2 := lt_trans hσ (by norm_num)
  have hs' : s < 2 := lt_trans hs1 (by norm_num)
  have hx4 := norm_discX_merPt_gt hv hσ.le hs1.le
  rw [pushOut] at h
  split_ifs at h with hx
  · rw [h] at hx
    linarith
  have hx0 : 0 < ‖discX w‖ := lt_trans (by norm_num) (not_le.1 hx)
  have hdv := norm_merDir hx0
  have hd0 : 0 ≤ merDep w := mul_nonneg zero_le_two (sub_nonneg.2 hw)
  have hd2 : merDep w < 2 := by
    have h0 : 0 < ‖w‖ := by
      refine norm_pos_iff.2 fun e => hx0.ne' ?_
      rw [e, norm_eq_zero]
      ext i
      rfl
    rw [merDep]
    linarith
  set m := max (merDep w + 1) (4 * |merSig w|) with hm
  have hm0 : 0 < m := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hl1 : 1 ≤ pushScale w := le_max_left _ _
  have hlm : 2 ≤ pushScale w * m := by
    have := (div_le_iff₀ hm0).1 (le_max_right 1 (2 / m))
    exact this
  have hA : |pushScale w * merSig w| < 2 := by
    rw [abs_mul, abs_of_nonneg (zero_le_one.trans hl1), pushScale, ← hm,
      max_mul_of_nonneg _ _ (abs_nonneg _), one_mul]
    refine max_lt (abs_merSig_lt w) ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ hm0]
    have := le_max_right (merDep w + 1) (4 * |merSig w|)
    linarith
  have hB : pushScale w * (merDep w + 1) - 1 < 2 := by
    have h₁ : pushScale w * (merDep w + 1) ≤ max (merDep w + 1) 2 := by
      rw [pushScale, ← hm, max_mul_of_nonneg _ _ (by linarith), one_mul]
      refine max_le_max le_rfl ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ hm0]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two
    have h₂ : max (merDep w + 1) 2 < 3 := max_lt (by linarith) (by norm_num)
    linarith
  have h₁ := congrArg merSig h
  have h₂ := congrArg merDep h
  rw [merSig_merPt hdv hA hB, merSig_merPt hv hσ' hs'] at h₁
  rw [merDep_merPt hdv _ hB.le, merDep_merPt hv _ hs'.le] at h₂
  have hlt : pushScale w * m < 2 := by
    rw [hm, mul_max_of_nonneg _ _ (zero_le_one.trans hl1)]
    refine max_lt (by linarith) ?_
    have h₃ : |σ| = pushScale w * |merSig w| := by
      rw [← h₁, abs_mul, abs_of_nonneg (zero_le_one.trans hl1)]
    nlinarith
  linarith

theorem eq_of_foldPt_eq_merPt {w : EuclideanSpace ℝ (Fin (k + 1))} (hw : ‖w‖ ≤ 1)
    (hb : ‖blendPt w‖ ≤ 1) {v : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ = 1) {σ s : ℝ}
    (hσ : |σ| < 1 / 2) (hs1 : s < 1) (h : foldPt w = merPt v σ s) :
    w = merPt v (foldSig σ (s / 4)) (foldDep σ (s / 4)) := by
  rw [foldPt] at h
  split_ifs at h with hr
  swap
  · exact absurd h (pushOut_ne_merPt hb hv hσ hs1)
  have hx : 1 / 8 < ‖discX w‖ := by
    refine lt_of_not_ge fun h8 => ?_
    rw [cornerRadius, ite_eq_left h8] at hr
    norm_num at hr
  have hx0 : 0 < ‖discX w‖ := lt_trans (by norm_num) hx
  have hr' : Real.sqrt (merSig w ^ 2 + merDep w ^ 2) ≤ 3 / 5 := by
    rw [cornerRadius, ite_eq_right hx.not_ge, div_one] at hr
    rcases min_le_iff.1 hr with h1 | h1
    · norm_num at h1
    · exact (le_max_left _ _).trans h1
  have hd0 : 0 ≤ merDep w := mul_nonneg zero_le_two (sub_nonneg.2 hw)
  obtain ⟨hre, him⟩ := halfRoot_re_nonneg_and_im (σ := merSig w) hd0
  set a := (halfRoot (merSig w) (merDep w)).im with ha
  set b := (halfRoot (merSig w) (merDep w)).re with hbdef
  have hsq : a ^ 2 + b ^ 2 = merSig w ^ 2 + merDep w ^ 2 := by
    rw [add_comm]
    exact normSq_halfRoot _ _
  have ha1 : |-a| < 2 := by
    rw [abs_neg, abs_of_nonneg him]
    have h1 : a ≤ Real.sqrt (merSig w ^ 2 + merDep w ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    linarith
  have hb1 : min (4 * b) (19 / 10) < 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hdv := norm_merDir hx0
  have hσ' : |σ| < 2 := lt_trans hσ (by norm_num)
  have hs' : s < 2 := lt_trans hs1 (by norm_num)
  rw [halfPt, ← ha, ← hbdef] at h
  have h₀ := congrArg merDir h
  have h₁ := congrArg merSig h
  have h₂ := congrArg merDep h
  rw [merDir_merPt hdv ha1 hb1, merDir_merPt hv hσ' hs'] at h₀
  rw [merSig_merPt hdv ha1 hb1, merSig_merPt hv hσ' hs'] at h₁
  rw [merDep_merPt hdv _ hb1.le, merDep_merPt hv _ hs'.le] at h₂
  have hbs : b = s / 4 := by
    rcases min_cases (4 * b) (19 / 10) with ⟨e, -⟩ | ⟨e, -⟩
    · rw [e] at h₂
      linarith
    · rw [e] at h₂
      linarith
  have e₁ : foldSig σ (s / 4) = merSig w := by
    rw [← h₁, ← hbs]
    exact foldSig_halfRoot _ _
  have e₂ : foldDep σ (s / 4) = merDep w := by
    rw [← h₁, ← hbs]
    exact foldDep_halfRoot _ hd0
  rw [e₁, e₂, ← h₀]
  exact (merPt_mer hx0).symm

end Novikov.WallSurgery.Tori
