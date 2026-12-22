module

public import Novikov.WallSurgery.Tori.CobordismFold

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

variable {k n : ℕ}

theorem norm_merPt_le {v : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ ≤ 1) (σ : ℝ) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s ≤ 2) : ‖merPt v σ s‖ ≤ 1 := by
  have h0 : (0 : ℝ) ≤ 1 - s / 2 := by linarith
  have hle : ‖merPt v σ s‖ ^ 2 ≤ (1 - s / 2) ^ 2 := by
    rw [norm_sq_discX, discX_merPt, merPt_last, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hv2 : ‖v‖ ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (norm_nonneg v) hv 2
      rwa [one_pow] at this
    calc ((1 - s / 2) * Real.cos (Real.pi * σ / 4)) ^ 2 * ‖v‖ ^ 2 +
          ((1 - s / 2) * Real.sin (Real.pi * σ / 4)) ^ 2
        ≤ ((1 - s / 2) * Real.cos (Real.pi * σ / 4)) ^ 2 * 1 +
          ((1 - s / 2) * Real.sin (Real.pi * σ / 4)) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hv2 (sq_nonneg _)) le_rfl
      _ = (1 - s / 2) ^ 2 := by
          rw [mul_one, mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  have h := abs_le_abs_of_sq_le (norm_nonneg _) h0 hle
  exact h.trans (by linarith)
where
  abs_le_abs_of_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
    (sq_le_sq₀ ha hb).1 h

theorem norm_merDir_le (w : EuclideanSpace ℝ (Fin (k + 1))) : ‖merDir w‖ ≤ 1 := by
  rcases eq_or_lt_of_le (norm_nonneg (discX w)) with h | h
  · rw [merDir, ← h, inv_zero, zero_smul, norm_zero]
    exact zero_le_one
  · exact (norm_merDir h).le

theorem merDep_nonneg {w : EuclideanSpace ℝ (Fin (k + 1))} (hw : ‖w‖ ≤ 1) : 0 ≤ merDep w :=
  mul_nonneg zero_le_two (sub_nonneg.2 hw)

theorem norm_halfPt_le {w : EuclideanSpace ℝ (Fin (k + 1))} (hw : ‖w‖ ≤ 1) : ‖halfPt w‖ ≤ 1 :=
  norm_merPt_le (norm_merDir_le w) _
    (le_min (mul_nonneg (by norm_num) (halfRoot_re_nonneg_and_im (merDep_nonneg hw)).1)
      (by norm_num)) ((min_le_right _ _).trans (by norm_num))

theorem norm_discX_le (w : EuclideanSpace ℝ (Fin (k + 1))) : ‖discX w‖ ≤ ‖w‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    (by
      rw [norm_sq_discX w]
      exact le_add_of_nonneg_right (sq_nonneg _))

theorem discX_squashPt (w : EuclideanSpace ℝ (Fin (k + 1))) : discX (squashPt w) = discX w := by
  ext i
  simp [squashPt, discX]

theorem squashPt_last (w : EuclideanSpace ℝ (Fin (k + 1))) :
    squashPt w (Fin.last k) = (w (Fin.last k) - Real.sqrt (1 - ‖discX w‖ ^ 2)) / 2 := by
  simp [squashPt]

theorem abs_last_le_sqrt {w : EuclideanSpace ℝ (Fin (k + 1))} (hw : ‖w‖ ≤ 1) :
    |w (Fin.last k)| ≤ Real.sqrt (1 - ‖discX w‖ ^ 2) := by
  have h : ‖w‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hw
  rw [norm_sq_discX] at h
  exact Real.abs_le_sqrt (by linarith)

theorem norm_squashPt_le {w : EuclideanSpace ℝ (Fin (k + 1))} (hw : ‖w‖ ≤ 1) :
    ‖squashPt w‖ ≤ 1 := by
  refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 ?_
  rw [norm_sq_discX, discX_squashPt, squashPt_last, one_pow]
  have h := abs_last_le_sqrt hw
  have h1 : ‖discX w‖ ^ 2 ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) ((norm_discX_le w).trans hw)
  have hs := Real.sq_sqrt (sub_nonneg.2 h1)
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  nlinarith [Real.sqrt_nonneg (1 - ‖discX w‖ ^ 2)]

theorem squashPt_last_nonpos {w : EuclideanSpace ℝ (Fin (k + 1))} (hw : ‖w‖ ≤ 1) :
    squashPt w (Fin.last k) ≤ 0 := by
  rw [squashPt_last]
  have h := (le_abs_self _).trans (abs_last_le_sqrt hw)
  linarith

theorem norm_blendPt_le {w : EuclideanSpace ℝ (Fin (k + 1))} (hw : ‖w‖ ≤ 1) :
    ‖blendPt w‖ ≤ 1 := by
  obtain ⟨h₀, h₁⟩ := ramp_mem (10 * cornerRadius 1 w - 6)
  have h := (convex_closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    (mem_closedBall_zero_iff.2 (norm_halfPt_le hw))
    (mem_closedBall_zero_iff.2 (norm_squashPt_le hw)) (sub_nonneg.2 h₁) h₀ (sub_add_cancel _ _)
  exact mem_closedBall_zero_iff.1 h

theorem halfPt_last_nonpos {w : EuclideanSpace ℝ (Fin (k + 1))} (hw : ‖w‖ ≤ 1) :
    halfPt w (Fin.last k) ≤ 0 := by
  obtain ⟨hre, him⟩ := halfRoot_re_nonneg_and_im (σ := merSig w) (merDep_nonneg hw)
  rw [halfPt, merPt_last]
  set a := (halfRoot (merSig w) (merDep w)).im
  set b := (halfRoot (merSig w) (merDep w)).re
  have h1 : min (4 * b) (19 / 10) ≤ 19 / 10 := min_le_right _ _
  refine mul_nonpos_of_nonneg_of_nonpos (by linarith) ?_
  have ha : a ≤ 4 := by
    have h := normSq_halfRoot (merSig w) (merDep w)
    have h₁ := sq_le_sq' (abs_lt.1 (abs_merSig_lt w)).1.le (abs_lt.1 (abs_merSig_lt w)).2.le
    have h₂ : merDep w ≤ 2 := by
      have := norm_nonneg w
      rw [merDep]
      linarith
    have h₃ := merDep_nonneg hw
    nlinarith
  have hp := Real.pi_pos
  rw [show Real.pi * -a / 4 = -(Real.pi * a / 4) by ring, Real.sin_neg, neg_nonpos]
  refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
  nlinarith

theorem blendPt_last_nonpos {w : EuclideanSpace ℝ (Fin (k + 1))} (hw : ‖w‖ ≤ 1) :
    blendPt w (Fin.last k) ≤ 0 := by
  obtain ⟨h₀, h₁⟩ := ramp_mem (10 * cornerRadius 1 w - 6)
  simp only [blendPt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h₁) (halfPt_last_nonpos hw))
    (mul_nonpos_of_nonneg_of_nonpos h₀ (squashPt_last_nonpos hw))

theorem pushScale_mul_le {w : EuclideanSpace ℝ (Fin (k + 1))} (hw : ‖w‖ ≤ 1)
    (h : 1 < pushScale w) :
    pushScale w * (merDep w + 1) ≤ 2 ∧ pushScale w * |merSig w| ≤ 1 / 2 := by
  have hd := merDep_nonneg hw
  set m := max (merDep w + 1) (4 * |merSig w|) with hm
  have hm0 : 0 < m := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have he : pushScale w = 2 / m := by
    rw [pushScale, ← hm] at h ⊢
    exact max_eq_right (lt_max_iff.1 h |>.resolve_left (lt_irrefl 1)).le
  rw [he, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hm0, div_le_iff₀ hm0]
  have h₁ := le_max_left (merDep w + 1) (4 * |merSig w|)
  have h₂ := le_max_right (merDep w + 1) (4 * |merSig w|)
  rw [← hm] at h₁ h₂
  constructor <;> linarith

theorem merPt_push {w : EuclideanSpace ℝ (Fin (k + 1))} (h : 0 < ‖discX w‖)
    (h1 : pushScale w = 1) :
    merPt (merDir w) (pushScale w * merSig w) (pushScale w * (merDep w + 1) - 1) = w := by
  rw [h1, one_mul, one_mul, add_sub_cancel_right, merPt_mer h]

theorem norm_pushOut_le {w : EuclideanSpace ℝ (Fin (k + 1))} (hw : ‖w‖ ≤ 1) :
    ‖pushOut w‖ ≤ 1 := by
  rw [pushOut]
  split_ifs with hx
  · exact hw
  have hx0 : 0 < ‖discX w‖ := lt_trans (by norm_num) (not_le.1 hx)
  rcases eq_or_lt_of_le (show 1 ≤ pushScale w from le_max_left _ _) with h | h
  · rwa [merPt_push hx0 h.symm]
  have hd := merDep_nonneg hw
  obtain ⟨h₁, -⟩ := pushScale_mul_le hw h
  refine norm_merPt_le (norm_merDir_le w) _ ?_ (by linarith)
  nlinarith

theorem pushOut_last_nonpos {w : EuclideanSpace ℝ (Fin (k + 1))} (hw : ‖w‖ ≤ 1)
    (hl : w (Fin.last k) ≤ 0) : pushOut w (Fin.last k) ≤ 0 := by
  rw [pushOut]
  split_ifs with hx
  · exact hl
  have hx0 : 0 < ‖discX w‖ := lt_trans (by norm_num) (not_le.1 hx)
  rcases eq_or_lt_of_le (show 1 ≤ pushScale w from le_max_left _ _) with h | h
  · rwa [merPt_push hx0 h.symm]
  have hd := merDep_nonneg hw
  obtain ⟨h₁, h₂⟩ := pushScale_mul_le hw h
  have hσ : merSig w ≤ 0 := by
    have hp := Real.pi_pos
    have : Real.arctan (w (Fin.last k) / ‖discX w‖) ≤ 0 := by
      rw [← Real.arctan_zero]
      exact Real.arctan_strictMono.monotone (div_nonpos_of_nonpos_of_nonneg hl (norm_nonneg _))
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) this
  rw [merPt_last]
  refine mul_nonpos_of_nonneg_of_nonpos (by linarith) ?_
  have hp := Real.pi_pos
  have h0 : pushScale w * merSig w ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans h.le) hσ
  have h3 : -(1 / 2) ≤ pushScale w * merSig w := by
    have := h₂
    rw [abs_of_nonpos hσ] at this
    linarith
  refine Real.sin_nonpos_of_nonpos_of_neg_pi_le ?_ ?_
  · exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hp.le h0) zero_le_four
  · nlinarith

theorem norm_foldPt_le {w : EuclideanSpace ℝ (Fin (k + 1))} (hw : ‖w‖ ≤ 1) : ‖foldPt w‖ ≤ 1 := by
  rw [foldPt]
  split_ifs
  · exact norm_halfPt_le hw
  · exact norm_pushOut_le (norm_blendPt_le hw)

theorem foldPt_last_nonpos {w : EuclideanSpace ℝ (Fin (k + 1))} (hw : ‖w‖ ≤ 1) :
    foldPt w (Fin.last k) ≤ 0 := by
  rw [foldPt]
  split_ifs
  · exact halfPt_last_nonpos hw
  · exact pushOut_last_nonpos (norm_blendPt_le hw) (blendPt_last_nonpos hw)

theorem cornerRadius_le_one (c : ℝ) (w : EuclideanSpace ℝ (Fin (k + 1))) : cornerRadius c w ≤ 1 := by
  rw [cornerRadius]
  split_ifs
  exacts [le_rfl, min_le_left _ _]

theorem pushScale_eq_one {w : EuclideanSpace ℝ (Fin (k + 1))}
    (h : 2 ≤ max (merDep w + 1) (4 * |merSig w|)) : pushScale w = 1 := by
  refine max_eq_left ((div_le_one (lt_of_lt_of_le zero_lt_two h)).2 h)

theorem pushScale_halfPt {w : EuclideanSpace ℝ (Fin (k + 1))} (hw : ‖w‖ ≤ 1)
    (h : cornerRadius 1 w = 3 / 5) : pushScale (halfPt w) = 1 := by
  have hx : 1 / 8 < ‖discX w‖ := by
    refine lt_of_not_ge fun h8 => ?_
    rw [cornerRadius, ite_eq_left h8] at h
    norm_num at h
  have hx0 : 0 < ‖discX w‖ := lt_trans (by norm_num) hx
  rw [cornerRadius, ite_eq_right hx.not_ge, div_one] at h
  have hm : max (Real.sqrt (merSig w ^ 2 + merDep w ^ 2)) (ramp (2 - 8 * ‖discX w‖)) = 3 / 5 := by
    rcases min_cases (1 : ℝ)
        (max (Real.sqrt (merSig w ^ 2 + merDep w ^ 2)) (ramp (2 - 8 * ‖discX w‖))) with
      ⟨e, -⟩ | ⟨e, -⟩
    · rw [e] at h
      norm_num at h
    · rwa [e] at h
  have hr : Real.sqrt (merSig w ^ 2 + merDep w ^ 2) = 3 / 5 := by
    have h₁ : Real.sqrt (merSig w ^ 2 + merDep w ^ 2) ≤ 3 / 5 := hm ▸ le_max_left _ _
    rcases max_cases (Real.sqrt (merSig w ^ 2 + merDep w ^ 2)) (ramp (2 - 8 * ‖discX w‖)) with
      ⟨e, -⟩ | ⟨e, -⟩
    · rwa [e] at hm
    rw [e] at hm
    exfalso
    have h8 : 2 - 8 * ‖discX w‖ = 3 / 5 := by
      rw [ramp] at hm
      rcases le_or_gt (2 - 8 * ‖discX w‖) 1 with c | c
      · rw [min_eq_right c] at hm
        rcases le_or_gt (2 - 8 * ‖discX w‖) 0 with c' | c'
        · rw [max_eq_left c'] at hm
          norm_num at hm
        · rwa [max_eq_right c'.le] at hm
      · rw [min_eq_left c.le, max_eq_right zero_le_one] at hm
        norm_num at hm
    have hs := (Real.sqrt_le_left (by norm_num)).1 h₁
    have hσ : |merSig w| ≤ 3 / 5 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (merDep w)])
      (by norm_num)
    have hd : merDep w ≤ 3 / 5 := by
      have := abs_le_of_sq_le_sq (a := merDep w) (b := 3 / 5)
        (by nlinarith [sq_nonneg (merSig w)]) (by norm_num)
      exact (le_abs_self _).trans this
    have := norm_discX_merPt_gt (norm_merDir hx0) (σ := merSig w) (s := merDep w)
    rw [merPt_mer hx0] at this
    have hc : 1 / 4 < ‖discX w‖ := by
      have hn : ‖w‖ = 1 - merDep w / 2 := by
        rw [merDep]
        ring
      have hang : |Real.pi * merSig w / 4| ≤ Real.pi / 3 := by
        rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        have := Real.pi_pos
        nlinarith
      have hcos : 1 / 2 ≤ Real.cos (Real.pi * merSig w / 4) := by
        rw [← Real.cos_pi_div_three, ← Real.cos_abs (Real.pi * merSig w / 4)]
        refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) ?_ hang
        have := Real.pi_pos
        linarith
      have e : ‖discX w‖ = ‖w‖ * Real.cos (Real.pi * merSig w / 4) := by
        have h2 : merSig w < 2 ∧ -2 < merSig w := ⟨(abs_lt.1 (abs_merSig_lt w)).2,
          (abs_lt.1 (abs_merSig_lt w)).1⟩
        have hd2 : merDep w < 2 := lt_of_le_of_lt hd (by norm_num)
        conv_lhs => rw [← merPt_mer hx0]
        rw [norm_discX_merPt (norm_merDir hx0) (abs_merSig_lt w) hd2, hn]
      nlinarith
    linarith
  have hs : merSig w ^ 2 + merDep w ^ 2 = 9 / 25 := by
    have := Real.sq_sqrt (show 0 ≤ merSig w ^ 2 + merDep w ^ 2 by positivity)
    rw [hr] at this
    linarith
  have hd0 := merDep_nonneg hw
  obtain ⟨hre, him⟩ := halfRoot_re_nonneg_and_im (σ := merSig w) hd0
  rw [halfPt]
  set a := (halfRoot (merSig w) (merDep w)).im with ha
  set b := (halfRoot (merSig w) (merDep w)).re with hb
  have hab : a ^ 2 + b ^ 2 = 9 / 25 := by
    rw [← hs, add_comm]
    exact normSq_halfRoot _ _
  have ha1 : |-a| < 2 := by
    rw [abs_neg, abs_of_nonneg him]
    nlinarith
  have hb1 : min (4 * b) (19 / 10) < 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine pushScale_eq_one ?_
  rw [merDep_merPt (norm_merDir hx0) _ hb1.le, merSig_merPt (norm_merDir hx0) ha1 hb1, abs_neg,
    abs_of_nonneg him]
  rcases le_or_gt (1 / 4) b with c | c
  · refine le_max_of_le_left ?_
    have : 1 ≤ min (4 * b) (19 / 10) := le_min (by linarith) (by norm_num)
    linarith
  · refine le_max_of_le_right ?_
    nlinarith

theorem foldPt_eq_self {w : EuclideanSpace ℝ (Fin (k + 1))} (hw : ‖w‖ = 1)
    (hl : w (Fin.last k) ≤ 0) : foldPt w = w := by
  have hd : merDep w = 0 := by
    rw [merDep, hw]
    ring
  have hσ0 : merSig w ≤ 0 := by
    have : Real.arctan (w (Fin.last k) / ‖discX w‖) ≤ 0 := by
      rw [← Real.arctan_zero]
      exact Real.arctan_strictMono.monotone (div_nonpos_of_nonpos_of_nonneg hl (norm_nonneg _))
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_four Real.pi_pos.le) this
  have hroot : (halfRoot (merSig w) 0).re = 0 ∧ (halfRoot (merSig w) 0).im = -merSig w := by
    have h := halfRoot_fold (σ := merSig w) (β := 0) hσ0 le_rfl
    have e₁ : foldSig (merSig w) 0 = merSig w := by
      rcases eq_or_lt_of_le hσ0 with c | c
      · simp [foldSig, c]
      · rw [foldSig, zero_pow two_ne_zero, zero_sub, add_zero, Real.sqrt_sq_eq_abs,
          abs_of_neg c]
        field_simp [c.ne]
    have e₂ : foldDep (merSig w) 0 = 0 := by
      rw [foldDep, mul_zero, zero_div]
    rwa [e₁, e₂] at h
  have hhalf : 0 < ‖discX w‖ → halfPt w = w := by
    intro hx0
    rw [halfPt, hd, hroot.1, hroot.2, neg_neg, mul_zero,
      min_eq_left (by norm_num : (0 : ℝ) ≤ 19 / 10), ← hd, merPt_mer hx0]
  have hsq : squashPt w = w := by
    refine disc_ext (discX_squashPt w) ?_
    have e : Real.sqrt (1 - ‖discX w‖ ^ 2) = -w (Fin.last k) := by
      have h := norm_sq_discX w
      rw [hw, one_pow] at h
      rw [show 1 - ‖discX w‖ ^ 2 = (-w (Fin.last k)) ^ 2 by rw [neg_sq]; linarith,
        Real.sqrt_sq (neg_nonneg.2 hl)]
    rw [squashPt_last, e]
    ring
  have hpos : cornerRadius 1 w < 7 / 10 → 0 < ‖discX w‖ := by
    intro h
    refine lt_of_not_ge fun h0 => ?_
    rw [cornerRadius, ite_eq_left (h0.trans (by norm_num))] at h
    norm_num at h
  have hblend : blendPt w = w := by
    rw [blendPt, hsq]
    rcases lt_or_ge (cornerRadius 1 w) (7 / 10) with c | c
    · rw [hhalf (hpos c), ← add_smul, sub_add_cancel, one_smul]
    · rw [ramp_of_one_le (by linarith), sub_self, zero_smul, zero_add, one_smul]
  rw [foldPt]
  split_ifs with hr
  · exact hhalf (hpos (lt_of_le_of_lt hr (by norm_num)))
  rw [hblend, pushOut]
  split_ifs with hx
  · rfl
  have hx0 : 0 < ‖discX w‖ := lt_trans (by norm_num) (not_le.1 hx)
  refine merPt_push hx0 (pushScale_eq_one (le_max_of_le_right ?_))
  have h : 1 / 2 ≤ |merSig w| := by
    rcases le_or_gt (‖discX w‖) (1 / 8) with c | c
    · exact absurd (c.trans (by norm_num : (1 : ℝ) / 8 ≤ 1 / 4)) hx
    have hr' : 3 / 5 < cornerRadius 1 w := not_le.1 hr
    rw [cornerRadius, ite_eq_right c.not_ge, div_one, hd, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq_eq_abs, ramp_of_nonpos (by linarith [not_le.1 hx]),
      max_eq_left (abs_nonneg _)] at hr'
    have := hr'.trans_le (min_le_right _ _)
    linarith
  linarith

theorem foldPt_last_eq_zero {w : EuclideanSpace ℝ (Fin (k + 1))} (hw : ‖w‖ = 1)
    (hl : 0 ≤ w (Fin.last k)) : foldPt w (Fin.last k) = 0 := by
  have hd : merDep w = 0 := by
    rw [merDep, hw]
    ring
  have hσ0 : 0 ≤ merSig w := by
    have : 0 ≤ Real.arctan (w (Fin.last k) / ‖discX w‖) := by
      rw [← Real.arctan_zero]
      exact Real.arctan_strictMono.monotone (div_nonneg hl (norm_nonneg _))
    exact mul_nonneg (div_nonneg zero_le_four Real.pi_pos.le) this
  have him : (halfRoot (merSig w) 0).im = 0 := by
    have h := (halfRoot_re_sq_sub (merSig w) 0).1
    have h₂ := normSq_halfRoot (merSig w) 0
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hσ0] at h
    rw [zero_pow two_ne_zero, add_zero] at h₂
    have : (halfRoot (merSig w) 0).im ^ 2 = 0 := by
      rw [sq (merSig w)] at h₂
      linear_combination (h₂ - h) / 2
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  have hhalf : halfPt w (Fin.last k) = 0 := by
    rw [halfPt, hd, him, neg_zero, merPt_last, mul_zero, zero_div, Real.sin_zero, mul_zero]
  have hsq : squashPt w (Fin.last k) = 0 := by
    have e : Real.sqrt (1 - ‖discX w‖ ^ 2) = w (Fin.last k) := by
      have h := norm_sq_discX w
      rw [hw, one_pow] at h
      rw [show 1 - ‖discX w‖ ^ 2 = w (Fin.last k) ^ 2 by linarith, Real.sqrt_sq hl]
    rw [squashPt_last, e, sub_self, zero_div]
  have hblend : blendPt w (Fin.last k) = 0 := by
    simp only [blendPt, PiLp.add_apply, PiLp.smul_apply, hhalf, hsq, smul_zero, add_zero]
  rw [foldPt]
  split_ifs
  · exact hhalf
  rw [pushOut]
  split_ifs with hx
  · exact hblend
  have h0 : merSig (blendPt w) = 0 := by
    rw [merSig, hblend, zero_div, Real.arctan_zero, mul_zero]
  rw [merPt_last, h0, mul_zero, mul_zero, zero_div, Real.sin_zero, mul_zero]

end Novikov.WallSurgery.Tori
