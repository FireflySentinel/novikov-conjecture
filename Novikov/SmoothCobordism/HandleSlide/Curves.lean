module

public import Novikov.SmoothCobordism.HandleSlide.Charts
public import Novikov.SmoothCobordism.HandleSlide.ScalarFlow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Real
open scoped ContDiff

namespace Novikov.SmoothCobordism.HandleSlide

variable {a b n : ℕ}

theorem speed_mul_sub_pos_left {x : ℝ} (h₁ : -π ≤ x) (h₂ : x ≤ 0) (hne : x ≠ -(π / 2)) :
    0 < drift x * (-(π / 2) - x) := by
  have h₃ := pi_gt_three
  have h₄ := pi_lt_d2
  rcases lt_or_gt_of_ne hne with h | h
  · refine mul_pos (drift_pos_of_lt ?_ ?_) (by linarith)
    · rw [abs_of_neg (by linarith)]
      linarith
    · rw [abs_of_neg (by linarith)]
      linarith
  · refine mul_pos_of_neg_of_neg (drift_neg_of_abs_lt ?_) (by linarith)
    exact abs_lt.2 ⟨h, by linarith⟩

theorem hasDerivAt_exp_neg_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (y : E)
    (t : ℝ) : HasDerivAt (fun s => exp (-s) • y) (-(exp (-t) • y)) t := by
  have h := ((hasDerivAt_neg t).exp).smul_const y
  refine h.congr_deriv ?_
  rw [mul_neg_one, neg_smul]

theorem hasDerivAt_exp_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (y : E)
    (t : ℝ) : HasDerivAt (fun s => exp s • y) (exp t • y) t :=
  (Real.hasDerivAt_exp t).smul_const y

theorem exists_forward_curve_left (u : EuclideanSpace ℝ (Fin (a + 1))) (hu : ‖u‖ = 1) :
    ∃ γ : ℝ → Model a b, γ 0 = leftMap (u, 0) ∧
      (∀ t, 0 ≤ t → (|(γ t).1| ≤ 7 / 2 ∧ sqr (γ t) ≤ 4) ∧ HasDerivAt γ (field (γ t)) t) ∧
      Tendsto γ atTop (𝓝 pointLeft) := by
  have h₃ := pi_gt_three
  have h₄ := pi_lt_d2
  have hu0 : |u 0| ≤ 1 := hu ▸ abs_head_le u
  have hx0 := leftInv_mem_unit hu0
  have hsub : uIcc (leftInv (u 0)) (-(π / 2)) ⊆ Icc (-π) 0 :=
    uIcc_subset_Icc hx0 ⟨by linarith, by linarith⟩
  obtain ⟨β, h0, hd, hmem, hlim⟩ := exists_scalar_flow contDiff_drift hasCompactSupport_drift
    (x₀ := leftInv (u 0)) (p := -(π / 2)) drift_zeros.1 fun x hx hne =>
      speed_mul_sub_pos_left (hsub hx).1 (hsub hx).2 hne
  refine ⟨fun t => (β t, (exp (-t) • tail u, 0)), ?_, fun t ht => ?_, ?_⟩
  · change (β 0, (exp (-0) • tail u, (0 : EuclideanSpace ℝ (Fin b)))) = _
    rw [h0, neg_zero, exp_zero, one_smul]
    rfl
  · have hβ := hsub (hmem t ht)
    have hx : |β t| ≤ 7 / 2 := abs_le.2 ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
    have hsq : sqr ((β t, (exp (-t) • tail u, 0)) : Model a b) ≤ 4 := by
      have h₁ : ‖tail u‖ ^ 2 ≤ 1 := by
        have h := norm_sq_split u
        rw [hu] at h
        have := sq_nonneg (u 0)
        linarith
      have h₂ : exp (-t) ≤ 1 := exp_le_one_iff.2 (by linarith)
      have h₅ : ‖exp (-t) • tail u‖ ^ 2 ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le, mul_pow]
        exact (mul_le_mul (pow_le_one₀ (exp_pos _).le h₂) h₁ (sq_nonneg _) zero_le_one).trans
          (one_mul 1).le
      change ‖exp (-t) • tail u‖ ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin b))‖ ^ 2 ≤ 4
      rw [norm_zero]
      linarith
    refine ⟨⟨hx, hsq⟩, ?_⟩
    have h := (hd t).prodMk ((hasDerivAt_exp_neg_smul (tail u) t).prodMk
      (hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin b))))
    refine h.congr_deriv ?_
    rw [field_of_core (u := ((β t, (exp (-t) • tail u, 0)) : Model a b)) hx hsq,
      drift_eq_speed hx]
    rfl
  · have h₁ : Tendsto (fun t : ℝ => exp (-t) • tail u) atTop (𝓝 0) := by
      have h := tendsto_exp_neg_atTop_nhds_zero.smul_const (tail u)
      rwa [zero_smul] at h
    exact hlim.prodMk_nhds (h₁.prodMk_nhds tendsto_const_nhds)

theorem exists_backward_curve_right (u : EuclideanSpace ℝ (Fin (b + 1))) (hu : ‖u‖ = 1) :
    ∃ γ : ℝ → Model a b, γ 0 = rightMap (0, u) ∧
      (∀ t, t ≤ 0 → (|(γ t).1| ≤ 7 / 2 ∧ sqr (γ t) ≤ 4) ∧ HasDerivAt γ (field (γ t)) t) ∧
      Tendsto γ atBot (𝓝 pointRight) := by
  have h₃ := pi_gt_three
  have h₄ := pi_lt_d2
  have hu0 : |u 0| ≤ 1 := hu ▸ abs_head_le u
  have hx0' := leftInv_mem_unit (u := -u 0) (by rwa [abs_neg])
  have hx0 : rightInv (u 0) ∈ Icc (0 : ℝ) π := by
    unfold rightInv
    exact ⟨by linarith [hx0'.2], by linarith [hx0'.1]⟩
  have hsub : uIcc (rightInv (u 0)) (π / 2) ⊆ Icc (0 : ℝ) π :=
    uIcc_subset_Icc hx0 ⟨by linarith, by linarith⟩
  obtain ⟨β, h0, hd, hmem, hlim⟩ := exists_scalar_flow (w := fun x => -drift x)
    contDiff_drift.neg hasCompactSupport_drift.neg (x₀ := rightInv (u 0)) (p := π / 2)
    (by rw [drift_zeros.2, neg_zero]) fun x hx hne => by
      have hx' := hsub hx
      rcases lt_or_gt_of_ne hne with h | h
      · refine mul_pos (neg_pos.2 (drift_neg_of_abs_lt ?_)) (by linarith)
        rw [abs_of_nonneg hx'.1]
        exact h
      · have h' : 0 < drift x := by
          refine drift_pos_of_lt ?_ ?_
          · rw [abs_of_nonneg hx'.1]
            exact h
          · rw [abs_of_nonneg hx'.1]
            linarith [hx'.2]
        exact mul_pos_of_neg_of_neg (neg_neg_of_pos h') (by linarith)
  refine ⟨fun t => (β (-t), (0, exp t • tail u)), ?_, fun t ht => ?_, ?_⟩
  · change (β (-0), ((0 : EuclideanSpace ℝ (Fin a)), exp 0 • tail u)) = _
    rw [neg_zero, h0, exp_zero, one_smul]
    rfl
  · have hβ := hsub (hmem (-t) (neg_nonneg.2 ht))
    have hx : |β (-t)| ≤ 7 / 2 := abs_le.2 ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
    have hsq : sqr ((β (-t), (0, exp t • tail u)) : Model a b) ≤ 4 := by
      have h₁ : ‖tail u‖ ^ 2 ≤ 1 := by
        have h := norm_sq_split u
        rw [hu] at h
        have := sq_nonneg (u 0)
        linarith
      have h₂ : exp t ≤ 1 := exp_le_one_iff.2 ht
      have h₅ : ‖exp t • tail u‖ ^ 2 ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le, mul_pow]
        exact (mul_le_mul (pow_le_one₀ (exp_pos _).le h₂) h₁ (sq_nonneg _) zero_le_one).trans
          (one_mul 1).le
      change ‖(0 : EuclideanSpace ℝ (Fin a))‖ ^ 2 + ‖exp t • tail u‖ ^ 2 ≤ 4
      rw [norm_zero]
      linarith
    refine ⟨⟨hx, hsq⟩, ?_⟩
    have hβd : HasDerivAt (fun s => β (-s)) (drift (β (-t))) t := by
      have h := (hd (-t)).comp t (hasDerivAt_neg t)
      exact h.congr_deriv (by ring)
    have h := hβd.prodMk ((hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin a))).prodMk
      (hasDerivAt_exp_smul (tail u) t))
    refine h.congr_deriv ?_
    rw [field_of_core (u := ((β (-t), (0, exp t • tail u)) : Model a b)) hx hsq,
      drift_eq_speed hx]
    exact Prod.ext rfl (Prod.ext neg_zero.symm rfl)
  · have h₁ : Tendsto (fun t : ℝ => exp t • tail u) atBot (𝓝 0) := by
      have h := tendsto_exp_atBot.smul_const (tail u)
      rwa [zero_smul] at h
    exact (hlim.comp tendsto_neg_atBot_atTop).prodMk_nhds (tendsto_const_nhds.prodMk_nhds h₁)

theorem exists_first_zero {g : ℝ → ℝ} (hg : Continuous g) (h0 : 0 < g 0) {T : ℝ} (hT : 0 ≤ T)
    (hgT : g T < 0) : ∃ s, 0 ≤ s ∧ g s = 0 ∧ ∀ t ∈ Icc 0 s, 0 ≤ g t := by
  set S : Set ℝ := Icc 0 T ∩ g ⁻¹' Iic 0 with hS
  have hSc : IsCompact S := isCompact_Icc.inter_right (isClosed_Iic.preimage hg)
  have hSne : S.Nonempty := ⟨T, right_mem_Icc.2 hT, hgT.le⟩
  obtain ⟨s, hs, hmin⟩ := hSc.exists_isLeast hSne
  have hs0 : 0 < s := by
    rcases hs.1.1.eq_or_lt with h | h
    · have h' : g s ≤ 0 := hs.2
      rw [← h] at h'
      exact absurd h' (not_le.2 h0)
    · exact h
  have hbefore : ∀ t ∈ Ico 0 s, 0 < g t := by
    intro t ht
    by_contra hc
    have hmem : t ∈ S := ⟨⟨ht.1, ht.2.le.trans hs.1.2⟩, not_lt.1 hc⟩
    exact (hmin hmem).not_gt ht.2
  have hnonneg : ∀ t ∈ Icc 0 s, 0 ≤ g t := by
    have h : Icc 0 s ⊆ g ⁻¹' Ici 0 := by
      rw [← closure_Ico hs0.ne]
      exact closure_minimal (fun t ht => (hbefore t ht).le) (isClosed_Ici.preimage hg)
    exact fun t ht => h ht
  exact ⟨s, hs0.le, le_antisymm hs.2 (hnonneg s (right_mem_Icc.2 hs0.le)), hnonneg⟩

theorem exists_backward_scalar_left {x : ℝ} (hx : x ∈ Icc (-(13 / 5)) (-(1 / 2))) :
    ∃ β : ℝ → ℝ, β 0 = x ∧ (∀ t, HasDerivAt β (-drift (β t)) t) ∧
      (∀ t, 0 ≤ t → β t ∈ Icc (-4) (π / 2)) ∧
      (x ≠ -(π / 2) → ∃ l, profile l < 0 ∧ Tendsto β atTop (𝓝 l)) := by
  have h₃ := pi_gt_three
  have h₄ := pi_lt_d2
  have h₅ := pi_gt_d2
  have hw : ContDiff ℝ ∞ fun y => -drift y := contDiff_drift.neg
  have hc : HasCompactSupport fun y => -drift y := hasCompactSupport_drift.neg
  rcases lt_trichotomy x (-(π / 2)) with h | h | h
  · have hsub : uIcc x (-4) = Icc (-4) x := uIcc_of_ge (by linarith [hx.1])
    obtain ⟨β, h0, hd, hmem, hlim⟩ := exists_scalar_flow hw hc (x₀ := x) (p := -4)
      (by rw [drift_of_four_le (x := -4) (by norm_num), neg_zero]) fun y hy hne => by
        rw [hsub] at hy
        have hy4 : -4 < y := lt_of_le_of_ne hy.1 (Ne.symm hne)
        have hyn : y < 0 := by linarith [hy.2]
        have habs : |y| = -y := abs_of_neg hyn
        have hpos : 0 < drift y := by
          refine drift_pos_of_lt ?_ ?_
          · rw [habs]
            linarith [hy.2]
          · rw [habs]
            linarith
        exact mul_pos_of_neg_of_neg (neg_neg_of_pos hpos) (by linarith)
    refine ⟨β, h0, hd, fun t ht => ?_, fun _ => ⟨-4, profile_neg_of_lt_neg_pi (by linarith),
      hlim⟩⟩
    have h' := hmem t ht
    rw [hsub] at h'
    exact ⟨h'.1, by linarith [h'.2, hx.2]⟩
  · refine ⟨fun _ => x, rfl, fun t => ?_, fun _ _ => ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      fun hne => absurd h hne⟩
    rw [h, drift_zeros.1, neg_zero]
    exact hasDerivAt_const t _
  · have hsub : uIcc x (π / 2) = Icc x (π / 2) := uIcc_of_le (by linarith [hx.2])
    obtain ⟨β, h0, hd, hmem, hlim⟩ := exists_scalar_flow hw hc (x₀ := x) (p := π / 2)
      (by rw [drift_zeros.2, neg_zero]) fun y hy hne => by
        rw [hsub] at hy
        have hylt : y < π / 2 := lt_of_le_of_ne hy.2 hne
        have hneg : drift y < 0 :=
          drift_neg_of_abs_lt (abs_lt.2 ⟨lt_of_lt_of_le h hy.1, hylt⟩)
        exact mul_pos (neg_pos.2 hneg) (by linarith)
    refine ⟨β, h0, hd, fun t ht => ?_, fun _ => ⟨π / 2,
      profile_neg_of_mem_Ioc (by positivity) (by linarith) (by linarith), hlim⟩⟩
    have h' := hmem t ht
    rw [hsub] at h'
    exact ⟨by linarith [h'.1, hx.1], h'.2⟩

theorem exists_eventually_neg {β : ℝ → ℝ} (hβ : ∀ t, 0 ≤ t → β t ∈ Icc (-4) (π / 2)) {r : ℝ}
    (hr : 0 < r) : ∃ T, 0 ≤ T ∧ profile (β T) - (exp T * r) ^ 2 < 0 := by
  have h₄ := pi_lt_d2
  refine ⟨max 0 (log (7 / r)), le_max_left _ _, ?_⟩
  set T := max 0 (log (7 / r))
  have h₁ : 7 / r ≤ exp T := by
    have h := exp_le_exp.2 (le_max_right 0 (log (7 / r)))
    rwa [exp_log (div_pos (by norm_num) hr)] at h
  have h₂ : 7 ≤ exp T * r := (div_le_iff₀ hr).1 h₁
  have hm := hβ T (le_max_left _ _)
  have h₃ : |profile (β T)| ≤ 6 := abs_profile_le (abs_le.2 ⟨by linarith [hm.1],
    by linarith [hm.2]⟩)
  have h₅ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7) h₂ 2
  have h₆ := le_abs_self (profile (β T))
  linarith

theorem exists_curve_to_left {v : EuclideanSpace ℝ (Fin (a + 1))} (h₀ : v ≠ 0)
    (hv : ‖v‖ < 1 / 4) :
    ∃ u : EuclideanSpace ℝ (Fin (a + 1)), ‖u‖ = 1 ∧ ∃ s : ℝ, 0 ≤ s ∧
      ∃ γ : ℝ → Model a b, γ 0 = leftMap (u, 0) ∧ γ s = leftMap (v, 0) ∧
        ∀ t ∈ Icc 0 s, (|(γ t).1| ≤ 7 / 2 ∧ sqr (γ t) ≤ 4) ∧ HasDerivAt γ (field (γ t)) t := by
  have h₃ := pi_gt_three
  have h₄ := pi_lt_d2
  have hv0 : |v 0| ≤ 1 / 4 := (abs_head_le v).trans hv.le
  set x := leftInv (v 0) with hx
  have hxm := leftInv_mem_small hv0
  obtain ⟨β, h0, hd, hmem, hlim⟩ := exists_backward_scalar_left hxm
  set g : ℝ → ℝ := fun s => profile (β s) - (exp s * ‖tail v‖) ^ 2 with hg
  have hβc : Continuous β := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hgc : Continuous g := (contDiff_profile.continuous.comp hβc).sub
    ((continuous_exp.mul continuous_const).pow 2)
  have hsplit := norm_sq_split v
  have hg0 : 0 < g 0 := by
    have h₁ : profile x = 1 - v 0 ^ 2 := by
      have h₂ := leftCoord_sq x
      rw [leftCoord_leftInv (hv0.trans (by norm_num))] at h₂
      rw [profile_of_abs_le (abs_le.2 ⟨by linarith [hxm.1], by linarith [hxm.2]⟩)]
      linarith
    have h₂ := pow_lt_pow_left₀ hv (norm_nonneg v) two_ne_zero
    change 0 < profile (β 0) - (exp 0 * ‖tail v‖) ^ 2
    rw [h0, h₁, exp_zero, one_mul]
    linarith
  obtain ⟨T, hT, hgT⟩ : ∃ T, 0 ≤ T ∧ g T < 0 := by
    rcases (norm_nonneg (tail v)).eq_or_lt with h | h
    swap
    · exact exists_eventually_neg hmem h
    have hne : x ≠ -(π / 2) := by
      intro hc
      have h₁ : v 0 = 0 := by
        have h₂ := congrArg leftCoord hc
        rw [hx, leftCoord_leftInv (hv0.trans (by norm_num)), leftCoord, neg_add_cancel,
          zero_div, sin_zero, mul_zero] at h₂
        exact h₂
      rw [← h, h₁] at hsplit
      exact h₀ (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by simpa using hsplit)))
    obtain ⟨l, hl, hβl⟩ := hlim hne
    have h₁ : ∀ᶠ t in atTop, profile (β t) < 0 :=
      (contDiff_profile.continuous.continuousAt.tendsto.comp hβl).eventually
        (eventually_lt_nhds hl)
    obtain ⟨T, hT, hT'⟩ := (h₁.and (eventually_ge_atTop 0)).exists
    refine ⟨T, hT', ?_⟩
    change profile (β T) - (exp T * ‖tail v‖) ^ 2 < 0
    rw [← h, mul_zero]
    simpa using hT
  obtain ⟨s, hs, hgs, hnonneg⟩ := exists_first_zero hgc hg0 hT hgT
  have hcore : ∀ t ∈ Icc 0 s, β t ∈ Icc (-π) 0 ∧ (exp t * ‖tail v‖) ^ 2 ≤ 1 := by
    intro t ht
    have h₁ : (exp t * ‖tail v‖) ^ 2 ≤ profile (β t) := sub_nonneg.1 (hnonneg t ht)
    have h₂ := mem_Icc_of_profile_nonneg (hmem t ht.1).2 ((sq_nonneg _).trans h₁)
    exact ⟨h₂, h₁.trans (profile_le_one_of_mem h₂)⟩
  have hnorm : ∀ t : ℝ, ‖exp t • tail v‖ = exp t * ‖tail v‖ := fun t => by
    rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
  have hβs := (hcore s (right_mem_Icc.2 hs)).1
  refine ⟨cons (leftCoord (β s)) (exp s • tail v), ?_, s, hs,
    fun t => (β (s - t), (exp (s - t) • tail v, 0)), ?_, ?_, fun t ht => ?_⟩
  · have h₁ := norm_sq_cons (leftCoord (β s)) (exp s • tail v)
    have h₂ : leftCoord (β s) ^ 2 = 1 - profile (β s) := by
      rw [leftCoord_sq, profile_of_abs_le (abs_le.2 ⟨by linarith [hβs.1], by linarith [hβs.2]⟩)]
      ring
    have h₅ : profile (β s) - (exp s * ‖tail v‖) ^ 2 = 0 := hgs
    rw [h₂, hnorm] at h₁
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by linarith)
  · change (β (s - 0), (exp (s - 0) • tail v, (0 : EuclideanSpace ℝ (Fin b)))) =
      (leftInv (leftCoord (β s)), (exp s • tail v, 0))
    rw [sub_zero, leftInv_leftCoord (by linarith [hβs.1]) (by linarith [hβs.2])]
  · change (β (s - s), (exp (s - s) • tail v, (0 : EuclideanSpace ℝ (Fin b)))) =
      (x, (tail v, 0))
    rw [sub_self, h0, exp_zero, one_smul]
  · have hst : s - t ∈ Icc 0 s := ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
    obtain ⟨hβt, hyt⟩ := hcore _ hst
    have hxt : |β (s - t)| ≤ 7 / 2 := abs_le.2 ⟨by linarith [hβt.1], by linarith [hβt.2]⟩
    have hsq : sqr ((β (s - t), (exp (s - t) • tail v, 0)) : Model a b) ≤ 4 := by
      change ‖exp (s - t) • tail v‖ ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin b))‖ ^ 2 ≤ 4
      rw [norm_zero, hnorm]
      linarith
    refine ⟨⟨hxt, hsq⟩, ?_⟩
    have hsub : HasDerivAt (fun r : ℝ => s - r) (-1) t := (hasDerivAt_id t).const_sub s
    have hβd : HasDerivAt (fun r => β (s - r)) (drift (β (s - t))) t :=
      ((hd (s - t)).comp t hsub).congr_deriv (by ring)
    have hyd : HasDerivAt (fun r => exp (s - r) • tail v) (-(exp (s - t) • tail v)) t := by
      have h := (hsub.exp).smul_const (tail v)
      exact h.congr_deriv (by rw [mul_neg_one, neg_smul])
    have h := hβd.prodMk (hyd.prodMk (hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin b))))
    refine h.congr_deriv ?_
    rw [field_of_core (u := ((β (s - t), (exp (s - t) • tail v, 0)) : Model a b)) hxt hsq,
      drift_eq_speed hxt]
    rfl

theorem exists_forward_scalar_right {x : ℝ} (hx : x ∈ Icc (1 / 2 : ℝ) (13 / 5)) :
    ∃ β : ℝ → ℝ, β 0 = x ∧ (∀ t, HasDerivAt β (drift (β t)) t) ∧
      (∀ t, 0 ≤ t → β t ∈ Icc (-(π / 2)) 4) ∧
      (x ≠ π / 2 → ∃ l, 0 < profile l ∧ Tendsto β atTop (𝓝 l)) := by
  have h₃ := pi_gt_three
  have h₄ := pi_lt_d2
  have h₅ := pi_gt_d2
  obtain ⟨β, h0, hd, hmem, hlim⟩ := exists_backward_scalar_left (x := -x)
    ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩
  have hbeta : ∀ y : ℝ, π / 2 < y → y ≤ 4 → y < 4 → 0 < drift y := by
    intro y h₁ _ h₂
    have h : |y| = y := abs_of_pos (lt_trans (by positivity) h₁)
    exact drift_pos_of_lt (h.symm ▸ h₁) (h.symm ▸ h₂)
  have hw : ContDiff ℝ ∞ drift := contDiff_drift
  have hc : HasCompactSupport drift := hasCompactSupport_drift
  rcases lt_trichotomy x (π / 2) with h | h | h
  · have hsub : uIcc x (-(π / 2)) = Icc (-(π / 2)) x := uIcc_of_ge (by linarith [hx.1])
    obtain ⟨γ, g0, gd, gmem, glim⟩ := exists_scalar_flow hw hc (x₀ := x) (p := -(π / 2))
      drift_zeros.1 fun y hy hne => by
        rw [hsub] at hy
        have hylt : -(π / 2) < y := lt_of_le_of_ne hy.1 (Ne.symm hne)
        have hneg : drift y < 0 := drift_neg_of_abs_lt (abs_lt.2 ⟨hylt, lt_of_le_of_lt hy.2 h⟩)
        exact mul_pos_of_neg_of_neg hneg (by linarith)
    refine ⟨γ, g0, gd, fun t ht => ?_, fun _ => ⟨-(π / 2), ?_, glim⟩⟩
    · have h' := gmem t ht
      rw [hsub] at h'
      exact ⟨h'.1, by linarith [h'.2, hx.2]⟩
    · rw [profile_neg]
      exact neg_pos.2 (profile_neg_of_mem_Ioc (by positivity) (by linarith) (by linarith))
  · refine ⟨fun _ => x, rfl, fun t => ?_, fun _ _ => ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      fun hne => absurd h hne⟩
    rw [h, drift_zeros.2]
    exact hasDerivAt_const t _
  · have hsub : uIcc x 4 = Icc x 4 := uIcc_of_le (by linarith [hx.2])
    have h4 : drift 4 = 0 := drift_of_four_le (by norm_num)
    obtain ⟨γ, g0, gd, gmem, glim⟩ := exists_scalar_flow hw hc (x₀ := x) (p := 4) h4
      fun y hy hne => by
        rw [hsub] at hy
        have hylt : y < 4 := lt_of_le_of_ne hy.2 hne
        exact mul_pos (hbeta y (lt_of_lt_of_le h hy.1) hy.2 hylt) (by linarith)
    refine ⟨γ, g0, gd, fun t ht => ?_, fun _ => ⟨4, ?_, glim⟩⟩
    · have h' := gmem t ht
      rw [hsub] at h'
      exact ⟨by linarith [h'.1, hx.1], h'.2⟩
    · have h₆ := profile_neg_of_lt_neg_pi (x := -4) (by linarith)
      rw [profile_neg] at h₆
      linarith

theorem exists_curve_to_right {v : EuclideanSpace ℝ (Fin (b + 1))} (h₀ : v ≠ 0)
    (hv : ‖v‖ < 1 / 4) :
    ∃ u : EuclideanSpace ℝ (Fin (b + 1)), ‖u‖ = 1 ∧ ∃ s : ℝ, 0 ≤ s ∧
      ∃ γ : ℝ → Model a b, γ 0 = rightMap (0, u) ∧ γ (-s) = rightMap (0, v) ∧
        ∀ t ∈ Icc (-s) 0, (|(γ t).1| ≤ 7 / 2 ∧ sqr (γ t) ≤ 4) ∧ HasDerivAt γ (field (γ t)) t := by
  have h₃ := pi_gt_three
  have h₄ := pi_lt_d2
  have hv0 : |v 0| ≤ 1 / 4 := (abs_head_le v).trans hv.le
  set x := rightInv (v 0) with hx
  have hx' := leftInv_mem_small (u := -v 0) (by rwa [abs_neg])
  have hxm : x ∈ Icc (1 / 2 : ℝ) (13 / 5) := by
    unfold x rightInv
    exact ⟨by linarith [hx'.2], by linarith [hx'.1]⟩
  obtain ⟨β, h0, hd, hmem, hlim⟩ := exists_forward_scalar_right hxm
  set g : ℝ → ℝ := fun s => -profile (β s) - (exp s * ‖tail v‖) ^ 2 with hg
  have hβc : Continuous β := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hgc : Continuous g := (contDiff_profile.continuous.comp hβc).neg.sub
    ((continuous_exp.mul continuous_const).pow 2)
  have hsplit := norm_sq_split v
  have hsq_coord : ∀ y : ℝ, rightCoord y ^ 2 = 1 - sin y := by
    intro y
    rw [rightCoord, neg_sq, leftCoord_sq, sin_neg]
    ring
  have hg0 : 0 < g 0 := by
    have h₁ : profile x = -1 + v 0 ^ 2 := by
      have h₂ := hsq_coord x
      rw [hx, rightCoord_rightInv (hv0.trans (by norm_num)), ← hx] at h₂
      rw [profile_of_abs_le (abs_le.2 ⟨by linarith [hxm.1], by linarith [hxm.2]⟩)]
      linarith
    have h₂ := pow_lt_pow_left₀ hv (norm_nonneg v) two_ne_zero
    change 0 < -profile (β 0) - (exp 0 * ‖tail v‖) ^ 2
    rw [h0, h₁, exp_zero, one_mul]
    linarith
  obtain ⟨T, hT, hgT⟩ : ∃ T, 0 ≤ T ∧ g T < 0 := by
    rcases (norm_nonneg (tail v)).eq_or_lt with h | h
    swap
    · have hm : ∀ t, 0 ≤ t → -β t ∈ Icc (-4) (π / 2) := fun t ht =>
        ⟨neg_le_neg (hmem t ht).2, neg_le.1 (hmem t ht).1⟩
      obtain ⟨T, hT, hT'⟩ := exists_eventually_neg hm h
      rw [profile_neg] at hT'
      exact ⟨T, hT, hT'⟩
    have hne : x ≠ π / 2 := by
      intro hc
      have h₁ : v 0 = 0 := by
        have h₂ := congrArg rightCoord hc
        rw [hx, rightCoord_rightInv (hv0.trans (by norm_num)), rightCoord, leftCoord,
          neg_add_cancel, zero_div, sin_zero, mul_zero, neg_zero] at h₂
        exact h₂
      rw [← h, h₁] at hsplit
      exact h₀ (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by simpa using hsplit)))
    obtain ⟨l, hl, hβl⟩ := hlim hne
    have h₁ : ∀ᶠ t in atTop, 0 < profile (β t) :=
      (contDiff_profile.continuous.continuousAt.tendsto.comp hβl).eventually
        (eventually_gt_nhds hl)
    obtain ⟨T, hT, hT'⟩ := (h₁.and (eventually_ge_atTop 0)).exists
    refine ⟨T, hT', ?_⟩
    change -profile (β T) - (exp T * ‖tail v‖) ^ 2 < 0
    rw [← h, mul_zero]
    simpa using hT
  obtain ⟨s, hs, hgs, hnonneg⟩ := exists_first_zero hgc hg0 hT hgT
  have hcore : ∀ t ∈ Icc 0 s, β t ∈ Icc 0 π ∧ (exp t * ‖tail v‖) ^ 2 ≤ 1 := by
    intro t ht
    have h₁ : (exp t * ‖tail v‖) ^ 2 ≤ -profile (β t) := sub_nonneg.1 (hnonneg t ht)
    rw [← profile_neg] at h₁
    have h₂ := mem_Icc_of_profile_nonneg (x := -β t) (neg_le.1 (hmem t ht.1).1)
      ((sq_nonneg _).trans h₁)
    exact ⟨⟨by linarith [h₂.2], by linarith [h₂.1]⟩, h₁.trans (profile_le_one_of_mem h₂)⟩
  have hnorm : ∀ t : ℝ, ‖exp t • tail v‖ = exp t * ‖tail v‖ := fun t => by
    rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
  have hβs := (hcore s (right_mem_Icc.2 hs)).1
  refine ⟨cons (rightCoord (β s)) (exp s • tail v), ?_, s, hs,
    fun t => (β (s + t), (0, exp (s + t) • tail v)), ?_, ?_, fun t ht => ?_⟩
  · have h₁ := norm_sq_cons (rightCoord (β s)) (exp s • tail v)
    have h₂ : rightCoord (β s) ^ 2 = 1 + profile (β s) := by
      rw [hsq_coord, profile_of_abs_le (abs_le.2 ⟨by linarith [hβs.1], by linarith [hβs.2]⟩)]
      ring
    have h₅ : -profile (β s) - (exp s * ‖tail v‖) ^ 2 = 0 := hgs
    rw [h₂, hnorm] at h₁
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by linarith)
  · change (β (s + 0), ((0 : EuclideanSpace ℝ (Fin a)), exp (s + 0) • tail v)) =
      (rightInv (rightCoord (β s)), (0, exp s • tail v))
    rw [add_zero, rightInv_rightCoord (by linarith [hβs.1]) (by linarith [hβs.2])]
  · change (β (s + -s), ((0 : EuclideanSpace ℝ (Fin a)), exp (s + -s) • tail v)) =
      (x, (0, tail v))
    rw [add_neg_cancel, h0, exp_zero, one_smul]
  · have hst : s + t ∈ Icc 0 s := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨hβt, hyt⟩ := hcore _ hst
    have hxt : |β (s + t)| ≤ 7 / 2 := abs_le.2 ⟨by linarith [hβt.1], by linarith [hβt.2]⟩
    have hsq : sqr ((β (s + t), (0, exp (s + t) • tail v)) : Model a b) ≤ 4 := by
      change ‖(0 : EuclideanSpace ℝ (Fin a))‖ ^ 2 + ‖exp (s + t) • tail v‖ ^ 2 ≤ 4
      rw [norm_zero, hnorm]
      linarith
    refine ⟨⟨hxt, hsq⟩, ?_⟩
    have hadd : HasDerivAt (fun r : ℝ => s + r) 1 t := (hasDerivAt_id t).const_add s
    have hβd : HasDerivAt (fun r => β (s + r)) (drift (β (s + t))) t :=
      ((hd (s + t)).comp t hadd).congr_deriv (mul_one _)
    have hzd : HasDerivAt (fun r => exp (s + r) • tail v) (exp (s + t) • tail v) t := by
      have h := (hadd.exp).smul_const (tail v)
      exact h.congr_deriv (by rw [mul_one])
    have h := hβd.prodMk ((hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin a))).prodMk hzd)
    refine h.congr_deriv ?_
    rw [field_of_core (u := ((β (s + t), (0, exp (s + t) • tail v)) : Model a b)) hxt hsq,
      drift_eq_speed hxt]
    exact Prod.ext rfl (Prod.ext neg_zero.symm rfl)

end Novikov.SmoothCobordism.HandleSlide
