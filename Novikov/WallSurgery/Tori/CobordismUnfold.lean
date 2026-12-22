module

public import Novikov.WallSurgery.Tori.CobordismFoldMap

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

variable {k n : ℕ}

theorem continuous_merPt {Y : Type*} [TopologicalSpace Y] {v : Y → EuclideanSpace ℝ (Fin k)}
    {σ s : Y → ℝ} {t : Set Y} (hv : ContinuousOn v t) (hσ : ContinuousOn σ t)
    (hs : ContinuousOn s t) : ContinuousOn (fun y => merPt (v y) (σ y) (s y)) t := by
  have h1 : ContinuousOn (fun y => 1 - s y / 2) t := continuousOn_const.sub (hs.div_const 2)
  have h2 : ContinuousOn (fun y => Real.pi * σ y / 4) t :=
    (continuousOn_const.mul hσ).div_const 4
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
  induction i using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    exact h1.mul (Real.continuous_sin.comp_continuousOn h2)
  | cast i =>
    simp only [Fin.snoc_castSucc]
    exact (h1.mul (Real.continuous_cos.comp_continuousOn h2)).mul
      (((PiLp.continuous_apply 2 _ i).comp_continuousOn hv))

theorem continuous_discX : Continuous (discX (k := k)) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => PiLp.continuous_apply 2 _ i.castSucc)

theorem continuousOn_merDir :
    ContinuousOn (merDir (k := k)) {w | 0 < ‖discX w‖} :=
  (continuous_discX.norm.continuousOn.inv₀ fun _ h => (ne_of_gt h)).smul
    continuous_discX.continuousOn

theorem continuousOn_merSig :
    ContinuousOn (merSig (k := k)) {w | 0 < ‖discX w‖} :=
  continuousOn_const.mul (Real.continuous_arctan.comp_continuousOn
    ((PiLp.continuous_apply 2 _ _).continuousOn.div continuous_discX.norm.continuousOn
      fun _ h => (ne_of_gt h)))

theorem continuous_merDep : Continuous (merDep (k := k)) :=
  continuous_const.mul (continuous_const.sub continuous_norm)

theorem continuousOn_halfRoot :
    ContinuousOn (fun p : ℝ × ℝ => halfRoot p.1 p.2) {p | 0 ≤ p.2} := by
  refine ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) ?_
  intro p hp
  have h : ContinuousAt (fun z : ℂ => z ^ (1 / 2 : ℂ)) ((p.2 : ℂ) - p.1 * Complex.I) :=
    Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simpa using hp)) (by norm_num)
  have hc : Continuous fun p : ℝ × ℝ => (p.2 : ℂ) - p.1 * Complex.I := by fun_prop
  exact (h.comp (f := fun p : ℝ × ℝ => (p.2 : ℂ) - p.1 * Complex.I)
    hc.continuousAt).continuousWithinAt

theorem continuousOn_halfPt :
    ContinuousOn (halfPt (k := k)) {w | 0 < ‖discX w‖ ∧ ‖w‖ ≤ 1} := by
  have hx : {w : EuclideanSpace ℝ (Fin (k + 1)) | 0 < ‖discX w‖ ∧ ‖w‖ ≤ 1} ⊆
      {w | 0 < ‖discX w‖} := fun w h => h.1
  have hr : ContinuousOn (fun w : EuclideanSpace ℝ (Fin (k + 1)) =>
      halfRoot (merSig w) (merDep w)) {w | 0 < ‖discX w‖ ∧ ‖w‖ ≤ 1} :=
    continuousOn_halfRoot.comp ((continuousOn_merSig.mono hx).prodMk
      continuous_merDep.continuousOn) fun w h => merDep_nonneg h.2
  exact continuous_merPt (continuousOn_merDir.mono hx)
    (Complex.continuous_im.comp_continuousOn hr).neg
    ((continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hr)).inf
      continuousOn_const)

theorem continuousOn_cornerRadius (c : ℝ) {Y : Set (EuclideanSpace ℝ (Fin (k + 1)))} :
    ContinuousOn (cornerRadius (k := k) c) Y := by
  refine Continuous.continuousOn ?_
  refine continuous_if_le continuous_discX.norm continuous_const continuousOn_const ?_ ?_
  · have hs : {w : EuclideanSpace ℝ (Fin (k + 1)) | 1 / 8 ≤ ‖discX w‖} ⊆
        {w | 0 < ‖discX w‖} := fun w (h : 1 / 8 ≤ ‖discX w‖) =>
      lt_of_lt_of_le (by norm_num) h
    refine continuousOn_const.inf (ContinuousOn.sup ?_ (continuous_ramp.comp_continuousOn
      (continuousOn_const.sub (continuousOn_const.mul continuous_discX.norm.continuousOn))))
    exact Real.continuous_sqrt.comp_continuousOn
      (((continuousOn_merSig.mono hs).pow 2).add
        ((continuous_merDep.continuousOn.div_const c).pow 2))
  · intro w (h : ‖discX w‖ = 1 / 8)
    rw [h, ramp_of_one_le (by norm_num : (1 : ℝ) ≤ 2 - 8 * (1 / 8))]
    exact (min_eq_left (le_max_right _ _)).symm

theorem blendPt_of_le {w : EuclideanSpace ℝ (Fin (k + 1))} (h : ‖discX w‖ ≤ 1 / 8) :
    blendPt w = squashPt w := by
  have e : cornerRadius 1 w = 1 := ite_eq_left h
  rw [blendPt, e, ramp_of_one_le (by norm_num : (1 : ℝ) ≤ 10 * 1 - 6), sub_self, zero_smul,
    zero_add, one_smul]

theorem continuous_squashPt : Continuous (squashPt (k := k)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  induction i using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    exact ((PiLp.continuous_apply 2 _ _).sub (Real.continuous_sqrt.comp
      (continuous_const.sub (continuous_discX.norm.pow 2)))).div_const 2
  | cast i =>
    simp only [Fin.snoc_castSucc]
    exact PiLp.continuous_apply 2 _ i.castSucc

theorem continuousOn_blendPt : ContinuousOn (blendPt (k := k)) {w | ‖w‖ ≤ 1} := by
  have e : blendPt (k := k) = fun w => if ‖discX w‖ ≤ 1 / 8 then squashPt w else blendPt w := by
    funext w
    split_ifs with h
    · exact blendPt_of_le h
    · rfl
  rw [e]
  refine ContinuousOn.if (fun w hw => ?_) continuous_squashPt.continuousOn ?_
  · have := frontier_le_subset_eq continuous_discX.norm continuous_const hw.2
    exact (blendPt_of_le this.le).symm
  · have hs : {w : EuclideanSpace ℝ (Fin (k + 1)) | ‖w‖ ≤ 1} ∩
        closure {w | ¬‖discX w‖ ≤ 1 / 8} ⊆ {w | 0 < ‖discX w‖ ∧ ‖w‖ ≤ 1} := by
      rintro w ⟨hw, hc⟩
      have h : (1 : ℝ) / 8 ≤ ‖discX w‖ :=
        closure_minimal (fun z (hz : ¬‖discX z‖ ≤ 1 / 8) => (not_le.1 hz).le)
          (isClosed_le continuous_const continuous_discX.norm) hc
      exact ⟨lt_of_lt_of_le (by norm_num) h, hw⟩
    have ht : ContinuousOn (fun w : EuclideanSpace ℝ (Fin (k + 1)) =>
        ramp (10 * cornerRadius 1 w - 6)) {w | 0 < ‖discX w‖ ∧ ‖w‖ ≤ 1} :=
      continuous_ramp.comp_continuousOn
        ((continuousOn_const.mul (continuousOn_cornerRadius 1)).sub continuousOn_const)
    exact (((continuousOn_const.sub ht).smul continuousOn_halfPt).add
      (ht.smul continuous_squashPt.continuousOn)).mono hs

theorem quarter_max_le {w : EuclideanSpace ℝ (Fin (k + 1))}
    (hx : 0 < ‖discX w‖) (h4 : ‖discX w‖ ≤ 1 / 4) :
    2 ≤ max (merDep w + 1) (4 * |merSig w|) := by
  by_contra h
  rw [not_le, max_lt_iff] at h
  have h1 : merDep w ≤ 1 := by linarith [h.1]
  have h2 : |merSig w| ≤ 1 / 2 := by linarith [h.2]
  have := norm_discX_merPt_gt (norm_merDir hx) (σ := merSig w) (s := merDep w) h2 h1
  rw [merPt_mer hx] at this
  linarith

theorem continuousOn_pushOut : ContinuousOn (pushOut (k := k)) {w | ‖w‖ ≤ 1} := by
  refine ContinuousOn.if (fun w hw => ?_) continuousOn_id ?_
  · have h4 := frontier_le_subset_eq continuous_discX.norm continuous_const hw.2
    have hx : 0 < ‖discX w‖ := by
      rw [show ‖discX w‖ = 1 / 4 from h4]
      norm_num
    exact (merPt_push hx (pushScale_eq_one (quarter_max_le hx h4.le))).symm
  · have hs : {w : EuclideanSpace ℝ (Fin (k + 1)) | ‖w‖ ≤ 1} ∩
        closure {w | ¬‖discX w‖ ≤ 1 / 4} ⊆ {w | 0 < ‖discX w‖ ∧ ‖w‖ ≤ 1} := by
      rintro w ⟨hw, hc⟩
      have h : (1 : ℝ) / 4 ≤ ‖discX w‖ :=
        closure_minimal (fun z (hz : ¬‖discX z‖ ≤ 1 / 4) => (not_le.1 hz).le)
          (isClosed_le continuous_const continuous_discX.norm) hc
      exact ⟨lt_of_lt_of_le (by norm_num) h, hw⟩
    refine ContinuousOn.mono ?_ hs
    have hx : {w : EuclideanSpace ℝ (Fin (k + 1)) | 0 < ‖discX w‖ ∧ ‖w‖ ≤ 1} ⊆
        {w | 0 < ‖discX w‖} := fun w h => h.1
    have hσ := continuousOn_merSig.mono hx
    have hd : ContinuousOn (fun w : EuclideanSpace ℝ (Fin (k + 1)) => merDep w + 1)
        {w | 0 < ‖discX w‖ ∧ ‖w‖ ≤ 1} :=
      (continuous_merDep.add continuous_const).continuousOn
    have hl : ContinuousOn (pushScale (k := k)) {w | 0 < ‖discX w‖ ∧ ‖w‖ ≤ 1} := by
      refine continuousOn_const.sup (continuousOn_const.div
        (hd.sup (continuousOn_const.mul hσ.abs)) fun w hw => ?_)
      have := merDep_nonneg hw.2
      exact (lt_of_lt_of_le (by linarith) (le_max_left _ _)).ne'
    exact continuous_merPt (continuousOn_merDir.mono hx) (hl.mul hσ)
      ((hl.mul hd).sub continuousOn_const)

theorem continuousOn_foldPt : ContinuousOn (foldPt (k := k)) {w | ‖w‖ ≤ 1} := by
  have hpos : ∀ w : EuclideanSpace ℝ (Fin (k + 1)), cornerRadius 1 w ≤ 3 / 5 → 0 < ‖discX w‖ := by
    intro w h
    refine lt_of_not_ge fun h0 => ?_
    rw [cornerRadius, ite_eq_left (h0.trans (by norm_num))] at h
    norm_num at h
  have hcr : Continuous (cornerRadius (k := k) 1) :=
    continuousOn_univ.1 (continuousOn_cornerRadius 1)
  refine ContinuousOn.if (fun w hw => ?_) ?_ ?_
  · have he : cornerRadius 1 w = 3 / 5 := frontier_le_subset_eq hcr continuous_const hw.2
    have hb : blendPt w = halfPt w := by
      rw [blendPt, he, ramp_of_nonpos (by norm_num : (10 : ℝ) * (3 / 5) - 6 ≤ 0), sub_zero,
        one_smul, zero_smul, add_zero]
    rw [hb, pushOut]
    split_ifs with h4
    · rfl
    have hh := norm_halfPt_le hw.1
    have hx : 0 < ‖discX (halfPt w)‖ := lt_trans (by norm_num) (not_le.1 h4)
    exact (merPt_push hx (pushScale_halfPt hw.1 he)).symm
  · refine continuousOn_halfPt.mono ?_
    rintro w ⟨hw, hc⟩
    have h : cornerRadius 1 w ≤ 3 / 5 := (isClosed_le hcr continuous_const).closure_subset hc
    exact ⟨hpos w h, hw⟩
  · exact (continuousOn_pushOut.comp continuousOn_blendPt fun w hw =>
      norm_blendPt_le hw).mono inter_subset_left

theorem continuous_foldSig : Continuous fun p : ℝ × ℝ => foldSig p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  have hr : Continuous fun p : ℝ × ℝ => Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by fun_prop
  rcases eq_or_ne (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) 0 with h | h
  · have h0 : foldSig p.1 p.2 = 0 := by rw [foldSig, h, div_zero]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (fun q => abs_foldSig_le q.1 q.2) ?_
    simpa only [h] using hr.tendsto p
  · exact (Continuous.continuousAt (by fun_prop)).div hr.continuousAt h

theorem abs_foldDep_le (σ β : ℝ) : |foldDep σ β| ≤ 2 * |β| := by
  have e : |foldDep σ β| = foldDep σ |β| := by
    rw [foldDep, foldDep, sq_abs, abs_div, abs_mul, abs_mul, abs_abs, abs_two,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [e]
  exact foldDep_le σ (abs_nonneg _)

theorem continuous_foldDep : Continuous fun p : ℝ × ℝ => foldDep p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  have hr : Continuous fun p : ℝ × ℝ => Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by fun_prop
  rcases eq_or_ne (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) 0 with h | h
  · have h0 : foldDep p.1 p.2 = 0 := by rw [foldDep, h, div_zero]
    have h1 : p.2 = 0 := by
      have := (Real.sqrt_eq_zero (by positivity)).1 h
      nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (fun q => abs_foldDep_le q.1 q.2) ?_
    have hc : Continuous fun q : ℝ × ℝ => 2 * |q.2| := by fun_prop
    simpa only [h1, abs_zero, mul_zero] using hc.tendsto p
  · exact (Continuous.continuousAt (by fun_prop)).div hr.continuousAt h

theorem continuousOn_unfoldPt : ContinuousOn (unfoldPt (k := k)) univ := by
  refine Continuous.continuousOn ?_
  have e : unfoldPt (k := k) =
      fun w => if ‖discX w‖ ≤ 1 / 8 then w else unfoldPt w := by
    funext w
    split_ifs with h
    · have e : cornerRadius 4 w = 1 := ite_eq_left h
      rw [unfoldPt, e, ramp_of_one_le (by norm_num : (1 : ℝ) ≤ 10 * 1 - 6), sub_self,
        zero_smul, zero_add, one_smul]
    · rfl
  rw [e]
  refine continuous_if_le continuous_discX.norm continuous_const continuousOn_id ?_ ?_
  · have hs : {w : EuclideanSpace ℝ (Fin (k + 1)) | 1 / 8 ≤ ‖discX w‖} ⊆
        {w | 0 < ‖discX w‖} := fun w (h : 1 / 8 ≤ ‖discX w‖) =>
      lt_of_lt_of_le (by norm_num) h
    have hσ := continuousOn_merSig.mono hs
    have hβ : ContinuousOn (fun w : EuclideanSpace ℝ (Fin (k + 1)) => merDep w / 4)
        {w | 1 / 8 ≤ ‖discX w‖} := (continuous_merDep.div_const 4).continuousOn
    have ht : ContinuousOn (fun w : EuclideanSpace ℝ (Fin (k + 1)) =>
        ramp (10 * cornerRadius 4 w - 6)) {w | 1 / 8 ≤ ‖discX w‖} :=
      continuous_ramp.comp_continuousOn
        ((continuousOn_const.mul (continuousOn_cornerRadius 4)).sub continuousOn_const)
    exact ((continuousOn_const.sub ht).smul (continuous_merPt (continuousOn_merDir.mono hs)
      (continuous_foldSig.comp_continuousOn (hσ.prodMk hβ))
      (continuous_foldDep.comp_continuousOn (hσ.prodMk hβ)))).add (ht.smul continuousOn_id)
  · intro w (h : ‖discX w‖ = 1 / 8)
    have e : cornerRadius 4 w = 1 := ite_eq_left h.le
    rw [unfoldPt, e, ramp_of_one_le (by norm_num : (1 : ℝ) ≤ 10 * 1 - 6), sub_self,
      zero_smul, zero_add, one_smul]

theorem continuous_downPt : Continuous (downPt (k := k)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  induction i using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    exact (PiLp.continuous_apply 2 _ _).abs.neg
  | cast i =>
    simp only [Fin.snoc_castSucc]
    exact PiLp.continuous_apply 2 _ i.castSucc

theorem norm_downPt (w : EuclideanSpace ℝ (Fin (k + 1))) : ‖downPt w‖ = ‖w‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  have h : discX (downPt w) = discX w := by
    ext i
    simp [downPt, discX]
  rw [norm_sq_discX, norm_sq_discX w, h]
  simp [downPt, sq_abs]

theorem norm_unfoldPt_le {w : EuclideanSpace ℝ (Fin (k + 1))} (hw : ‖w‖ ≤ 1) :
    ‖unfoldPt w‖ ≤ 1 := by
  obtain ⟨h₀, h₁⟩ := ramp_mem (10 * cornerRadius 4 w - 6)
  have hβ : 0 ≤ merDep w / 4 := div_nonneg (merDep_nonneg hw) zero_le_four
  have hβ1 : merDep w / 4 ≤ 1 / 2 := by
    have := norm_nonneg w
    rw [merDep]
    linarith
  have hm : ‖merPt (merDir w) (foldSig (merSig w) (merDep w / 4))
      (foldDep (merSig w) (merDep w / 4))‖ ≤ 1 :=
    norm_merPt_le (norm_merDir_le w) _ (foldDep_nonneg _ hβ)
      ((foldDep_le _ hβ).trans (by linarith))
  have h := (convex_closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    (mem_closedBall_zero_iff.2 hm) (mem_closedBall_zero_iff.2 hw) (sub_nonneg.2 h₁) h₀
    (sub_add_cancel _ _)
  exact mem_closedBall_zero_iff.1 h

theorem unfoldPt_merPt {v : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ = 1) {σ s : ℝ}
    (hσ : |σ| ≤ 1 / 2) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    unfoldPt (merPt v σ s) = merPt v (foldSig σ (s / 4)) (foldDep σ (s / 4)) := by
  have h := sqrt_fold_le hσ hs hs1
  have hσ' : |σ| < 2 := lt_of_le_of_lt hσ (by norm_num)
  have hs' : s < 2 := lt_of_le_of_lt hs1 (by norm_num)
  rw [unfoldPt, cornerRadius_merPt hv hσ hs1 (h.trans (by norm_num)),
    ramp_of_nonpos (by linarith), sub_zero, one_smul, zero_smul, add_zero,
    merDir_merPt hv hσ' hs', merSig_merPt hv hσ' hs', merDep_merPt hv _ hs'.le]

theorem downPt_merPt {v : EuclideanSpace ℝ (Fin k)} {σ s : ℝ} (hσ : |σ| ≤ 2) (hs : s ≤ 2) :
    downPt (merPt v σ s) = merPt v (-|σ|) s := by
  have h0 : (0 : ℝ) ≤ 1 - s / 2 := by linarith
  have hp := Real.pi_pos
  refine disc_ext ?_ ?_
  · have h : discX (downPt (merPt v σ s)) = discX (merPt v σ s) := by
      ext i
      simp [downPt, discX]
    have e : Real.pi * -|σ| / 4 = -|Real.pi * σ / 4| := by
      rw [abs_div, abs_mul, abs_of_pos hp, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      ring
    rw [h, discX_merPt, discX_merPt, e, Real.cos_neg, Real.cos_abs]
  · have hang : |Real.pi * σ / 4| ≤ Real.pi := by
      rw [abs_div, abs_mul, abs_of_pos hp, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      nlinarith [abs_nonneg σ]
    have e : |Real.sin (Real.pi * σ / 4)| = Real.sin (Real.pi * |σ| / 4) := by
      rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi hang, abs_div, abs_mul, abs_of_pos hp,
        abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have e' : downPt (merPt v σ s) (Fin.last k) = -|merPt v σ s (Fin.last k)| := by
      simp [downPt]
    rw [e', merPt_last, merPt_last, abs_mul, abs_of_nonneg h0, e,
      show Real.pi * -|σ| / 4 = -(Real.pi * |σ| / 4) by ring, Real.sin_neg]
    ring

theorem foldSig_neg (σ β : ℝ) : foldSig (-σ) β = foldSig σ β := by
  rw [foldSig, foldSig, neg_sq]

theorem foldDep_neg (σ β : ℝ) : foldDep (-σ) β = foldDep σ β := by
  rw [foldDep, foldDep, neg_sq, abs_neg]

theorem unfoldPt_downPt_merPt {v : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ = 1) {σ s : ℝ}
    (hσ : |σ| ≤ 1 / 2) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    unfoldPt (downPt (merPt v σ s)) =
      merPt v (foldSig σ (s / 4)) (foldDep σ (s / 4)) := by
  have h : |(-|σ|)| ≤ 1 / 2 := by rwa [abs_neg, abs_abs]
  rw [downPt_merPt (hσ.trans (by norm_num)) (hs1.trans (by norm_num)),
    unfoldPt_merPt hv h hs hs1, foldSig_neg, foldDep_neg]
  congr 1
  · rw [foldSig, foldSig, sq_abs]
  · rw [foldDep, foldDep, sq_abs, abs_abs]

end Novikov.WallSurgery.Tori
