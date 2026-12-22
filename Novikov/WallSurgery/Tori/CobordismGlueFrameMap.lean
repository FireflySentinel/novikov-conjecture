module

public import Novikov.WallSurgery.Tori.CobordismGlueFrameJet

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Real
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)
open _root_.Novikov.WallSurgery.Normal (appendStab)
open _root_.Novikov.WallSurgery.Odd (lastReflection)

variable {k n : ℕ}

def blendTime (w : EuclideanSpace ℝ (Fin (k + 1))) : ℝ :=
  if ‖discX w‖ ≤ 1 / 4 then 1 else
    max (ramp (((halfRoot (merSig w) (merDep w)).re - 1 / 8) * 20))
      (ramp (((halfRoot (merSig w) (merDep w)).im - 1 / 2) * 20))

theorem blendTime_mem (w : EuclideanSpace ℝ (Fin (k + 1))) :
    0 ≤ blendTime w ∧ blendTime w ≤ 1 := by
  unfold blendTime
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨(ramp_mem _).1.trans (le_max_left _ _), max_le (ramp_mem _).2 (ramp_mem _).2⟩

theorem lt_of_ramp_max {a b : ℝ} (h : max (ramp ((a - 1 / 8) * 20)) (ramp ((b - 1 / 2) * 20)) < 1) :
    a < 7 / 40 ∧ b < 11 / 20 := by
  obtain ⟨h₁, h₂⟩ := max_lt_iff.1 h
  constructor
  · refine not_le.1 fun c => h₁.ne (ramp_of_one_le ?_)
    linarith
  · refine not_le.1 fun c => h₂.ne (ramp_of_one_le ?_)
    linarith

theorem half_le_norm_discX {w : EuclideanSpace ℝ (Fin (k + 1))} (hw : ‖w‖ ≤ 1)
    (hx : 0 < ‖discX w‖) (hu : (halfRoot (merSig w) (merDep w)).re < 7 / 40)
    (hv : (halfRoot (merSig w) (merDep w)).im < 11 / 20) : 1 / 2 ≤ ‖discX w‖ := by
  set σ := merSig w with hσ
  set s := merDep w with hs
  have hs0 : 0 ≤ s := mul_nonneg zero_le_two (sub_nonneg.2 hw)
  obtain ⟨hu0, hv0⟩ := halfRoot_re_nonneg_and_im (σ := σ) hs0
  set u := (halfRoot σ s).re
  set vv := (halfRoot σ s).im
  have hn : u ^ 2 + vv ^ 2 = σ ^ 2 + s ^ 2 := normSq_halfRoot σ s
  have hmul := (halfRoot_re_sq_sub σ s).2
  change 2 * u * vv = √(σ ^ 2 + s ^ 2) * s at hmul
  have hr2 : √(σ ^ 2 + s ^ 2) ^ 2 = σ ^ 2 + s ^ 2 :=
    sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  set r := √(σ ^ 2 + s ^ 2) with hr
  have hr0 : 0 ≤ r := sqrt_nonneg _
  have hsum : σ ^ 2 + s ^ 2 ≤ 1 / 3 := by
    rw [← hn]
    nlinarith
  have hσ1 : |σ| ≤ 29 / 50 := by
    refine (pow_le_pow_iff_left₀ (abs_nonneg _) (by norm_num) two_ne_zero).1 ?_
    rw [sq_abs]
    nlinarith [sq_nonneg s]
  have hs1 : s ≤ 7 / 20 := by
    rcases hr0.eq_or_lt with h | h
    · rw [← h, zero_pow two_ne_zero] at hr2
      nlinarith [sq_nonneg σ]
    have hvr : vv ≤ r := by
      refine (pow_le_pow_iff_left₀ hv0 hr0 two_ne_zero).1 ?_
      rw [hr2, ← hn]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have h1 : r * s ≤ r * (7 / 20) := by
      rw [← hmul]
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hu.le zero_le_two) hvr hv0 (by norm_num)
      linarith
    exact le_of_mul_le_mul_left h1 h
  have hp := pi_pos
  have hσ2 : |σ| < 2 := lt_of_le_of_lt hσ1 (by norm_num)
  have hs2 : s < 2 := by linarith
  have e : ‖discX w‖ = (1 - s / 2) * cos (π * σ / 4) := by
    conv_lhs => rw [← merPt_mer hx]
    exact norm_discX_merPt (norm_merDir hx) hσ2 hs2
  have ha : |π * σ / 4| ≤ 23 / 50 := by
    rw [abs_div, abs_mul, abs_of_pos hp, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h := mul_le_mul pi_lt_d2.le hσ1 (abs_nonneg _) (by norm_num)
    linarith
  have hc : 89 / 100 ≤ cos (π * σ / 4) := by
    have h := one_sub_sq_div_two_le_cos (x := π * σ / 4)
    have h' : (π * σ / 4) ^ 2 ≤ (23 / 50) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    linarith
  rw [e]
  have h := mul_le_mul (show 33 / 40 ≤ 1 - s / 2 by linarith) hc (by norm_num) (by linarith)
  linarith

theorem blendTime_lt {w : EuclideanSpace ℝ (Fin (k + 1))} (h : blendTime w < 1) :
    1 / 4 < ‖discX w‖ ∧ (halfRoot (merSig w) (merDep w)).re < 7 / 40 ∧
      (halfRoot (merSig w) (merDep w)).im < 11 / 20 := by
  unfold blendTime at h
  split_ifs at h with hx
  · exact absurd h (lt_irrefl _)
  exact ⟨not_le.1 hx, lt_of_ramp_max h⟩

theorem blendTime_eq_one {w : EuclideanSpace ℝ (Fin (k + 1))} (hw : ‖w‖ ≤ 1)
    (h : ‖discX w‖ < 1 / 2) : blendTime w = 1 := by
  refine (blendTime_mem w).2.eq_of_not_lt fun c => ?_
  obtain ⟨h₁, h₂, h₃⟩ := blendTime_lt c
  exact h.not_ge (half_le_norm_discX hw (lt_trans (by norm_num) h₁) h₂ h₃)

theorem continuousOn_blendTime :
    ContinuousOn (blendTime (k := k)) {w | ‖w‖ ≤ 1} := by
  refine ContinuousOn.if (fun w hw => ?_) continuousOn_const ?_
  · have h : ‖discX w‖ = 1 / 4 := frontier_le_subset_eq continuous_discX.norm continuous_const hw.2
    have hw1 : ‖w‖ ≤ 1 := hw.1
    have h1 := blendTime_eq_one hw1 (show ‖discX w‖ < 1 / 2 by rw [h]; norm_num)
    refine (le_antisymm (max_le (ramp_mem _).2 (ramp_mem _).2) ?_).symm
    refine not_lt.1 fun c => ?_
    obtain ⟨h₂, h₃⟩ := lt_of_ramp_max c
    have h4 := half_le_norm_discX hw1 (by rw [h]; norm_num) h₂ h₃
    rw [h] at h4
    norm_num at h4
  · have hs : {w : EuclideanSpace ℝ (Fin (k + 1)) | ‖w‖ ≤ 1} ∩
        closure {w | ¬‖discX w‖ ≤ 1 / 4} ⊆ {w | 0 < ‖discX w‖ ∧ ‖w‖ ≤ 1} := by
      rintro w ⟨hw, hc⟩
      have h : (1 : ℝ) / 4 ≤ ‖discX w‖ :=
        closure_minimal (fun z (hz : ¬‖discX z‖ ≤ 1 / 4) => (not_le.1 hz).le)
          (isClosed_le continuous_const continuous_discX.norm) hc
      exact ⟨lt_of_lt_of_le (by norm_num) h, hw⟩
    refine ContinuousOn.mono ?_ hs
    have hr : ContinuousOn (fun w : EuclideanSpace ℝ (Fin (k + 1)) =>
        halfRoot (merSig w) (merDep w)) {w | 0 < ‖discX w‖ ∧ ‖w‖ ≤ 1} :=
      continuousOn_halfRoot.comp ((continuousOn_merSig.mono fun w h => h.1).prodMk
        continuous_merDep.continuousOn) fun w h => merDep_nonneg h.2
    exact (continuous_ramp.comp_continuousOn
      (((Complex.continuous_re.comp_continuousOn hr).sub continuousOn_const).mul
        continuousOn_const)).sup (continuous_ramp.comp_continuousOn
      (((Complex.continuous_im.comp_continuousOn hr).sub continuousOn_const).mul
        continuousOn_const))

def IsDiscCorner (w : EuclideanSpace ℝ (Fin (k + 1))) : Prop := ‖w‖ = 1 ∧ w (Fin.last k) = 0

theorem mem_halfDom {w : EuclideanSpace ℝ (Fin (k + 1))} (hw : ‖w‖ ≤ 1) (hc : ¬IsDiscCorner w)
    (hx : 0 < ‖discX w‖) : w ∈ halfDom k := by
  refine ⟨hx, ?_⟩
  rcases (mul_nonneg zero_le_two (sub_nonneg.2 hw) : 0 ≤ merDep w).eq_or_lt with h | h
  swap
  · exact Or.inl h
  refine Or.inr fun hσ => hc ⟨?_, ?_⟩
  · have h' : 2 * (1 - ‖w‖) = 0 := h.symm
    linarith
  · have hp : (4 : ℝ) / π ≠ 0 := div_ne_zero four_ne_zero pi_ne_zero
    have h1 := (mul_eq_zero.1 hσ).resolve_left hp
    rw [arctan_eq_zero_iff, div_eq_zero_iff] at h1
    exact h1.resolve_right hx.ne'

def frameE (w : EuclideanSpace ℝ (Fin (k + 1))) :
    EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
  (1 - blendTime w) • fderiv ℝ halfAmb w + blendTime w • rotE w

theorem continuousOn_frameE :
    ContinuousOn (frameE (k := k)) {w | ‖w‖ ≤ 1 ∧ ¬IsDiscCorner w} := by
  intro w₀ hw₀
  have hrot : ContinuousAt (rotE (k := k)) w₀ :=
    continuousOn_rotE.continuousAt univ_mem
  by_cases h : ‖discX w₀‖ < 1 / 2
  · refine hrot.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
    · have h₁ : ∀ᶠ w in 𝓝[{w | ‖w‖ ≤ 1 ∧ ¬IsDiscCorner w}] w₀, ‖discX w‖ < 1 / 2 :=
        nhdsWithin_le_nhds (continuous_discX.norm.continuousAt.eventually_lt_const h)
      filter_upwards [h₁, self_mem_nhdsWithin] with w a b
      rw [frameE, blendTime_eq_one b.1 a, sub_self]
      module
    · rw [frameE, blendTime_eq_one hw₀.1 h, sub_self]
      module
  have hx : 0 < ‖discX w₀‖ := lt_of_lt_of_le (by norm_num) (not_lt.1 h)
  have hd := mem_halfDom hw₀.1 hw₀.2 hx
  have hJ : ContinuousAt (fun w => fderiv ℝ (halfAmb (k := k)) w) w₀ := by
    have hs : ContDiffOn ℝ ∞ (halfAmb (k := k)) (halfDom k) := fun w hw =>
      (contDiffAt_halfAmb hw).contDiffWithinAt
    exact (hs.continuousOn_fderiv_of_isOpen isOpen_halfDom (mod_cast le_top)).continuousAt
      (isOpen_halfDom.mem_nhds hd)
  have ht : ContinuousWithinAt (blendTime (k := k)) {w | ‖w‖ ≤ 1 ∧ ¬IsDiscCorner w} w₀ :=
    (continuousOn_blendTime w₀ hw₀.1).mono fun w hw => hw.1
  exact ((continuousWithinAt_const.sub ht).smul hJ.continuousWithinAt).add
    (ht.smul hrot.continuousWithinAt)

theorem norm_initCoords_le (w : EuclideanSpace ℝ (Fin (k + 1))) : ‖initCoords w‖ ≤ ‖w‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_sq_eq_init_add_last w]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem injective_blendTime {w : EuclideanSpace ℝ (Fin (k + 1))} (hw : ‖w‖ ≤ 1)
    (hc : ¬IsDiscCorner w) {t : ℝ} (ht : blendTime w ≤ t) (ht1 : t ≤ 1) :
    Injective ((1 - t) • fderiv ℝ halfAmb w + t • rotE w) := by
  have hx : ‖initCoords w‖ ≤ 1 := (norm_initCoords_le w).trans hw
  rcases ht1.eq_or_lt with h | h
  · have e : (1 - t) • fderiv ℝ halfAmb w + t • rotE w = rotE w := by
      rw [h, sub_self]
      module
    rw [e]
    exact injective_rotE hx
  obtain ⟨a, b, c⟩ := blendTime_lt (lt_of_le_of_lt ht h)
  have hp : 0 < ‖discX w‖ := lt_trans (by norm_num) a
  exact injective_blend hw hp (mem_halfDom hw hc hp).2 b c
    ⟨(blendTime_mem w).1.trans ht, ht1⟩

theorem det_frameE_pos {w : EuclideanSpace ℝ (Fin (k + 1))} (hw : ‖w‖ ≤ 1)
    (hc : ¬IsDiscCorner w) : 0 < (frameE w).det := by
  obtain ⟨-, h₁⟩ := blendTime_mem w
  set t₀ := blendTime w with ht₀
  set f : ℝ → EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
    fun τ => (1 - (t₀ + τ * (1 - t₀))) • fderiv ℝ halfAmb w + (t₀ + τ * (1 - t₀)) • rotE w
    with hf
  have e₀ : f 0 = frameE w := by
    rw [hf]
    dsimp only
    rw [zero_mul, add_zero, frameE, ← ht₀]
  have e₁ : f 1 = rotE w := by
    rw [hf]
    dsimp only
    rw [one_mul, add_sub_cancel, sub_self]
    module
  have hx : ‖initCoords w‖ ≤ 1 := (norm_initCoords_le w).trans hw
  rw [← e₀]
  refine det_pos_of_path (by fun_prop) (fun τ hτ => ?_) (e₁ ▸ det_rotE_pos hx)
  have htl : t₀ ≤ t₀ + τ * (1 - t₀) :=
    le_add_of_nonneg_right (mul_nonneg hτ.1 (sub_nonneg.2 h₁))
  have htu : t₀ + τ * (1 - t₀) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hτ.2 (sub_nonneg.2 h₁)
    linarith
  exact injective_blendTime hw hc (ht₀ ▸ htl) htu

def frameH (t : ℝ) (w : EuclideanSpace ℝ (Fin (k + 1))) :
    EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
  if t ≤ 1 / 2 then rotE ((2 * t) • w) else (2 - 2 * t) • rotE w + (2 * t - 1) • frameE w

theorem frameH_zero (w : EuclideanSpace ℝ (Fin (k + 1))) :
    frameH 0 w = ContinuousLinearMap.id ℝ _ := by
  rw [frameH, ite_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_zero, zero_smul, rotE_zero]

theorem frameH_one (w : EuclideanSpace ℝ (Fin (k + 1))) : frameH 1 w = frameE w := by
  rw [frameH, ite_eq_right (by norm_num : ¬(1 : ℝ) ≤ 1 / 2)]
  module

theorem continuousOn_frameH :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin (k + 1)) => frameH p.1 p.2)
      {p | ‖p.2‖ ≤ 1 ∧ ¬IsDiscCorner p.2} := by
  have hrot : Continuous (rotE (k := k)) := continuousOn_univ.1 continuousOn_rotE
  refine ContinuousOn.if (fun p hp => ?_) ?_ ?_
  · have h : p.1 = 1 / 2 := frontier_le_subset_eq continuous_fst continuous_const hp.2
    rw [h, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul,
      show (2 : ℝ) - 1 = 1 by norm_num, sub_self]
    module
  · exact (hrot.comp ((continuous_const.mul continuous_fst).smul continuous_snd)).continuousOn
  · refine ContinuousOn.mono ?_ (inter_subset_left
      (t := closure {p : ℝ × EuclideanSpace ℝ (Fin (k + 1)) | ¬p.1 ≤ 1 / 2}))
    have hE : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin (k + 1)) => frameE p.2)
        {p | ‖p.2‖ ≤ 1 ∧ ¬IsDiscCorner p.2} :=
      continuousOn_frameE.comp continuous_snd.continuousOn fun p hp => hp
    exact ((continuous_const.sub (continuous_const.mul continuous_fst)).continuousOn.smul
      (hrot.comp continuous_snd).continuousOn).add
        (((continuous_const.mul continuous_fst).sub continuous_const).continuousOn.smul hE)

theorem det_frameH_ne_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {w : EuclideanSpace ℝ (Fin (k + 1))} (hw : ‖w‖ ≤ 1) (hc : ¬IsDiscCorner w) :
    (frameH t w).det ≠ 0 := by
  unfold frameH
  split_ifs with h
  · refine (det_rotE_pos ((norm_initCoords_le _).trans ?_)).ne'
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg zero_le_two ht.1)]
    exact (mul_le_mul (by linarith) hw (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  obtain ⟨h₀, h₁⟩ := blendTime_mem w
  have h2 : 0 ≤ 2 * t - 1 := by linarith [not_le.1 h]
  have h3 : 2 * t - 1 ≤ 1 := by linarith [ht.2]
  have e : (2 - 2 * t) • rotE w + (2 * t - 1) • frameE w =
      (1 - (1 - (2 * t - 1) * (1 - blendTime w))) • fderiv ℝ halfAmb w +
        (1 - (2 * t - 1) * (1 - blendTime w)) • rotE w := by
    rw [frameE]
    module
  have htl : blendTime w ≤ 1 - (2 * t - 1) * (1 - blendTime w) := by
    have := mul_le_mul_of_nonneg_right h3 (sub_nonneg.2 h₁)
    linarith
  have htu : 1 - (2 * t - 1) * (1 - blendTime w) ≤ 1 :=
    sub_le_self _ (mul_nonneg h2 (sub_nonneg.2 h₁))
  rw [e]
  exact (LinearEquiv.ofInjectiveEndo _
    (injective_blendTime hw hc htl htu)).isUnit_det'.ne_zero

theorem lastReflection_frameE {w : EuclideanSpace ℝ (Fin (k + 1))} (hw : ‖w‖ = 1)
    (hl : 0 < w (Fin.last k)) (ξ : EuclideanSpace ℝ (Fin (k + 1))) :
    lastReflection k (frameE w ξ) = frameE w (radialReflect w ξ) := by
  change lastReflection k ((1 - blendTime w) • fderiv ℝ halfAmb w ξ + blendTime w • rotE w ξ) =
    (1 - blendTime w) • fderiv ℝ halfAmb w (radialReflect w ξ) +
      blendTime w • rotE w (radialReflect w ξ)
  rw [map_add, map_smul, map_smul, lastReflection_rotE hw hl.le]
  congr 1
  rcases (blendTime_mem w).2.eq_or_lt with h | h
  · rw [h, sub_self, zero_smul, zero_smul]
  obtain ⟨a, -, -⟩ := blendTime_lt h
  have hp : 0 < ‖discX w‖ := lt_trans (by norm_num) a
  have hc : ¬IsDiscCorner w := fun c => hl.ne' c.2
  have hσ : 0 < merSig w :=
    mul_pos (div_pos four_pos pi_pos) (arctan_pos.2 (div_pos hl hp))
  rw [lastReflection_fderiv_halfAmb hw (mem_halfDom hw.le hc hp) hσ]

variable (n) in
def liftDisc (A : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1))) :
    (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ) :=
  let e := PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (k + 1) => ℝ
  (appendStab (k + 1) n).toContinuousLinearMap.comp
    (((e.toContinuousLinearMap.comp (A.comp e.symm.toContinuousLinearMap)).prodMap
      (ContinuousLinearMap.id ℝ (Fin n → ℝ))).comp
        (appendStab (k + 1) n).symm.toContinuousLinearMap)

theorem liftDisc_appendStab (A : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ]
    EuclideanSpace ℝ (Fin (k + 1))) (a : Fin (k + 1) → ℝ) (b : Fin n → ℝ) :
    liftDisc n A (appendStab (k + 1) n (a, b)) =
      appendStab (k + 1) n (WithLp.ofLp (A (WithLp.toLp 2 a)), b) := by
  change appendStab (k + 1) n (_, ((appendStab (k + 1) n).symm
    (appendStab (k + 1) n (a, b))).2) = _
  rw [(appendStab (k + 1) n).symm_apply_apply]
  change appendStab (k + 1) n (WithLp.ofLp (A (WithLp.toLp 2
    ((appendStab (k + 1) n).symm (appendStab (k + 1) n (a, b))).1)), b) = _
  rw [(appendStab (k + 1) n).symm_apply_apply]

theorem det_liftDisc (A : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1))) :
    (liftDisc n A).det = A.det := by
  set e := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (k + 1) => ℝ).toLinearEquiv with he
  have h₁ : (liftDisc n A).toLinearMap =
      (appendStab (k + 1) n).toLinearEquiv.toLinearMap ∘ₗ
        (((e.toLinearMap ∘ₗ A.toLinearMap ∘ₗ e.symm.toLinearMap).prodMap LinearMap.id) ∘ₗ
          (appendStab (k + 1) n).toLinearEquiv.symm.toLinearMap) := rfl
  change LinearMap.det (liftDisc n A).toLinearMap = LinearMap.det A.toLinearMap
  rw [h₁, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, mul_one]
  exact LinearMap.det_conj A.toLinearMap e

theorem continuous_liftDisc :
    Continuous (liftDisc (k := k) n) := by
  refine continuous_clm_apply.2 fun v => ?_
  change Continuous fun A : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) =>
    appendStab (k + 1) n (WithLp.ofLp (A (WithLp.toLp 2 ((appendStab (k + 1) n).symm v).1)),
      ((appendStab (k + 1) n).symm v).2)
  exact (appendStab (k + 1) n).continuous.comp
    (((PiLp.continuous_ofLp 2 _).comp (continuous_id.clm_apply continuous_const)).prodMk
      continuous_const)

end Novikov.WallSurgery.Tori
