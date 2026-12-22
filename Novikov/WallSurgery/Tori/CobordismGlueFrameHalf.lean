module

public import Novikov.WallSurgery.Tori.CobordismGlueFrameRotation

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Real
open scoped Manifold ContDiff ComplexConjugate

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.WallSurgery.Odd (lastReflection)

variable {k : ℕ}

def halfAmb (w : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin (k + 1)) :=
  merPt (merDir w) (-(halfRoot (merSig w) (merDep w)).im)
    (4 * (halfRoot (merSig w) (merDep w)).re)

def halfDom (k : ℕ) : Set (EuclideanSpace ℝ (Fin (k + 1))) :=
  {w | 0 < ‖discX w‖ ∧ (0 < merDep w ∨ merSig w ≠ 0)}

theorem isOpen_halfDom : IsOpen (halfDom k) := by
  have h1 : IsOpen {w : EuclideanSpace ℝ (Fin (k + 1)) | 0 < ‖discX w‖} :=
    isOpen_lt continuous_const continuous_discX.norm
  have h2 := (continuousOn_merSig (k := k)).isOpen_inter_preimage h1 isOpen_ne
    (t := {x : ℝ | x ≠ 0})
  have h3 : IsOpen {w : EuclideanSpace ℝ (Fin (k + 1)) | 0 < merDep w} :=
    isOpen_lt continuous_const continuous_merDep
  have e : halfDom k = ({w | 0 < ‖discX w‖} ∩ {w | 0 < merDep w}) ∪
      ({w | 0 < ‖discX w‖} ∩ merSig ⁻¹' {x : ℝ | x ≠ 0}) := by
    rw [← inter_union_distrib_left]
    rfl
  rw [e]
  exact (h1.inter h3).union h2

theorem ne_zero_of_discX_pos {w : EuclideanSpace ℝ (Fin (k + 1))} (h : 0 < ‖discX w‖) :
    w ≠ 0 := by
  rintro rfl
  have e : discX (0 : EuclideanSpace ℝ (Fin (k + 1))) = 0 := map_zero initCoords
  rw [e, norm_zero] at h
  exact lt_irrefl _ h

theorem contDiffAt_halfAmb {w : EuclideanSpace ℝ (Fin (k + 1))} (h : w ∈ halfDom k) :
    ContDiffAt ℝ ∞ halfAmb w := by
  have hσ := contDiffAt_merSig h.1
  have hs : ContDiffAt ℝ ∞ (merDep (k := k)) w :=
    contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_id.norm ℝ (ne_zero_of_discX_pos h.1)))
  have hr := contDiffAt_halfRoot hσ hs h.2
  exact contDiffAt_merPt (contDiffAt_merDir h.1)
    ((Complex.imCLM.contDiff.contDiffAt.comp w hr).neg)
    (contDiffAt_const.mul (Complex.reCLM.contDiff.contDiffAt.comp w hr))

theorem halfRoot_re_pos {σ : ℝ} (hσ : 0 < σ) (s : ℝ) : 0 < (halfRoot σ s).re := by
  have hne : ∀ t, (halfRoot σ t).re ≠ 0 := by
    intro t h
    have h1 := (halfRoot_re_sq_sub σ t).1
    rw [h] at h1
    have h2 : 0 < √(σ ^ 2 + t ^ 2) * σ :=
      mul_pos (sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos hσ 2) (sq_nonneg _))) hσ
    nlinarith [sq_nonneg (halfRoot σ t).im]
  have hc : Continuous fun t => (halfRoot σ t).re := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    have h := contDiffAt_halfRoot (Y := ℝ) (σ := fun _ => σ) (s := fun t => t) (y := t)
      contDiffAt_const contDiffAt_id (Or.inr hσ.ne')
    exact Complex.continuous_re.continuousAt.comp h.continuousAt
  have h0 : 0 < (halfRoot σ 0).re :=
    lt_of_le_of_ne (halfRoot_re_nonneg_and_im (σ := σ) le_rfl).1 (hne 0).symm
  by_contra h
  have h' : (halfRoot σ s).re < 0 := lt_of_le_of_ne (not_lt.1 h) (hne s)
  obtain ⟨t, -, e⟩ := intermediate_value_uIcc (a := s) (b := 0) hc.continuousOn
    (show (0 : ℝ) ∈ uIcc (halfRoot σ s).re (halfRoot σ 0).re from
      mem_uIcc.2 (Or.inl ⟨h'.le, h0.le⟩))
  exact hne t e

theorem halfRoot_neg {σ : ℝ} (hσ : 0 < σ) (s : ℝ) : halfRoot σ (-s) = conj (halfRoot σ s) := by
  have h : halfRoot σ (-s) ^ 2 = conj (halfRoot σ s) ^ 2 := by
    rw [← map_pow, halfRoot_sq, halfRoot_sq, neg_sq, map_mul, Complex.conj_ofReal, map_add,
      map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with e | e
  · exact e
  have h1 := congrArg Complex.re e
  rw [Complex.neg_re, Complex.conj_re] at h1
  have h2 := halfRoot_re_pos hσ (-s)
  have h3 := halfRoot_re_pos hσ s
  linarith

def radialFlip (w : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin (k + 1)) :=
  (2 * ‖w‖⁻¹ - 1) • w

theorem halfAmb_radialFlip {w : EuclideanSpace ℝ (Fin (k + 1))} (hw0 : w ≠ 0) (hw : ‖w‖ < 2)
    (hσ : 0 < merSig w) : halfAmb (radialFlip w) = lastReflection k (halfAmb w) := by
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  set c := 2 * ‖w‖⁻¹ - 1 with hc
  have hc0 : 0 < c := by
    rw [hc, sub_pos, ← div_eq_mul_inv, one_lt_div hn]
    exact hw
  have hx : discX (radialFlip w) = c • discX w := map_smul (initCoords (k := k)) c w
  have hd : merDir (radialFlip w) = merDir w := by
    rw [merDir, merDir, hx, norm_smul, Real.norm_of_nonneg hc0.le, smul_smul, mul_inv,
      mul_comm c⁻¹, inv_mul_cancel_right₀ hc0.ne']
  have hs : merSig (radialFlip w) = merSig w := by
    have e : radialFlip w (Fin.last k) = c * w (Fin.last k) := rfl
    rw [merSig, merSig, hx, norm_smul, Real.norm_of_nonneg hc0.le, e, mul_div_mul_left _ _ hc0.ne']
  have hdep : merDep (radialFlip w) = -merDep w := by
    have e : ‖radialFlip w‖ = 2 - ‖w‖ := by
      change ‖c • w‖ = _
      rw [norm_smul, Real.norm_of_nonneg hc0.le, hc]
      field_simp
    rw [merDep, merDep, e]
    ring
  rw [halfAmb, halfAmb, hd, hs, hdep, halfRoot_neg hσ, Complex.conj_im, Complex.conj_re, neg_neg,
    GlueData.lastReflection_merPt, neg_neg]

theorem hasFDerivAt_radialFlip {z : EuclideanSpace ℝ (Fin (k + 1))} (hz : ‖z‖ = 1) :
    HasFDerivAt radialFlip
      (ContinuousLinearMap.id ℝ _ - ((2 : ℝ) • innerSL ℝ z).smulRight z) z := by
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (k + 1)) => ‖w‖ ^ 2)
      (2 • innerSL ℝ z) z := (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have h2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (k + 1)) => ‖w‖) (innerSL ℝ z) z := by
    have h := h1.sqrt (by rw [hz]; norm_num)
    have e : (fun w : EuclideanSpace ℝ (Fin (k + 1)) => √(‖w‖ ^ 2)) = fun w => ‖w‖ :=
      funext fun w => sqrt_sq (norm_nonneg w)
    rw [e, hz, one_pow, sqrt_one] at h
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    change 1 / (2 * 1) * (2 • inner ℝ z v) = inner ℝ z v
    rw [two_nsmul]
    ring
  have h3 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (k + 1)) => 2 * ‖w‖⁻¹ - 1)
      (-((2 : ℝ) • innerSL ℝ z)) z := by
    have h := ((hasDerivAt_inv (show ‖z‖ ≠ 0 by rw [hz]; exact one_ne_zero)).comp_hasFDerivAt z
      h2).const_mul 2 |>.sub_const 1
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    change 2 * (-(‖z‖ ^ 2)⁻¹ * inner ℝ z v) = -(2 * inner ℝ z v)
    rw [hz]
    ring
  have h := h3.smul (hasFDerivAt_id z)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  change (2 * ‖z‖⁻¹ - 1) • v + (-(2 * inner ℝ z v)) • z = v - (2 * inner ℝ z v) • z
  rw [hz, inv_one, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, one_smul, neg_smul, sub_eq_add_neg]

theorem lastReflection_fderiv_halfAmb {z : EuclideanSpace ℝ (Fin (k + 1))} (hz : ‖z‖ = 1)
    (hd : z ∈ halfDom k) (hσ : 0 < merSig z) (ξ : EuclideanSpace ℝ (Fin (k + 1))) :
    lastReflection k (fderiv ℝ halfAmb z ξ) = fderiv ℝ halfAmb z (radialReflect z ξ) := by
  have h1 : radialFlip z = z := by
    rw [radialFlip, hz, inv_one, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, one_smul]
  have hH : HasFDerivAt halfAmb (fderiv ℝ halfAmb z) z :=
    ((contDiffAt_halfAmb hd).differentiableAt (by simp)).hasFDerivAt
  have hR := hasFDerivAt_radialFlip hz
  have hL : HasFDerivAt (halfAmb ∘ radialFlip) ((fderiv ℝ halfAmb z).comp
      (ContinuousLinearMap.id ℝ _ - ((2 : ℝ) • innerSL ℝ z).smulRight z)) z :=
    (h1.symm ▸ hH : HasFDerivAt halfAmb _ (radialFlip z)).comp z hR
  set L : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
    (lastReflection k).toContinuousLinearEquiv.toContinuousLinearMap with hLdef
  have hM : HasFDerivAt (L ∘ halfAmb) (L.comp (fderiv ℝ halfAmb z)) z := L.hasFDerivAt.comp z hH
  have he : halfAmb ∘ radialFlip =ᶠ[𝓝 z] L ∘ halfAmb := by
    have h₂ : ∀ᶠ w in 𝓝 z, w ≠ 0 :=
      isOpen_ne.mem_nhds (norm_pos_iff.1 (by rw [hz]; exact one_pos))
    have h₃ : ∀ᶠ w in 𝓝 z, ‖w‖ < 2 :=
      continuous_norm.continuousAt.eventually_lt_const (show ‖z‖ < 2 by rw [hz]; norm_num)
    have h₄ : ∀ᶠ w in 𝓝 z, 0 < merSig w :=
      (continuousOn_merSig.continuousAt ((isOpen_lt continuous_const
        continuous_discX.norm).mem_nhds hd.1)).eventually_const_lt hσ
    filter_upwards [h₂, h₃, h₄] with w a b c
    exact halfAmb_radialFlip a b c
  have e := (hL.congr_of_eventuallyEq he.symm).unique hM
  have e' := DFunLike.congr_fun e ξ
  exact e'.symm

end Novikov.WallSurgery.Tori
