module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

open Set Function Topology
open scoped ContDiff

namespace Novikov.WallSurgery.Odd

variable {E : Type*} [NormedAddCommGroup E]

def shapeB (p : E × E) : ℝ :=
  Real.sqrt ((1 + Real.sqrt (1 + 4 * ‖p.1‖ ^ 2 / (1 + ‖p.2‖ ^ 2) ^ 2)) / 2)

def shapeA (p : E × E) : ℝ :=
  1 / ((1 + ‖p.2‖ ^ 2) * shapeB p)

def shapeMap [NormedSpace ℝ E] (p : E × E) : E × E :=
  (shapeA p • p.1, shapeB p • p.2)

def shapeLevel [NormedSpace ℝ E] (p : E × E) : ℝ :=
  ‖(shapeMap p).2‖ ^ 2 - ‖(shapeMap p).1‖ ^ 2

def shapePoint [NormedSpace ℝ E] (p : E × E) : E × ℝ :=
  ((2 * ‖p.1‖ / (1 + ‖p.2‖ ^ 2)) • p.2,
    1 - ‖p.1‖ * (1 - ‖p.2‖ ^ 2) / (1 + ‖p.2‖ ^ 2) /
      (2 * (1 + ‖p.1‖ * (1 - ‖p.2‖ ^ 2) / (1 + ‖p.2‖ ^ 2))))

theorem shapeB_sq (p : E × E) :
    shapeB p ^ 2 = (1 + Real.sqrt (1 + 4 * ‖p.1‖ ^ 2 / (1 + ‖p.2‖ ^ 2) ^ 2)) / 2 :=
  Real.sq_sqrt (by positivity)

theorem shapeB_pos (p : E × E) : 0 < shapeB p :=
  Real.sqrt_pos.2 (by positivity)

theorem shapeA_pos (p : E × E) : 0 < shapeA p :=
  div_pos one_pos (mul_pos (by positivity) (shapeB_pos p))

theorem shapeLevel_eq [NormedSpace ℝ E] (p : E × E) :
    shapeLevel p = 1 - (1 - ‖p.2‖ ^ 2) * shapeB p ^ 2 := by
  have hB := shapeB_pos p
  have hz : (0 : ℝ) < 1 + ‖p.2‖ ^ 2 := by positivity
  have key : shapeB p ^ 4 - shapeB p ^ 2 = ‖p.1‖ ^ 2 / (1 + ‖p.2‖ ^ 2) ^ 2 := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + 4 * ‖p.1‖ ^ 2 / (1 + ‖p.2‖ ^ 2) ^ 2 by
      positivity)
    rw [show shapeB p ^ 4 = (shapeB p ^ 2) ^ 2 by ring, shapeB_sq]
    linear_combination (1 / 4 : ℝ) * h
  have hA : (shapeA p * ‖p.1‖) ^ 2 = shapeB p ^ 2 - 1 := by
    have h : (shapeA p * ‖p.1‖) ^ 2 =
        ‖p.1‖ ^ 2 / (1 + ‖p.2‖ ^ 2) ^ 2 / shapeB p ^ 2 := by
      unfold shapeA
      field_simp
    rw [h, ← key]
    field_simp
  change ‖shapeB p • p.2‖ ^ 2 - ‖shapeA p • p.1‖ ^ 2 = _
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hB.le, Real.norm_of_nonneg (shapeA_pos p).le,
    hA]
  ring

def shapeDepth (t : ℝ) : ℝ := 2 * (1 - t) / (2 * t - 1)

def shapeSum (q : E × ℝ) : ℝ :=
  Real.sqrt (shapeDepth q.2 ^ 2 + ‖q.1‖ ^ 2) + shapeDepth q.2

def shapeProfile (q : E × ℝ) : ℝ :=
  1 - 2 * shapeDepth q.2 / shapeSum q * ((1 + Real.sqrt (1 + shapeSum q ^ 2)) / 2)

def shapeSwitch (t : ℝ) : ℝ := Real.smoothTransition ((t - 8 / 11) / (3 / 4 - 8 / 11))

def shapeCutoff (w : E) : ℝ := Real.smoothTransition ((4 - ‖w‖ ^ 2) / 3)

def shapeRamp (t : ℝ) : ℝ := -1 + t / 10

def shapeHeight (q : E × ℝ) : ℝ :=
  shapeCutoff q.1 * (shapeRamp q.2 + shapeSwitch q.2 * (shapeProfile q - shapeRamp q.2)) +
    (1 - shapeCutoff q.1) * (2 * q.2 - 1)

theorem shapeSwitch_of_le {t : ℝ} (h : t ≤ 8 / 11) : shapeSwitch t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by norm_num))

theorem shapeSwitch_of_ge {t : ℝ} (h : 3 / 4 ≤ t) : shapeSwitch t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).2 (by linarith))

theorem shapeDepth_nonneg {t : ℝ} (h : 1 / 2 < t) (h' : t ≤ 1) : 0 ≤ shapeDepth t :=
  div_nonneg (by linarith) (by linarith)

theorem shapeDepth_pos {t : ℝ} (h : 1 / 2 < t) (h' : t < 1) : 0 < shapeDepth t :=
  div_pos (by linarith) (by linarith)

theorem shapeSum_pos {q : E × ℝ} (h : 1 / 2 < q.2) (h' : q.2 ≤ 1) (hq : q.1 ≠ 0 ∨ q.2 < 1) :
    0 < shapeSum q ∧ 0 < shapeDepth q.2 ^ 2 + ‖q.1‖ ^ 2 := by
  have h0 := shapeDepth_nonneg h h'
  have hs : 0 < shapeDepth q.2 ^ 2 + ‖q.1‖ ^ 2 := by
    rcases hq with hq | hq
    · have := norm_pos_iff.2 hq
      positivity
    · have := shapeDepth_pos h hq
      positivity
  exact ⟨add_pos_of_pos_of_nonneg (Real.sqrt_pos.2 hs) h0, hs⟩

theorem contDiffAt_shapeProfile [InnerProductSpace ℝ E] {q : E × ℝ} (h : 1 / 2 < q.2) (h' : q.2 ≤ 1)
    (hq : q.1 ≠ 0 ∨ q.2 < 1) : ContDiffAt ℝ ∞ shapeProfile q := by
  obtain ⟨hs, hs'⟩ := shapeSum_pos h h' hq
  have hd : ContDiffAt ℝ ∞ (fun q : E × ℝ => shapeDepth q.2) q :=
    (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_snd)).div
      ((contDiffAt_const.mul contDiffAt_snd).sub contDiffAt_const) (by linarith)
  have hsum : ContDiffAt ℝ ∞ (shapeSum (E := E)) q :=
    (((hd.pow 2).add (contDiffAt_fst.norm_sq ℝ)).sqrt hs'.ne').add hd
  have hroot : ContDiffAt ℝ ∞ (fun q : E × ℝ => Real.sqrt (1 + shapeSum q ^ 2)) q :=
    (contDiffAt_const.add (hsum.pow 2)).sqrt (by positivity)
  exact contDiffAt_const.sub (((contDiffAt_const.mul hd).div hsum hs.ne').mul
    ((contDiffAt_const.add hroot).div_const 2))

theorem contDiffAt_shapeHeight [InnerProductSpace ℝ E] {q : E × ℝ} (h' : q.2 ≤ 1) (hq : q.1 ≠ 0 ∨
    q.2 < 1) :
    ContDiffAt ℝ ∞ shapeHeight q := by
  have hramp : ContDiffAt ℝ ∞ (fun q : E × ℝ => shapeRamp q.2) q :=
    contDiffAt_const.add (contDiffAt_snd.div_const 10)
  have hχ : ContDiffAt ℝ ∞ (fun q : E × ℝ => shapeCutoff q.1) q :=
    Real.smoothTransition.contDiffAt.comp q
      ((contDiffAt_const.sub (contDiffAt_fst.norm_sq ℝ)).div_const 3)
  have hmid : ContDiffAt ℝ ∞ (fun q : E × ℝ =>
      shapeRamp q.2 + shapeSwitch q.2 * (shapeProfile q - shapeRamp q.2)) q := by
    by_cases hlow : q.2 < 8 / 11
    · refine hramp.congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually (eventually_lt_nhds hlow)] with x hx
      rw [shapeSwitch_of_le hx.le, zero_mul, add_zero]
    · have h : 1 / 2 < q.2 := by linarith [not_lt.1 hlow]
      have hψ : ContDiffAt ℝ ∞ (fun q : E × ℝ => shapeSwitch q.2) q :=
        Real.smoothTransition.contDiffAt.comp q
          ((contDiffAt_snd.sub contDiffAt_const).div_const _)
      exact hramp.add (hψ.mul ((contDiffAt_shapeProfile h h' hq).sub hramp))
  exact (hχ.mul hmid).add ((contDiffAt_const.sub hχ).mul
    ((contDiffAt_const.mul contDiffAt_snd).sub contDiffAt_const))

theorem shapeProfile_ge {q : E × ℝ} (h : 8 / 11 ≤ q.2) (h' : q.2 ≤ 1)
    (hq : q.1 ≠ 0 ∨ q.2 < 1) : -(4 / 5) ≤ shapeProfile q := by
  have h2 : 1 / 2 < q.2 := by linarith
  obtain ⟨hs, -⟩ := shapeSum_pos h2 h' hq
  have h0 := shapeDepth_nonneg h2 h'
  have hle : shapeDepth q.2 ≤ 6 / 5 := by
    unfold shapeDepth
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h2d : 2 * shapeDepth q.2 ≤ shapeSum q := by
    have : shapeDepth q.2 ≤ Real.sqrt (shapeDepth q.2 ^ 2 + ‖q.1‖ ^ 2) :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    unfold shapeSum
    linarith
  have hroot : Real.sqrt (1 + shapeSum q ^ 2) * (2 * shapeDepth q.2) ≤
      shapeSum q * Real.sqrt (1 + (2 * shapeDepth q.2) ^ 2) := by
    have e₁ := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + shapeSum q ^ 2 by positivity)
    have e₂ := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + (2 * shapeDepth q.2) ^ 2 by positivity)
    refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow (Real.sqrt (1 + shapeSum q ^ 2)), mul_pow (shapeSum q), e₁, e₂]
    nlinarith [pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * shapeDepth q.2) h2d 2]
  have h135 : Real.sqrt (1 + (2 * shapeDepth q.2) ^ 2) ≤ 13 / 5 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith
  have key : 2 * shapeDepth q.2 / shapeSum q * ((1 + Real.sqrt (1 + shapeSum q ^ 2)) / 2) ≤
      9 / 5 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hs]
    have h₃ : shapeSum q * Real.sqrt (1 + (2 * shapeDepth q.2) ^ 2) ≤ shapeSum q * (13 / 5) :=
      mul_le_mul_of_nonneg_left h135 hs.le
    nlinarith
  unfold shapeProfile
  linarith

theorem exists_hasDerivAt_shapeProfile {q : E × ℝ} (h : 1 / 2 < q.2) (h' : q.2 ≤ 1)
    (hq : q.1 ≠ 0 ∨ q.2 < 1) :
    ∃ m, 0 < m ∧ HasDerivAt (fun s => shapeProfile (q.1, s)) m q.2 := by
  obtain ⟨hs, hs'⟩ := shapeSum_pos h h' hq
  have h0 := shapeDepth_nonneg h h'
  set ρ := shapeDepth q.2 with hρ
  set r := Real.sqrt (ρ ^ 2 + ‖q.1‖ ^ 2) with hr
  set σ := r + ρ with hσ
  set u := Real.sqrt (1 + σ ^ 2) with hu
  have hσe : shapeSum q = σ := rfl
  rw [hσe] at hs
  have hr0 : 0 < r := Real.sqrt_pos.2 hs'
  have hu0 : 0 < u := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = ρ ^ 2 + ‖q.1‖ ^ 2 := Real.sq_sqrt hs'.le
  set δ : ℝ := -2 / (2 * q.2 - 1) ^ 2 with hδ
  have hden : (2 * q.2 - 1) ≠ 0 := by linarith
  have hδ0 : δ < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have dρ : HasDerivAt shapeDepth δ q.2 := by
    have h₁ : HasDerivAt (fun s : ℝ => 2 * (1 - s)) (2 * (-1)) q.2 :=
      ((hasDerivAt_id q.2).const_sub 1).const_mul 2
    have h₂ : HasDerivAt (fun s : ℝ => 2 * s - 1) (2 * 1) q.2 :=
      ((hasDerivAt_id q.2).const_mul 2).sub_const 1
    refine (HasDerivAt.div h₁ h₂ hden).congr_deriv ?_
    rw [hδ]
    congr 1
    ring
  have dr : HasDerivAt (fun s => Real.sqrt (shapeDepth s ^ 2 + ‖q.1‖ ^ 2)) (ρ * δ / r) q.2 := by
    refine (((dρ.pow 2).add_const (‖q.1‖ ^ 2)).sqrt hs'.ne').congr_deriv ?_
    change (2 : ℕ) * ρ ^ (2 - 1) * δ / (2 * r) = ρ * δ / r
    simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
    field_simp
  have dσ : HasDerivAt (fun s => shapeSum (q.1, s)) (ρ * δ / r + δ) q.2 := dr.add dρ
  have du : HasDerivAt (fun s => Real.sqrt (1 + shapeSum (q.1, s) ^ 2))
      (σ * (ρ * δ / r + δ) / u) q.2 := by
    have h₁ : 1 + shapeSum (q.1, q.2) ^ 2 ≠ 0 := by positivity
    refine (((dσ.pow 2).const_add 1).sqrt h₁).congr_deriv ?_
    change (2 : ℕ) * σ ^ (2 - 1) * (ρ * δ / r + δ) / (2 * u) = σ * (ρ * δ / r + δ) / u
    simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
    field_simp
  have dF : HasDerivAt (fun s => shapeProfile (q.1, s))
      (-((2 * δ * σ - 2 * ρ * (ρ * δ / r + δ)) / σ ^ 2 * ((1 + u) / 2) +
        2 * ρ / σ * (σ * (ρ * δ / r + δ) / u / 2))) q.2 :=
    (((dρ.const_mul 2).div dσ hs.ne').mul ((du.const_add 1).div_const 2)).const_sub 1
  refine ⟨_, ?_, dF⟩
  have e : -((2 * δ * σ - 2 * ρ * (ρ * δ / r + δ)) / σ ^ 2 * ((1 + u) / 2) +
      2 * ρ / σ * (σ * (ρ * δ / r + δ) / u / 2)) =
      (-δ) * (‖q.1‖ ^ 2 * (1 + u) / (r * σ ^ 2) + ρ * σ / (r * u)) := by
    have hw : ‖q.1‖ ^ 2 = r ^ 2 - ρ ^ 2 := by rw [hr2]; ring
    have hrρ : r + ρ ≠ 0 := hs.ne'
    rw [hw, hσ]
    field_simp
    ring
  rw [e]
  refine mul_pos (neg_pos.2 hδ0) ?_
  rcases hq with hq | hq
  · have hw := norm_pos_iff.2 hq
    exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  · have hρ0 : 0 < ρ := shapeDepth_pos h hq
    exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)

theorem exists_hasDerivAt_shapeHeight [NormedSpace ℝ E] {q : E × ℝ} (h' : q.2 ≤ 1) (hq : q.1 ≠ 0 ∨
    q.2 < 1) :
    ∃ m, 0 < m ∧ HasDerivAt (fun s => shapeHeight (q.1, s)) m q.2 := by
  have dramp : HasDerivAt shapeRamp (1 / 10) q.2 :=
    ((hasDerivAt_id q.2).div_const 10).const_add (-1)
  have dmid : ∃ m, 0 < m ∧ HasDerivAt
      (fun s => shapeRamp s + shapeSwitch s * (shapeProfile (q.1, s) - shapeRamp s)) m q.2 := by
    by_cases hlow : q.2 < 8 / 11
    · refine ⟨1 / 10, by norm_num, dramp.congr_of_eventuallyEq ?_⟩
      filter_upwards [eventually_lt_nhds hlow] with s hs
      rw [shapeSwitch_of_le hs.le, zero_mul, add_zero]
    · have h8 := not_lt.1 hlow
      have h : 1 / 2 < q.2 := by linarith
      obtain ⟨m, hm, dF⟩ := exists_hasDerivAt_shapeProfile h h' hq
      have hψd : DifferentiableAt ℝ shapeSwitch q.2 :=
        (Real.smoothTransition.contDiffAt.comp q.2
          ((contDiffAt_id.sub contDiffAt_const).div_const _) :
          ContDiffAt ℝ ∞ shapeSwitch q.2).differentiableAt (by simp)
      have hmono : Monotone shapeSwitch := fun x y hxy =>
        Real.smoothTransition.monotone (div_le_div_of_nonneg_right
          (sub_le_sub_right hxy _) (by norm_num))
      have hψ' : 0 ≤ deriv shapeSwitch q.2 := hmono.deriv_nonneg
      have hψ0 : 0 ≤ shapeSwitch q.2 := Real.smoothTransition.nonneg _
      have hψ1 : shapeSwitch q.2 ≤ 1 := Real.smoothTransition.le_one _
      refine ⟨_, ?_, dramp.add (hψd.hasDerivAt.mul (dF.sub dramp))⟩
      have hgap : 0 ≤ deriv shapeSwitch q.2 * (shapeProfile (q.1, q.2) - shapeRamp q.2) := by
        rcases le_or_gt q.2 (3 / 4) with h34 | h34
        · refine mul_nonneg hψ' (sub_nonneg.2 ?_)
          have h₁ := shapeProfile_ge (q := q) h8 h' hq
          change shapeRamp q.2 ≤ shapeProfile q
          unfold shapeRamp
          linarith
        · have h₁ : shapeSwitch =ᶠ[𝓝 q.2] fun _ => 1 := by
            filter_upwards [eventually_gt_nhds h34] with s hs
            exact shapeSwitch_of_ge hs.le
          rw [h₁.deriv_eq, deriv_const, zero_mul]
      rcases hψ0.eq_or_lt with h₀ | h₀
      · rw [← h₀]
        rw [← h₀] at hψ1
        linarith
      · have := mul_pos h₀ hm
        have := mul_nonneg (sub_nonneg.2 hψ1) (show (0 : ℝ) ≤ 1 / 10 by norm_num)
        linarith
  obtain ⟨m, hm, dm⟩ := dmid
  have hχ0 : 0 ≤ shapeCutoff q.1 := Real.smoothTransition.nonneg _
  have hχ1 : shapeCutoff q.1 ≤ 1 := Real.smoothTransition.le_one _
  have dlin : HasDerivAt (fun s : ℝ => 2 * s - 1) (2 * 1) q.2 :=
    ((hasDerivAt_id q.2).const_mul 2).sub_const 1
  refine ⟨_, ?_, (dm.const_mul (shapeCutoff q.1)).add
    (dlin.const_mul (1 - shapeCutoff q.1))⟩
  rcases hχ0.eq_or_lt with h₀ | h₀
  · rw [← h₀]
    norm_num
  · have := mul_pos h₀ hm
    have := mul_nonneg (sub_nonneg.2 hχ1) (show (0 : ℝ) ≤ 2 * 1 by norm_num)
    linarith

theorem shapeHeight_shapePoint [NormedSpace ℝ E] (p : E × E) (hx : p.1 ≠ 0) (hx1 : ‖p.1‖ < 1) (hz :
    ‖p.2‖ ≤ 1) :
    shapeHeight (shapePoint p) = shapeLevel p := by
  have hr : 0 < ‖p.1‖ := norm_pos_iff.2 hx
  have hz0 := norm_nonneg p.2
  have hz2 : ‖p.2‖ ^ 2 ≤ 1 := by nlinarith
  have hD : (0 : ℝ) < 1 + ‖p.2‖ ^ 2 := by positivity
  set ρ := ‖p.1‖ * (1 - ‖p.2‖ ^ 2) / (1 + ‖p.2‖ ^ 2) with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg (mul_nonneg hr.le (sub_nonneg.2 hz2)) hD.le
  have hρr : ρ ≤ ‖p.1‖ := by
    rw [hρ, div_le_iff₀ hD]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hr.le
  set t := 1 - ρ / (2 * (1 + ρ)) with ht
  have hρ1 : (0 : ℝ) < 1 + ρ := by positivity
  have ht34 : 3 / 4 ≤ t := by
    have : ρ / (2 * (1 + ρ)) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hdepth : shapeDepth t = ρ := by
    have h₁ : 2 * (1 - t) = ρ / (1 + ρ) := by
      rw [ht]
      field_simp
      ring
    have h₂ : 2 * t - 1 = 1 / (1 + ρ) := by
      rw [ht]
      field_simp
      ring
    unfold shapeDepth
    rw [h₁, h₂]
    field_simp
  set w := (2 * ‖p.1‖ / (1 + ‖p.2‖ ^ 2)) • p.2 with hw
  have hnw : ‖w‖ = 2 * ‖p.1‖ / (1 + ‖p.2‖ ^ 2) * ‖p.2‖ := by
    rw [hw, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hw1 : ‖w‖ ≤ 1 := by
    rw [hnw, div_mul_eq_mul_div, div_le_one hD]
    nlinarith [sq_nonneg (‖p.2‖ - 1)]
  have hrad : Real.sqrt (ρ ^ 2 + ‖w‖ ^ 2) = ‖p.1‖ := by
    have h : ρ ^ 2 + ‖w‖ ^ 2 = ‖p.1‖ ^ 2 := by
      rw [hnw, hρ]
      field_simp
      ring
    rw [h, Real.sqrt_sq hr.le]
  have hsum : shapeSum (w, t) = 2 * ‖p.1‖ / (1 + ‖p.2‖ ^ 2) := by
    change Real.sqrt (shapeDepth t ^ 2 + ‖w‖ ^ 2) + shapeDepth t = _
    rw [hdepth, hrad, hρ]
    field_simp
    ring
  have hprof : shapeProfile (w, t) = 1 - (1 - ‖p.2‖ ^ 2) * shapeB p ^ 2 := by
    have h₁ : 2 * shapeDepth t / shapeSum (w, t) = 1 - ‖p.2‖ ^ 2 := by
      rw [hdepth, hsum, hρ]
      field_simp
    have h₂ : (1 + Real.sqrt (1 + shapeSum (w, t) ^ 2)) / 2 = shapeB p ^ 2 := by
      rw [shapeB_sq, hsum, div_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
    change 1 - 2 * shapeDepth t / shapeSum (w, t) *
      ((1 + Real.sqrt (1 + shapeSum (w, t) ^ 2)) / 2) = _
    rw [h₁, h₂]
  have hχ : shapeCutoff w = 1 :=
    Real.smoothTransition.one_of_one_le (by
      have : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
      linarith)
  change shapeCutoff w * (shapeRamp t + shapeSwitch t * (shapeProfile (w, t) - shapeRamp t)) +
    (1 - shapeCutoff w) * (2 * t - 1) = _
  rw [hχ, shapeSwitch_of_ge ht34, hprof, shapeLevel_eq]
  ring

theorem exists_shapeHeight [InnerProductSpace ℝ E] :
    ∃ Λ : E × ℝ → ℝ,
      ContDiffOn ℝ ∞ Λ {q | q.2 ∈ Icc (0 : ℝ) 1 ∧ (q.1 ≠ 0 ∨ q.2 < 1)} ∧
      (∀ w, Λ (w, 0) = -1) ∧ (∀ w, w ≠ 0 → Λ (w, 1) = 1) ∧
      (∀ w t, 2 ≤ ‖w‖ → t ∈ Icc (0 : ℝ) 1 → Λ (w, t) = 2 * t - 1) ∧
      (∀ w t, t ∈ Icc (0 : ℝ) 1 → (w ≠ 0 ∨ t < 1) →
        0 < derivWithin (fun s => Λ (w, s)) (Icc 0 1) t) ∧
      ∀ p : E × E, p.1 ≠ 0 → ‖p.1‖ < 1 → ‖p.2‖ ≤ 1 → Λ (shapePoint p) = shapeLevel p := by
  refine ⟨shapeHeight, fun q hq => (contDiffAt_shapeHeight hq.1.2 hq.2).contDiffWithinAt,
    fun w => ?_, fun w hw => ?_, fun w t hw _ => ?_, fun w t ht hq => ?_,
    shapeHeight_shapePoint⟩
  · have h : shapeSwitch 0 = 0 := shapeSwitch_of_le (by norm_num)
    change shapeCutoff w * (shapeRamp 0 + shapeSwitch 0 * (shapeProfile (w, 0) - shapeRamp 0)) +
      (1 - shapeCutoff w) * (2 * 0 - 1) = -1
    rw [h, shapeRamp]
    ring
  · have h : shapeSwitch 1 = 1 := shapeSwitch_of_ge (by norm_num)
    have hd : shapeDepth 1 = 0 := by norm_num [shapeDepth]
    have hp : shapeProfile (w, 1) = 1 := by
      unfold shapeProfile
      change 1 - 2 * shapeDepth 1 / shapeSum (w, 1) * _ = 1
      rw [hd, mul_zero, zero_div, zero_mul, sub_zero]
    change shapeCutoff w * (shapeRamp 1 + shapeSwitch 1 * (shapeProfile (w, 1) - shapeRamp 1)) +
      (1 - shapeCutoff w) * (2 * 1 - 1) = 1
    rw [h, hp]
    ring
  · have h : shapeCutoff w = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by norm_num))
    change shapeCutoff w * _ + (1 - shapeCutoff w) * (2 * t - 1) = 2 * t - 1
    rw [h]
    ring
  · obtain ⟨m, hm, dm⟩ := exists_hasDerivAt_shapeHeight (q := (w, t)) ht.2 hq
    rw [dm.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one t ht)]
    exact hm

theorem contDiff_shapeB [InnerProductSpace ℝ E] : ContDiff ℝ ∞ (shapeB (E := E)) := by
  have h₁ : ContDiff ℝ ∞ fun p : E × E => (1 + ‖p.2‖ ^ 2) ^ 2 :=
    (contDiff_const.add (contDiff_snd.norm_sq ℝ)).pow 2
  have h₂ : ContDiff ℝ ∞ fun p : E × E => 4 * ‖p.1‖ ^ 2 / (1 + ‖p.2‖ ^ 2) ^ 2 :=
    (contDiff_const.mul (contDiff_fst.norm_sq ℝ)).div h₁ fun p => by positivity
  have h₃ : ContDiff ℝ ∞ fun p : E × E =>
      Real.sqrt (1 + 4 * ‖p.1‖ ^ 2 / (1 + ‖p.2‖ ^ 2) ^ 2) :=
    (contDiff_const.add h₂).sqrt fun p => by positivity
  exact ((contDiff_const.add h₃).div_const 2).sqrt fun p => by positivity

theorem contDiff_shapeMap [InnerProductSpace ℝ E] : ContDiff ℝ ∞ (shapeMap (E := E)) := by
  have hA : ContDiff ℝ ∞ (shapeA (E := E)) :=
    contDiff_const.div ((contDiff_const.add (contDiff_snd.norm_sq ℝ)).mul contDiff_shapeB)
      fun p => (mul_pos (by positivity) (shapeB_pos p)).ne'
  exact (hA.smul contDiff_fst).prodMk (contDiff_shapeB.smul contDiff_snd)

def shapeInv [NormedSpace ℝ E] (q : E × E) : E × E :=
  (((1 + ‖q.2‖ ^ 2 / (1 + ‖q.1‖ ^ 2)) * Real.sqrt (1 + ‖q.1‖ ^ 2)) • q.1,
    (Real.sqrt (1 + ‖q.1‖ ^ 2))⁻¹ • q.2)

theorem contDiff_shapeInv [InnerProductSpace ℝ E] : ContDiff ℝ ∞ (shapeInv (E := E)) := by
  have h₁ : ContDiff ℝ ∞ fun q : E × E => 1 + ‖q.1‖ ^ 2 :=
    contDiff_const.add (contDiff_fst.norm_sq ℝ)
  have h₂ : ContDiff ℝ ∞ fun q : E × E => Real.sqrt (1 + ‖q.1‖ ^ 2) :=
    h₁.sqrt fun q => by positivity
  have h₃ : ContDiff ℝ ∞ fun q : E × E => 1 + ‖q.2‖ ^ 2 / (1 + ‖q.1‖ ^ 2) :=
    contDiff_const.add ((contDiff_snd.norm_sq ℝ).div h₁ fun q => by positivity)
  exact ((h₃.mul h₂).smul contDiff_fst).prodMk
    ((h₂.inv fun q => (Real.sqrt_pos.2 (by positivity)).ne').smul contDiff_snd)

theorem shapeB_eq_sqrt [NormedSpace ℝ E] (p : E × E) :
    shapeB p = Real.sqrt (1 + ‖(shapeMap p).1‖ ^ 2) := by
  have hB := shapeB_pos p
  have key : shapeB p ^ 4 - shapeB p ^ 2 = ‖p.1‖ ^ 2 / (1 + ‖p.2‖ ^ 2) ^ 2 := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + 4 * ‖p.1‖ ^ 2 / (1 + ‖p.2‖ ^ 2) ^ 2 by
      positivity)
    rw [show shapeB p ^ 4 = (shapeB p ^ 2) ^ 2 by ring, shapeB_sq]
    linear_combination (1 / 4 : ℝ) * h
  have hn : ‖(shapeMap p).1‖ ^ 2 = shapeB p ^ 2 - 1 := by
    change ‖shapeA p • p.1‖ ^ 2 = _
    rw [norm_smul, Real.norm_of_nonneg (shapeA_pos p).le]
    have h : (shapeA p * ‖p.1‖) ^ 2 =
        ‖p.1‖ ^ 2 / (1 + ‖p.2‖ ^ 2) ^ 2 / shapeB p ^ 2 := by
      unfold shapeA
      field_simp
    rw [h, ← key]
    field_simp
  rw [hn, add_sub_cancel, Real.sqrt_sq hB.le]

theorem shapeInv_shapeMap [NormedSpace ℝ E] (p : E × E) : shapeInv (shapeMap p) = p := by
  have hB := shapeB_pos p
  have h := shapeB_eq_sqrt p
  have hz : (shapeMap p).2 = shapeB p • p.2 := rfl
  have hx : (shapeMap p).1 = shapeA p • p.1 := rfl
  have hz2 : ‖(shapeMap p).2‖ ^ 2 / (1 + ‖(shapeMap p).1‖ ^ 2) = ‖p.2‖ ^ 2 := by
    rw [← Real.sq_sqrt (show (0 : ℝ) ≤ 1 + ‖(shapeMap p).1‖ ^ 2 by positivity), ← h, hz,
      norm_smul, Real.norm_of_nonneg hB.le]
    field_simp
  refine Prod.ext ?_ ?_
  · change ((1 + ‖(shapeMap p).2‖ ^ 2 / (1 + ‖(shapeMap p).1‖ ^ 2)) *
      Real.sqrt (1 + ‖(shapeMap p).1‖ ^ 2)) • (shapeMap p).1 = p.1
    rw [hz2, ← h, hx, smul_smul]
    have e : (1 + ‖p.2‖ ^ 2) * shapeB p * shapeA p = 1 := by
      unfold shapeA
      have : (0 : ℝ) < 1 + ‖p.2‖ ^ 2 := by positivity
      field_simp
    rw [e, one_smul]
  · change (Real.sqrt (1 + ‖(shapeMap p).1‖ ^ 2))⁻¹ • (shapeMap p).2 = p.2
    rw [← h, hz, smul_smul, inv_mul_cancel₀ hB.ne', one_smul]

end Novikov.WallSurgery.Odd
