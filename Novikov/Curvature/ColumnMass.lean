module

public import Novikov.Curvature.Terminal

@[expose] public section

open MeasureTheory Filter Set
open scoped BigOperators ContDiff Matrix

namespace Novikov

noncomputable section

variable {G : Type*} [Fintype G] [DecidableEq G] [PseudoMetricSpace G]

omit [PseudoMetricSpace G] in
theorem scoreJumpVector_mass_bound (x y : G) (a : ℝ) : scoreMass (scoreJumpVector x y a) ≤ 2*|a| := by
  unfold scoreMass scoreJumpVector
  simp_rw [abs_mul,← Finset.mul_sum]
  have h : ∑ g, |labelDelta x g-labelDelta y g| ≤ (2:ℝ) := by
    calc _ ≤ ∑ g, (|labelDelta x g|+|labelDelta y g|) := Finset.sum_le_sum fun g _ => by simpa using abs_sub_le (labelDelta x g) 0 (labelDelta y g)
      _ = _ := by norm_num [labelDelta,Finset.sum_add_distrib,apply_ite abs]
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (mul_comm _ _)

omit [Fintype G] [DecidableEq G] [PseudoMetricSpace G] in
theorem cdf_shift_abs_integrable {δ : ℕ → ℝ} (h0 : ∀ j, 0 < δ j)
    (h2 : ∀ j, 2*δ j ≤ δ (j+1)) (j : ℕ) (a : ℝ) : Integrable (fun t => |deriv (Cdf.cdf δ j) (t-a)|) := by
  have hi : Integrable (fun t => |deriv (Cdf.cdf δ j) t|) := by
    have hc := ((Cdf.cdf_smooth h0 j).continuous_deriv (by simp)).abs
    refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_Icc (a := -2*δ j) (b := 2*δ j)) ?_)
    intro t ht
    have h : 2*δ j < |t| := by
      by_contra! hh
      exact ht ⟨by linarith [(abs_le.mp hh).1],(abs_le.mp hh).2⟩
    rw [Cdf.cdf_deriv_support h0 h2 j h,abs_zero]
  exact hi.comp_sub_right a

omit [Fintype G] [DecidableEq G] [PseudoMetricSpace G] in
theorem cdf_shift_abs_integral_bound {δ : ℕ → ℝ} (h0 : ∀ j, 0 < δ j)
    (h2 : ∀ j, 2*δ j ≤ δ (j+1)) (j : ℕ) (a : ℝ) : ∫ t, |deriv (Cdf.cdf δ j) (t-a)| ≤ 4*Cdf.Cmu 1 := by
  rw [integral_sub_right_eq_self (fun t => |deriv (Cdf.cdf δ j) t|) a]
  exact Cdf.cdf_deriv_abs_integral_bound h0 h2 j

theorem chartScoreColumn_mass {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ)
    {δ : ℕ → ℝ} (h0 : ∀ j, 0 < δ j) (h2 : ∀ j, 2*δ j ≤ δ (j+1)) (j : ℕ)
    {r η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) (i : Fin d) (C : ℝ) (hC : 0 ≤ C)
    (htraceD : ∀ t, ∑ g, scoreWeights r η lam hη hlam.le (smoothedProbability (Cdf.cdf δ j) b v t) g ≤ C)
    (htraceE : ∀ t, scoreWeightTraceOther r η lam hη hlam.le (smoothedProbability (Cdf.cdf δ j) b v t) ≤ C*lam) :
    let X := chartScoreColumn (Cdf.cdf δ j) b v r η lam hη hlam.le i
    Integrable (fun t => scoreMass (X t)) ∧ (∫ t, scoreMass (X t)) ≤ 8*C*lam*Cdf.Cmu 1 := by
  let F := Cdf.cdf δ j
  let X := chartScoreColumn F b v r η lam hη hlam.le i
  let φ := fun t => deriv F (t-v i)
  have hb (t : ℝ) : scoreMass (X t) ≤ 2*C*lam*|φ t| := by
    rw [show X t = _ from chartScoreColumn_eq F ((Cdf.cdf_smooth h0 j).differentiable (by simp)) b v r η lam hη hlam.le i t]
    refine (scorePairDerivative_mass_bound hη hlam _ _ C hC (htraceD t) (htraceE t)).trans ?_
    have hh := (scoreMatrix_mulVec_le_mass r _).trans (scoreJumpVector_mass_bound (b i.castSucc) (b i.succ) (φ t))
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)
  have hcont := chartScoreColumn_continuous F ((Cdf.cdf_smooth h0 j).of_le (by simp)) b v r η lam hη hlam.le i
  have hc : Continuous (fun t => scoreMass (X t)) := continuous_finsetSum _ (fun g _ => ((continuous_apply g).comp hcont).abs)
  have hi := (cdf_shift_abs_integrable h0 h2 j (v i)).const_mul (2*C*lam)
  refine ⟨hi.mono' hc.aestronglyMeasurable (Eventually.of_forall fun t => ?_),?_⟩
  · rw [Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    exact hb t
  · calc ∫ t, scoreMass (X t) ≤ ∫ t, 2*C*lam*|φ t| :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hi (Eventually.of_forall hb)
      _ = 2*C*lam*(∫ t, |φ t|) := integral_const_mul _ _
      _ ≤ 2*C*lam*(4*Cdf.Cmu 1) := mul_le_mul_of_nonneg_left (cdf_shift_abs_integral_bound h0 h2 j (v i)) (by positivity)
      _ = _ := by ring

omit [PseudoMetricSpace G] in
theorem smoothedProbability_smooth_time {d : ℕ} (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (b : Fin (d+1) → G) (v : Fin d → ℝ) : ContDiff ℝ ∞ (smoothedProbability F b v) := by
  apply contDiff_pi.mpr
  intro g
  unfold smoothedProbability
  refine contDiff_const.add (ContDiff.sum fun i _ => ?_)
  exact contDiff_const.mul (hF.comp (contDiff_id.sub contDiff_const))

theorem chartScoreTimeDerivative_mass {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ) (hv : Monotone v)
    {δ : ℕ → ℝ} (h0 : ∀ j, 0 < δ j) (j : ℕ) {r η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam)
    (C : ℝ) (hC : 0 ≤ C)
    (htraceD : ∀ t, ∑ g, scoreWeights r η lam hη hlam.le (smoothedProbability (Cdf.cdf δ j) b v t) g ≤ C)
    (htraceE : ∀ t, scoreWeightTraceOther r η lam hη hlam.le (smoothedProbability (Cdf.cdf δ j) b v t) ≤ C*lam)
    (t : ℝ) : scoreMass (deriv (chartScoreField (Cdf.cdf δ j) b v r η lam hη hlam.le) t) ≤ C*lam*Cdf.Cmu 1/δ j := by
  let F := Cdf.cdf δ j
  let μ := smoothedProbability F b v
  have hμ := smoothedProbability_smooth_time F (Cdf.cdf_smooth h0 j) b v
  have hS : ContDiff ℝ ∞ (scorePair r η lam hη hlam.le : (G → ℝ) → ((G → ℝ) × (G → ℝ))) :=
    scoreSolutionMap_smooth (scoreMatrix_symm r) (scoreMatrix_nonneg r) (scoreMatrix_le_one r) hη hlam.le
  have hh := ((hS.differentiable (by simp) (μ t)).hasFDerivAt.comp_hasDerivAt t
      ((hμ.differentiable (by simp) t).hasDerivAt)).fst
  have hh' : HasFDerivAt _ _ t := hh
  have he : deriv (chartScoreField F b v r η lam hη hlam.le) t = (scorePairDerivative r η lam hη hlam.le (μ t) (deriv μ t)).1 := by
    change deriv (fun x => (scorePair r η lam hη hlam.le (μ x)).1) t = _
    simpa [scorePairDerivative,μ] using hh'.hasDerivAt.deriv
  rw [he]
  refine (scorePairDerivative_mass_bound hη hlam _ _ C hC (htraceD t) (htraceE t)).trans ?_
  have hm : scoreMass (deriv μ t) ≤ Cdf.Cmu 1/δ j := by
    have h := smoothedProbability_cdf_timeDerivativeMass h0 b v hv j t
    have h' (g : G) : deriv μ t g = deriv (fun s => μ s g) t := (hasDerivAt_pi.mp ((hμ.differentiable (by simp) t).hasDerivAt) g).deriv.symm
    unfold scoreMass
    simp_rw [h']
    exact h
  exact (mul_le_mul_of_nonneg_left ((scoreMatrix_mulVec_le_mass r _).trans hm) (by positivity)).trans_eq (by ring)

theorem terminalChartColumn_mass (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (G : Type*) [Fintype G] [DecidableEq G] [PseudoMetricSpace G], ∀ {r : ℝ}, 0 < r →
    (∀ g : G, (Finset.univ.filter fun h => dist g h < 4*r).card ≤ N) →
    ∀ {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ), Monotone v →
    ∀ {δ : ℕ → ℝ}, (∀ j, 0 < δ j) → (∀ j, 2*δ j ≤ δ (j+1)) → ∀ j (i : Fin d),
    let X := terminalChartColumn (Cdf.cdf δ j) b v r i
    Integrable (fun t => scoreMass (X t)) ∧ (∫ t, scoreMass (X t)) ≤ 8*C*Cdf.Cmu 1 ∧
    ∀ t, scoreMass (deriv (fun s => terminalVector r (smoothedProbability (Cdf.cdf δ j) b v s)) t) ≤ C*Cdf.Cmu 1/δ j := by
  obtain ⟨C₁,hC₁,hf⟩ := finalCutoff_deriv_bounded
  obtain ⟨C₂,hC₂,hN⟩ := finalNormalizer_deriv_bounded
  let C := 2*(1+C₂)*C₁*N
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro G _ _ _ r hr hball d b v hv δ h0 h2 j i
  let F := Cdf.cdf δ j
  let μ := smoothedProbability F b v
  let X := terminalChartColumn F b v r i
  let φ := fun t => deriv F (t-v i)
  have hF := Cdf.cdf_dist' h0 j
  have hμ0 (t : ℝ) (g : G) : 0 ≤ μ t g := smoothedProbability_nonneg F hF.mono hF.nonneg hF.le_one b v hv t g
  have hm (t : ℝ) : ∑ g, μ t g = 1 := smoothedProbability_mass F b v t
  have hb (t : ℝ) : scoreMass (X t) ≤ 2*C*|φ t| := by
    rw [show X t = _ from terminalChartColumn_eq F ((Cdf.cdf_smooth h0 j).differentiable (by simp)) b v r i t]
    have h := terminalDerivative_mass_bound hr (μ t) (scoreJumpVector (b i.castSucc) (b i.succ) (φ t)) (hμ0 t) (hm t) N hball hC₁ hC₂ hf hN
    refine h.trans ?_
    have hh := (scoreMatrix_mulVec_le_mass r _).trans (scoreJumpVector_mass_bound (b i.castSucc) (b i.succ) (φ t))
    exact (mul_le_mul_of_nonneg_left hh hC).trans_eq (by ring)
  have hcont := terminalChartColumn_continuous F ((Cdf.cdf_smooth h0 j).of_le (by simp)) b v r i
  have hc : Continuous (fun t => scoreMass (X t)) := continuous_finsetSum _ (fun g _ => ((continuous_apply g).comp hcont).abs)
  have hi := (cdf_shift_abs_integrable h0 h2 j (v i)).const_mul (2*C)
  refine ⟨hi.mono' hc.aestronglyMeasurable (Eventually.of_forall fun t => ?_),?_,?_⟩
  · rw [Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    exact hb t
  · calc ∫ t, scoreMass (X t) ≤ ∫ t, 2*C*|φ t| :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hi (Eventually.of_forall hb)
      _ = 2*C*(∫ t, |φ t|) := integral_const_mul _ _
      _ ≤ 2*C*(4*Cdf.Cmu 1) := mul_le_mul_of_nonneg_left (cdf_shift_abs_integral_bound h0 h2 j (v i)) (by positivity)
      _ = _ := by ring
  · intro t
    have hμ := smoothedProbability_smooth_time F (Cdf.cdf_smooth h0 j) b v
    have hder := terminalVector_hasDerivAt r μ ((hμ.differentiable (by simp) t).hasDerivAt)
    rw [hder.deriv]
    have h := terminalDerivative_mass_bound hr (μ t) (deriv μ t) (hμ0 t) (hm t) N hball hC₁ hC₂ hf hN
    refine h.trans ?_
    have hm' : scoreMass (deriv μ t) ≤ Cdf.Cmu 1/δ j := by
      have h := smoothedProbability_cdf_timeDerivativeMass h0 b v hv j t
      have h' (g : G) : deriv μ t g = deriv (fun s => μ s g) t := (hasDerivAt_pi.mp ((hμ.differentiable (by simp) t).hasDerivAt) g).deriv.symm
      unfold scoreMass
      simp_rw [h']
      exact h
    exact (mul_le_mul_of_nonneg_left ((scoreMatrix_mulVec_le_mass r _).trans hm') hC).trans_eq (by ring)

end
end Novikov
