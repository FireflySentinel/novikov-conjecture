module

public import NovikovDefinitions.Curvature

public import Mathlib

@[expose] public section

open scoped BigOperators ContDiff Convolution
open MeasureTheory Set

noncomputable section

namespace Novikov.Cdf

theorem bumpSquare_supp : HasCompactSupport (fun x => bump x ^ 2) := by
  convert muB.hasCompactSupport.mul_right (f' := bump) using 1
  ext x
  simp [bump,sq]

theorem bumpSquareMass_pos : 0 < bumpSquareMass := by
  unfold bumpSquareMass
  have hcont : Continuous (fun x => bump x^2) := muB.continuous.pow 2
  have h0 : bump 0 = 1 := muB.one_of_mem_closedBall (Metric.mem_closedBall_self muB.rIn_pos.le)
  exact hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (0:ℝ)) bumpSquare_supp
    (fun x => sq_nonneg _) (by simp [h0])

theorem mu_nonneg (x : ℝ) : 0 ≤ mu x := div_nonneg (sq_nonneg _) bumpSquareMass_pos.le

theorem mu_smooth {n : ℕ∞} : ContDiff ℝ n mu := (muB.contDiff.pow 2).div_const _

@[fun_prop] theorem mu_cont : Continuous mu := (mu_smooth (n := 0)).continuous

theorem mu_even (x : ℝ) : mu (-x) = mu x := by
  unfold mu bump
  rw [muB.neg]

theorem mu_supp : HasCompactSupport mu := by
  unfold mu
  convert bumpSquare_supp.mul_right (f' := fun _ => bumpSquareMass⁻¹) using 1
  ext x
  simp [div_eq_mul_inv]

theorem mu_int : ∫ x, mu x = 1 := by
  simp only [mu, div_eq_mul_inv, mul_comm _ (bumpSquareMass⁻¹), integral_const_mul]
  change bumpSquareMass⁻¹ * bumpSquareMass = 1
  exact inv_mul_cancel₀ bumpSquareMass_pos.ne'

theorem mu_zero {x : ℝ} (hx : 1 ≤ |x|) : mu x = 0 := by
  unfold mu bump
  rw [muB.zero_of_le_dist (by simpa [muB, Real.dist_eq] using hx), zero_pow (by decide : (2:ℕ) ≠ 0), zero_div]

theorem mu_square : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ∀ x, mu x = (f x)^2 := by
  refine ⟨fun x => bump x / √bumpSquareMass, muB.contDiff.div_const _, fun x => ?_⟩
  rw [div_pow, Real.sq_sqrt bumpSquareMass_pos.le]
  rfl

theorem mo_eq (d : ℝ) : mo d = fun t => d⁻¹ * mu (d⁻¹ * t) := by
  ext t; rw [mo, div_eq_inv_mul]

theorem mo_nonneg {d : ℝ} (hd : 0 < d) (x : ℝ) : 0 ≤ mo d x :=
  mul_nonneg (inv_nonneg.2 hd.le) (mu_nonneg _)

theorem mo_smooth (d : ℝ) {n : ℕ∞} : ContDiff ℝ n (mo d) := by
  rw [mo_eq]
  exact contDiff_const.mul (mu_smooth.comp (contDiff_const.mul contDiff_id))

theorem mo_cont (d : ℝ) : Continuous (mo d) := (mo_smooth d (n := 0)).continuous

theorem mo_even (d x : ℝ) : mo d (-x) = mo d x := by rw [mo, mo, neg_div, mu_even]

theorem mo_zero {d : ℝ} (hd : 0 < d) {x : ℝ} (hx : d ≤ |x|) : mo d x = 0 := by
  rw [mo, mu_zero, mul_zero]
  rw [abs_div, abs_of_pos hd, le_div_iff₀ hd, one_mul]
  exact hx

theorem mo_supp {d : ℝ} (hd : 0 < d) : HasCompactSupport (mo d) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -d) (b := d)) fun x hx => mo_zero hd ?_
  by_contra h
  push Not at h
  exact hx ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩

theorem mo_integrable {d : ℝ} (hd : 0 < d) : Integrable (mo d) :=
  (mo_cont d).integrable_of_hasCompactSupport (mo_supp hd)

theorem mo_int {d : ℝ} (hd : 0 < d) : ∫ x, mo d x = 1 := by
  rw [mo_eq]
  rw [integral_const_mul, Measure.integral_comp_inv_mul_left mu d, mu_int, abs_of_pos hd]
  simp [hd.ne']

def Cmu (k : ℕ) : ℝ := ∫ x, |iteratedDeriv k mu x|

theorem Cmu_nonneg (k : ℕ) : 0 ≤ Cmu k := integral_nonneg fun _ => abs_nonneg _

theorem mo_iter {d : ℝ} (k : ℕ) (x : ℝ) :
    iteratedDeriv k (mo d) x = d⁻¹ * ((d⁻¹) ^ k * iteratedDeriv k mu (d⁻¹ * x)) := by
  rw [mo_eq, iteratedDeriv_const_mul_field]
  congr 1
  rw [iteratedDeriv_comp_const_mul (mu_smooth (n := k))]

theorem mo_iter_int {d : ℝ} (hd : 0 < d) (k : ℕ) :
    ∫ x, |iteratedDeriv k (mo d) x| = (d⁻¹) ^ k * Cmu k := by
  simp_rw [mo_iter, abs_mul]
  rw [integral_const_mul, integral_const_mul,
    Measure.integral_comp_inv_mul_left (fun x => |iteratedDeriv k mu x|) d, abs_of_pos hd,
    abs_of_pos (inv_pos.2 hd), abs_of_pos (pow_pos (inv_pos.2 hd) k), Cmu]
  simp only [smul_eq_mul]
  field_simp

def cv (d : ℝ) (G : ℝ → ℝ) (t : ℝ) : ℝ := ∫ w, mo d w * G (t - w)

theorem cdf_zero (δ : ℕ → ℝ) : cdf δ 0 = cv (δ 0) heav := rfl
theorem cdf_succ (δ : ℕ → ℝ) (j : ℕ) : cdf δ (j + 1) = cv (δ (j + 1)) (cdf δ j) := rfl

theorem cv_eq_conv (d : ℝ) (G : ℝ → ℝ) :
    cv d G = (mo d) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G := by
  ext t; rw [convolution_def]; rfl

theorem cv_eq (d : ℝ) (G : ℝ → ℝ) (t : ℝ) : cv d G t = ∫ w, mo d (t - w) * G w := by
  have := integral_sub_left_eq_self (fun w => mo d w * G (t - w)) volume t
  rw [cv, ← this]
  simp

structure Dist (G : ℝ → ℝ) (a : ℝ) : Prop where
  mono : Monotone G
  zero : ∀ t, t ≤ -a → G t = 0
  one : ∀ t, a < t → G t = 1

namespace Dist
variable {G : ℝ → ℝ} {a : ℝ}

theorem nonneg (h : Dist G a) (t : ℝ) : 0 ≤ G t := by
  rcases le_total t (-a) with ht | ht
  · rw [h.zero t ht]
  · rw [← h.zero (-a) le_rfl]; exact h.mono ht

theorem le_one (h : Dist G a) (t : ℝ) : G t ≤ 1 := by
  have := h.one (max t a + 1) (by linarith [le_max_right t a])
  rw [← this]
  exact h.mono (by linarith [le_max_left t a])

theorem abs_le (h : Dist G a) (t : ℝ) : |G t| ≤ 1 := by
  rw [abs_of_nonneg (h.nonneg t)]; exact h.le_one t

theorem meas (h : Dist G a) : Measurable G := h.mono.measurable

theorem locInt (h : Dist G a) : LocallyIntegrable G := h.mono.locallyIntegrable

theorem mul_int (h : Dist G a) {f : ℝ → ℝ} (hf : Integrable f) (t : ℝ) :
    Integrable fun w => f w * G (t - w) := by
  refine hf.mul_bdd (c := 1) ?_ ?_
  · exact (h.meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun w => h.abs_le _

theorem cv (h : Dist G a) {d : ℝ} (hd : 0 < d) : Dist (Novikov.Cdf.cv d G) (a + d) where
  mono s t hst := by
    refine integral_mono (h.mul_int (mo_integrable hd) s) (h.mul_int (mo_integrable hd) t) fun w => ?_
    exact mul_le_mul_of_nonneg_left (h.mono (by linarith)) (mo_nonneg hd w)
  zero t ht := by
    rw [Novikov.Cdf.cv]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun w => ?_)
    show mo d w * G (t - w) = 0
    rcases le_or_gt d |w| with hw | hw
    · rw [mo_zero hd hw, zero_mul]
    · rw [h.zero _ (by linarith [(abs_lt.1 hw).1]), mul_zero]
  one t ht := by
    rw [Novikov.Cdf.cv, ← mo_int hd]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    show mo d w * G (t - w) = mo d w
    rcases le_or_gt d |w| with hw | hw
    · rw [mo_zero hd hw, zero_mul]
    · rw [h.one _ (by linarith [(abs_lt.1 hw).2]), mul_one]

theorem weaken (h : Dist G a) {a' : ℝ} (ha : a ≤ a') : Dist G a' :=
  ⟨h.mono, fun t ht => h.zero t (by linarith), fun t ht => h.one t (by linarith)⟩

end Dist

theorem heav_dist : Dist heav 0 where
  mono s t hst := by
    unfold heav
    split_ifs with h1 h2 <;> norm_num
    exact h2 (h1.trans_le hst)
  zero t ht := by simp only [neg_zero] at ht; simp [heav, not_lt.2 ht]
  one t ht := by simp [heav, ht]

theorem conv_smooth {f G : ℝ → ℝ} (hf : HasCompactSupport f) (hf' : ContDiff ℝ ∞ f)
    (hG : LocallyIntegrable G) : ContDiff ℝ ∞ (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G) :=
  hf.contDiff_convolution_left _ hf' hG

theorem conv_iter {G : ℝ → ℝ} (hG : LocallyIntegrable G) (k : ℕ) :
    ∀ {f : ℝ → ℝ}, HasCompactSupport f → ContDiff ℝ ∞ f →
    iteratedDeriv k (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G) =
      (iteratedDeriv k f) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G := by
  induction k with
  | zero => intro f _ _; simp
  | succ k ih =>
    intro f hf hf'
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have : deriv (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G) =
        (deriv f) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G := by
      ext x
      exact (hf.hasDerivAt_convolution_left _ (hf'.of_le (by exact_mod_cast le_top)) hG x).deriv
    rw [this]
    exact ih hf.deriv ((contDiff_infty_iff_deriv (f := f)).1 hf').2

theorem cv_smooth {d : ℝ} (hd : 0 < d) {G : ℝ → ℝ} (hG : LocallyIntegrable G) :
    ContDiff ℝ ∞ (cv d G) := by
  rw [cv_eq_conv]; exact conv_smooth (mo_supp hd) (mo_smooth d) hG

theorem cv_iter {d : ℝ} (hd : 0 < d) {G : ℝ → ℝ} (hG : LocallyIntegrable G) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (cv d G) t = ∫ w, iteratedDeriv k (mo d) w * G (t - w) := by
  rw [cv_eq_conv, conv_iter hG k (mo_supp hd) (mo_smooth d), convolution_def]
  rfl

theorem mo_iter_supp {d : ℝ} (hd : 0 < d) (k : ℕ) : HasCompactSupport (iteratedDeriv k (mo d)) := by
  induction k with
  | zero => simpa using mo_supp hd
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem mo_iter_cont (d : ℝ) (k : ℕ) : Continuous (iteratedDeriv k (mo d)) :=
  (mo_smooth d (n := ⊤)).continuous_iteratedDeriv k (by exact_mod_cast le_top)

theorem mo_iter_integrable {d : ℝ} (hd : 0 < d) (k : ℕ) : Integrable (iteratedDeriv k (mo d)) :=
  (mo_iter_cont d k).integrable_of_hasCompactSupport (mo_iter_supp hd k)

theorem cv_iter_bound {d : ℝ} (hd : 0 < d) {G : ℝ → ℝ} {a : ℝ} (hG : Dist G a) (k : ℕ) (t : ℝ) :
    |iteratedDeriv k (cv d G) t| ≤ (d⁻¹) ^ k * Cmu k := by
  rw [cv_iter hd hG.locInt, ← mo_iter_int hd]
  refine (abs_integral_le_integral_abs).trans ?_
  refine integral_mono (hG.mul_int (mo_iter_integrable hd k) t).abs (mo_iter_integrable hd k).abs ?_
  intro w
  show |iteratedDeriv k (mo d) w * G (t - w)| ≤ |iteratedDeriv k (mo d) w|
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hG.abs_le _)

section cdf
variable {δ : ℕ → ℝ} (h0 : ∀ j, 0 < δ j)
include h0

theorem cdf_dist' (j : ℕ) : Dist (cdf δ j) (∑ i ∈ Finset.range (j + 1), δ i) := by
  induction j with
  | zero =>
    rw [cdf_zero]
    simpa using heav_dist.cv (h0 0)
  | succ j ih =>
    rw [cdf_succ, Finset.sum_range_succ]
    exact ih.cv (h0 _)

theorem cdf_smooth (j : ℕ) : ContDiff ℝ ∞ (cdf δ j) := by
  cases j with
  | zero => exact cv_smooth (h0 0) heav_dist.locInt
  | succ j => exact cv_smooth (h0 _) (cdf_dist' h0 j).locInt

theorem cdf_iter_bound (j k : ℕ) (t : ℝ) : |iteratedDeriv k (cdf δ j) t| ≤ ((δ j)⁻¹) ^ k * Cmu k := by
  cases j with
  | zero => exact cv_iter_bound (h0 0) heav_dist k t
  | succ j => exact cv_iter_bound (h0 _) (cdf_dist' h0 j) k t

theorem cdf_dist (h2 : ∀ j, 2 * δ j ≤ δ (j + 1)) (j : ℕ) : Dist (cdf δ j) (2 * δ j) := by
  refine (cdf_dist' h0 j).weaken ?_
  induction j with
  | zero => simp; linarith [h0 0]
  | succ j ih => rw [Finset.sum_range_succ]; linarith [h2 j]

end cdf


theorem cdf_deriv_nonneg {δ : ℕ → ℝ} (h0 : ∀ j, 0 < δ j) (j : ℕ) (t : ℝ) :
    0 ≤ deriv (cdf δ j) t := (cdf_dist' h0 j).mono.deriv_nonneg

theorem cdf_deriv_support {δ : ℕ → ℝ} (h0 : ∀ j, 0 < δ j)
    (h2 : ∀ j, 2*δ j ≤ δ (j+1)) (j : ℕ) {t : ℝ} (ht : 2*δ j < |t|) : deriv (cdf δ j) t = 0 := by
  have hd := cdf_dist h0 h2 j
  rcases lt_abs.mp ht with h | h
  · have hmax : IsMaxOn (cdf δ j) univ t := by
      intro x hx
      rw [Set.mem_ofPred_eq, hd.one _ h]
      exact hd.le_one _
    exact (hmax.isLocalMax Filter.univ_mem).deriv_eq_zero
  · have hmin : IsMinOn (cdf δ j) univ t := by
      intro x hx
      rw [Set.mem_ofPred_eq, hd.zero _ (by linarith)]
      exact hd.nonneg _
    exact (hmin.isLocalMin Filter.univ_mem).deriv_eq_zero

theorem cdf_deriv_square_integrable {δ : ℕ → ℝ} (h0 : ∀ j, 0 < δ j)
    (h2 : ∀ j, 2*δ j ≤ δ (j+1)) (j : ℕ) : Integrable (fun t => (deriv (cdf δ j) t)^2) := by
  have hcont : Continuous (fun t => (deriv (cdf δ j) t)^2) := ((cdf_smooth h0 j).continuous_deriv (by simp)).pow 2
  refine hcont.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_Icc (a := -2*δ j) (b := 2*δ j)) ?_)
  intro t ht
  have h : 2*δ j < |t| := by
    by_contra! hh
    exact ht ⟨by linarith [(abs_le.mp hh).1], (abs_le.mp hh).2⟩
  rw [cdf_deriv_support h0 h2 j h, zero_pow (by decide : (2:ℕ) ≠ 0)]

theorem cdf_deriv_square_bound {δ : ℕ → ℝ} (h0 : ∀ j, 0 < δ j)
    (h2 : ∀ j, 2*δ j ≤ δ (j+1)) (j : ℕ) :
    ∫ t, (deriv (cdf δ j) t)^2 ≤ 4 * (Cmu 1)^2 / δ j := by
  let S := Icc (-2*δ j) (2*δ j)
  let C := ((δ j)⁻¹ * Cmu 1)^2
  have hm : MeasurableSet S := measurableSet_Icc
  have hgi : Integrable (S.indicator (fun _ => C)) := by
    rw [integrable_indicator_iff hm]
    exact integrableOn_const (by simp [S, Real.volume_Icc])
  calc ∫ t, (deriv (cdf δ j) t)^2 ≤ ∫ t, S.indicator (fun _ => C) t := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) hgi
          (Filter.Eventually.of_forall fun t => ?_)
        by_cases ht : t ∈ S
        · rw [Set.indicator_of_mem ht]
          have hb : |deriv (cdf δ j) t| ≤ (δ j)⁻¹ * Cmu 1 := by
            simpa using cdf_iter_bound h0 j 1 t
          dsimp [C]
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hb 2
        · have h : 2*δ j < |t| := by
            by_contra! hh
            exact ht ⟨by linarith [(abs_le.mp hh).1], (abs_le.mp hh).2⟩
          change (deriv (cdf δ j) t)^2 ≤ S.indicator (fun _ => C) t
          rw [Set.indicator_of_notMem ht, cdf_deriv_support h0 h2 j h]
          norm_num
    _ = _ := by
      rw [integral_indicator_const _ hm, measureReal_def]
      dsimp [S,C]
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [h0 j])]
      field_simp
      ring

theorem cdf_deriv_succ {δ : ℕ → ℝ} (h0 : ∀ j, 0 < δ j) (j : ℕ) (t : ℝ) :
    deriv (cdf δ (j+1)) t = ∫ w, mo (δ (j+1)) w * deriv (cdf δ j) (t-w) := by
  let F (x w : ℝ) := mo (δ (j+1)) w * cdf δ j (x-w)
  let F' (x w : ℝ) := mo (δ (j+1)) w * deriv (cdf δ j) (x-w)
  let C := (δ j)⁻¹ * Cmu 1
  have hC : 0 ≤ C := mul_nonneg (inv_nonneg.mpr (h0 j).le) (Cmu_nonneg _)
  have hbound (x w : ℝ) : ‖F' x w‖ ≤ mo (δ (j+1)) w * C := by
    dsimp [F', C]
    rw [abs_mul, abs_of_nonneg (mo_nonneg (h0 _) _)]
    exact mul_le_mul_of_nonneg_left (by simpa using cdf_iter_bound h0 j 1 (x-w)) (mo_nonneg (h0 _) _)
  have hder (x w : ℝ) : HasDerivAt (fun x => F x w) (F' x w) x := by
    have hh := ((cdf_smooth h0 j).differentiable (by simp) (x-w)).hasDerivAt.comp x
      ((hasDerivAt_id x).sub_const w)
    simpa [F,F',Function.comp_def] using hh.const_mul (mo (δ (j+1)) w)
  have hmeas : ∀ x, AEStronglyMeasurable (F x) volume := fun x =>
    ((mo_cont _).mul ((cdf_smooth h0 j).continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hfint : Integrable (F t) := (cdf_dist' h0 j).mul_int (mo_integrable (h0 _)) t
  have hf'meas : AEStronglyMeasurable (F' t) volume :=
    ((mo_cont _).mul (((cdf_smooth h0 j).continuous_deriv (by simp)).comp
      (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (x₀ := t) (s := Set.univ) (bound := fun w => mo (δ (j+1)) w*C) Filter.univ_mem
    (Filter.Eventually.of_forall hmeas) hfint hf'meas
    (Filter.Eventually.of_forall fun w x _ => hbound x w)
    ((mo_integrable (h0 _)).mul_const C)
    (Filter.Eventually.of_forall fun w x _ => hder x w)
  exact hh.2.deriv


theorem cdf_deriv_abs_integral_bound {δ : ℕ → ℝ} (h0 : ∀ j, 0 < δ j)
    (h2 : ∀ j, 2*δ j ≤ δ (j+1)) (j : ℕ) : ∫ t, |deriv (cdf δ j) t| ≤ 4 * Cmu 1 := by
  let S := Icc (-2*δ j) (2*δ j)
  let C := (δ j)⁻¹*Cmu 1
  have hS : MeasurableSet S := measurableSet_Icc
  have hi : Integrable (S.indicator (fun _ => C)) :=
    (integrable_indicator_iff hS).2 (integrableOn_const (by simp [S,Real.volume_Icc]))
  calc ∫ t, |deriv (cdf δ j) t| ≤ ∫ t,S.indicator (fun _ => C) t := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) hi
          (Filter.Eventually.of_forall fun t => ?_)
        by_cases ht : t∈S
        · rw [indicator_of_mem ht]
          simpa [C] using cdf_iter_bound h0 j 1 t
        · have hh : 2*δ j < |t| := by
            by_contra! hh
            exact ht ⟨by linarith [(abs_le.mp hh).1],(abs_le.mp hh).2⟩
          change |deriv (cdf δ j) t| ≤ _
          rw [cdf_deriv_support h0 h2 j hh,abs_zero,indicator_of_notMem ht]
    _ = _ := by
      rw [integral_indicator_const _ hS,measureReal_def]
      dsimp [S,C]
      rw [Real.volume_Icc,ENNReal.toReal_ofReal (by linarith [h0 j])]
      field_simp [ne_of_gt (h0 j)]
      ring

end Novikov.Cdf
