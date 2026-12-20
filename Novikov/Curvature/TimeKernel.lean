module

public import NovikovDefinitions.Curvature

public import Mathlib

@[expose] public section

open MeasureTheory Filter
open scoped BigOperators

namespace Novikov

noncomputable section


theorem timeKernel_measurable (P : Measure ℝ) [SFinite P] (φ : ℝ → ℝ) (hφ : Measurable φ) :
    Measurable (Function.uncurry (timeKernel P φ)) := by
  let f (z : ((ℝ×ℝ)×ℝ)×ℝ) :=
    ((if z.2 < z.1.1.1 ∧ z.1.1.1 < z.1.1.2 then (1 : ℝ) else 0) -
      (if z.1.1.2 < z.1.1.1 ∧ z.1.1.1 < z.2 then 1 else 0)) *
      φ (z.1.2-z.1.1.2) * φ (z.1.2-z.2)
  have hf : Measurable f := by
    unfold f
    have h1 : MeasurableSet {z : ((ℝ×ℝ)×ℝ)×ℝ | z.2 < z.1.1.1 ∧ z.1.1.1 < z.1.1.2} :=
      (measurableSet_lt measurable_snd measurable_fst.fst.fst).inter
        (measurableSet_lt measurable_fst.fst.fst measurable_fst.fst.snd)
    have h2 : MeasurableSet {z : ((ℝ×ℝ)×ℝ)×ℝ | z.1.1.2 < z.1.1.1 ∧ z.1.1.1 < z.2} :=
      (measurableSet_lt measurable_fst.fst.snd measurable_fst.fst.fst).inter
        (measurableSet_lt measurable_fst.fst.fst measurable_snd)
    exact ((measurable_const.piecewise h1 measurable_const).sub
      (measurable_const.piecewise h2 measurable_const)).mul (hφ.comp (measurable_fst.snd.sub measurable_fst.fst.snd)) |>.mul
        (hφ.comp (measurable_fst.snd.sub measurable_snd))
  exact ((hf.stronglyMeasurable.integral_prod_right' (ν := volume)).integral_prod_right' (ν := P)).measurable

theorem timeKernel_support (P : Measure ℝ) (φ : ℝ → ℝ) (r : ℝ)
    (hs : ∀ x, r < |x| → φ x = 0) {t u : ℝ} (h : 2 * r < |u-t|) :
    timeKernel P φ t u = 0 := by
  unfold timeKernel
  have hi (a v : ℝ) :
      ((if v < t ∧ t < u then (1 : ℝ) else 0) - (if u < t ∧ t < v then 1 else 0)) *
        φ (a-u) * φ (a-v) = 0 := by
    by_cases hu : r < |a-u|
    · simp [hs _ hu]
    by_cases hv : r < |a-v|
    · simp [hs _ hv]
    have hu' := abs_le.mp (le_of_not_gt hu)
    have hv' := abs_le.mp (le_of_not_gt hv)
    have h' := lt_abs.mp h
    have hleft : ¬ (v<t ∧ t<u) := by
      rintro ⟨hvt, htu⟩
      rcases h' with h' | h' <;> linarith
    have hright : ¬ (u<t ∧ t<v) := by
      rintro ⟨hut, htv⟩
      rcases h' with h' | h' <;> linarith
    simp [hleft, hright]
  simp [hi]


theorem timeKernel_support_time_of_ae (P : Measure ℝ) (φ : ℝ → ℝ) {r R c : ℝ}
    (hs : ∀ x, r < |x| → φ x = 0) (hP : ∀ᵐ a ∂P, |a-c| ≤ R) {t u : ℝ}
    (ht : R+r < |t-c|) : timeKernel P φ t u = 0 := by
  unfold timeKernel
  refine integral_eq_zero_of_ae (hP.mono fun a ha => ?_)
  have hi (v : ℝ) :
      ((if v < t ∧ t < u then (1 : ℝ) else 0) - (if u < t ∧ t < v then 1 else 0)) *
        φ (a-u) * φ (a-v) = 0 := by
    by_cases hu : r < |a-u|
    · simp [hs _ hu]
    by_cases hv : r < |a-v|
    · simp [hs _ hv]
    have hu' := abs_le.mp (le_of_not_gt hu)
    have hv' := abs_le.mp (le_of_not_gt hv)
    have ha' := abs_le.mp ha
    rcases lt_abs.mp ht with hh | hh
    · have h1 : ¬ (v<t ∧ t<u) := by rintro ⟨hvt,htu⟩; linarith
      have h2 : ¬ (u<t ∧ t<v) := by rintro ⟨hut,htv⟩; linarith
      simp [h1,h2]
    · have h1 : ¬ (v<t ∧ t<u) := by rintro ⟨hvt,htu⟩; linarith
      have h2 : ¬ (u<t ∧ t<v) := by rintro ⟨hut,htv⟩; linarith
      simp [h1,h2]
  simp [hi]

theorem timeKernel_le_marginal (P : Measure ℝ) (φ : ℝ → ℝ)
    (hφ : Integrable φ) (hφ0 : ∀ x, 0 ≤ φ x) (hmass : ∫ x, φ x = 1)
    (t u : ℝ) (hu : Integrable (fun a => φ (a-u)) P) :
    |timeKernel P φ t u| ≤ ∫ a, φ (a-u) ∂P := by
  let f (a v : ℝ) := ((if v < t ∧ t < u then (1 : ℝ) else 0) -
    (if u < t ∧ t < v then 1 else 0)) * φ (a-u) * φ (a-v)
  have hinner (a : ℝ) : |∫ v, f a v| ≤ φ (a-u) := by
    have hshift := volume.measurePreserving_sub_left a
    have hi : Integrable (fun v => φ (a-v)) := hshift.integrable_comp_of_integrable hφ
    have hmass' : ∫ v, φ (a-v) = 1 := by
      rw [hshift.integral_comp (measurableEmbedding_subLeft a) φ, hmass]
    refine (abs_integral_le_integral_abs (f := fun v => f a v)).trans ?_
    calc ∫ v, |f a v| ≤ ∫ v, φ (a-u) * φ (a-v) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            (hi.const_mul _) (Eventually.of_forall fun v => ?_)
          dsimp [f]
          rw [abs_mul, abs_mul, abs_of_nonneg (hφ0 _), abs_of_nonneg (hφ0 _)]
          refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (hφ0 _) ?_) (hφ0 _)
          split_ifs <;> norm_num
      _ = φ (a-u) := by rw [integral_const_mul, hmass', mul_one]
  change |∫ a, (∫ v, f a v) ∂P| ≤ _
  refine (abs_integral_le_integral_abs (f := fun a => ∫ v, f a v)).trans ?_
  exact integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hu
    (Eventually.of_forall hinner)


theorem timeKernel_bound_of_density (P : Measure ℝ) (φ : ℝ → ℝ)
    (hφ : Integrable φ) (hφ0 : ∀ x, 0 ≤ φ x) (hmass : ∫ x, φ x = 1)
    (C : ℝ) (hC : 0 ≤ C) (hP : P ≤ ENNReal.ofReal C • volume) (t u : ℝ) :
    |timeKernel P φ t u| ≤ C := by
  have hi : Integrable (fun a => φ (a-u)) volume := hφ.comp_sub_right u
  have hi' : Integrable (fun a => φ (a-u)) (ENNReal.ofReal C • volume) :=
    hi.smul_measure ENNReal.ofReal_ne_top
  refine (timeKernel_le_marginal P φ hφ hφ0 hmass t u (hi'.mono_measure hP)).trans ?_
  calc ∫ a, φ (a-u) ∂P ≤ ∫ a, φ (a-u) ∂(ENNReal.ofReal C • volume) :=
      integral_mono_measure hP (Eventually.of_forall fun a => hφ0 _) hi'
    _ = C := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal hC, integral_sub_right_eq_self φ u, hmass]
      simp

theorem timeKernel_bound (P : Measure ℝ) [IsProbabilityMeasure P] (φ : ℝ → ℝ)
    (hφ : Integrable φ) (hφ0 : ∀ x, 0 ≤ φ x) (hmass : ∫ x, φ x = 1)
    (hc : Continuous φ) (C : ℝ) (hC : ∀ x, φ x ≤ C) (t u : ℝ) :
    |timeKernel P φ t u| ≤ C := by
  have hC0 : 0 ≤ C := (hφ0 0).trans (hC 0)
  have hmeas : AEStronglyMeasurable (fun a => φ (a-u)) P :=
    (hc.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  have hi : Integrable (fun a => φ (a-u)) P :=
    (integrable_const C).mono' hmeas (Eventually.of_forall fun a => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hφ0 _)]; exact hC _)
  refine (timeKernel_le_marginal P φ hφ hφ0 hmass t u hi).trans ?_
  calc ∫ a, φ (a-u) ∂P ≤ ∫ _a : ℝ, C ∂P := integral_mono hi (integrable_const C) (fun a => hC _)
    _ = C := by simp

variable {G : Type*} [DecidableEq G]

def labelDelta (g h : G) : ℝ := if g = h then 1 else 0

def smoothedProbability {d : ℕ} (F : ℝ → ℝ) (b : Fin (d+1) → G)
    (v : Fin d → ℝ) (t : ℝ) (g : G) : ℝ :=
  labelDelta (b 0) g + ∑ i, (labelDelta (b i.succ) g - labelDelta (b i.castSucc) g) * F (t - v i)


theorem smoothedProbability_segmentSum {d : ℕ} (F : ℝ → ℝ) (b : Fin (d+1) → G)
    (v : Fin d → ℝ) (t : ℝ) (g : G) :
    smoothedProbability F b v t g = ∑ i, labelDelta (b i) g * smoothedSegmentWeight F v t i := by
  simp only [smoothedSegmentWeight, mul_sub, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_succ (f := fun i => labelDelta (b i) g * Fin.cons (α := fun _ => ℝ) 1 (fun i => F (t-v i)) i),
    Fin.sum_univ_castSucc (f := fun i => labelDelta (b i) g * Fin.snoc (α := fun _ => ℝ) (fun i => F (t-v i)) 0 i)]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last, mul_one, mul_zero, add_zero]
  unfold smoothedProbability
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  ring

theorem smoothedSegmentWeight_nonneg {d : ℕ} (F : ℝ → ℝ) (hF : Monotone F)
    (hF0 : ∀ x, 0 ≤ F x) (hF1 : ∀ x, F x ≤ 1) (v : Fin d → ℝ) (hv : Monotone v) (t : ℝ)
    (i : Fin (d+1)) : 0 ≤ smoothedSegmentWeight F v t i := by
  unfold smoothedSegmentWeight
  apply sub_nonneg.mpr
  cases i using Fin.lastCases with
  | last =>
      rw [Fin.snoc_last]
      rcases d with _ | d
      · simp
      · rw [Fin.cons_last]; exact hF0 _
  | cast i =>
      rw [Fin.snoc_castSucc]
      rcases d with _ | d
      · exact Fin.elim0 i
      · cases i using Fin.cases with
        | zero => simpa using hF1 (t-v 0)
        | succ j =>
            rw [← Fin.succ_castSucc, Fin.cons_succ]
            apply hF
            exact sub_le_sub_left (hv (by exact_mod_cast (Nat.le_succ (j:ℕ)))) _

theorem smoothedProbability_nonneg {d : ℕ} (F : ℝ → ℝ) (hF : Monotone F)
    (hF0 : ∀ x, 0 ≤ F x) (hF1 : ∀ x, F x ≤ 1) (b : Fin (d+1) → G) (v : Fin d → ℝ)
    (hv : Monotone v) (t : ℝ) (g : G) : 0 ≤ smoothedProbability F b v t g := by
  rw [smoothedProbability_segmentSum]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (by unfold labelDelta; positivity)
    (smoothedSegmentWeight_nonneg F hF hF0 hF1 v hv t i)

theorem smoothedProbability_mass [Fintype G] {d : ℕ} (F : ℝ → ℝ) (b : Fin (d+1) → G)
    (v : Fin d → ℝ) (t : ℝ) : ∑ g, smoothedProbability F b v t g = 1 := by
  classical
  unfold smoothedProbability
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  have hd (g : G) : ∑ i, labelDelta g i = 1 := by simp [labelDelta]
  rw [hd]
  have h0 : ∀ i : Fin d, ∑ j : G, (labelDelta (b i.succ) j-labelDelta (b i.castSucc) j)*F (t-v i) = 0 := by
    intro i
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hd, hd, sub_self, zero_mul]
  simp [h0]

theorem smoothedProbability_jump {d : ℕ} (F φ : ℝ → ℝ) (b : Fin (d+1) → G)
    (v : Fin d → ℝ) (t : ℝ) (g : G) (i : Fin d) (hF : HasDerivAt F (φ (t - v i)) (t - v i)) :
    HasDerivAt (fun z => smoothedProbability F b (Function.update v i z) t g)
      (φ (t - v i) * (labelDelta (b i.castSucc) g - labelDelta (b i.succ) g)) (v i) := by
  classical
  have hder : HasDerivAt (fun z : ℝ => F (t-z)) (-φ (t-v i)) (v i) := by
    have hh := hF.comp (v i) ((hasDerivAt_const (v i) t).sub (hasDerivAt_id (v i)))
    simpa [Function.comp_def] using hh
  have hEq : (fun z => smoothedProbability F b (Function.update v i z) t g) =
      fun z => labelDelta (b 0) g +
        ∑ j ∈ (Finset.univ.erase i), (labelDelta (b j.succ) g - labelDelta (b j.castSucc) g) * F (t - v j) +
          (labelDelta (b i.succ) g - labelDelta (b i.castSucc) g) * F (t-z) := by
    ext z
    unfold smoothedProbability
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    rw [← add_assoc]
    congr 2
    exact Finset.sum_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  rw [hEq]
  convert (hder.const_mul (labelDelta (b i.succ) g - labelDelta (b i.castSucc) g)).const_add
    (labelDelta (b 0) g + ∑ j ∈ (Finset.univ.erase i),
      (labelDelta (b j.succ) g - labelDelta (b j.castSucc) g) * F (t-v j)) using 1
  ring

theorem smoothedProbability_jump_density {d : ℕ} (φ : ℝ → ℝ) (hφ : Continuous φ)
    (a : ℝ) (b : Fin (d+1) → G) (v : Fin d → ℝ) (t : ℝ) (g : G) (i : Fin d) :
    HasDerivAt (fun z => smoothedProbability (fun y => ∫ x in a..y, φ x) b (Function.update v i z) t g)
      (φ (t - v i) * (labelDelta (b i.castSucc) g - labelDelta (b i.succ) g)) (v i) :=
  smoothedProbability_jump _ _ b v t g i
    (intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable _ _)
      hφ.aestronglyMeasurable.stronglyMeasurableAtFilter hφ.continuousAt)

theorem labelJump_add (a b c g : G) :
    labelDelta a g - labelDelta b g + (labelDelta b g - labelDelta c g) =
      labelDelta a g - labelDelta c g := by ring

@[simp] theorem labelJump_self (a g : G) : labelDelta a g - labelDelta a g = 0 := sub_self _

end
end Novikov
