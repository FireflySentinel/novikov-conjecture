module

public import Novikov.Curvature.TimeKernel

@[expose] public section

open MeasureTheory Filter Set
open scoped BigOperators

namespace Novikov

noncomputable section

theorem stripIntegralBound (f : ℝ → ℝ → ℝ) (A : ℝ → ℝ) (r C : ℝ)
    (hr : 0 ≤ r) (_hC : 0 ≤ C) (_hA : ∀ t, 0 ≤ A t) (hAi : Integrable A)
    (hs : ∀ t u, 2*r < |u-t| → f t u = 0)
    (hb : ∀ t u, |f t u| ≤ A t * C) :
    |∫ t, ∫ u, f t u| ≤ 4*r*C * ∫ t, A t := by
  have h (t : ℝ) : |∫ u, f t u| ≤ 4*r*C*A t := by
    let S := Icc (t-2*r) (t+2*r)
    have hm : MeasurableSet S := measurableSet_Icc
    let g : ℝ → ℝ := S.indicator (fun _ => A t * C)
    have hg : Integrable g := by
      rw [show g = _ from rfl, integrable_indicator_iff hm]
      exact integrableOn_const (by simp [S, Real.volume_Icc])
    refine (abs_integral_le_integral_abs (f := f t)).trans ?_
    calc ∫ u, |f t u| ≤ ∫ u, g u := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hg
            (Eventually.of_forall fun u => ?_)
          by_cases hu : u ∈ S
          · rw [show g u = A t * C from indicator_of_mem hu _]
            exact hb t u
          · have hh : 2*r < |u-t| := by
              by_contra! hh
              have hab := abs_le.mp hh
              exact hu ⟨by linarith, by linarith⟩
            change |f t u| ≤ g u
            rw [hs t u hh, abs_zero, show g u = 0 from indicator_of_notMem hu _]
      _ = 4*r*C*A t := by
        rw [show g = _ from rfl, integral_indicator_const _ hm, measureReal_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith : 0 ≤ t+2*r-(t-2*r)), smul_eq_mul]
        ring
  refine (abs_integral_le_integral_abs (f := fun t => ∫ u, f t u)).trans ?_
  calc ∫ t, |∫ u, f t u| ≤ ∫ t, 4*r*C*A t :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            (hAi.const_mul _) (Eventually.of_forall h)
    _ = _ := integral_const_mul _ _

variable {G : Type*} [Fintype G]

def absMass (x : G → ℝ) : ℝ := ∑ g, |x g|

def curvaturePairing (M : G → G → ℝ) (x y : G → ℝ) : ℝ :=
  ∑ g, ∑ h, x g * M g h * y h

theorem curvaturePairing_bound (M : G → G → ℝ) (x y : G → ℝ) (hM : ∀ g h, |M g h| ≤ 1) :
    |curvaturePairing M x y| ≤ absMass x * absMass y := by
  classical
  unfold curvaturePairing absMass
  rw [Finset.sum_mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ => ?_)
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left (hM g h) (abs_nonneg (x g))) (abs_nonneg _)


def curvatureKernelIntegral (K : ℝ → ℝ → ℝ) (M : G → G → ℝ) (X Y : ℝ → G → ℝ) : ℝ :=
  ∫ t, ∫ u, K t u * curvaturePairing M (X t) (Y u)

theorem curvatureKernelIntegral_bound (K : ℝ → ℝ → ℝ) (M : G → G → ℝ)
    (X Y : ℝ → G → ℝ) (r C V : ℝ) (hr : 0 ≤ r) (hC : 0 ≤ C) (hV : 0 ≤ V)
    (hM : ∀ g h, |M g h| ≤ 1) (hX : Integrable (fun t => absMass (X t)))
    (hY : ∀ t, absMass (Y t) ≤ V)
    (hKs : ∀ t u, 2*r < |u-t| → K t u = 0) (hKb : ∀ t u, |K t u| ≤ C) :
    |curvatureKernelIntegral K M X Y| ≤ 4*r*C*V * ∫ t, absMass (X t) := by
  unfold curvatureKernelIntegral
  convert stripIntegralBound (fun t u => K t u * curvaturePairing M (X t) (Y u))
    (fun t => absMass (X t)) r (C*V) hr (mul_nonneg hC hV)
    (fun t => Finset.sum_nonneg fun _ _ => abs_nonneg _) hX
    (fun t u h => by rw [hKs t u h, zero_mul]) (fun t u => ?_) using 1
  · ring
  · rw [abs_mul]
    have hx : 0 ≤ absMass (X t) := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hy : 0 ≤ absMass (Y u) := Finset.sum_nonneg fun _ _ => abs_nonneg _
    calc |K t u| * |curvaturePairing M (X t) (Y u)|
        ≤ C * (absMass (X t) * absMass (Y u)) := mul_le_mul (hKb t u)
          (curvaturePairing_bound M _ _ hM) (abs_nonneg _) hC
      _ ≤ C * (absMass (X t) * V) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hY u) hx) hC
      _ = _ := by ring



def curvatureBetaPair (K : ℝ → ℝ → ℝ) (M : G → G → ℝ) (X Y : ℝ → G → ℝ) : ℝ :=
  curvatureKernelIntegral (fun t u => K u t) (fun g h => M h g) X Y - curvatureKernelIntegral K M X Y

theorem curvatureBetaPair_bound (K : ℝ → ℝ → ℝ) (M : G → G → ℝ) (X Y : ℝ → G → ℝ)
    (r C V : ℝ) (hr : 0 ≤ r) (hC : 0 ≤ C) (hV : 0 ≤ V)
    (hM : ∀ g h, |M g h| ≤ 1) (hX : Integrable (fun t => absMass (X t)))
    (hY : ∀ t, absMass (Y t) ≤ V)
    (hKs : ∀ t u, 2*r < |u-t| → K t u = 0) (hKb : ∀ t u, |K t u| ≤ C) :
    |curvatureBetaPair K M X Y| ≤ 8*r*C*V*(∫ t, absMass (X t)) := by
  have h1 := curvatureKernelIntegral_bound K M X Y r C V hr hC hV hM hX hY hKs hKb
  have hs (t u : ℝ) (h : 2*r < |u-t|) : K u t = 0 := hKs u t (by simpa only [abs_sub_comm t u] using h)
  have h2 := curvatureKernelIntegral_bound (fun t u => K u t) (fun g h => M h g) X Y r C V hr hC hV
    (fun g h => hM h g) hX hY hs (fun t u => hKb u t)
  exact ((show |curvatureBetaPair K M X Y| ≤ _ from by unfold curvatureBetaPair; simpa using abs_sub_le (curvatureKernelIntegral (fun t u => K u t) (fun g h => M h g) X Y) 0 (curvatureKernelIntegral K M X Y)).trans (add_le_add h2 h1)).trans_eq (by ring)


theorem betaIntegratedBound (β : ℝ → ℝ) (C : ℝ) (hβ : ∀ t, |β t| ≤ C)
    (a b : ℝ) (hab : a ≤ b) : |∫ t in a..b, β t| ≤ C*(b-a) := by
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] using
    intervalIntegral.norm_integral_le_of_norm_le_const (f := β) (a := a) (b := b) (C := C) (fun t _ => by simpa only [Real.norm_eq_abs] using hβ t)

def curvatureWeightedKernel (K : ℝ → ℝ → ℝ) (M : G → G → ℝ)
    (w : ℝ → G → ℝ) (t u : ℝ) (g h : G) : ℝ :=
  K t u * M g h * √(w t g) * √(w u h)

theorem curvatureWeightedKernel_sq_sum (K : ℝ → ℝ → ℝ) (M : G → G → ℝ) (w : ℝ → G → ℝ)
    (hw : ∀ t g, 0 ≤ w t g) (hM : ∀ g h, |M g h| ≤ 1) (t u : ℝ) :
    ∑ g, ∑ h, (curvatureWeightedKernel K M w t u g h)^2 ≤
      (K t u)^2 * (∑ g, w t g) * ∑ h, w u h := by
  unfold curvatureWeightedKernel
  simp_rw [mul_pow, Real.sq_sqrt (hw _ _)]
  calc ∑ g, ∑ h, K t u ^ 2 * M g h ^ 2 * w t g * w u h ≤
      ∑ g, ∑ h, K t u ^ 2 * w t g * w u h := by
        refine Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun h _ => ?_
        have hMh : (M g h)^2 ≤ 1 := by
          rw [show (1:ℝ) = (1:ℝ)^2 by norm_num, sq_le_sq, abs_one]
          exact hM g h
        have hh := mul_le_mul_of_nonneg_left hMh (sq_nonneg (K t u))
        rw [mul_one] at hh
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (hw t g)) (hw u h)
    _ = _ := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
      rw [← Finset.mul_sum]
      ring

theorem curvatureWeightedKernel_strip (K : ℝ → ℝ → ℝ) (M : G → G → ℝ) (w : ℝ → G → ℝ)
    (hw : ∀ t g, 0 ≤ w t g) (hM : ∀ g h, |M g h| ≤ 1)
    {r C W a b : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C) (hW : 0 ≤ W) (hab : a ≤ b)
    (hwm : ∀ t, ∑ g, w t g ≤ W) (hKb : ∀ t u, |K t u| ≤ C)
    (hKs : ∀ t u, 2*r < |u-t| → K t u = 0) (hKt : ∀ t u, t ∉ Icc a b → K t u = 0) :
    ∫ t, ∫ u, ∑ g, ∑ h, (curvatureWeightedKernel K M w t u g h)^2 ≤
      4*r*C^2*W^2*(b-a) := by
  let A := (Icc a b).indicator (fun _ => (1:ℝ))
  have hA : ∀ t, 0 ≤ A t := by
    intro t
    by_cases ht : t ∈ Icc a b <;> simp [A,ht]
  have hAi : Integrable A := by
    unfold A
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by simp [Real.volume_Icc])
  have hAs : ∫ t, A t = b-a := by
    unfold A
    rw [integral_indicator_const _ measurableSet_Icc, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    simp
  let f (t u : ℝ) := ∑ g, ∑ h, (curvatureWeightedKernel K M w t u g h)^2
  have hs (t u : ℝ) (h : 2*r < |u-t|) : f t u = 0 := by simp [f,curvatureWeightedKernel,hKs t u h]
  have hb (t u : ℝ) : |f t u| ≤ A t * (C^2*W^2) := by
    by_cases ht : t ∈ Icc a b
    · rw [show A t = 1 from indicator_of_mem ht _, one_mul,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine (curvatureWeightedKernel_sq_sum K M w hw hM t u).trans ?_
      have hKs' : K t u ^2 ≤ C^2 := sq_le_sq.mpr (by rw [abs_of_nonneg hC]; exact hKb t u)
      have hw0 (t : ℝ) : 0 ≤ ∑ g, w t g := Finset.sum_nonneg fun g _ => hw t g
      simpa only [pow_two,mul_assoc] using mul_le_mul (mul_le_mul hKs' (hwm t) (hw0 t) (sq_nonneg C))
        (hwm u) (hw0 u) (by positivity)
    · simp [f,curvatureWeightedKernel,hKt t u ht,A,Set.indicator_of_notMem ht]
  have h := stripIntegralBound f A r (C^2*W^2) hr (by positivity) hA hAi hs hb
  rw [hAs] at h
  exact (le_abs_self _).trans (h.trans_eq (by ring))


def normalizedColumn (w X : ℝ → G → ℝ) (t : ℝ) (g : G) : ℝ := X t g / √(w t g)

omit [Fintype G] in
theorem normalizedColumn_sq (w X : ℝ → G → ℝ) (hw : ∀ t g, 0 ≤ w t g) (t : ℝ) (g : G) :
    (normalizedColumn w X t g)^2 = (X t g)^2 / w t g := by
  unfold normalizedColumn
  rw [div_pow, Real.sq_sqrt (hw t g)]

omit [Fintype G] in
theorem curvatureWeightedKernel_normalizedColumn (K : ℝ → ℝ → ℝ) (M : G → G → ℝ) (w X Y : ℝ → G → ℝ)
    (hw : ∀ t g, 0 ≤ w t g) (hX : ∀ t g, w t g = 0 → X t g = 0)
    (hY : ∀ t g, w t g = 0 → Y t g = 0) (t u : ℝ) (g h : G) :
    curvatureWeightedKernel K M w t u g h * (normalizedColumn w X t g * normalizedColumn w Y u h) =
      K t u * M g h * (X t g * Y u h) := by
  unfold curvatureWeightedKernel normalizedColumn
  by_cases h0 : w t g = 0
  · simp [h0,hX t g h0]
  by_cases h1 : w u h = 0
  · simp [h1,hY u h h1]
  have hg : √(w t g) ≠ 0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne (hw t g) (Ne.symm h0))).ne'
  have hh : √(w u h) ≠ 0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne (hw u h) (Ne.symm h1))).ne'
  field_simp

end
end Novikov
