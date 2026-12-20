module

public import NovikovDefinitions.Curvature

public import Novikov.Curvature.WindowMeasure
public import Novikov.Curvature.WeightedKernelMeasure

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators

namespace Novikov

noncomputable section

theorem curvatureTimeKernel_measurable {δ : ℕ → ℝ} (hδ : ∀ j, 0 < δ j) (J j : ℕ) :
    Measurable (Function.uncurry (curvatureTimeKernel δ J j)) := by
  let : IsProbabilityMeasure (curvatureWindows δ J (j+1)) := curvatureWindowAux_probability hδ J (J-(j+1))
  exact timeKernel_measurable _ _ (Cdf.mo_cont _).measurable


theorem shiftedCurvatureKernel_bound {δ : ℕ → ℝ} (hδ : ∀ j, 0 < δ j) {J j : ℕ} (hj : j<J)
    (s τ : ℝ) (hτ : |τ| ≤ 1) (t u : ℝ) :
    |shiftedScaledCurvatureKernel δ J j s τ 1 t u| ≤ (δ J*Cdf.bumpSquareMass)⁻¹ := by
  unfold shiftedScaledCurvatureKernel
  rw [div_one,abs_mul]
  exact (mul_le_mul_of_nonneg_left (curvatureTimeKernel_bound hδ J j hj (t-s) (u-s)) (abs_nonneg _)).trans
    (mul_le_of_le_one_left (inv_nonneg.mpr (mul_nonneg (hδ J).le Cdf.bumpSquareMass_pos.le)) hτ)

theorem shiftedCurvatureKernel_support {δ : ℕ → ℝ} (hδ : ∀ j, 0 < δ j) (J j : ℕ) (s τ t u : ℝ)
    (h : 2*δ (j+1) < |u-t|) : shiftedScaledCurvatureKernel δ J j s τ 1 t u = 0 := by
  unfold shiftedScaledCurvatureKernel
  have hs : 2*δ (j+1) < |u-s-(t-s)| := by simpa only [show u-s-(t-s)=u-t by ring] using h
  rw [curvatureTimeKernel_support hδ J j hs,mul_zero,zero_div]

variable {G : Type*} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]

theorem shiftedScaledCurvatureKernel_L2 {δ : ℕ → ℝ} (hδ : ∀ j, 0 < δ j) (J j : ℕ) (hj : j<J)
    (hwindow : (∑ i ∈ Finset.range (J-(j+1)), δ (J-i)) + δ (j+1) ≤ 1/2)
    (s τ q : ℝ) (hτ : |τ| ≤ 1) (hq : 0 < q) (M : G → G → ℝ) (hM : ∀ g h, |M g h| ≤ 1)
    (w : ℝ → G → ℝ) (hw : ∀ t g, 0 ≤ w t g) (hwm : ∀ g, Measurable (fun t => w t g))
    (W : ℝ) (hW : 0 ≤ W) (hWm : ∀ t, ∑ g,w t g ≤ W) :
    let K := shiftedScaledCurvatureKernel δ J j s τ q
    MemLp (cutWeightedKernel K M w) 2 (cutKernelMeasure.prod cutKernelMeasure) ∧
    ∫ z, (cutWeightedKernel K M w z)^2 ∂(cutKernelMeasure.prod cutKernelMeasure) ≤
      4*δ (j+1)*(((δ J*Cdf.bumpSquareMass)⁻¹)/q)^2*W^2 := by
  let K := shiftedScaledCurvatureKernel δ J j s τ q
  let C := ((δ J*Cdf.bumpSquareMass)⁻¹)/q
  have hC : 0 ≤ C := by dsimp [C]; exact div_nonneg (inv_nonneg.mpr (mul_nonneg (hδ J).le Cdf.bumpSquareMass_pos.le)) hq.le
  have hKm : Measurable (Function.uncurry K) := by
    unfold K shiftedScaledCurvatureKernel Function.uncurry
    have hm : Measurable (fun z : ℝ×ℝ => curvatureTimeKernel δ J j (z.1-s) (z.2-s)) :=
      (curvatureTimeKernel_measurable hδ J j).comp ((measurable_fst.sub measurable_const).prodMk (measurable_snd.sub measurable_const))
    exact (measurable_const.mul hm).div_const q
  have hKb (t u : ℝ) : |K t u| ≤ C := by
    unfold K shiftedScaledCurvatureKernel C
    rw [abs_div,abs_of_pos hq,abs_mul]
    refine div_le_div_of_nonneg_right ?_ hq.le
    exact (mul_le_mul_of_nonneg_left (curvatureTimeKernel_bound hδ J j hj (t-s) (u-s)) (abs_nonneg τ)).trans
      (mul_le_of_le_one_left (inv_nonneg.mpr (mul_nonneg (hδ J).le Cdf.bumpSquareMass_pos.le)) hτ)
  have hKs (t u : ℝ) (h : 2*δ (j+1) < |u-t|) : K t u = 0 := by
    have hs : 2*δ (j+1) < |u-s-(t-s)| := by simpa only [show u-s-(t-s)=u-t by ring] using h
    simp [K,shiftedScaledCurvatureKernel,curvatureTimeKernel_support hδ J j hs]
  have hKt (t u : ℝ) (ht : t ∉ Icc (s-1) s) : K t u = 0 := by
    have h : (1/2:ℝ) < |t-s-(-1/2)| := by
      by_contra! hh
      have hh' := abs_le.mp hh
      exact ht ⟨by linarith [hh'.1],by linarith [hh'.2]⟩
    simp [K,shiftedScaledCurvatureKernel,curvatureTimeKernel_window_support hδ J j (hwindow.trans_lt h)]
  refine ⟨cutWeightedKernel_memLp K M w hw hM hKm hwm (hδ _).le hC hW hWm hKb hKs hKt,?_⟩
  have h := cutWeightedKernel_square_integral K M w hw hM hKm hwm (hδ _).le hC hW
    (show s - 1 ≤ s by linarith) hWm hKb hKs hKt
  refine h.trans_eq ?_
  dsimp [C]
  ring

theorem shiftedScaledCurvatureKernel_intermediate {δ : ℕ → ℝ} (hδ : ∀ j, 0 < δ j) (J j : ℕ) (hj : j<J)
    (hwindow : (∑ i ∈ Finset.range (J-(j+1)), δ (J-i)) + δ (j+1) ≤ 1/2)
    (s τ : ℝ) (hτ : |τ| ≤ 1) (M : G → G → ℝ) (hM : ∀ g h, |M g h| ≤ 1)
    (w : ℝ → G → ℝ) (hw : ∀ t g, 0 ≤ w t g) (hwm : ∀ g, Measurable (fun t => w t g))
    (W : ℝ) (hW : 0 ≤ W) (hWm : ∀ t, ∑ g,w t g ≤ W) :
    let K := shiftedScaledCurvatureKernel δ J j s τ ((1+(j:ℝ))*√(δ (j+1)))
    MemLp (cutWeightedKernel K M w) 2 (cutKernelMeasure.prod cutKernelMeasure) ∧
    ∫ z, (cutWeightedKernel K M w z)^2 ∂(cutKernelMeasure.prod cutKernelMeasure) ≤
      4*((δ J*Cdf.bumpSquareMass)⁻¹)^2*W^2/(1+(j:ℝ))^2 := by
  let q := (1+(j:ℝ))*√(δ (j+1))
  have hq : 0 < q := mul_pos (by positivity) (Real.sqrt_pos.2 (hδ _))
  have hh := shiftedScaledCurvatureKernel_L2 hδ J j hj hwindow s τ q hτ hq M hM w hw hwm W hW hWm
  refine ⟨hh.1,hh.2.trans_eq ?_⟩
  dsimp [q]
  rw [div_pow,mul_pow,Real.sq_sqrt (hδ _).le]
  field_simp [ne_of_gt (hδ (j+1))]

end
end Novikov
