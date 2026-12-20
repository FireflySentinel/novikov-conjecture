module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace Novikov

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def cutDerivative (f : E → ℝ) (x v : E) : ℝ := fderiv ℝ f x v

theorem cutDerivative_derivative {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v w : E) :
    fderiv ℝ (fun y => cutDerivative f y v) x w = fderiv ℝ (fderiv ℝ f) x w v := by
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  unfold cutDerivative
  rw [fderiv_clm_apply hf' (differentiableAt_const v)]
  simp

theorem cutDerivative_differentiable {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v : E) :
    DifferentiableAt ℝ (fun y => cutDerivative f y v) x := by
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  unfold cutDerivative
  exact hf'.clm_apply (differentiableAt_const v)

theorem exteriorDerivative_scalarPair {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : Differentiable ℝ g)
    (x v w : E) :
    fderiv ℝ (fun y => cutDerivative f y w * g y) x v -
      fderiv ℝ (fun y => cutDerivative f y v * g y) x w =
      cutDerivative f x w * cutDerivative g x v - cutDerivative f x v * cutDerivative g x w := by
  rw [fderiv_fun_mul (cutDerivative_differentiable hf x w) (hg x),
    fderiv_fun_mul (cutDerivative_differentiable hf x v) (hg x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [cutDerivative_derivative hf, cutDerivative_derivative hf]
  have hsym := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by norm_num)
  rw [hsym.eq v w]
  unfold cutDerivative
  ring

variable {G : Type*} [Fintype G]

def curvatureOneFormAtTimes (M : G → G → ℝ) (Y Z : G → E → ℝ) (x v : E) : ℝ :=
  ∑ g, ∑ h, M g h * (cutDerivative (Y g) x v * Z h x)

theorem exteriorDerivative_pairing {M : G → G → ℝ} {Y Z : G → E → ℝ}
    (hY : ∀ g, ContDiff ℝ 2 (Y g)) (hZ : ∀ h, Differentiable ℝ (Z h)) (x v w : E) :
    fderiv ℝ (fun q => curvatureOneFormAtTimes M Y Z q w) x v -
      fderiv ℝ (fun q => curvatureOneFormAtTimes M Y Z q v) x w =
      ∑ g, ∑ h, M g h * (cutDerivative (Y g) x w * cutDerivative (Z h) x v -
        cutDerivative (Y g) x v * cutDerivative (Z h) x w) := by
  classical
  have hd (a : E) (g h : G) : DifferentiableAt ℝ (fun q => M g h * (cutDerivative (Y g) q a * Z h q)) x :=
    (differentiableAt_const _).mul ((cutDerivative_differentiable (hY g) x a).mul (hZ h x))
  have hf (a b : E) : fderiv ℝ (fun q => curvatureOneFormAtTimes M Y Z q a) x b =
      ∑ g, ∑ h, M g h * fderiv ℝ (fun q => cutDerivative (Y g) q a * Z h q) x b := by
    unfold curvatureOneFormAtTimes
    rw [fderiv_fun_sum (fun g _ => DifferentiableAt.fun_sum (fun h _ => hd a g h))]
    simp only [sum_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [fderiv_fun_sum (fun h _ => hd a g h)]
    simp only [sum_apply]
    refine Finset.sum_congr rfl fun h _ => ?_
    let f : E → ℝ := fun q => cutDerivative (Y g) q a * Z h q
    have hF : DifferentiableAt ℝ f x := (cutDerivative_differentiable (hY g) x a).mul (hZ h x)
    change (fderiv ℝ (fun q => M g h * f q) x) b = M g h * (fderiv ℝ f x) b
    rw [fderiv_const_mul hF (M g h)]
    simp
  rw [hf w v, hf v w, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← mul_sub, exteriorDerivative_scalarPair (hY g) (hZ h)]

end
end Novikov
