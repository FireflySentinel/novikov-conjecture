module

public import Novikov.Curvature.ConnectionExterior
public import Novikov.ChartMonomials

@[expose] public section

open MeasureTheory Set Filter Finset Novikov.PathCalculus
open scoped ContDiff BigOperators

namespace Novikov

noncomputable section

theorem chartCurvatureKernels_tau (L n ρ : ℝ) (J : ℕ) (s τ : ℝ) (j : Fin (J+1)) (t u : ℝ) :
    chartCurvatureKernels L n ρ J s τ j t u = τ*chartCurvatureKernels L n ρ J s 1 j t u := by
  refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [chartCurvatureKernels,shiftedScaledCurvatureKernel] <;> ring

theorem formCoordinateDerivs_const_mul (l : List ℤ) (a : ℝ) (f : (ℤ→ℝ)→ℝ) :
    formCoordinateDerivs l (fun v => a*f v) = fun v => a*formCoordinateDerivs l f v := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [formCoordinateDerivs,ih]
    funext v
    unfold Gr.pd
    rw [deriv_const_mul_field]

theorem formCoordinateDerivs_CD (l : List ℤ) (f : (ℤ→ℝ)→ℝ) (hf : Gr.CD ∞ f) :
    Gr.CD ∞ (formCoordinateDerivs l f) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact ih.pd (by simp) i

theorem formCoordinateDerivs_cut_smooth {d : ℕ} (l : List ℤ) (f : (ℤ→ℝ)→ℝ) (hf : Gr.CD ∞ f) :
    ContDiff ℝ ∞ (fun v : Fin d→ℝ => formCoordinateDerivs l f (cutCoordinates v)) := by
  apply (formCoordinateDerivs_CD l f hf).contDiff_comp (chartAxes d) 0
  · intro v i hi
    unfold cutCoordinates
    rw [dite_eq_right]
    · rfl
    · intro h; exact hi (Finset.mem_Ico.mpr ⟨h.1,by omega⟩)
  · intro i hi
    have hi' := Finset.mem_Ico.mp hi
    let j : Fin d := ⟨i.toNat,by omega⟩
    have h : (j.val:ℤ)=i := by dsimp [j]; omega
    rw [← h]
    simp only [cutCoordinates_axis]
    exact contDiff_pi.mp contDiff_id j

variable {G : Type*} [Group G] [PseudoMetricSpace G] [DecidableEq G]

namespace CurvatureParameters

omit [Group G] in
theorem theta_tau (p : CurvatureParameters G) {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ) (τ : ℝ) (i : Fin d) :
    p.theta b v τ i = τ*p.theta b v 1 i := by
  unfold theta chartGlobalThetaCoefficient
  simp_rw [chartCurvatureKernels_tau p.L p.n p.ρ p.J 0 τ]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [mul_assoc,integral_const_mul,mul_neg]

omit [Group G] in
theorem coeff_tau (p : CurvatureParameters G) (τ : ℝ) (d : ℕ) (b : Fin (d+1)→G) (w : ℤ→ℝ) (i : ℤ) :
    p.coeff τ d b w i = τ*p.coeff 1 d b w i := by
  unfold coeff
  split_ifs
  · exact p.theta_tau _ _ _ _
  · ring

theorem form_tau (p : CurvatureParameters G) (τ : Set.Icc (0:ℝ) 1) (d : ℕ) (b : Fin (d+1)→G) (w : ℤ→ℝ) :
    (p.connection τ).form d b w = (τ:ℝ) • (p.connection ⟨1,by norm_num⟩).form d b w := by
  change Gr.oneForm (p.coeff τ d b w) = (τ:ℝ) • Gr.oneForm (p.coeff 1 d b w)
  rw [← Gr.oneForm_smul]
  congr 1
  funext i
  exact p.coeff_tau _ _ _ _ _

theorem form_coefficient_smooth (p : CurvatureParameters G) (τ : Set.Icc (0:ℝ) 1) (d : ℕ) (b : Fin (d+1)→G) (I : Finset ℤ) :
    Gr.CD ∞ (fun w => (p.connection τ).form d b w I) := by
  have hτ : |(τ:ℝ)|≤1 := by rw [abs_of_nonneg τ.property.1]; exact τ.property.2
  change Gr.CD ∞ (fun w => Gr.oneForm (p.coeff τ d b w) I)
  simp only [Gr.oneForm_apply]
  refine Gr.CD.sum fun i _ => ?_
  by_cases h : I={i}
  · simp only [h,ite_true]
    exact p.coeff_smooth hτ d b i
  · simp only [h,ite_false]
    exact Gr.CD.const _

theorem connection_continuousDerivs (p : CurvatureParameters G) (d : ℕ) (b : Fin (d+1)→G) (I : Finset ℤ) (l : List ℤ) :
    Continuous (fun z : Set.Icc (0 : ℝ) 1 × (Fin d → ℝ) =>
      formCoordinateDerivs l (fun w => (p.connection z.1).form d b w I) (cutCoordinates z.2)) := by
  let τ₁ : Set.Icc (0:ℝ) 1 := ⟨1,by norm_num⟩
  let f (w : ℤ→ℝ) := (p.connection τ₁).form d b w I
  have he (τ : Set.Icc (0:ℝ) 1) : (fun w => (p.connection τ).form d b w I) = fun w => (τ:ℝ)*f w := by
    funext w
    exact congrArg (fun a : Gr ℝ => a I) (p.form_tau τ d b w)
  simp_rw [he,formCoordinateDerivs_const_mul]
  exact (continuous_subtype_val.comp continuous_fst).mul ((formCoordinateDerivs_cut_smooth l f (p.form_coefficient_smooth τ₁ d b I)).continuous.comp continuous_snd)

end CurvatureParameters
end
end Novikov
