module

public import Novikov.Curvature.Connection

@[expose] public section

open MeasureTheory Set Filter Finset Novikov.PathCalculus
open scoped BigOperators ContDiff

namespace Novikov

noncomputable section

variable {G : Type*} [Group G] [PseudoMetricSpace G] [DecidableEq G]
  [MeasurableSpace G] [MeasurableSingletonClass G]

namespace CurvatureParameters

def siteSet (p : CurvatureParameters G) {d : ℕ} (b : Fin (d+1) → G) : Finset G := labelNeighbourhood p.r p.balls b

def siteLabels (p : CurvatureParameters G) {d : ℕ} (b : Fin (d+1) → G) : Fin (d+1) → p.siteSet b :=
  restrictedChartLabels (p.siteSet b) b (fun i => labelNeighbourhood_mem p.r p.balls b i (by rw [dist_self]; exact mul_pos (by norm_num) p.r_pos))

omit [Group G] [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem theta_site (p : CurvatureParameters G) {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ) (τ : ℝ) (i : Fin d) :
    p.theta b v τ i = chartThetaCoefficient (p.siteLabels b) v p.r p.L p.n p.ρ p.CG p.ηstar p.J p.eta_pos p.lambda_pos 0 τ i :=
  chartGlobalThetaCoefficient_restrict b v p.r p.L p.n p.ρ p.CG p.ηstar p.L_pos p.n_pos p.J p.r_pos p.eta_pos p.lambda_pos p.balls
    (p.siteSet b) (fun i _g h => labelNeighbourhood_mem p.r p.balls b i h) 0 τ i

theorem deriv_update_line {d : ℕ} (f : (Fin d → ℝ) → ℝ) (v : Fin d → ℝ) (i : Fin d) :
    deriv (fun q => f (Function.update v i q)) (v i) = deriv (fun q : ℝ => f (v+q•cutBasis i)) 0 := by
  let g (q : ℝ) := f (v+q•cutBasis i)
  have he : (fun q => f (Function.update v i q)) = fun q => g (q-v i) := by
    funext q
    unfold g
    congr 1
    funext k
    by_cases hk : k=i
    · subst k; simp [cutBasis]
    · simp [Function.update_of_ne hk,cutBasis,Pi.single_eq_of_ne hk]
  rw [he]
  simpa only [sub_eq_add_neg,add_neg_cancel,g] using deriv_comp_add_const g (-(v i)) (v i)

omit [Group G] [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem coeff_pd_site (p : CurvatureParameters G) (τ : ℝ) {d : ℕ} (b : Fin (d+1) → G)
    (w : ℤ → ℝ) (i l : Fin d) :
    Gr.pd (i.val:ℤ) (fun w => p.coeff τ d b w (l.val:ℤ)) w =
      deriv (fun q : ℝ => chartThetaCoefficient (p.siteLabels b) ((fun k : Fin d => w (k.val:ℤ))+q•cutBasis i)
        p.r p.L p.n p.ρ p.CG p.ηstar p.J p.eta_pos p.lambda_pos 0 τ l) 0 := by
  let v (k : Fin d) := w (k.val:ℤ)
  let f (v : Fin d→ℝ) := chartThetaCoefficient (p.siteLabels b) v p.r p.L p.n p.ρ p.CG p.ηstar p.J p.eta_pos p.lambda_pos 0 τ l
  have he : (fun q => p.coeff τ d b (Function.update w (i.val:ℤ) q) (l.val:ℤ)) = fun q => f (Function.update v i q) := by
    funext q
    have hl : 0 ≤ (l.val:ℤ) ∧ (l.val:ℤ) < (d:ℤ) := ⟨by positivity,by exact_mod_cast l.isLt⟩
    unfold coeff
    rw [dite_eq_left hl]
    have hl' : (⟨(l.val:ℤ).toNat,by omega⟩ : Fin d) = l := Fin.ext (by simp)
    rw [hl',p.theta_site]
    unfold f
    congr 1
    funext k
    by_cases hk : k=i
    · subst k; simp [v]
    · have hn : (k.val:ℤ) ≠ (i.val:ℤ) := by intro h; exact hk (Fin.ext (by exact_mod_cast h))
      simp [Function.update_of_ne hn,Function.update_of_ne hk,v]
  unfold Gr.pd
  rw [he]
  exact deriv_update_line f v i

theorem connection_curvature_entry (p : CurvatureParameters G) (τ : Set.Icc (0:ℝ) 1) {d : ℕ}
    (b : Fin (d+1) → G) (w : ℤ → ℝ) (i l : Fin d) (hil : i<l) :
    Gr.d ((p.connection τ).form d b) w {(i.val:ℤ),(l.val:ℤ)} =
      ∑ j : Fin (p.J+1), (cutPairIntegral (chartCurvatureKernels p.L p.n p.ρ p.J 0 τ j) (chartCurvatureMatrices p.r p.J j)
        (chartCurvatureColumns (p.siteLabels b) (fun k => w (k.val:ℤ)) p.r p.L p.n p.CG p.ηstar p.J p.eta_pos p.lambda_pos j i)
        (chartCurvatureColumns (p.siteLabels b) (fun k => w (k.val:ℤ)) p.r p.L p.n p.CG p.ηstar p.J p.eta_pos p.lambda_pos j l) -
        cutPairIntegral (chartCurvatureKernels p.L p.n p.ρ p.J 0 τ j) (chartCurvatureMatrices p.r p.J j)
        (chartCurvatureColumns (p.siteLabels b) (fun k => w (k.val:ℤ)) p.r p.L p.n p.CG p.ηstar p.J p.eta_pos p.lambda_pos j l)
        (chartCurvatureColumns (p.siteLabels b) (fun k => w (k.val:ℤ)) p.r p.L p.n p.CG p.ηstar p.J p.eta_pos p.lambda_pos j i)) := by
  have hτ : |(τ:ℝ)| ≤ 1 := by rw [abs_of_nonneg τ.property.1]; exact τ.property.2
  have hc (z : ℤ) : Gr.CD 1 (fun w => p.coeff τ d b w z) := (p.coeff_smooth hτ d b z).of_le (by simp)
  change Gr.d (fun w => Gr.oneForm (p.coeff τ d b w)) w _ = _
  rw [Gr.d_oneForm hc,Gr.twoForm_pair _ (by exact_mod_cast hil),p.coeff_pd_site τ b w i l,p.coeff_pd_site τ b w l i]
  exact chartThetaCoefficient_exterior (p.siteLabels b) _ p.r p.L p.n p.ρ p.CG p.ηstar p.L_pos p.n_pos p.rho_pos p.rho_bound
    p.J p.last_bound p.eta_pos p.lambda_pos 0 τ hτ i l

end CurvatureParameters
end
end Novikov
