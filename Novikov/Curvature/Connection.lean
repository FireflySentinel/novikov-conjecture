module

public import NovikovDefinitions.Curvature

public import Novikov.Curvature.GlobalChart
public import Novikov.Curvature.Equivariance
public import Novikov.PathTests

@[expose] public section

open MeasureTheory Set Filter Finset Novikov.PathCalculus
open scoped BigOperators ContDiff

namespace Novikov

noncomputable section

variable {G : Type*} [PseudoMetricSpace G] [DecidableEq G]

namespace CurvatureParameters

theorem theta_smooth (p : CurvatureParameters G) {d : ℕ} (b : Fin (d+1) → G) {τ : ℝ} (hτ : |τ| ≤ 1) (i : Fin d) :
    ContDiff ℝ ∞ (fun v : Fin d → ℝ => p.theta b v τ i) := by
  let S := labelNeighbourhood p.r p.balls b
  have hS (i : Fin (d+1)) (g : G) (h : dist g (b i)<6*p.r) : g∈S := labelNeighbourhood_mem p.r p.balls b i h
  let hb (i : Fin (d+1)) : b i∈S := hS i (b i) (by rw [dist_self]; exact mul_pos (by norm_num) p.r_pos)
  have he : (fun v => p.theta b v τ i) = fun v => chartThetaCoefficient (restrictedChartLabels S b hb) v
      p.r p.L p.n p.ρ p.CG p.ηstar p.J p.eta_pos p.lambda_pos 0 τ i := by
    funext v
    exact chartGlobalThetaCoefficient_restrict b v p.r p.L p.n p.ρ p.CG p.ηstar p.L_pos p.n_pos p.J p.r_pos p.eta_pos p.lambda_pos p.balls S hS 0 τ i
  rw [he]
  exact chartThetaCoefficient_smooth _ p.r p.L p.n p.ρ p.CG p.ηstar p.L_pos p.n_pos p.rho_pos p.rho_bound p.J p.last_bound p.eta_pos p.lambda_pos 0 τ hτ i

theorem theta_snoc_zero (p : CurvatureParameters G) {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ)
    (g : G) (τ : ℝ) (i : Fin d) :
    p.theta (Fin.snoc b g) (Fin.snoc v 0) τ i.castSucc = p.theta b v τ i :=
  chartGlobalThetaCoefficient_snoc_zero b v g p.r p.L p.n p.ρ p.CG p.ηstar p.L_pos p.n_pos p.rho_pos p.rho_bound p.J p.last_bound p.r_pos p.eta_pos p.lambda_pos p.balls τ i

theorem coeff_smooth (p : CurvatureParameters G) {τ : ℝ} (hτ : |τ| ≤ 1) (d : ℕ) (b : Fin (d+1) → G) (i : ℤ) :
    Gr.CD ∞ (fun v => p.coeff τ d b v i) := by
  by_cases hi : 0 ≤ i ∧ i < (d:ℤ)
  · simp only [coeff,hi]
    apply Gr.CD.comp (p.theta_smooth b hτ _)
    intro S v
    exact contDiff_pi.mpr fun k => Gr.contDiff_updateFinset_apply S v (k.val:ℤ)
  · simp only [coeff,hi,dite_false]
    exact Gr.CD.const _

variable [Group G]

theorem coeff_zeroFace (p : CurvatureParameters G) (τ : ℝ) (d : ℕ) (b : Fin (d+1) → G) :
    evalAtTime (d:ℤ) 0 (horizontal (d:ℤ) (fun w => Gr.oneForm (p.coeff τ (d+1) (Fin.snoc b 1) w))) =
      fun w => Gr.oneForm (p.coeff τ d b w) := by
  classical
  funext w
  ext I
  simp only [evalAtTime,horizontal,Gr.omitAxis_apply]
  by_cases hI : I.card=1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hI
    simp only [Finset.mem_singleton,Gr.oneForm_singleton]
    by_cases hi : (d:ℤ)=i
    · subst i
      simp [coeff]
    · rw [ite_eq_right hi]
      by_cases hj : 0 ≤ i ∧ i < (d:ℤ)
      · have hj' : 0 ≤ i ∧ i < ((d+1:ℕ):ℤ) := by omega
        unfold coeff
        rw [dite_eq_left hj',dite_eq_left hj]
        have he : (fun k : Fin (d+1) => Function.update w (d:ℤ) 0 (k.val:ℤ)) = Fin.snoc (fun k : Fin d => w (k.val:ℤ)) 0 := by
          funext k
          refine Fin.lastCases ?_ (fun l => ?_) k
          · simp
          · rw [Fin.val_castSucc,Fin.snoc_castSucc,Function.update_of_ne (show (l.val:ℤ)≠d by exact_mod_cast l.isLt.ne)]
        rw [he]
        have hk : (⟨i.toNat,by omega⟩ : Fin (d+1)) = (⟨i.toNat,by omega⟩ : Fin d).castSucc := Fin.ext rfl
        rw [hk,p.theta_snoc_zero]
      · have hj' : ¬(0 ≤ i ∧ i < ((d+1:ℕ):ℤ)) := by omega
        unfold coeff
        rw [dite_eq_right hj',dite_eq_right hj]
  · rw [Gr.oneForm_of_card_ne _ hI,Gr.oneForm_of_card_ne _ hI]
    split_ifs <;> rfl

def connection (p : CurvatureParameters G) (τ : Set.Icc (0:ℝ) 1) : ChartConnection G where
  coeff := p.coeff τ
  smooth := p.coeff_smooth (by rw [abs_of_nonneg τ.property.1]; exact τ.property.2)
  zeroFace := p.coeff_zeroFace τ

theorem connection_finiteAxes (p : CurvatureParameters G) (τ : Set.Icc (0:ℝ) 1) :
    chartFiniteAxes (fun d b => (p.connection τ).form d b) := by
  intro d b v I hI
  by_cases h : I.card=1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h
    have hi : i∉chartAxes d := by simpa using hI
    have hn : ¬(0 ≤ i ∧ i < (d:ℤ)) := by simpa [chartAxes,Finset.mem_Ico] using hi
    simp [ChartConnection.form,connection,coeff,hn]
  · exact Gr.oneForm_of_card_ne _ h

theorem connection_finiteDependence (p : CurvatureParameters G) (τ : Set.Icc (0:ℝ) 1) :
    chartFiniteDependence (fun d b => (p.connection τ).form d b) := by
  intro d b v w h
  have he : (fun k : Fin d => v (k.val:ℤ)) = fun k => w (k.val:ℤ) := by
    funext k
    apply h
    change (k.val:ℤ)∈Finset.Ico 0 (d:ℤ)
    exact Finset.mem_Ico.2 ⟨by positivity,by exact_mod_cast k.isLt⟩
  unfold ChartConnection.form
  apply congrArg Gr.oneForm
  funext i
  change p.coeff τ d b v i = p.coeff τ d b w i
  simp only [coeff]
  split_ifs with hi
  · rw [he]
  · rfl

theorem connection_flat (p : CurvatureParameters G) (d : ℕ) (b : Fin (d+1) → G) (v : ℤ → ℝ) (i : ℤ) :
    (p.connection ⟨0,by norm_num⟩).coeff d b v i=0 := by
  change p.coeff 0 d b v i=0
  unfold coeff
  split_ifs
  · unfold theta chartGlobalThetaCoefficient
    refine Finset.sum_eq_zero fun j _ => ?_
    have h (t u : ℝ) : chartCurvatureKernels p.L p.n p.ρ p.J 0 0 j t u=0 := by
      refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [chartCurvatureKernels,shiftedScaledCurvatureKernel]
    simp [h]
  · rfl


theorem connection_invariant (p : CurvatureParameters G)
    (hdist : ∀ g x y : G, dist (g*x) (g*y)=dist x y) (τ : Set.Icc (0:ℝ) 1)
    (g : G) (d : ℕ) (b : Fin (d+1) → G) (v : ℤ → ℝ) (i : ℤ) :
    (p.connection τ).coeff d (fun k => g*b k) v i = (p.connection τ).coeff d b v i := by
  change p.coeff τ d (fun k => g*b k) v i = p.coeff τ d b v i
  unfold coeff
  split_ifs with hi
  · unfold theta
    exact chartGlobalThetaCoefficient_relabel b _ p.r p.L p.n p.ρ p.CG p.ηstar p.J p.r_pos p.eta_pos p.lambda_pos p.balls 0 τ _
      (Equiv.mulLeft g) (hdist g)
  · rfl

end CurvatureParameters
end
end Novikov
