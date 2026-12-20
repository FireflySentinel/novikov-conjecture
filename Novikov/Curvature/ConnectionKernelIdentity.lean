module

public import Novikov.Curvature.DirectionalKernelIdentity
public import Novikov.PathFullMotionBound

@[expose] public section

open MeasureTheory Set Filter Finset Novikov.PathCalculus
open scoped BigOperators ContDiff

namespace Novikov

noncomputable section

variable {G : Type*} [Group G] [PseudoMetricSpace G] [DecidableEq G]
  [MeasurableSpace G] [MeasurableSingletonClass G]

namespace CurvatureParameters

def directionalPair (p : CurvatureParameters G) {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ) (τ : ℝ) (a u : Option (Fin d→ℝ)) : ℝ :=
  chartDirectionalPairIntegral (p.siteLabels b) v p.r p.L p.n p.ρ p.CG p.ηstar p.J p.eta_pos p.lambda_pos τ a u

omit [Group G] [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem theta_directionalPair (p : CurvatureParameters G) {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ) (τ : ℝ) (i : Fin d) :
    p.theta b v τ i = -p.directionalPair b v τ (some (cutBasis i)) none := by
  rw [p.theta_site]
  exact chartThetaCoefficient_pairIntegral _ _ _ _ _ _ _ _ p.L_pos p.n_pos _ _ _ τ i

omit [Group G] in
theorem curvatureEntry_directionalPair (p : CurvatureParameters G) {d : ℕ} (τ : Set.Icc (0:ℝ) 1) (b : Fin (d+1)→G) (w : ℤ→ℝ) (i l : Fin d) :
    p.curvaturePairEntry τ b w i l = p.directionalPair b (fun k=>w (k.val:ℤ)) τ (some (cutBasis i)) (some (cutBasis l)) -
      p.directionalPair b (fun k=>w (k.val:ℤ)) τ (some (cutBasis l)) (some (cutBasis i)) := by
  have hτ : |(τ:ℝ)|≤1 := by rw [abs_of_nonneg τ.property.1]; exact τ.property.2
  unfold curvaturePairEntry directionalPair
  rw [chartDirectionalPairIntegral_cutPair _ _ _ _ _ _ _ _ p.L_pos p.n_pos p.rho_pos p.rho_bound _ p.last_bound _ _ τ hτ,
      chartDirectionalPairIntegral_cutPair _ _ _ _ _ _ _ _ p.L_pos p.n_pos p.rho_pos p.rho_bound _ p.last_bound _ _ τ hτ,←Finset.sum_sub_distrib]
  simp_rw [optionalFieldDerivative_cutBasis _ _ _ _ _ _ _ p.L_pos p.n_pos]

theorem connection_curvature_beta_directionalPair (p : CurvatureParameters G) (τ : Set.Icc (0:ℝ) 1) {d : ℕ}
    (b : Fin (d+1)→G) (w : ℤ→ℝ) (l : Fin d) :
    -(Gr.interior (chartAxes d) (Gr.d ((p.connection τ).form d b) w)) {(l.val:ℤ)} =
    p.directionalPair b (fun k=>w (k.val:ℤ)) τ (some cutMotion) (some (cutBasis l)) -
    p.directionalPair b (fun k=>w (k.val:ℤ)) τ (some (cutBasis l)) (some cutMotion) := by
  have hτ : |(τ:ℝ)|≤1 := by rw [abs_of_nonneg τ.property.1]; exact τ.property.2
  rw [p.connection_curvature_beta τ b w l]
  exact chartCurvatureBeta_pairIntegral _ _ _ _ _ _ _ _ p.L_pos p.n_pos p.rho_pos p.rho_bound _ p.last_bound _ _ τ hτ l

theorem connection_theta_motion_directionalPair (p : CurvatureParameters G) (τ : Set.Icc (0:ℝ) 1) {d : ℕ}
    (b : Fin (d+1)→G) (w : ℤ→ℝ) :
    -(Gr.interior (chartAxes d) ((p.connection τ).form d b w)) ∅ =
    -p.directionalPair b (fun k=>w (k.val:ℤ)) τ (some cutMotion) none := by
  have hτ : |(τ:ℝ)|≤1 := by rw [abs_of_nonneg τ.property.1]; exact τ.property.2
  rw [Gr.interior_apply,Gr.sum_apply,axes_range,Finset.sum_image (fun _ _ _ _ h=>Fin.ext (by exact_mod_cast h))]
  simp only [Gr.ins_apply,Finset.notMem_empty,ite_false,Finset.insert_empty,Finset.filter_singleton,lt_irrefl,Finset.card_empty,pow_zero,one_zsmul]
  change -(∑ i : Fin d,Gr.oneForm (p.coeff τ d b w) {(i.val:ℤ)}) = _
  simp only [Gr.oneForm_singleton]
  have he (i : Fin d) : p.coeff τ d b w (i.val:ℤ)=p.theta b (fun k=>w (k.val:ℤ)) τ i := by
    unfold coeff
    rw [dite_eq_left (show 0≤(i.val:ℤ) ∧ (i.val:ℤ)<(d:ℤ) from ⟨by positivity,by exact_mod_cast i.isLt⟩)]
    congr
  simp_rw [he,p.theta_directionalPair]
  rw [Finset.sum_neg_distrib,neg_neg]
  let v := fun k : Fin d=>w (k.val:ℤ)
  unfold directionalPair
  simp_rw [chartDirectionalPairIntegral_cutPair _ _ _ _ _ _ _ _ p.L_pos p.n_pos p.rho_pos p.rho_bound _ p.last_bound _ _ τ hτ]
  rw [Finset.sum_comm,←Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _=>?_
  simp_rw [optionalFieldDerivative_cutBasis _ _ _ _ _ _ _ p.L_pos p.n_pos,optionalFieldDerivative_cutMotion _ _ _ _ _ _ _ p.L_pos p.n_pos]
  let K := chartCurvatureKernels p.L p.n p.ρ p.J 0 τ j
  let M := chartCurvatureMatrices (G:=p.siteSet b) p.r p.J j
  let Y := fun x : (Fin d→ℝ)×ℝ=>fun g : p.siteSet b=>chartCurvatureFields (p.siteLabels b) p.r p.L p.n p.CG p.ηstar p.J p.eta_pos p.lambda_pos j g x
  let X (i : Fin d) := chartCurvatureColumns (p.siteLabels b) v p.r p.L p.n p.CG p.ηstar p.J p.eta_pos p.lambda_pos j i
  have hY : ContDiff ℝ ∞ Y := contDiff_pi.mpr fun g=>chartCurvatureFields_smooth (p.siteLabels b) p.r p.L p.n p.CG p.ηstar p.L_pos p.n_pos p.J p.eta_pos p.lambda_pos j g
  have hX (i : Fin d) : Continuous (X i) := chartCurvatureColumns_continuous (p.siteLabels b) v p.r p.L p.n p.CG p.ηstar p.L_pos p.n_pos p.J p.eta_pos p.lambda_pos j i
  have hYt : Continuous (fun t=>Y (v,t)) := hY.continuous.comp (continuous_const.prodMk continuous_id)
  have hM (g h : p.siteSet b) : |M g h|≤1 := by
    dsimp only [M]
    refine Fin.lastCases ?_ (fun k=>?_) j
    · simp [chartCurvatureMatrices]; split_ifs <;> norm_num
    · simp [chartCurvatureMatrices,show k.val<p.J from k.isLt,abs_of_nonneg (scoreMatrix_nonneg _ _ _),scoreMatrix_le_one]
  obtain ⟨B,hB,hKm,hKb,hKs⟩ := chartCurvatureKernel_supportBound p.L_pos p.n_pos p.rho_pos p.rho_bound p.J p.last_bound 0 τ hτ j
  have hvel : chartCurvatureVelocity (p.siteLabels b) v p.r p.L p.n p.CG p.ηstar p.J p.eta_pos p.lambda_pos j = fun t g=>-∑ i,X i t g := by
    funext t g
    rw [chartCurvatureVelocity_sum (p.siteLabels b) v p.r p.L p.n p.CG p.ηstar p.L_pos p.n_pos p.J p.eta_pos p.lambda_pos j t]
    simp [X,Finset.sum_apply]
  change (∑ i,cutPairIntegral K M (X i) (fun t=>Y (v,t))) = -cutPairIntegral K M _ (fun t=>Y (v,t))
  rw [hvel,compactCutPairIntegral_linear K hKm M hM X (fun t=>Y (v,t)) hX hYt _ _ _ _ hB hKb hKs,neg_neg]

end CurvatureParameters
end
end Novikov
