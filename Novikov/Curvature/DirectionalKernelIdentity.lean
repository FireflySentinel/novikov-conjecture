module

public import Novikov.Curvature.DirectionalKernelJets
public import Novikov.Curvature.ConnectionBeta
public import Novikov.Curvature.ConnectionTimeShift

@[expose] public section

open MeasureTheory Set Filter Finset Novikov.PathCalculus
open scoped BigOperators ContDiff

namespace Novikov

noncomputable section

variable {G : Type*} [Fintype G] [DecidableEq G] [PseudoMetricSpace G]

theorem chartCurvatureField_derivative_coordinate {d : ℕ} (b : Fin (d+1)→G) (v a : Fin d→ℝ)
    (r L n CG ηstar : ℝ) (hL : 0<L) (hn : 0<n) (J : ℕ)
    (hη : ∀ j : ℕ,0<ηstar/(2+(j:ℝ))^2) (hlam : ∀ j : ℕ,0<scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (j : Fin (J+1)) (t : ℝ) (g : G) :
    optionalFieldDerivative (fun x g=>chartCurvatureFields b r L n CG ηstar J hη hlam j g x) (some a) t v g =
    jointCutDerivative (chartCurvatureFields b r L n CG ηstar J hη hlam j g) v t a := by
  let Y := fun x : (Fin d→ℝ)×ℝ => fun g : G=>chartCurvatureFields b r L n CG ηstar J hη hlam j g x
  have hY : ContDiff ℝ ∞ Y := contDiff_pi.mpr fun g=>chartCurvatureFields_smooth b r L n CG ηstar hL hn J hη hlam j g
  let P := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : G=>ℝ) g
  have hp := P.hasFDerivAt.comp (v,t) ((hY.differentiable (by simp)) (v,t)).hasFDerivAt
  exact (congrArg (fun L : ((Fin d→ℝ)×ℝ)→L[ℝ]ℝ=>L (a,0)) hp.fderiv).symm

theorem optionalFieldDerivative_cutBasis {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ)
    (r L n CG ηstar : ℝ) (hL : 0<L) (hn : 0<n) (J : ℕ)
    (hη : ∀ j : ℕ,0<ηstar/(2+(j:ℝ))^2) (hlam : ∀ j : ℕ,0<scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (j : Fin (J+1)) (i : Fin d) (t : ℝ) :
    optionalFieldDerivative (fun x g=>chartCurvatureFields b r L n CG ηstar J hη hlam j g x) (some (cutBasis i)) t v =
    chartCurvatureColumns b v r L n CG ηstar J hη hlam j i t := by
  funext g
  rw [chartCurvatureField_derivative_coordinate b v _ r L n CG ηstar hL hn J hη hlam j t g]
  exact (chartCurvatureColumns_jointDerivative b v r L n CG ηstar hL hn J hη hlam j i t g).symm

theorem optionalFieldDerivative_cutMotion {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ)
    (r L n CG ηstar : ℝ) (hL : 0<L) (hn : 0<n) (J : ℕ)
    (hη : ∀ j : ℕ,0<ηstar/(2+(j:ℝ))^2) (hlam : ∀ j : ℕ,0<scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (j : Fin (J+1)) (t : ℝ) :
    optionalFieldDerivative (fun x g=>chartCurvatureFields b r L n CG ηstar J hη hlam j g x) (some cutMotion) t v =
    chartCurvatureVelocity b v r L n CG ηstar J hη hlam j t := by
  funext g
  rw [chartCurvatureField_derivative_coordinate b v _ r L n CG ηstar hL hn J hη hlam j t g]
  exact (chartCurvatureVelocity_jointDerivative b v r L n CG ηstar hL hn J hη hlam j g t).symm

theorem chartThetaCoefficient_pairIntegral {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ)
    (r L n ρ CG ηstar : ℝ) (hL : 0<L) (hn : 0<n) (J : ℕ)
    (hη : ∀ j : ℕ,0<ηstar/(2+(j:ℝ))^2) (hlam : ∀ j : ℕ,0<scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (τ : ℝ) (i : Fin d) :
    chartThetaCoefficient b v r L n ρ CG ηstar J hη hlam 0 τ i =
    -chartDirectionalPairIntegral b v r L n ρ CG ηstar J hη hlam τ (some (cutBasis i)) none := by
  unfold chartThetaCoefficient chartDirectionalPairIntegral jointTheta
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _=>?_ 
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z=>?_)
  unfold jointThetaIntegrand curvaturePairing
  dsimp only [Function.uncurry]
  apply congrArg (fun x : ℝ => chartCurvatureKernels L n ρ J 0 τ j z.1 z.2 * x)
  refine Finset.sum_congr rfl fun g _=>Finset.sum_congr rfl fun h _=>?_ 
  rw [chartCurvatureField_derivative_coordinate b v _ r L n CG ηstar hL hn J hη hlam j z.1 g]
  simp only [optionalFieldDerivative]
  ring

variable [MeasurableSpace G] [MeasurableSingletonClass G]

theorem chartDirectionalPairIntegral_cutPair {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ)
    (r L n ρ CG ηstar : ℝ) (hL : 0<L) (hn : 0<n) (hρ : 0<ρ) (hρ' : ρ≤1/32) (J : ℕ) (hJ : dyadicRadius L n J≤1/32)
    (hη : ∀ j : ℕ,0<ηstar/(2+(j:ℝ))^2) (hlam : ∀ j : ℕ,0<scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (τ : ℝ) (hτ : |τ|≤1) (a b' : Option (Fin d→ℝ)) :
    chartDirectionalPairIntegral b v r L n ρ CG ηstar J hη hlam τ a b' =
    ∑ j : Fin (J+1), cutPairIntegral (chartCurvatureKernels L n ρ J 0 τ j) (chartCurvatureMatrices r J j)
      (fun t=>optionalFieldDerivative (fun x g=>chartCurvatureFields b r L n CG ηstar J hη hlam j g x) a t v)
      (fun t=>optionalFieldDerivative (fun x g=>chartCurvatureFields b r L n CG ηstar J hη hlam j g x) b' t v) := by
  unfold chartDirectionalPairIntegral
  refine Finset.sum_congr rfl fun j _=>?_
  let Y := fun x : (Fin d→ℝ)×ℝ => fun g : G=>chartCurvatureFields b r L n CG ηstar J hη hlam j g x
  have hY : ContDiff ℝ ∞ Y := contDiff_pi.mpr fun g=>chartCurvatureFields_smooth b r L n CG ηstar hL hn J hη hlam j g
  have hF (a : Option (Fin d→ℝ)) : Continuous (fun t=>optionalFieldDerivative Y a t v) :=
    (optionalFieldDerivative_smooth Y hY a).continuous.comp (continuous_const.prodMk continuous_id)
  have hM (g h : G) : |chartCurvatureMatrices r J j g h|≤1 := by
    refine Fin.lastCases ?_ (fun k=>?_) j
    · simp [chartCurvatureMatrices]; split_ifs <;> norm_num
    · simp [chartCurvatureMatrices,show k.val<J from k.isLt,abs_of_nonneg (scoreMatrix_nonneg _ _ _),scoreMatrix_le_one]
  obtain ⟨B,hB,hKm,hKb,hKs⟩ := chartCurvatureKernel_supportBound hL hn hρ hρ' J hJ 0 τ hτ j
  exact (cutPairIntegral_joint _ hKm _ hM _ _ (hF a) (hF b') _ _ _ _ hB hKb hKs).symm

theorem chartCurvatureBeta_pairIntegral {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ)
    (r L n ρ CG ηstar : ℝ) (hL : 0<L) (hn : 0<n) (hρ : 0<ρ) (hρ' : ρ≤1/32) (J : ℕ) (hJ : dyadicRadius L n J≤1/32)
    (hη : ∀ j : ℕ,0<ηstar/(2+(j:ℝ))^2) (hlam : ∀ j : ℕ,0<scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (τ : ℝ) (hτ : |τ|≤1) (i : Fin d) :
    chartCurvatureBeta b v r L n ρ CG ηstar J hη hlam 0 τ i =
    chartDirectionalPairIntegral b v r L n ρ CG ηstar J hη hlam τ (some cutMotion) (some (cutBasis i)) -
    chartDirectionalPairIntegral b v r L n ρ CG ηstar J hη hlam τ (some (cutBasis i)) (some cutMotion) := by
  rw [chartDirectionalPairIntegral_cutPair b v r L n ρ CG ηstar hL hn hρ hρ' J hJ hη hlam τ hτ,
      chartDirectionalPairIntegral_cutPair b v r L n ρ CG ηstar hL hn hρ hρ' J hJ hη hlam τ hτ,
      chartCurvatureBeta_entry b v r L n ρ CG ηstar hL hn hρ hρ' J hJ hη hlam 0 τ hτ i,←Finset.sum_sub_distrib]
  simp_rw [optionalFieldDerivative_cutBasis b v r L n CG ηstar hL hn J hη hlam,
    optionalFieldDerivative_cutMotion b v r L n CG ηstar hL hn J hη hlam]

end
end Novikov
