module

public import Novikov.Curvature.ConnectionBeta

@[expose] public section

open MeasureTheory Set Filter Finset Novikov.PathCalculus
open scoped ContDiff BigOperators

namespace Novikov

noncomputable section

variable {G : Type*} [Fintype G] [PseudoMetricSpace G] [DecidableEq G]

theorem chartCurvatureColumns_shift {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ)
    (r L n CG ηstar : ℝ) (hL : 0<L) (hn : 0<n) (J : ℕ)
    (hη : ∀ j : ℕ,0<ηstar/(2+(j:ℝ))^2) (hlam : ∀ j : ℕ,0<scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (j : Fin (J+1)) (i : Fin d) (q t : ℝ) (g : G) :
    chartCurvatureColumns b (v+q•cutMotion) r L n CG ηstar J hη hlam j i t g =
    chartCurvatureColumns b v r L n CG ηstar J hη hlam j i (t+q) g := by
  simp only [chartCurvatureColumns_jointDerivative b _ r L n CG ηstar hL hn J hη hlam j i _ g]
  let f := chartCurvatureFields b r L n CG ηstar J hη hlam j g
  have hf := chartCurvatureFields_smooth b r L n CG ηstar hL hn J hη hlam j g
  rw [jointCutDerivative_eq f (hf.differentiable (by simp)),jointCutDerivative_eq f (hf.differentiable (by simp))]
  unfold cutDerivative
  have he : (fun v' : Fin d→ℝ=> f (v'+q•cutMotion,t)) = fun v' => f (v',t+q) :=
    funext fun v' => chartCurvatureFields_shift b v' r L n CG ηstar J hη hlam j g q t
  have h := congrArg (fun F : (Fin d→ℝ)→ℝ => fderiv ℝ F v (cutBasis i)) he
  have hshift := fderiv_comp_add_right (𝕜:=ℝ) (f:=fun x : Fin d→ℝ => f (x,t)) (x:=v) (q•cutMotion)
  exact (congrArg (fun L : (Fin d→ℝ)→L[ℝ]ℝ=>L (cutBasis i)) hshift).symm.trans h

theorem chartCurvatureKernels_shift (L n ρ : ℝ) (J : ℕ) (s τ : ℝ) (j : Fin (J+1)) (t u : ℝ) :
    chartCurvatureKernels L n ρ J s τ j t u = chartCurvatureKernels L n ρ J 0 τ j (t-s) (u-s) := by
  refine Fin.lastCases ?_ (fun k=>?_) j <;> simp [chartCurvatureKernels,shiftedScaledCurvatureKernel]

variable [MeasurableSpace G] [MeasurableSingletonClass G]

theorem chartCurvatureCutPair_timeShift {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ)
    (r L n ρ CG ηstar : ℝ) (hL : 0<L) (hn : 0<n) (hρ : 0<ρ) (hρ' : ρ≤1/32)
    (J : ℕ) (hJ : dyadicRadius L n J≤1/32)
    (hη : ∀ j : ℕ,0<ηstar/(2+(j:ℝ))^2) (hlam : ∀ j : ℕ,0<scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (j : Fin (J+1)) (i l : Fin d) (s τ : ℝ) (hτ : |τ|≤1) :
    cutPairIntegral (chartCurvatureKernels L n ρ J s τ j) (chartCurvatureMatrices r J j)
      (chartCurvatureColumns b v r L n CG ηstar J hη hlam j i) (chartCurvatureColumns b v r L n CG ηstar J hη hlam j l) =
    cutPairIntegral (chartCurvatureKernels L n ρ J 0 τ j) (chartCurvatureMatrices r J j)
      (chartCurvatureColumns b (v+s•cutMotion) r L n CG ηstar J hη hlam j i)
      (chartCurvatureColumns b (v+s•cutMotion) r L n CG ηstar J hη hlam j l) := by
  let M := chartCurvatureMatrices (G:=G) r J j
  have hM : ∀ g h, |M g h|≤1 := chartCurvatureMatrices_abs_le_one r J j
  let X (w : Fin d→ℝ) (i : Fin d) := chartCurvatureColumns b w r L n CG ηstar J hη hlam j i
  have hX (w : Fin d→ℝ) (i : Fin d) := chartCurvatureColumns_continuous b w r L n CG ηstar hL hn J hη hlam j i
  obtain ⟨B,hB,hKm,hKb,hKs⟩ := chartCurvatureKernel_supportBound hL hn hρ hρ' J hJ s τ hτ j
  obtain ⟨B',hB',hKm',hKb',hKs'⟩ := chartCurvatureKernel_supportBound hL hn hρ hρ' J hJ 0 τ hτ j
  rw [cutPairIntegral_joint _ hKm M hM _ _ (hX v i) (hX v l) (s-1) s (s-2) (s+1) hB hKb hKs,
      cutPairIntegral_joint _ hKm' M hM _ _ (hX (v+s•cutMotion) i) (hX (v+s•cutMotion) l) (0-1) 0 (0-2) (0+1) hB' hKb' hKs']
  let f (z : ℝ×ℝ) := chartCurvatureKernels L n ρ J 0 τ j z.1 z.2 * curvaturePairing M (X (v+s•cutMotion) i z.1) (X (v+s•cutMotion) l z.2)
  have he (a : Fin d) (t : ℝ) : X v a t = X (v+s•cutMotion) a (t-s) := by
    funext g
    exact (chartCurvatureColumns_shift b v r L n CG ηstar hL hn J hη hlam j a s (t-s) g).trans (by congr 1; ring) |>.symm
  change ∫ z : ℝ×ℝ, chartCurvatureKernels L n ρ J s τ j z.1 z.2*curvaturePairing M (X v i z.1) (X v l z.2) ∂(volume.prod volume) = ∫ z,f z ∂(volume.prod volume)
  rw [← integral_sub_right_eq_self (μ:=volume.prod volume) f (s,s)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [f,Prod.fst_sub,Prod.snd_sub,chartCurvatureKernels_shift L n ρ J s τ j,he]

end
end Novikov
