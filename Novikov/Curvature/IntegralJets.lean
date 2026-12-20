module

public import Novikov.Curvature.PairingJets

@[expose] public section

open MeasureTheory Filter Set Finset
open scoped BigOperators ContDiff

namespace Novikov

noncomputable section

universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
theorem directionalJets_integral {μ : Measure (ℝ×ℝ)} (K : ℝ×ℝ→ℝ) (hKm : Measurable K)
    {S : Set (ℝ×ℝ)} (hS : IsCompact S) (hSm : MeasurableSet S) (hSμ : μ S≠⊤)
    (hKs : ∀ z∉S,K z=0) {B : ℝ} (hB : 0≤B) (hKb : ∀ z,|K z|≤B)
    (l : List E) (f : E×(ℝ×ℝ)→F) (hf : ContDiff ℝ ∞ f) (x : E) :
    directionalJets l (fun x=>∫ z,K z•f (x,z) ∂μ) x = ∫ z,K z•directionalJets l (fun x=>f (x,z)) x ∂μ := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    let f' (z : E×(ℝ×ℝ)) := parametricCutFDeriv f z a
    have hf' : ContDiff ℝ ∞ f' := (parametricCutFDeriv_smooth f hf).clm_apply contDiff_const
    have he : directionalDerivative a (fun x=>∫ z,K z•f (x,z) ∂μ) = fun x=>∫ z,K z•f' (x,z) ∂μ := by
      funext x
      unfold directionalDerivative
      rw [(compactWeightedIntegral_hasFDerivAt K hKm hS hSm hSμ hKs hB hKb f hf x).fderiv]
      have hi : Integrable (fun z=>K z•parametricCutFDeriv f (x,z)) μ :=
        continuousWeighted_integrable K hKm hS hSm hSμ hKs hB hKb _
          ((parametricCutFDeriv_smooth f hf).continuous.comp (continuous_const.prodMk continuous_id))
      rw [ContinuousLinearMap.integral_apply hi]
      rfl
    rw [directionalJets,he,ih f' hf']
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have h : (fun x => f' (x,z)) = directionalDerivative a (fun x=>f (x,z)) := by
      funext x
      have h := ((hf.differentiable (by simp)) (x,z)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜:=ℝ) x z)
      have hh := congrArg (fun L : E→L[ℝ]F=>L a) h.fderiv
      exact hh.symm
    change K z•directionalJets l (fun x=>f' (x,z)) x = K z•directionalJets (a::l) (fun x=>f (x,z)) x
    rw [h]
    rfl

end
end Novikov
