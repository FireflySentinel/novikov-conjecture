module

public import Novikov.Curvature.ParametricPairing

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff

namespace Novikov

noncomputable section

universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
theorem continuousWeighted_integrable {μ : Measure (ℝ×ℝ)} (K : ℝ×ℝ → ℝ) (hKm : Measurable K)
    {S : Set (ℝ×ℝ)} (hS : IsCompact S) (hSm : MeasurableSet S) (hSμ : μ S ≠ ⊤)
    (hKs : ∀ z ∉ S, K z = 0) {B : ℝ} (hB : 0 ≤ B) (hKb : ∀ z, |K z| ≤ B)
    (f : ℝ×ℝ → F) (hf : Continuous f) : Integrable (fun z => K z • f z) μ := by
  obtain ⟨D,hD⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
  let g := S.indicator (fun _ => B*max D 0)
  have hg : Integrable g μ := (integrable_indicator_iff hSm).2 (integrableOn_const hSμ)
  refine hg.mono' (hKm.stronglyMeasurable.smul hf.stronglyMeasurable).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  by_cases hz : z∈S
  · rw [show g z=B*max D 0 from indicator_of_mem hz _,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (hKb z) ((hD z hz).trans (le_max_left _ _)) (norm_nonneg _) hB
  · rw [hKs z hz,zero_smul,norm_zero,show g z=0 from indicator_of_notMem hz _]

def parametricCutFDeriv (f : E×(ℝ×ℝ) → F) (z : E×(ℝ×ℝ)) : E →L[ℝ] F :=
  (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ E (ℝ×ℝ))

omit [ProperSpace E] [CompleteSpace F] in
theorem parametricCutFDeriv_smooth (f : E×(ℝ×ℝ) → F) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (parametricCutFDeriv f) :=
  (hf.fderiv_right (m:=∞) (by simp)).clm_comp contDiff_const

omit [CompleteSpace F] in
theorem compactWeightedIntegral_hasFDerivAt {μ : Measure (ℝ×ℝ)} (K : ℝ×ℝ → ℝ) (hKm : Measurable K)
    {S : Set (ℝ×ℝ)} (hS : IsCompact S) (hSm : MeasurableSet S) (hSμ : μ S ≠ ⊤)
    (hKs : ∀ z ∉ S, K z = 0) {B : ℝ} (hB : 0 ≤ B) (hKb : ∀ z, |K z| ≤ B)
    (f : E×(ℝ×ℝ) → F) (hf : ContDiff ℝ ∞ f) (x : E) :
    HasFDerivAt (fun x' => ∫ z, K z • f (x',z) ∂μ) (∫ z, K z • parametricCutFDeriv f (x,z) ∂μ) x := by
  let F0 (x : E) (z : ℝ×ℝ) := K z • f (x,z)
  let F1 (x : E) (z : ℝ×ℝ) := K z • parametricCutFDeriv f (x,z)
  have hF0c (x : E) : Continuous (fun z => f (x,z)) := hf.continuous.comp (continuous_const.prodMk continuous_id)
  have hF0m (x : E) : AEStronglyMeasurable (F0 x) μ := (hKm.stronglyMeasurable.smul (hF0c x).stronglyMeasurable).aestronglyMeasurable
  have hF1c : Continuous (parametricCutFDeriv f) := (parametricCutFDeriv_smooth f hf).continuous
  have hF1m (x : E) : AEStronglyMeasurable (F1 x) μ :=
    (hKm.stronglyMeasurable.smul (hF1c.comp (continuous_const.prodMk continuous_id)).stronglyMeasurable).aestronglyMeasurable
  obtain ⟨A,hA⟩ := ((isCompact_closedBall x (1:ℝ)).prod hS).exists_bound_of_continuousOn hF1c.continuousOn
  let bound := S.indicator (fun _ => B*max A 0)
  have hi : Integrable bound μ := (integrable_indicator_iff hSm).2 (integrableOn_const hSμ)
  have hb : ∀ᵐ z ∂μ, ∀ y ∈ Metric.ball x 1, ‖F1 y z‖ ≤ bound z := by
    refine Eventually.of_forall fun z y hy => ?_
    by_cases hz : z∈S
    · rw [show bound z=B*max A 0 from indicator_of_mem hz _,show F1 y z = K z • parametricCutFDeriv f (y,z) from rfl,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (hKb z) ((hA (y,z) ⟨Metric.ball_subset_closedBall hy,hz⟩).trans (le_max_left _ _)) (norm_nonneg _) hB
    · rw [show F1 y z = K z • parametricCutFDeriv f (y,z) from rfl,hKs z hz,zero_smul,norm_zero,show bound z=0 from indicator_of_notMem hz _]
  have hd : ∀ᵐ z ∂μ, ∀ y∈Metric.ball x 1, HasFDerivAt (fun y' => F0 y' z) (F1 y z) y := by
    refine Eventually.of_forall fun z y _ => ?_
    have h := ((hf.differentiable (by simp) (y,z)).hasFDerivAt.comp y (hasFDerivAt_prodMk_left (𝕜:=ℝ) y z)).const_smul (K z)
    exact h
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x (by norm_num))
    (Eventually.of_forall hF0m) (continuousWeighted_integrable K hKm hS hSm hSμ hKs hB hKb _ (hF0c x)) (hF1m x) hb hi hd

theorem compactWeightedIntegral_smooth {μ : Measure (ℝ×ℝ)} (K : ℝ×ℝ → ℝ) (hKm : Measurable K)
    {S : Set (ℝ×ℝ)} (hS : IsCompact S) (hSm : MeasurableSet S) (hSμ : μ S ≠ ⊤)
    (hKs : ∀ z ∉ S, K z = 0) {B : ℝ} (hB : 0 ≤ B) (hKb : ∀ z, |K z| ≤ B)
    (f : E×(ℝ×ℝ) → F) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => ∫ z, K z • f (x,z) ∂μ) := by
  have hNat (n : ℕ) : ∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F],
      ∀ (f : E×(ℝ×ℝ) → F), ContDiff ℝ ∞ f → ContDiff ℝ n (fun x => ∫ z,K z • f (x,z) ∂μ) := by
    induction n with
    | zero =>
        intro F _ _ _ f hf
        exact contDiff_zero.mpr (continuous_iff_continuousAt.2 (fun x => (compactWeightedIntegral_hasFDerivAt K hKm hS hSm hSμ hKs hB hKb f hf x).continuousAt))
    | succ n ih =>
        intro F _ _ _ f hf
        rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
        have h (x : E) := compactWeightedIntegral_hasFDerivAt K hKm hS hSm hSμ hKs hB hKb f hf x
        refine ⟨fun x => (h x).differentiableAt,by simp,?_⟩
        have he : fderiv ℝ (fun x => ∫ z,K z • f (x,z) ∂μ) = fun x => ∫ z,K z • parametricCutFDeriv f (x,z) ∂μ :=
          funext fun x => (h x).fderiv
        rw [he]
        exact ih (E →L[ℝ] F) _ (parametricCutFDeriv_smooth f hf)
  exact contDiff_infty.mpr fun n => hNat n F f hf

end
end Novikov
