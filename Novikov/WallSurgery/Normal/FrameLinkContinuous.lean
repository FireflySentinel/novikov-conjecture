module

public import Novikov.WallSurgery.Normal.FrameLinkApply

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Normal

universe u v

open SmoothCobordism (closedModel cobordismModel CompactManifold BoundaryParametrization
  RelativeCobordism SurgeryTube Surgery HandleSphere openUnitBall handleCollar rimPoint
  norm_rimPoint_le handlePoint contMDiffAt_of_comp_isLocalDiffeomorphAt)

section Sigma

variable {q m : ℕ}

theorem continuousOn_linkMap : ContinuousOn
    (fun p : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) => linkMap p.1 p.2)
    {p | p.1 ≠ 0 ∧ ‖p.2‖ ≤ 1} := by
  refine continuousOn_clm_apply.2 fun v => ?_
  simp only [linkMap_apply]
  set S : Set (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) :=
    {p | p.1 ≠ 0 ∧ ‖p.2‖ ≤ 1}
  have hr : ContinuousOn (fun p : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) =>
      ‖p.1‖) S := continuous_fst.norm.continuousOn
  have hi : ContinuousOn (fun p : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) =>
      ‖p.1‖⁻¹) S := hr.inv₀ fun p hp => norm_ne_zero_iff.2 hp.1
  have hu : ContinuousOn (fun p : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) =>
      ‖p.1‖⁻¹ • p.1) S := hi.smul continuous_fst.continuousOn
  have hμ : ContinuousOn (fun p : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) =>
      ⟪‖p.1‖⁻¹ • p.1, v.1⟫) S := hu.inner continuousOn_const
  have hh : ContinuousOn (fun p : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) =>
      sigmaHeight p.2) S := (continuous_sigmaHeight.comp continuous_snd).continuousOn
  have hf : ContinuousOn (fun p : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) =>
      sigmaFlat p.2) S := (continuous_sigmaFlat.comp continuous_snd).continuousOn
  have hdh : ContinuousOn (fun p : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) =>
      dSigmaHeight p.2 v.2) S :=
    ((continuous_dSigmaHeight.comp continuous_snd).clm_apply continuous_const).continuousOn
  have hdf : ContinuousOn (fun p : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) =>
      dSigmaFlat p.2 v.2) S :=
    ((continuous_dSigmaFlat.comp continuous_snd).clm_apply continuous_const).continuousOn
  have hv : ContinuousOn (fun _ : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) =>
      v.1) S := continuousOn_const
  have h₁ := (hi.smul (hv.sub (hμ.smul hu))).sub
    (continuousOn_slope_linkMap.smul (((hh.smul hμ).add (hr.smul hdh)).smul hu))
  exact h₁.prodMk ((hμ.smul hf).add (hr.smul hdf))

end Sigma

end Novikov.WallSurgery.Normal
