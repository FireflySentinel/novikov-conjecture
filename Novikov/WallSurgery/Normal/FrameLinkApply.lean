module

public import Novikov.WallSurgery.Normal.FrameLink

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

theorem linkMap_apply (x : EuclideanSpace ℝ (Fin q)) (z : EuclideanSpace ℝ (Fin (m + 1)))
    (v : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) :
    linkMap x z v =
      (‖x‖⁻¹ • (v.1 - ⟪‖x‖⁻¹ • x, v.1⟫ • (‖x‖⁻¹ • x)) - slope (‖x‖ * sigmaHeight z) •
        ((sigmaHeight z • ⟪‖x‖⁻¹ • x, v.1⟫ + ‖x‖ • dSigmaHeight z v.2) • (‖x‖⁻¹ • x)),
        ⟪‖x‖⁻¹ • x, v.1⟫ • sigmaFlat z + ‖x‖ • dSigmaFlat z v.2) :=
  rfl

theorem continuousOn_slope_linkMap : ContinuousOn
    (fun p : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) =>
      slope (‖p.1‖ * sigmaHeight p.2)) {p | p.1 ≠ 0 ∧ ‖p.2‖ ≤ 1} := by
  have hh : Continuous fun p : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) =>
      sigmaHeight p.2 := continuous_sigmaHeight.comp continuous_snd
  refine (continuousOn_const.div (continuousOn_const.mul ((continuousOn_const.add
    (continuous_fst.norm.mul hh).continuousOn).pow 2)) fun p hp => ?_).neg
  have h₀ : 0 ≤ sigmaHeight p.2 := by
    refine div_nonneg ?_ (one_add_norm_sq_pos _).le
    nlinarith [norm_nonneg p.2, hp.2]
  have : 0 < 1 + ‖p.1‖ * sigmaHeight p.2 := by
    nlinarith [mul_nonneg (norm_nonneg p.1) h₀]
  exact mul_ne_zero two_ne_zero (pow_ne_zero _ this.ne')

end Sigma

end Novikov.WallSurgery.Normal
