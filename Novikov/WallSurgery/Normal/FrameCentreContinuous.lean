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

theorem continuous_centreMap :
    Continuous (centreMap (q := q) (m := m)) := by
  set h₀ := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin (m + 1)))
    with hh₀
  let A : EuclideanSpace ℝ (Fin q) → (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)))
      →L[ℝ] EuclideanSpace ℝ (Fin q) := fun x =>
    (4 * ‖x‖) • ((2 : ℝ) • (h₀ - ((innerSL ℝ (‖x‖⁻¹ • x)).comp h₀).smulRight (‖x‖⁻¹ • x)) +
      (2 / 9 : ℝ) • ((innerSL ℝ (‖x‖⁻¹ • x)).comp h₀).smulRight (‖x‖⁻¹ • x) - h₀)
  have hA : Continuous A := by
    have hb : ∀ x : EuclideanSpace ℝ (Fin q), ‖‖x‖⁻¹ • x‖ ≤ 1 := fun x => by
      rw [norm_smul, norm_inv, norm_norm]
      exact inv_mul_le_one
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x = 0
    · have h0 : A 0 = 0 := by
        have hz : (4 * ‖(0 : EuclideanSpace ℝ (Fin q))‖) = 0 := by rw [norm_zero, mul_zero]
        refine ContinuousLinearMap.ext fun p => ?_
        change (4 * ‖(0 : EuclideanSpace ℝ (Fin q))‖) • (_ : EuclideanSpace ℝ (Fin q)) = 0
        rw [hz]
        exact zero_smul ℝ _
      rw [ContinuousAt, hx, h0]
      refine squeeze_zero_norm (a := fun y => 4 * ‖y‖ * (7 * ‖h₀‖)) (fun y => ?_) ?_
      · set u := ‖y‖⁻¹ • y with hu
        have hpar : ‖((innerSL ℝ u).comp h₀).smulRight u‖ ≤ ‖h₀‖ := by
          rw [ContinuousLinearMap.norm_smulRight_apply]
          have h₁ : ‖(innerSL ℝ u).comp h₀‖ ≤ ‖h₀‖ := by
            refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
            rw [innerSL_apply_norm]
            exact mul_le_of_le_one_left (norm_nonneg _) (hb y)
          calc ‖(innerSL ℝ u).comp h₀‖ * ‖u‖ ≤ ‖h₀‖ * 1 :=
                mul_le_mul h₁ (hb y) (norm_nonneg _) (norm_nonneg _)
            _ = ‖h₀‖ := mul_one _
        change ‖(4 * ‖y‖) • _‖ ≤ _
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (norm_sub_le _ _).trans ?_
        refine (add_le_add_left (norm_add_le _ _) _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 9)]
        have h₂ := (norm_sub_le h₀ (((innerSL ℝ u).comp h₀).smulRight u)).trans
          (add_le_add_right hpar _)
        nlinarith [norm_nonneg h₀, h₂, hpar]
      · have : Continuous fun y : EuclideanSpace ℝ (Fin q) => 4 * ‖y‖ * (7 * ‖h₀‖) := by fun_prop
        simpa using this.tendsto 0
    have hu : ContinuousAt (fun y : EuclideanSpace ℝ (Fin q) => ‖y‖⁻¹ • y) x :=
      (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hx)).smul continuousAt_id
    have hpar : ContinuousAt (fun y : EuclideanSpace ℝ (Fin q) =>
        ((innerSL ℝ (‖y‖⁻¹ • y)).comp h₀).smulRight (‖y‖⁻¹ • y)) x :=
      ((ContinuousLinearMap.smulRightL ℝ _ _).continuous.continuousAt.comp
        (((innerSL ℝ).continuous.continuousAt.comp hu).clm_comp continuousAt_const)).clm_apply hu
    exact (continuousAt_const.mul continuous_norm.continuousAt).smul
      ((((continuousAt_const.sub hpar).const_smul (2 : ℝ)).add
        (hpar.const_smul (2 / 9 : ℝ))).sub continuousAt_const)
  exact (ContinuousLinearMap.prodL ℝ).continuous.comp
    ((continuous_const.add hA).prodMk continuous_const)

end Sigma

end Novikov.WallSurgery.Normal
