module

public import Novikov.WallSurgery.Normal.Extend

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

def sigmaHeight (z : EuclideanSpace ℝ (Fin (m + 1))) : ℝ := (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2)

def sigmaFlat (z : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin (m + 1)) :=
  (2 / (1 + ‖z‖ ^ 2)) • z

def dSigmaHeight (z : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
  (-4 / (1 + ‖z‖ ^ 2) ^ 2) • innerSL ℝ z

def dSigmaFlat (z : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  (2 / (1 + ‖z‖ ^ 2)) • ContinuousLinearMap.id ℝ _ +
    ((-4 / (1 + ‖z‖ ^ 2) ^ 2) • innerSL ℝ z).smulRight z

theorem one_add_norm_sq_pos (z : EuclideanSpace ℝ (Fin (m + 1))) : 0 < 1 + ‖z‖ ^ 2 := by
  positivity

theorem hasFDerivAt_sigmaHeight (z : EuclideanSpace ℝ (Fin (m + 1))) :
    HasFDerivAt sigmaHeight (dSigmaHeight z) z := by
  have hn := (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have h := (hn.const_sub 1).mul ((hasFDerivAt_inv (one_add_norm_sq_pos z).ne').comp z
    (hn.const_add 1))
  have e : (sigmaHeight : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =
      fun w => (1 - ‖w‖ ^ 2) * (1 + ‖w‖ ^ 2)⁻¹ := funext fun w => div_eq_mul_inv _ _
  rw [e]
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have h₁ := (one_add_norm_sq_pos z).ne'
  simp only [dSigmaHeight, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, neg_apply, smul_eq_mul, comp_apply, nsmul_eq_mul,
    Nat.cast_ofNat]
  field_simp
  ring

theorem hasFDerivAt_sigmaFlat (z : EuclideanSpace ℝ (Fin (m + 1))) :
    HasFDerivAt sigmaFlat (dSigmaFlat z) z := by
  have hn := (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have h := (((hasFDerivAt_inv (one_add_norm_sq_pos z).ne').comp z (hn.const_add 1)).const_mul
    (2 : ℝ)).smul (hasFDerivAt_id z)
  have e : (sigmaFlat : EuclideanSpace ℝ (Fin (m + 1)) → _) =
      fun w => (2 * (1 + ‖w‖ ^ 2)⁻¹) • w := funext fun w => by
    rw [sigmaFlat, div_eq_mul_inv]
  rw [e]
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have h₁ := (one_add_norm_sq_pos z).ne'
  simp only [dSigmaFlat, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, comp_apply, nsmul_eq_mul, Nat.cast_ofNat, id_eq]
  rw [div_eq_mul_inv]
  congr 1
  congr 1
  field_simp
  ring

theorem sigma_injective_derivative (z : EuclideanSpace ℝ (Fin (m + 1))) {r μ : ℝ} (hr : r ≠ 0)
    (e : EuclideanSpace ℝ (Fin (m + 1))) (h₁ : μ * sigmaHeight z + r * dSigmaHeight z e = 0)
    (h₂ : μ • sigmaFlat z + r • dSigmaFlat z e = 0) : μ = 0 ∧ e = 0 := by
  have hp := (one_add_norm_sq_pos z).ne'
  set N : ℝ := 1 + ‖z‖ ^ 2 with hN
  have hd₁ : dSigmaHeight z e = -4 / N ^ 2 * ⟪z, e⟫ := rfl
  have hd₂ : dSigmaFlat z e = (2 / N) • e + (-4 / N ^ 2 * ⟪z, e⟫) • z := rfl
  have hf : sigmaFlat z = (2 / N) • z := rfl
  have hh : sigmaHeight z = (2 - N) / N := by
    rw [sigmaHeight, hN]
    ring
  have h₃ := congrArg (fun w => ⟪sigmaFlat z, w⟫) h₂
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_zero_right, hd₂, hf,
    real_inner_smul_left, real_inner_smul_left, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    show ‖z‖ ^ 2 = N - 1 by rw [hN]; ring] at h₃
  have h₄ := congrArg (fun a => sigmaHeight z * a) h₁
  rw [mul_zero, hh, hd₁] at h₄
  have hμ : μ = 0 := by
    have hsum := congrArg₂ (fun a b : ℝ => a + b) h₃ h₄
    rw [add_zero] at hsum
    have key : μ * (4 * (N - 1) + (2 - N) ^ 2) / N ^ 2 = 0 := by
      refine Eq.trans ?_ hsum
      field_simp
      ring
    rw [show 4 * (N - 1) + (2 - N) ^ 2 = N ^ 2 by ring, mul_div_assoc,
      div_self (pow_ne_zero _ hp), mul_one] at key
    exact key
  refine ⟨hμ, ?_⟩
  rw [hμ, zero_mul, zero_add, hd₁] at h₁
  have hi : ⟪z, e⟫ = 0 := by
    have h₅ := (mul_eq_zero.1 h₁).resolve_left hr
    exact (mul_eq_zero.1 h₅).resolve_left (div_ne_zero (by norm_num) (pow_ne_zero _ hp))
  rw [hμ, zero_smul, zero_add, hd₂, hi, mul_zero, zero_smul, add_zero, smul_smul] at h₂
  exact (smul_eq_zero.1 h₂).resolve_left (mul_ne_zero hr (div_ne_zero two_ne_zero hp))

theorem continuous_sigmaHeight : Continuous (sigmaHeight : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :=
  continuous_iff_continuousAt.2 fun z => (hasFDerivAt_sigmaHeight z).continuousAt

theorem continuous_sigmaFlat :
    Continuous (sigmaFlat : EuclideanSpace ℝ (Fin (m + 1)) → _) :=
  continuous_iff_continuousAt.2 fun z => (hasFDerivAt_sigmaFlat z).continuousAt

theorem continuous_dSigmaHeight :
    Continuous (dSigmaHeight : EuclideanSpace ℝ (Fin (m + 1)) → _) := by
  have h : Continuous fun z : EuclideanSpace ℝ (Fin (m + 1)) => -4 / (1 + ‖z‖ ^ 2) ^ 2 :=
    continuous_const.div ((continuous_const.add (continuous_norm.pow 2)).pow 2) fun z =>
      pow_ne_zero _ (one_add_norm_sq_pos z).ne'
  exact h.smul (innerSL ℝ).continuous

theorem continuous_dSigmaFlat :
    Continuous (dSigmaFlat : EuclideanSpace ℝ (Fin (m + 1)) → _) := by
  have h : Continuous fun z : EuclideanSpace ℝ (Fin (m + 1)) => 2 / (1 + ‖z‖ ^ 2) :=
    continuous_const.div (continuous_const.add (continuous_norm.pow 2)) fun z =>
      (one_add_norm_sq_pos z).ne'
  refine (h.smul continuous_const).add ?_
  exact ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin (m + 1)))
    (EuclideanSpace ℝ (Fin (m + 1)))).continuous.comp continuous_dSigmaHeight).clm_apply
      continuous_id

end Sigma

end Novikov.WallSurgery.Normal
