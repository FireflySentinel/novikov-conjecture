module

public import Novikov.WallSurgery.Normal.FrameSigma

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

def slope (v : ℝ) : ℝ := -(1 / (2 * (1 + v) ^ 2))

def linkMap (x : EuclideanSpace ℝ (Fin q)) (z : EuclideanSpace ℝ (Fin (m + 1))) :
    (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ]
      EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) :=
  let u : EuclideanSpace ℝ (Fin q) := ‖x‖⁻¹ • x
  let h := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin (m + 1)))
  let e := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin (m + 1)))
  let radial := (innerSL ℝ u).comp h
  let height := sigmaHeight z • radial + ‖x‖ • (dSigmaHeight z).comp e
  (‖x‖⁻¹ • (h - radial.smulRight u) - slope (‖x‖ * sigmaHeight z) • height.smulRight u).prod
    (radial.smulRight (sigmaFlat z) + ‖x‖ • (dSigmaFlat z).comp e)

theorem injective_linkMap {x : EuclideanSpace ℝ (Fin q)} (hx : x ≠ 0)
    {z : EuclideanSpace ℝ (Fin (m + 1))} (hz : ‖z‖ ≤ 1) : Injective (linkMap x z) := by
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  obtain ⟨h, e⟩ := p
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  set u : EuclideanSpace ℝ (Fin q) := ‖x‖⁻¹ • x with hu
  have hun : ⟪u, u⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr,
      one_pow]
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hp
  change ‖x‖⁻¹ • (h - ⟪u, h⟫ • u) - slope (‖x‖ * sigmaHeight z) •
    ((sigmaHeight z • ⟪u, h⟫ + ‖x‖ • dSigmaHeight z e) • u) = 0 at h₁
  change ⟪u, h⟫ • sigmaFlat z + ‖x‖ • dSigmaFlat z e = 0 at h₂
  set μ := ⟪u, h⟫ with hμ
  have hv : 0 ≤ ‖x‖ * sigmaHeight z := by
    refine mul_nonneg (norm_nonneg _) (div_nonneg ?_ (one_add_norm_sq_pos z).le)
    nlinarith [norm_nonneg z]
  have hs : slope (‖x‖ * sigmaHeight z) ≠ 0 := by
    have : 0 < 1 + ‖x‖ * sigmaHeight z := by linarith
    exact neg_ne_zero.2 (div_ne_zero one_ne_zero
      (mul_ne_zero two_ne_zero (pow_ne_zero _ this.ne')))
  have h₃ := congrArg (fun w => ⟪u, w⟫) h₁
  rw [inner_sub_right, real_inner_smul_right, inner_sub_right, real_inner_smul_right, hun,
    real_inner_smul_right, real_inner_smul_right, hun, ← hμ, mul_one, sub_self, mul_zero, zero_sub,
    mul_one, inner_zero_right, neg_eq_zero] at h₃
  have h₄ : sigmaHeight z • μ + ‖x‖ • dSigmaHeight z e = 0 := (mul_eq_zero.1 h₃).resolve_left hs
  rw [h₄, zero_smul, smul_zero, sub_zero] at h₁
  have h₅ : h - μ • u = 0 := (smul_eq_zero.1 h₁).resolve_left (inv_ne_zero hr)
  rw [smul_eq_mul, mul_comm, smul_eq_mul] at h₄
  obtain ⟨hμ0, he⟩ := sigma_injective_derivative z hr e h₄ h₂
  rw [hμ0, zero_smul, sub_zero] at h₅
  exact Prod.ext h₅ he

def centreMap (x : EuclideanSpace ℝ (Fin q)) :
    (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ]
      EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) :=
  let u : EuclideanSpace ℝ (Fin q) := ‖x‖⁻¹ • x
  let h := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin (m + 1)))
  let par := ((innerSL ℝ u).comp h).smulRight u
  (h + (4 * ‖x‖) • ((2 : ℝ) • (h - par) + (2 / 9 : ℝ) • par - h)).prod
    (ContinuousLinearMap.snd ℝ _ _)

theorem injective_centreMap {x : EuclideanSpace ℝ (Fin q)} (hx : ‖x‖ ≤ 1 / 4) :
    Injective (centreMap (m := m) x) := by
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  obtain ⟨h, e⟩ := p
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hp
  set u : EuclideanSpace ℝ (Fin q) := ‖x‖⁻¹ • x with hu
  change h + (4 * ‖x‖) • ((2 : ℝ) • (h - ⟪u, h⟫ • u) + (2 / 9 : ℝ) • (⟪u, h⟫ • u) - h) = 0 at h₁
  change e = 0 at h₂
  set t : ℝ := 4 * ‖x‖ with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by linarith
  set μ := ⟪u, h⟫ with hμ
  have h₃ : (1 + t) • h + (t * (-2 + 2 / 9) * μ) • u = 0 := by
    rw [← h₁]
    module
  have hh : h = 0 := by
    by_cases hx0 : x = 0
    · have : t = 0 := by rw [ht, hx0, norm_zero, mul_zero]
      rwa [this, add_zero, one_smul, zero_mul, zero_mul, zero_smul, add_zero] at h₃
    have hun : ⟪u, u⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, hu, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0), one_pow]
    have h₄ := congrArg (fun w => ⟪u, w⟫) h₃
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hun, ← hμ, mul_one,
      inner_zero_right] at h₄
    have hμ0 : μ = 0 := by
      have : (1 - 7 / 9 * t) * μ = 0 := by linear_combination h₄
      exact (mul_eq_zero.1 this).resolve_left (by linarith : (0 : ℝ) < 1 - 7 / 9 * t).ne'
    rw [hμ0, mul_zero, zero_smul, add_zero] at h₃
    exact (smul_eq_zero.1 h₃).resolve_left (by linarith : (0 : ℝ) < 1 + t).ne'
  exact Prod.ext hh h₂

def handleTwist (x : EuclideanSpace ℝ (Fin q)) (z : EuclideanSpace ℝ (Fin (m + 1))) :
    (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ]
      EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) :=
  if 1 / 2 ≤ ‖x‖ then linkMap x z
  else if 1 / 4 ≤ ‖x‖ then linkMap ((2 * ‖x‖)⁻¹ • x) ((4 * ‖x‖ - 1) • z)
  else centreMap x

theorem injective_handleTwist (x : EuclideanSpace ℝ (Fin q))
    {z : EuclideanSpace ℝ (Fin (m + 1))} (hz : ‖z‖ ≤ 1) : Injective (handleTwist x z) := by
  unfold handleTwist
  split_ifs with h₁ h₂
  · exact injective_linkMap (norm_ne_zero_iff.1 (by linarith : (0 : ℝ) < ‖x‖).ne') hz
  · have h₃ : (0 : ℝ) < ‖x‖ := by linarith
    refine injective_linkMap (smul_ne_zero (inv_ne_zero (by positivity))
      (norm_ne_zero_iff.1 h₃.ne')) ?_
    rw [norm_smul, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 4 * ‖x‖ - 1)]
    calc (4 * ‖x‖ - 1) * ‖z‖ ≤ 1 * 1 :=
          mul_le_mul (by linarith [not_le.1 h₁]) hz (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · exact injective_centreMap (not_le.1 h₂).le

theorem linkMap_half (u : EuclideanSpace ℝ (Fin q)) (hu : ‖u‖ = 1) :
    linkMap (m := m) ((1 / 2 : ℝ) • u) 0 = centreMap ((1 / 4 : ℝ) • u) := by
  have h₁ : ‖(1 / 2 : ℝ) • u‖ = 1 / 2 := by
    rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (by norm_num)]
  have h₂ : ‖(1 / 4 : ℝ) • u‖ = 1 / 4 := by
    rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (by norm_num)]
  have h₃ : ‖(1 / 2 : ℝ) • u‖⁻¹ • (1 / 2 : ℝ) • u = u := by
    rw [h₁, smul_smul, show (1 / 2 : ℝ)⁻¹ * (1 / 2) = 1 by norm_num, one_smul]
  have h₄ : ‖(1 / 4 : ℝ) • u‖⁻¹ • (1 / 4 : ℝ) • u = u := by
    rw [h₂, smul_smul, show (1 / 4 : ℝ)⁻¹ * (1 / 4) = 1 by norm_num, one_smul]
  have hh : sigmaHeight (0 : EuclideanSpace ℝ (Fin (m + 1))) = 1 := by
    rw [sigmaHeight, norm_zero]
    norm_num
  have hf : sigmaFlat (0 : EuclideanSpace ℝ (Fin (m + 1))) = 0 := smul_zero _
  have hdh : dSigmaHeight (0 : EuclideanSpace ℝ (Fin (m + 1))) = 0 := by
    rw [dSigmaHeight, map_zero, smul_zero]
  have hdf : dSigmaFlat (0 : EuclideanSpace ℝ (Fin (m + 1))) =
      (2 : ℝ) • ContinuousLinearMap.id ℝ _ := by
    rw [dSigmaFlat, map_zero, smul_zero, norm_zero]
    refine ContinuousLinearMap.ext fun v => ?_
    rw [add_apply, ContinuousLinearMap.smulRight_apply, zero_apply, zero_smul, add_zero]
    norm_num
  have hs : slope (1 / 2) = -(2 / 9) := by
    rw [slope]
    norm_num
  refine ContinuousLinearMap.ext fun p => Prod.ext ?_ ?_
  · simp only [linkMap, centreMap, h₃, h₄]
    rw [h₁, h₂, hh, hdh, mul_one, hs]
    change (1 / 2 : ℝ)⁻¹ • (p.1 - ⟪u, p.1⟫ • u) -
        (-(2 / 9 : ℝ)) • (((1 : ℝ) • ⟪u, p.1⟫ + (1 / 2 : ℝ) • (0 : ℝ)) • u) =
      p.1 + (4 * (1 / 4 : ℝ)) • ((2 : ℝ) • (p.1 - ⟪u, p.1⟫ • u) +
        (2 / 9 : ℝ) • (⟪u, p.1⟫ • u) - p.1)
    rw [one_smul, smul_zero, add_zero]
    module
  · simp only [linkMap, centreMap, h₃]
    rw [h₁, hf, hdf]
    change ⟪u, p.1⟫ • (0 : EuclideanSpace ℝ (Fin (m + 1))) + (1 / 2 : ℝ) • ((2 : ℝ) • p.2) = p.2
    rw [smul_zero, zero_add, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]

end Sigma

end Novikov.WallSurgery.Normal
