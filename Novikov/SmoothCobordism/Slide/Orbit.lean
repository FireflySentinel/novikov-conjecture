module

public import Novikov.SmoothCobordism.Rearrange.Orbits
import Novikov.SmoothCobordism.Uniqueness
import Mathlib.Geometry.Manifold.IntegralCurve.Transform

@[expose] public section

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}
  {f g : c.MorseFunction} {ξ : f.GradientLikeField} {η : g.GradientLikeField}

theorem apply_mem_Ioo_iff (f g : c.MorseFunction) (y : c.total) :
    f y ∈ Ioo (0 : ℝ) 1 ↔ g y ∈ Ioo (0 : ℝ) 1 := by
  have key : ∀ f g : c.MorseFunction, f y ∈ Ioo (0 : ℝ) 1 → g y ∈ Ioo (0 : ℝ) 1 := by
    intro f g h
    refine ⟨lt_of_le_of_ne (g.mem_Icc y).1 fun h0 => ?_,
      lt_of_le_of_ne (g.mem_Icc y).2 fun h1 => ?_⟩
    · exact h.1.ne' ((f.eq_zero_iff y).mpr ((g.eq_zero_iff y).mp h0.symm))
    · exact h.2.ne ((f.eq_one_iff y).mpr ((g.eq_one_iff y).mp h1))
  exact ⟨key f g, key g f⟩

theorem exists_flow_eq_flow (hη : η.toFun = ξ.toFun) {x : c.total} (hx : f x ∈ Ioo (0 : ℝ) 1)
    (t : ℝ) : ∃ s, flow η t x = flow ξ s x := by
  set σ : ℝ := if 0 ≤ t then 1 else -1 with hσ
  have hσt : σ * |t| = t := by
    rw [hσ]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.mp h), neg_one_mul, neg_neg]
  set α : ℝ → c.total := fun τ => flow η (σ * τ) x with hα
  have hxg : g x ∈ Ioo (0 : ℝ) 1 := (apply_mem_Ioo_iff f g x).mp hx
  have hfα : ∀ τ, f (α τ) ∈ Ioo (0 : ℝ) 1 := fun τ =>
    (apply_mem_Ioo_iff g f _).mp (value_flow_mem_Ioo η hxg _)
  have hgα : ∀ τ, g (α τ) ∈ Ioo (0 : ℝ) 1 := fun τ => value_flow_mem_Ioo η hxg _
  have hαc : Continuous α :=
    (continuous_flow_time η x).comp (continuous_const.mul continuous_id)
  set h : ℝ → ℝ := fun τ => σ * speed (g (α τ)) / speed (f (α τ)) with hh
  have hhc : Continuous h := by
    refine (continuous_const.mul (continuous_speed.comp
      (g.contMDiff.continuous.comp hαc))).div
      (continuous_speed.comp (f.contMDiff.continuous.comp hαc)) fun τ => ?_
    exact (speed_pos (hfα τ)).ne'
  have hfield : ∀ y : c.total, f y ∈ Ioo (0 : ℝ) 1 →
      field η y = (speed (g y) / speed (f y)) • field ξ y := by
    intro y hy
    change speed (g y) • η.toFun y = (speed (g y) / speed (f y)) • (speed (f y) • ξ.toFun y)
    rw [hη, smul_smul, div_mul_cancel₀ _ (speed_pos hy).ne']
  have hcurve : IsMIntegralCurve α (σ • field η) := by
    have h₁ := (isMIntegralCurve_flow η x).comp_mul σ
    have e : ((fun t => flow η t x) ∘ fun τ => τ * σ) = α := by
      funext τ
      change flow η (τ * σ) x = flow η (σ * τ) x
      rw [mul_comm]
    rwa [e] at h₁
  have hderiv : ∀ τ ∈ Icc (0 : ℝ) |t|, HasMFDerivWithinAt 𝓘(ℝ) (cobordismModel (k + 1)) α
      (Icc 0 |t|) τ ((1 : ℝ →L[ℝ] ℝ).smulRight (h τ • field ξ (α τ))) := by
    intro τ _
    have e : (σ • field η) (α τ) = h τ • field ξ (α τ) := by
      rw [Pi.smul_apply, hfield _ (hfα τ), smul_smul, hh]
      simp only [mul_div_assoc]
    rw [← e]
    exact (hcurve τ).hasMFDerivWithinAt
  have hres := flow_eq_of_isMIntegralCurveOn_smul ξ hhc (abs_nonneg t) hderiv
  refine ⟨∫ τ in (0 : ℝ)..|t|, h τ, ?_⟩
  have e₀ : α 0 = x := by
    change flow η (σ * 0) x = x
    rw [mul_zero, flow_zero]
  have e₁ : α |t| = flow η t x := by
    change flow η (σ * |t|) x = flow η t x
    rw [hσt]
  rw [e₀, e₁] at hres
  exact hres

theorem flow_mem_leftHandSet_iff {x p : c.total} (hx : f x ∈ Ioo (0 : ℝ) 1)
    (hp : p ∈ f.criticalPoints) (s : ℝ) :
    flow ξ s x ∈ ξ.leftHandSet p ↔ x ∈ ξ.leftHandSet p := by
  have h : (fun t => flow ξ t (flow ξ s x)) = (fun t => flow ξ t x) ∘ fun t => t + s :=
    funext fun t => flow_flow ξ t s x
  rw [mem_leftHandSet_iff ξ (value_flow_mem_Ioo ξ hx s) hp, mem_leftHandSet_iff ξ hx hp, h,
    ← tendsto_map'_iff, map_add_atTop_eq]

theorem flow_mem_rightHandSet_iff {x p : c.total} (hx : f x ∈ Ioo (0 : ℝ) 1)
    (hp : p ∈ f.criticalPoints) (s : ℝ) :
    flow ξ s x ∈ ξ.rightHandSet p ↔ x ∈ ξ.rightHandSet p := by
  have key : ∀ (r : ℝ) (y : c.total), Tendsto (fun t => flow ξ t y) atBot (𝓝 p) →
      Tendsto (fun t => flow ξ t (flow ξ r y)) atBot (𝓝 p) := by
    intro r y hy
    have h : (fun t => flow ξ t (flow ξ r y)) = (fun t => flow ξ t y) ∘ fun t => t + r :=
      funext fun t => flow_flow ξ t r y
    rw [h]
    exact hy.comp (tendsto_atBot_add_const_right atBot r tendsto_id)
  rw [mem_rightHandSet_iff ξ (value_flow_mem_Ioo ξ hx s) hp, mem_rightHandSet_iff ξ hx hp]
  refine ⟨fun h => ?_, key s x⟩
  have h' := key (-s) _ h
  rwa [flow_neg_flow] at h'

theorem leftHandSet_congr (hη : η.toFun = ξ.toFun) (p : c.total) :
    η.leftHandSet p = ξ.leftHandSet p := by
  unfold GradientLikeField.leftHandSet
  rw [hη]

theorem rightHandSet_congr (hη : η.toFun = ξ.toFun) (p : c.total) :
    η.rightHandSet p = ξ.rightHandSet p := by
  unfold GradientLikeField.rightHandSet
  rw [hη]

end Novikov.SmoothCobordism.Slide
