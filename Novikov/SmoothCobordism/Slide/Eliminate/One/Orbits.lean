module

public import Novikov.SmoothCobordism.Slide.Eliminate.One.Cover
public import Novikov.SmoothCobordism.SphereSum.Main
public import Novikov.SmoothCobordism.Slide.Orbit
public import Novikov.SmoothCobordism.Slide.MorseReverse

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology TopologicalSpace Module
open scoped Manifold ContDiff unitInterval

namespace Novikov.SmoothCobordism.Slide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level LevelGroup

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}

theorem flow_eq_of_field_eq {g g' : c.MorseFunction} (η : g.GradientLikeField)
    (η' : g'.GradientLikeField) {C : Set c.total} (h : ∀ y ∉ C, field η' y = field η y)
    {u : c.total} (t : ℝ) (hu : ∀ τ ∈ uIcc 0 t, flow η τ u ∉ C) : flow η' t u = flow η t u := by
  set sg : ℝ := if 0 ≤ t then 1 else -1 with hsg
  have hsgt : sg * |t| = t := by
    rw [hsg]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.mp h), neg_one_mul, neg_neg]
  set α : ℝ → c.total := fun τ => flow η (sg * τ) u with hα
  have hmem : ∀ τ ∈ Icc (0 : ℝ) |t|, sg * τ ∈ uIcc 0 t := by
    intro τ hτ
    rcases le_total 0 t with ht | ht
    · rw [uIcc_of_le ht]
      rw [abs_of_nonneg ht] at hτ
      have e : sg = 1 := ite_eq_left ht
      rw [e, one_mul]
      exact hτ
    · rw [uIcc_of_ge ht]
      rw [abs_of_nonpos ht] at hτ
      rcases ht.eq_or_lt with h0 | h0
      · rw [h0, neg_zero] at hτ
        have e : τ = 0 := le_antisymm hτ.2 hτ.1
        rw [e, mul_zero, h0]
        exact ⟨le_rfl, le_rfl⟩
      have e : sg = -1 := ite_eq_right (not_le.2 h0)
      rw [e, neg_one_mul]
      exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hcurve : IsMIntegralCurve α (sg • field η) := by
    have h₁ := (isMIntegralCurve_flow η u).comp_mul sg
    have e : ((fun t => flow η t u) ∘ fun τ => τ * sg) = α := by
      funext τ
      change flow η (τ * sg) u = flow η (sg * τ) u
      rw [mul_comm]
    rwa [e] at h₁
  have hderiv : ∀ τ ∈ Icc (0 : ℝ) |t|, HasMFDerivWithinAt 𝓘(ℝ) (cobordismModel (k + 1)) α
      (Icc 0 |t|) τ ((1 : ℝ →L[ℝ] ℝ).smulRight (sg • field η' (α τ))) := by
    intro τ hτ
    have e : (sg • field η) (α τ) = sg • field η' (α τ) := by
      rw [Pi.smul_apply, h _ (hu _ (hmem τ hτ))]
    rw [← e]
    exact (hcurve τ).hasMFDerivWithinAt
  have hres := flow_eq_of_isMIntegralCurveOn_smul η' (h := fun _ => sg) continuous_const
    (abs_nonneg t) hderiv
  have hint : (∫ _ in (0 : ℝ)..|t|, sg) = t := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm, hsgt]
  have e₀ : α 0 = u := by
    change flow η (sg * 0) u = u
    rw [mul_zero, flow_zero]
  have e₁ : α |t| = flow η t u := by
    change flow η (sg * |t|) u = flow η t u
    rw [hsgt]
  rw [e₀, e₁, hint] at hres
  exact hres.symm

theorem hitPoint_eq_of_value {g : c.MorseFunction} (η : g.GradientLikeField) {b : ℝ}
    {u : c.total} (hu : g u ∈ Ioo (0 : ℝ) 1) (hnc : u ∉ g.criticalPoints) {s : ℝ}
    (hs : g (flow η s u) = b) : u ∈ hitSet η b ∧ hitPoint η b u = flow η s u := by
  have h : u ∈ hitSet η b := ⟨hu, hnc, s, hs⟩
  refine ⟨h, ?_⟩
  unfold hitPoint
  rw [hitTime_eq h hs]

theorem hitPoint_flow {g : c.MorseFunction} (η : g.GradientLikeField) {b : ℝ} {u : c.total}
    (hu : u ∈ hitSet η b) (s : ℝ) :
    flow η s u ∈ hitSet η b ∧ hitPoint η b (flow η s u) = hitPoint η b u := by
  have h : flow η s u ∈ hitSet η b := (flow_mem_hitSet_iff η s).2 hu
  have hv : g (flow η (hitTime η b u - s) (flow η s u)) = b := by
    rw [flow_flow, sub_add_cancel]
    exact value_hitPoint hu
  refine ⟨h, (hitPoint_eq_of_value η h.1 h.2.1 hv).2.trans ?_⟩
  rw [flow_flow, sub_add_cancel]
  rfl

theorem notMem_leftHandSet_of_hit {g : c.MorseFunction} (η : g.GradientLikeField) {b : ℝ}
    {u r : c.total} (hu : u ∈ hitSet η b) (hr : r ∈ g.criticalPoints) (h : g r < b) :
    u ∉ η.leftHandSet r := by
  intro hm
  obtain ⟨hI, -, t, ht⟩ := hu
  have h1 := value_le_of_tendsto_atTop ((mem_leftHandSet_iff η hI hr).1 hm) t
  rw [ht] at h1
  exact absurd h (not_lt.2 h1)

theorem notMem_rightHandSet_of_hit {g : c.MorseFunction} (η : g.GradientLikeField) {b : ℝ}
    {u r : c.total} (hu : u ∈ hitSet η b) (hr : r ∈ g.criticalPoints) (h : b < g r) :
    u ∉ η.rightHandSet r := by
  intro hm
  obtain ⟨hI, -, t, ht⟩ := hu
  have h1 := le_value_of_tendsto_atBot ((mem_rightHandSet_iff η hI hr).1 hm) t
  rw [ht] at h1
  exact absurd h (not_lt.2 h1)

theorem homotopic_refl_hitPoint {g : c.MorseFunction} (η : g.GradientLikeField) {b : ℝ}
    {γ : HandleSphere 2 → c.total} (hγ : Continuous γ)
    (hc : Continuous fun θ => hitPoint η b (γ θ))
    (hτ : Continuous fun θ => hitTime η b (γ θ))
    (hnull : (pathOfCircle hγ).Homotopic (Path.refl _)) :
    (pathOfCircle hc).Homotopic (Path.refl _) := by
  set H : I × I → c.total := fun z =>
    flow η ((z.2 : ℝ) * hitTime η b (γ (circleLoop z.1))) (γ (circleLoop z.1)) with hH
  have hHc : Continuous H := by
    have h1 : Continuous fun z : I × I => circleLoop z.1 :=
      continuous_circleLoop.comp (continuous_subtype_val.comp continuous_fst)
    exact (continuous_flow η).comp (((continuous_subtype_val.comp continuous_snd).mul
      (hτ.comp h1)).prodMk (hγ.comp h1))
  set x : c.total := γ (circleLoop 0) with hx
  set y : c.total := hitPoint η b x with hy
  set ℓ : Path x y := ⟨⟨fun s : I => flow η ((s : ℝ) * hitTime η b x) x,
    (continuous_flow_time η x).comp (continuous_subtype_val.mul continuous_const)⟩, by
      change flow η (((0 : I) : ℝ) * hitTime η b x) x = x
      rw [Set.Icc.coe_zero, zero_mul, flow_zero], by
      change flow η (((1 : I) : ℝ) * hitTime η b x) x = y
      rw [Set.Icc.coe_one, one_mul]
      rfl⟩ with hℓ
  have hsq : ((pathOfCircle hγ).trans ℓ).Homotopic (ℓ.trans (pathOfCircle hc)) := by
    refine SphereSum.homotopic_of_square (H := H) hHc (pathOfCircle hγ) ℓ ℓ (pathOfCircle hc)
      (fun s => ?_) (fun s => ?_) (fun s => ?_) fun s => ?_
    · change γ (circleLoop s) =
        flow η (((0 : I) : ℝ) * hitTime η b (γ (circleLoop s))) (γ (circleLoop s))
      rw [Set.Icc.coe_zero, zero_mul, flow_zero]
    · change flow η ((s : ℝ) * hitTime η b x) x =
        flow η ((s : ℝ) * hitTime η b (γ (circleLoop ((1 : I) : ℝ))))
          (γ (circleLoop ((1 : I) : ℝ)))
      rw [Set.Icc.coe_one, circleLoop_zero_one]
    · change flow η ((s : ℝ) * hitTime η b x) x =
        flow η ((s : ℝ) * hitTime η b (γ (circleLoop ((0 : I) : ℝ))))
          (γ (circleLoop ((0 : I) : ℝ)))
      rw [Set.Icc.coe_zero]
    · change hitPoint η b (γ (circleLoop s)) =
        flow η (((1 : I) : ℝ) * hitTime η b (γ (circleLoop s))) (γ (circleLoop s))
      rw [Set.Icc.coe_one, one_mul]
      rfl
  refine Path.Homotopic.Quotient.eq.1 ?_
  have h1 := Path.Homotopic.Quotient.eq.2 hsq
  have h2 : Path.Homotopic.Quotient.mk (pathOfCircle hγ) =
      Path.Homotopic.Quotient.refl x := Path.Homotopic.Quotient.eq.2 hnull
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, h2,
    Path.Homotopic.Quotient.refl_trans] at h1
  have h3 := congrArg (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk ℓ).symm) h1
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans] at h3
  exact h3.symm

end Novikov.SmoothCobordism.Slide
