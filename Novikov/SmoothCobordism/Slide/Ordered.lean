module

public import Novikov.SmoothCobordism.Trajectory
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic

@[expose] public section

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism

universe u

namespace RelativeCobordism.MorseFunction.GradientLikeField

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

def IsOrdered (ξ : f.GradientLikeField) : Prop :=
  ∀ l m p q, p ∈ ξ.criticalOfIndex l → q ∈ ξ.criticalOfIndex m → p ≠ q →
    (ξ.rightHandSet p ∩ ξ.leftHandSet q).Nonempty → l < m

theorem mfderiv_apply_nonneg (ξ : f.GradientLikeField) (x : c.total) :
    (0 : ℝ) ≤ mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) f x (ξ.toFun x) := by
  by_cases hx : x ∈ f.criticalPoints
  · have h : mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) f x = 0 := hx
    rw [h]
    exact le_rfl
  · exact (ξ.pos x hx).le

theorem monotoneOn_comp_integralCurve (ξ : f.GradientLikeField) {γ : ℝ → c.total} {s : Set ℝ}
    (hs : Convex ℝ s) (hγ : IsMIntegralCurveOn γ ξ.toFun s) : MonotoneOn (f ∘ γ) s := by
  have hd : ∀ t ∈ s, HasDerivWithinAt (f ∘ γ)
      (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) f (γ t) (ξ.toFun (γ t))) s t := by
    intro t ht
    have hf : HasMFDerivAt (cobordismModel (k + 1)) 𝓘(ℝ) f (γ t)
        (mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) f (γ t)) :=
      (f.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
    have h := hf.comp_hasMFDerivWithinAt t (hγ t ht)
    have hfd : HasFDerivWithinAt (𝕜 := ℝ) (f ∘ γ)
        (show ℝ →L[ℝ] ℝ from (mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) f (γ t)).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (ξ.toFun (γ t)))) s t :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp h
    refine hfd.hasDerivWithinAt.congr_deriv ?_
    change (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) f (γ t)
      ((1 : ℝ) • ξ.toFun (γ t))) = _
    rw [one_smul]
  refine monotoneOn_of_deriv_nonneg hs (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => ((hd t (interior_subset ht)).mono interior_subset).differentiableWithinAt)
    fun t ht => ?_
  rw [((hd t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).deriv]
  exact ξ.mfderiv_apply_nonneg _

theorem apply_le_of_mem_leftHandSet (ξ : f.GradientLikeField) {γ : ℝ → c.total} {q : c.total}
    (hγ : IsMIntegralCurveOn γ ξ.toFun (Ici 0)) (hlim : Tendsto γ atTop (𝓝 q)) {t : ℝ}
    (ht : 0 ≤ t) : f (γ t) ≤ f q := by
  have hmono := ξ.monotoneOn_comp_integralCurve (convex_Ici 0) hγ
  refine ge_of_tendsto ((f.contMDiff.continuous.tendsto q).comp hlim) ?_
  filter_upwards [eventually_ge_atTop t] with u hu
  exact hmono ht (ht.trans hu) hu

theorem le_apply_of_mem_rightHandSet (ξ : f.GradientLikeField) {γ : ℝ → c.total} {p : c.total}
    (hγ : IsMIntegralCurveOn γ ξ.toFun (Iic 0)) (hlim : Tendsto γ atBot (𝓝 p)) {t : ℝ}
    (ht : t ≤ 0) : f p ≤ f (γ t) := by
  have hmono := ξ.monotoneOn_comp_integralCurve (convex_Iic 0) hγ
  refine le_of_tendsto ((f.contMDiff.continuous.tendsto p).comp hlim) ?_
  filter_upwards [eventually_le_atBot t] with u hu
  exact hmono (hu.trans ht) ht hu

theorem isOrdered_of_eqOn_outside {ξ ζ : f.GradientLikeField} (hξ : ξ.IsOrdered) {a b : ℝ}
    (hab : a ≤ b)
    (heq : EqOn (fun x => (ζ.toFun x : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)))
      (fun x => ξ.toFun x) (f ⁻¹' Ioo a b)ᶜ)
    (hidx : ∀ l, ζ.criticalOfIndex l = ξ.criticalOfIndex l) {l₀ : ℕ}
    (hlow : ∀ p ∈ f.criticalPoints, f p < a → p ∈ ξ.criticalOfIndex l₀)
    (hhigh : ∀ p ∈ f.criticalPoints, b < f p → p ∈ ξ.criticalOfIndex (l₀ + 1))
    (hreg : ∀ p ∈ f.criticalPoints, f p ∉ Icc a b) : ζ.IsOrdered := by
  intro l m p q hp hq hne ⟨x, ⟨γ₁, h₁0, h₁, t₁⟩, ⟨γ₂, h₂0, h₂, t₂⟩⟩
  rw [hidx] at hp hq
  have hpx : f p ≤ f x := h₁0 ▸ ζ.le_apply_of_mem_rightHandSet h₁ t₁ le_rfl
  have hxq : f x ≤ f q := h₂0 ▸ ζ.apply_le_of_mem_leftHandSet h₂ t₂ le_rfl
  have hindex : ∀ {r : c.total} {n n' : ℕ}, r ∈ ξ.criticalOfIndex n →
      r ∈ ξ.criticalOfIndex n' → n = n' := by
    rintro r n n' ⟨_, h⟩ ⟨_, h'⟩
    exact h.symm.trans h'
  have hside : ∀ r ∈ f.criticalPoints, f r < a ∨ b < f r := by
    intro r hr
    rcases lt_or_ge (f r) a with h | h
    · exact Or.inl h
    refine Or.inr (lt_of_not_ge fun h' => hreg r hr ⟨h, h'⟩)
  have hback : ∀ u ≤ (0 : ℝ), f (γ₁ u) ≤ f x := fun u hu =>
    h₁0 ▸ ζ.monotoneOn_comp_integralCurve (convex_Iic 0) h₁ hu (self_mem_Iic) hu
  have hfwd : ∀ u, (0 : ℝ) ≤ u → f x ≤ f (γ₂ u) := fun u hu =>
    h₂0 ▸ ζ.monotoneOn_comp_integralCurve (convex_Ici 0) h₂ (self_mem_Ici) hu hu
  have hfin : (∀ y : c.total, (f y < a ∨ b < f y) → (ζ.toFun y :
        (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) = ξ.toFun y) := by
    intro y hy
    refine heq fun h => ?_
    rcases hy with hy | hy
    · exact (lt_asymm hy h.1).elim
    · exact (lt_asymm hy h.2).elim
  have htransfer : (∀ u ≤ (0 : ℝ), f (γ₁ u) < a ∨ b < f (γ₁ u)) →
      (∀ u, (0 : ℝ) ≤ u → f (γ₂ u) < a ∨ b < f (γ₂ u)) → l < m := by
    intro h₃ h₄
    refine hξ l m p q hp hq hne ⟨x, ⟨γ₁, h₁0, fun u hu => ?_, t₁⟩, ⟨γ₂, h₂0, fun u hu => ?_, t₂⟩⟩
    · have e : ζ.toFun (γ₁ u) = ξ.toFun (γ₁ u) := hfin _ (h₃ u hu)
      rw [← e]
      exact h₁ u hu
    · have e : ζ.toFun (γ₂ u) = ξ.toFun (γ₂ u) := hfin _ (h₄ u hu)
      rw [← e]
      exact h₂ u hu
  rcases hside p hp.1 with hpa | hpb
  · rcases hside q hq.1 with hqa | hqb
    · refine htransfer (fun u hu => Or.inl ?_) fun u hu => Or.inl ?_
      · exact (hback u hu).trans_lt (hxq.trans_lt hqa)
      · exact (ζ.apply_le_of_mem_leftHandSet h₂ t₂ hu).trans_lt hqa
    · have e₁ := hindex hp (hlow p hp.1 hpa)
      have e₂ := hindex hq (hhigh q hq.1 hqb)
      omega
  · rcases hside q hq.1 with hqa | hqb
    · exact absurd (hpx.trans hxq) (not_le.mpr (hqa.trans_le (hab.trans hpb.le)))
    · refine htransfer (fun u hu => Or.inr ?_) fun u hu => Or.inr ?_
      · exact hpb.trans_le (ζ.le_apply_of_mem_rightHandSet h₁ t₁ hu)
      · exact hpb.trans_le (hpx.trans (hfwd u hu))

end RelativeCobordism.MorseFunction.GradientLikeField

end Novikov.SmoothCobordism
