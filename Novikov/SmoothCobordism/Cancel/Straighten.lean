module

public import Novikov.SmoothCobordism.Cancel.StraightenTools
import Novikov.SmoothCobordism.Cancel.StraightenCharts
import Novikov.SmoothCobordism.Cancel.StraightenGlue

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric MeasureTheory Module
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Cancel

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

theorem exists_straightening (ξ : f.GradientLikeField) {p q : c.total} {l : ℕ}
    (hp : p ∈ ξ.criticalOfIndex l) (hq : q ∈ ξ.criticalOfIndex (l + 1)) {a b₀ b₁ : ℝ}
    (L : f.Level a) (hb₀ : 0 < b₀) (hpa : b₀ < f p ∧ f p < a) (hqa : a < f q ∧ f q < b₁)
    (hb₁ : b₁ < 1) (honly : ∀ r ∈ f.criticalPoints, f r ∈ Icc b₀ b₁ → r = p ∨ r = q)
    (hone : ∃ x, L.incl ⁻¹' ξ.rightHandSet p ∩ L.incl ⁻¹' ξ.leftHandSet q = {x})
    (htransverse : ∀ x, L.incl x ∈ ξ.rightHandSet p → L.incl x ∈ ξ.leftHandSet q →
      ∀ (i : HandleSphere (k + 2 - l) → L.manifold) (j : HandleSphere (l + 1) → L.manifold),
        Manifold.IsSmoothEmbedding (𝓡 (k + 2 - l - 1)) (manifoldModel (k + 1)) ∞ i →
        Manifold.IsSmoothEmbedding (𝓡 (l + 1 - 1)) (manifoldModel (k + 1)) ∞ j →
        range i = L.incl ⁻¹' ξ.rightHandSet p → range j = L.incl ⁻¹' ξ.leftHandSet q →
        ∀ y z, i y = x → j z = x →
          LinearMap.range (show EuclideanSpace ℝ (Fin (k + 2 - l - 1)) →L[ℝ] (Fin (k + 1) → ℝ)
              from mfderiv (𝓡 (k + 2 - l - 1)) (manifoldModel (k + 1)) i y).toLinearMap ⊔
            LinearMap.range (show EuclideanSpace ℝ (Fin (l + 1 - 1)) →L[ℝ] (Fin (k + 1) → ℝ)
              from mfderiv (𝓡 (l + 1 - 1)) (manifoldModel (k + 1)) j z).toLinearMap = ⊤)
    {U : Set c.total} (hU : IsOpen U) (htraj : ξ.trajectory p q ⊆ U)
    (hUs : Disjoint U (range c.side)) :
    ∃ ξ₁ : f.GradientLikeField, (∀ n, ξ₁.criticalOfIndex n = ξ.criticalOfIndex n) ∧
      (∀ x ∉ U, (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from ξ₁.toFun x) =
        ξ.toFun x) ∧ ∃ l' m : ℕ, Nonempty (Straightening ξ₁ p q l' m U) := by
  obtain ⟨m, ⟨En⟩⟩ := exists_ends ξ hp hq L hb₀ hpa hqa hb₁ honly hone htransverse
  obtain ⟨Al, Bm, hdet, hblock⟩ := En.exists_turn
  obtain ⟨D⟩ := En.exists_bend Al Bm hdet hblock hU htraj hUs
  exact En.straightening_of_bend Al Bm hU htraj D

end Novikov.SmoothCobordism.Cancel
