module

public import Novikov.SmoothCobordism.Fundamental.Represents
public import Novikov.SmoothCobordism.HandleSlide.Transvection

@[expose] public section

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.HandleSlide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level Slide Whitney LevelGroup

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}
  {ξ : f.GradientLikeField} {q s α β : ℕ} {x : c.total}

theorem exists_handle_slide_represents [PathConnectedSpace V] [ConnectedSpace c.total]
    (hlr : Reflects ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩)
    (hls : ∀ v : V, Surjective (FundamentalGroup.map
      ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩ v))
    (m : Marking ξ q s α β x) (hord : ξ.IsOrdered)
    (hmin : ∀ p ∈ f.criticalPoints, ∀ l, p ∈ ξ.criticalOfIndex l → q + 2 ≤ l)
    (hsep : ∀ p ∈ f.criticalPoints, f p < m.value ↔ p ∈ ξ.criticalOfIndex (q + 2))
    (hreg : ∀ p ∈ f.criticalPoints, f p ≠ m.value) {i j : Fin α} (hij : i ≠ j) :
    ∃ (g : c.MorseFunction) (η : g.GradientLikeField) (m' : Marking η q s α β x),
      g.criticalPoints = f.criticalPoints ∧
      (∀ᶠ y in 𝓝ˢ ((cobordismModel (k + 1)).boundary c.total), g y = f y) ∧
      (∀ l, η.criticalOfIndex l = ξ.criticalOfIndex l) ∧ η.IsOrdered ∧
      m'.low = m.low ∧ m'.high = m.high ∧
      (∀ p ∈ g.criticalPoints, g p < m'.value ↔ p ∈ η.criticalOfIndex (q + 2)) ∧
      (∀ p ∈ g.criticalPoints, g p ≠ m'.value) ∧
      (∀ a b, m'.entry a b = if a = i then m.entry i b + m.entry j b else m.entry a b) ∧
      ∀ u z, m.Represents u z → m'.Represents (Matrix.vecMul u (1 - Matrix.single i j 1)) z := by
  obtain ⟨g, η, m', hc, hbd, hidx, ho, hl, hh, hs, hr, he, hrep⟩ :=
    exists_handle_slide hlr hls m hord hmin hsep hreg hij
  refine ⟨g, η, m', hc, hbd, hidx, ho, hl, hh, hs, hr, he, fun u z h => (hrep _ _).2 ?_⟩
  have e : (1 - Matrix.single i j 1) * (1 + Matrix.single i j 1) =
      (1 : Matrix (Fin α) (Fin α) (MonoidAlgebra ℤ (FundamentalGroup c.total x))) := by
    rw [sub_mul, one_mul, mul_add, mul_one, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
      add_zero, add_sub_cancel_right]
  rwa [Matrix.vecMul_vecMul, e, Matrix.vecMul_one]

end Novikov.SmoothCobordism.HandleSlide
