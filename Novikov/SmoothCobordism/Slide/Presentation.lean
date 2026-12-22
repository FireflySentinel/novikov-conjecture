module

public import Novikov.SmoothCobordism.Slide.Needs
public import Novikov.SmoothCobordism.Whitney.Statements
public import Mathlib.Algebra.MonoidAlgebra.Basic

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Module
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism

universe u

namespace Slide

open Whitney

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}

structure Marking {f : c.MorseFunction} (ξ : f.GradientLikeField) (q s α β : ℕ) (x : c.total) where
  dim_eq : q + s + 4 = k
  value : ℝ
  value_pos : 0 < value
  value_lt_one : value < 1
  level : f.Level value
  low : Fin β → c.total
  low_injective : Injective low
  range_low : range low = ξ.criticalOfIndex (q + 2)
  high : Fin α → c.total
  high_injective : Injective high
  range_high : range high = ξ.criticalOfIndex (q + 3)
  apply_low_lt : ∀ j, f (low j) < value
  lt_apply_high : ∀ i, value < f (high i)
  model : (EuclideanSpace ℝ (Fin (q + 2)) × EuclideanSpace ℝ (Fin (s + 3))) ≃L[ℝ]
    (Fin (k + 1) → ℝ)
  sphere : Fin α → HandleSphere (q + 3) → level.manifold
  isSmoothEmbedding_sphere : ∀ i, Manifold.IsSmoothEmbedding
    𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) (manifoldModel (k + 1)) ∞ (sphere i)
  range_sphere : ∀ i, range (sphere i) = level.incl ⁻¹' ξ.leftHandSet (high i)
  sphere_interior : ∀ i, range (sphere i) ⊆ (manifoldModel (k + 1)).interior level.manifold
  belt : Fin β → HandleSphere (s + 4) → level.manifold
  isSmoothEmbedding_belt : ∀ j, Manifold.IsSmoothEmbedding
    𝓘(ℝ, EuclideanSpace ℝ (Fin (s + 3))) (manifoldModel (k + 1)) ∞ (belt j)
  range_belt : ∀ j, range (belt j) = level.incl ⁻¹' ξ.rightHandSet (low j)
  belt_interior : ∀ j, range (belt j) ⊆ (manifoldModel (k + 1)).interior level.manifold
  isTransverse : ∀ i j, Whitney.IsTransverse (EuclideanSpace ℝ (Fin (q + 2)))
    (EuclideanSpace ℝ (Fin (s + 3))) (manifoldModel (k + 1)) (sphere i) (belt j)
  orient : Fin α → ManifoldOrientation (EuclideanSpace ℝ (Fin (q + 2))) (HandleSphere (q + 3))
  normal : ∀ j, NormalOrientation (EuclideanSpace ℝ (Fin (s + 3))) (manifoldModel (k + 1))
    (belt j)
  spherePoint : HandleSphere (q + 3)
  beltPoint : HandleSphere (s + 4)
  arc : ∀ i, Path x (level.incl (sphere i spherePoint))
  arc' : ∀ j, Path (level.incl (belt j beltPoint)) x

namespace Marking

variable {f : c.MorseFunction} {ξ : f.GradientLikeField} {q s α β : ℕ} {x : c.total}

theorem continuous_incl (m : Marking ξ q s α β x) : Continuous m.level.incl :=
  m.level.isSmoothEmbedding.isEmbedding.continuous

theorem continuous_incl_sphere (m : Marking ξ q s α β x) (i : Fin α) :
    Continuous (m.level.incl ∘ m.sphere i) :=
  m.continuous_incl.comp (m.isSmoothEmbedding_sphere i).isEmbedding.continuous

theorem continuous_incl_belt (m : Marking ξ q s α β x) (j : Fin β) :
    Continuous (m.level.incl ∘ m.belt j) :=
  m.continuous_incl.comp (m.isSmoothEmbedding_belt j).isEmbedding.continuous

def crossing (m : Marking ξ q s α β x) (i : Fin α) (j : Fin β)
    (p : HandleSphere (q + 3)) (p' : HandleSphere (s + 4)) (h : m.sphere i p = m.belt j p') :
    FundamentalGroup c.total x :=
  crossingElement (m.continuous_incl_sphere i) (m.continuous_incl_belt j) (m.arc i) (m.arc' j)
    p p' (congrArg m.level.incl h)

def entry (m : Marking ξ q s α β x) (i : Fin α) (j : Fin β) :
    MonoidAlgebra ℤ (FundamentalGroup c.total x) :=
  ∑ᶠ p : HandleSphere (q + 3) × HandleSphere (s + 4), ∑ᶠ h : m.sphere i p.1 = m.belt j p.2,
    MonoidAlgebra.single (m.crossing i j p.1 p.2 h)⁻¹
      (intersectionSign m.model (m.orient i) (m.normal j) (m.sphere i) p.1 p.2)

end Marking

end Slide

end Novikov.SmoothCobordism
