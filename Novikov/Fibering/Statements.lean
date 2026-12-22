module

public import Novikov.SmoothCobordism.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.CWComplex.Classical.Finite
public import Mathlib.Topology.Homotopy.Basic

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace
open Novikov.SmoothCobordism
open scoped Manifold ContDiff

namespace Novikov.Fibering

universe u

structure IsSmoothFiberBundle {E H E' H' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') {M : Type u} [TopologicalSpace M]
    [ChartedSpace H M] (p : C(M, Circle)) : Prop where
  trivial : ∀ y : Circle, ∃ U : Opens Circle, y ∈ U ∧ ∃ F : CompactManifold.{u} J,
    ∃ Φ : (F × U) ≃ₘ⟮J.prod (𝓡 1), I⟯ (⟨p ⁻¹' U, U.isOpen.preimage p.continuous⟩ : Opens M),
      ∀ z, p (Φ z) = z.2

def InfiniteCyclicCover {M : Type u} [TopologicalSpace M] (f : C(M, Circle)) : Type u :=
  {z : M × ℝ // Circle.exp z.2 = f z.1}

instance {M : Type u} [TopologicalSpace M] (f : C(M, Circle)) :
    TopologicalSpace (InfiniteCyclicCover f) :=
  inferInstanceAs (TopologicalSpace {z : M × ℝ // Circle.exp z.2 = f z.1})

def HasFiniteHomotopyType (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CWComplex (univ : Set Y)),
    RelCWComplex.Finite (univ : Set Y) ∧ Nonempty (ContinuousMap.HomotopyEquiv X Y)

end Novikov.Fibering
