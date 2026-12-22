module

public import Novikov.SmoothCobordism.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Geometry.Manifold.Instances.Real

@[expose] public section

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism

universe u

namespace RelativeCobordism

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}

theorem pathConnectedSpace_total [ConnectedSpace c.total] : PathConnectedSpace c.total := by
  have hconvex : Convex ℝ {v : Fin (k + 1) → ℝ | ∀ i : Fin (k + 1), i.val = 0 → 0 ≤ v i} :=
    fun _ hu _ hv _ _ ha hb _ i hi => add_nonneg (mul_nonneg ha (hu i hi)) (mul_nonneg hb (hv i hi))
  have : LocallyPathConnectedSpace (ManifoldHalfSpace (k + 1)) := hconvex.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) :=
    inferInstanceAs (LocallyPathConnectedSpace (ManifoldHalfSpace (k + 1) × EuclideanHalfSpace 1))
  have : LocallyPathConnectedSpace c.total :=
    ChartedSpace.locallyPathConnectedSpace
      (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) c.total
  exact pathConnectedSpace_iff_connectedSpace.mpr inferInstance

end RelativeCobordism

end Novikov.SmoothCobordism
