module

public import Novikov.SmoothBoundaryLClass

@[expose] public section

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff

namespace Novikov

open ManifoldCollar

structure SmoothBounding {d : ℕ} (M : ClosedOrientedManifold.{0} d) {Y : TopCat.{0}}
    (f : M.space ⟶ Y) where
  total : TopCat.{0}
  hausdorff : T2Space total
  compact : CompactSpace total
  secondCountable : SecondCountableTopology total
  boundary : Set total
  charts : ChartedSpace (Fin (d + 1) → ℝ) (↥(boundaryᶜ))
  smooth : IsManifold 𝓘(ℝ, Fin (d + 1) → ℝ) ∞ (↥(boundaryᶜ))
  collar : ManifoldCollar total boundary
  boundaryIso : M.space ≅ TopCat.of boundary
  smoothCollar : PontryaginDef.IsSmoothCollar collar M boundaryIso
  map : total ⟶ Y
  map_boundary : (boundaryIso.hom ≫ singularSubspaceIncl boundary) ≫ map = f

attribute [instance] SmoothBounding.hausdorff SmoothBounding.compact SmoothBounding.secondCountable
  SmoothBounding.charts SmoothBounding.smooth

structure SmoothFilling {d : ℕ} (M : ClosedOrientedManifold.{0} d) {Y : TopCat.{0}}
    (f : M.space ⟶ Y) extends SmoothBounding M f where
  cycle : CollaredFundamentalCycle (W := total) (A := boundary) d
  edgeChain : freeSimplicialChain (TopCat.toSSet.obj (TopCat.of boundary)) (d + 1)
  edge_fundamental :
    freeSimplicialMap (TopCat.toSSet.map boundaryIso.hom) d M.fundamentalFreeCycle =
      oaiIntegralChainToRationalFree (TopCat.of boundary) d cycle.edge +
        freeSimplicialBoundary (TopCat.toSSet.obj (TopCat.of boundary)) d edgeChain

end Novikov
