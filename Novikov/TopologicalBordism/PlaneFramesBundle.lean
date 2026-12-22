module

public import Novikov.TopologicalBordism.PlaneFrames
public import Novikov.TopologicalBordism.TautologicalBundle

@[expose] public section

noncomputable section

open CategoryTheory Opposite Set Topology Matrix Function
open Novikov.PontryaginDef
open scoped Simplicial

namespace Novikov

variable {q e p : ℕ} (hq : q = p + e) (hp : 0 < p) (A : (planeBorel hq hp).Subcomplex)

attribute [local irreducible] frameClassifyingMap frameAtSimplex

def framePlaneMap : C(RealizationModel (A : SSet.{0}), OrientedPlane q e) :=
  ⟨Quot.lift (fun r : RealizationRaw (A : SSet.{0}) =>
      planeProjectionMap q e (frameAtSimplex hq hp A r.1 r.2.1 r.2.2)) (by
    intro a b h
    cases h with
    | step α x t =>
      change planeProjectionMap q e (frameAtSimplex hq hp A _ ((A : SSet.{0}).map α.op x) t) =
        planeProjectionMap q e (frameAtSimplex hq hp A _ x (deltaMap α t))
      rw [frameAtSimplex_map]
      exact planeProjectionMap_smul _ _), by
    refine isQuotientMap_quot_mk.continuous_iff.mpr ?_
    change Continuous fun r : Σ n : SimplexCategory, Σ _ : (A : SSet.{0}).obj (op n),
      SimplexWeight n => planeProjectionMap q e (frameAtSimplex hq hp A r.1 r.2.1 r.2.2)
    refine continuous_sigma fun n => continuous_sigma fun a => ?_
    exact (planeProjectionMap q e).continuous.comp (frameAtSimplex hq hp A n a).continuous⟩

def frameBundleRaw (w : EuclideanSpace ℝ (Fin q)) (r : RealizationRaw (A : SSet.{0})) :
    (orientedUniversalTwist e).Total :=
  (orientedUniversalTwist e).point r.1 ((frameClassifyingMap hq hp A).app (op r.1) r.2.1) r.2.2
    (tautologicalVector (frameAtSimplex hq hp A r.1 r.2.1 r.2.2) w)

theorem frameBundleRaw_step (w : EuclideanSpace ℝ (Fin q)) {m n : SimplexCategory} (α : m ⟶ n)
    (a : (A : SSet.{0}).obj (op n)) (t : Delta m) :
    frameBundleRaw hq hp A w ⟨m, (A : SSet.{0}).map α.op a, t⟩ =
      frameBundleRaw hq hp A w ⟨n, a, deltaMap α t⟩ := by
  have hnat : (frameClassifyingMap hq hp A).app (op m) ((A : SSet.{0}).map α.op a) =
      (orientedBundleClassifyingSimplicialSet e).map α.op
        ((frameClassifyingMap hq hp A).app (op n) a) :=
    NatTrans.naturality_apply (frameClassifyingMap hq hp A) α.op a
  have hv : tautologicalVector (frameAtSimplex hq hp A m ((A : SSet.{0}).map α.op a) t) w =
      (orientedUniversalTwist e).transition α ((frameClassifyingMap hq hp A).app (op n) a) t
        (tautologicalVector (frameAtSimplex hq hp A n a (deltaMap α t)) w) := by
    rw [frameAtSimplex_map, tautologicalVector_smul]
    exact (frameTransition hq hp A α a t _).symm
  exact (congrArg₂ (fun y u => (orientedUniversalTwist e).point m y t u) hnat hv).trans
    ((orientedUniversalTwist e).point_step α ((frameClassifyingMap hq hp A).app (op n) a) t
      (tautologicalVector (frameAtSimplex hq hp A n a (deltaMap α t)) w))

def frameBundleMap (b : RealizationModel (A : SSet.{0})) (w : EuclideanSpace ℝ (Fin q)) :
    (orientedUniversalTwist e).Total :=
  Quot.lift (frameBundleRaw hq hp A w) (by
    intro a b h
    cases h with
    | step α x t => exact frameBundleRaw_step hq hp A w α x t) b

end Novikov
