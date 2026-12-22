module

public import Novikov.TopologicalBordism.PlaneFramesBundle

@[expose] public section

noncomputable section

open CategoryTheory Opposite Set Topology Matrix Function
open Novikov.PontryaginDef
open scoped Simplicial

namespace Novikov

variable {q e p : ℕ} (hq : q = p + e) (hp : 0 < p) (A : (planeBorel hq hp).Subcomplex)

attribute [local irreducible] frameClassifyingMap frameAtSimplex

theorem continuous_frameBundleRaw_simplex (n : SimplexCategory) (a : (A : SSet.{0}).obj (op n)) :
    Continuous fun z : SimplexWeight n × EuclideanSpace ℝ (Fin q) =>
      frameBundleRaw hq hp A z.2 ⟨n, a, z.1⟩ := by
  have h1 : Continuous fun z : SimplexWeight n × EuclideanSpace ℝ (Fin q) =>
      (z.1, tautologicalVector (frameAtSimplex hq hp A n a z.1) z.2) :=
    continuous_fst.prodMk (continuous_tautologicalVector.comp
      (((frameAtSimplex hq hp A n a).continuous.comp continuous_fst).prodMk continuous_snd))
  exact ((orientedUniversalTwist e).continuous_point n
    ((frameClassifyingMap hq hp A).app (op n) a)).comp h1

theorem continuous_frameBundleRaw :
    Continuous fun z : RealizationRaw (A : SSet.{0}) × EuclideanSpace ℝ (Fin q) =>
      frameBundleRaw hq hp A z.2 z.1 := by
  change Continuous fun z : (Σ n : SimplexCategory, Σ _ : (A : SSet.{0}).obj (op n),
      SimplexWeight n) × EuclideanSpace ℝ (Fin q) => frameBundleRaw hq hp A z.2 z.1
  have h1 : Continuous fun z : Σ n : SimplexCategory,
      (Σ _ : (A : SSet.{0}).obj (op n), SimplexWeight n) × EuclideanSpace ℝ (Fin q) =>
      frameBundleRaw hq hp A z.2.2 ⟨z.1, z.2.1⟩ := by
    refine continuous_sigma fun n => ?_
    have h2 : Continuous fun z : Σ _ : (A : SSet.{0}).obj (op n),
        SimplexWeight n × EuclideanSpace ℝ (Fin q) =>
        frameBundleRaw hq hp A z.2.2 ⟨n, z.1, z.2.1⟩ :=
      continuous_sigma fun a => continuous_frameBundleRaw_simplex hq hp A n a
    exact h2.comp (Homeomorph.sigmaProdDistrib
      (X := fun _ : (A : SSet.{0}).obj (op n) => SimplexWeight n)
      (Y := EuclideanSpace ℝ (Fin q))).continuous
  exact h1.comp (Homeomorph.sigmaProdDistrib
    (X := fun n : SimplexCategory => Σ _ : (A : SSet.{0}).obj (op n), SimplexWeight n)
    (Y := EuclideanSpace ℝ (Fin q))).continuous

theorem continuous_frameBundleMap :
    Continuous fun z : RealizationModel (A : SSet.{0}) × EuclideanSpace ℝ (Fin q) =>
      frameBundleMap hq hp A z.1 z.2 := by
  have hmk : IsQuotientMap (Quot.mk (RealizationRelation (A : SSet.{0})) :
      RealizationRaw (A : SSet.{0}) → RealizationModel (A : SSet.{0})) := isQuotientMap_quot_mk
  exact hmk.continuous_lift_prod_left (continuous_frameBundleRaw hq hp A)

def frameBaseMap : C(RealizationModel (A : SSet.{0}), OrientedBase e) :=
  ⟨realizationModelMap (frameClassifyingMap hq hp A),
    realizationModelMap_continuous (frameClassifyingMap hq hp A)⟩

theorem projection_frameBundleMap (b : RealizationModel (A : SSet.{0}))
    (w : EuclideanSpace ℝ (Fin q)) :
    (orientedUniversalTwist e).projection (frameBundleMap hq hp A b w) =
      frameBaseMap hq hp A b := by
  obtain ⟨r, rfl⟩ := Quot.mk_surjective b
  rfl

theorem frameBundleMap_zero (b : RealizationModel (A : SSet.{0})) :
    frameBundleMap hq hp A b 0 =
      (orientedUniversalTwist e).zeroSection (frameBaseMap hq hp A b) := by
  obtain ⟨r, rfl⟩ := Quot.mk_surjective b
  change (orientedUniversalTwist e).point _ _ _ (tautologicalVector _ 0) = _
  rw [tautologicalVector_zero]
  rfl

end Novikov
