module

public import Novikov.WallSurgery.Normal.ImmersionExistence
public import Novikov.WallSurgery.Normal.ImmersionUnique
public import Novikov.WallSurgery.Normal.ImmersionInvariance

@[expose] public section

noncomputable section

open Set Function Metric Topology Module
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Normal

universe u v

open SmoothCobordism (CompactManifold HandleSphere)

variable {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {k q m : ℕ}

theorem exists_immersionClass (P : NormalMap.{u} ξ (k + 1)) (h : q + m = k + 1) (hm : 1 ≤ m)
    (α : SphereDatum P.map q) :
    ∃ f : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → P.manifold,
      InImmersionClass P.framing α f ∧
        ∀ g, InImmersionClass P.framing α g ↔
          IsTubeImmersion P.manifold g ∧
            (RegularHomotopic f g ∨
              RegularHomotopic (f ∘ Prod.map id (fibreReflection m)) g) := by
  obtain ⟨f, hf⟩ := exists_inImmersionClass P h hm α
  refine ⟨f, hf, fun g => ⟨fun hg => ⟨hg.1,
    regularHomotopic_of_inImmersionClass P h hm α hf hg⟩, fun hg => ?_⟩⟩
  rcases hg.2 with hr | hr
  · exact hf.of_regularHomotopic hr
  · exact hf.comp_fibreReflection.of_regularHomotopic hr

end Novikov.WallSurgery.Normal
