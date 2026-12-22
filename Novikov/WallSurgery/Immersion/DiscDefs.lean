module

public import Novikov.WallSurgery.Immersion.Statements

@[expose] public section

noncomputable section

open Set Function Metric Topology
open Novikov.SmoothCobordism
open scoped Manifold ContDiff

namespace Novikov.WallSurgery

section Disc

variable {q p n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
  [IsManifold (closedModel n) ∞ M]

local notation "𝔽" => EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)

def discCore (q p : ℕ) : Set (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)) :=
  closedBall 0 1 ×ˢ {0}

def discRim (q p : ℕ) : Set (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)) :=
  sphere 0 1 ×ˢ {0}

structure IsImmersionOn (n : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    (g : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p) → M)
    (W : Set (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p))) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p))
    (closedModel n) ∞ g W
  injective_mfderiv : ∀ x ∈ W, Injective
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)) (closedModel n) g x)

def derivativeField (g : 𝔽 → M) (w : 𝔽 × 𝔽) : TangentBundle (closedModel n) M :=
  tangentMap 𝓘(ℝ, 𝔽) (closedModel n) g ⟨w.1, w.2⟩

structure FrameFieldOn (n : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold (closedModel n) ∞ M]
    (U : Set (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p))) where
  toFun : (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)) ×
    (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)) → TangentBundle (closedModel n) M
  continuousOn_toFun : ContinuousOn toFun (U ×ˢ univ)
  linear : ∀ x ∈ U, ∃ (y : M) (L : (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p))
    →ₗ[ℝ] (Fin n → ℝ)), Injective L ∧ ∀ v, toFun (x, v) = ⟨y, L v⟩

structure FieldsHomotopicRel {U : Set 𝔽} (A : Set 𝔽) (F G : 𝔽 × 𝔽 → TangentBundle (closedModel n) M)
    : Prop where
  exists_family : ∃ H : unitInterval → FrameFieldOn n (M := M) U,
    ContinuousOn (fun w : unitInterval × (𝔽 × 𝔽) => (H w.1).toFun w.2) (univ ×ˢ (U ×ˢ univ)) ∧
    EqOn (H 0).toFun F (U ×ˢ univ) ∧ EqOn (H 1).toFun G (U ×ˢ univ) ∧
    ∀ t, EqOn (H t).toFun F (A ×ˢ univ)

structure RegularlyHomotopicOn (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold (closedModel n) ∞ M]
    (W B : Set (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)))
    (g₀ g₁ : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p) → M) : Prop where
  exists_family : ∃ G : unitInterval → EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p) → M,
    (∀ t, IsImmersionOn n (G t) W) ∧
    ContinuousOn (fun w : unitInterval × ((EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)) ×
      (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p))) =>
        derivativeField (n := n) (G w.1) w.2) (univ ×ˢ (W ×ˢ univ)) ∧
    EqOn (G 0) g₀ W ∧ EqOn (G 1) g₁ W ∧ ∀ t, EqOn (G t) g₀ B

end Disc

end Novikov.WallSurgery
