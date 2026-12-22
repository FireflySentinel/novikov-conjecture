module

public import Novikov.WallSurgery.Normal.LiftDDisc

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module Bundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Normal

universe u v

open SmoothCobordism (closedModel cobordismModel CompactManifold RelativeCobordism SurgeryTube
  Surgery HandleSphere openUnitBall handlePoint norm_le_of_mem_openUnitBall
  contMDiffAt_of_comp_isLocalDiffeomorphAt)

section Disc

variable {k q m : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {T : SurgeryTube V q m} {S : Surgery T V'}
  {c : RelativeCobordism V V' B}

theorem exists_discNormal_of (τ : SurgeryTrace T S c) {Z : Type*} [TopologicalSpace Z]
    {b : Z → openUnitBall q × openUnitBall (m + 1)} (hb : Continuous b) :
    ∃ Dd : Z → (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ]
          (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1),
      (∀ y, Bijective (Dd y)) ∧
      (∀ x, Continuous fun y => (⟨τ.handle.disc (b y), Dd y x⟩ :
        TangentBundle (cobordismModel (k + 1)) c.total)) ∧
      ∀ (y : Z) x, ∃ ζ : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)),
        handleTwist (ballCoords q m (b y)).1 (ballCoords q m (b y)).2
            (dBallCoords q m (b y) ζ) = x ∧ dDisc τ (b y) ζ = Dd y x := by
  obtain ⟨E, hEb, hME, hEc⟩ := exists_twistLift q m hb
  refine ⟨fun y => (dDisc τ (b y)).comp (E y), fun y => ?_, fun x => ?_, fun y x => ?_⟩
  · exact (bijective_dDisc τ (b y)).comp (hEb y)
  · exact continuous_dDisc τ (hEc x)
  · exact ⟨E y x, hME y x, rfl⟩

end Disc

end Novikov.WallSurgery.Normal
