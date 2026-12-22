module

public import Novikov.WallSurgery.Normal.LiftBall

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

def dDisc (τ : SurgeryTrace T S c) (d : openUnitBall q × openUnitBall (m + 1)) :
    (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ]
      (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
  mfderiv ((𝓡 q).prod (𝓡 (m + 1))) (cobordismModel (k + 1)) τ.handle.disc d

theorem bijective_dDisc (τ : SurgeryTrace T S c) (d : openUnitBall q × openUnitBall (m + 1)) :
    Bijective (dDisc τ d) :=
  ((τ.handle.disc_isSmoothOpenEmbedding.isLocalDiffeomorph d).mfderivToContinuousLinearEquiv
    (show (∞ : WithTop ℕ∞) ≠ 0 by simp)).bijective

theorem continuous_dDisc (τ : SurgeryTrace T S c) {Z : Type*} [TopologicalSpace Z]
    {b : Z → openUnitBall q × openUnitBall (m + 1)}
    {v : Z → EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))}
    (h : Continuous fun z => (⟨b z, v z⟩ : TangentBundle ((𝓡 q).prod (𝓡 (m + 1)))
      (openUnitBall q × openUnitBall (m + 1)))) :
    Continuous fun z => (⟨τ.handle.disc (b z), dDisc τ (b z) (v z)⟩ :
      TangentBundle (cobordismModel (k + 1)) c.total) := by
  have h₁ : Continuous (tangentMap ((𝓡 q).prod (𝓡 (m + 1))) (cobordismModel (k + 1))
      τ.handle.disc) :=
    τ.handle.disc_isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff.continuous_tangentMap
      (by simp)
  exact h₁.comp h

end Disc

end Novikov.WallSurgery.Normal
