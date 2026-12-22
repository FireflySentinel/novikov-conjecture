module

public import Novikov.WallSurgery.Odd.DualBeltDerivRim

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff RealInnerProductSpace unitInterval

namespace Novikov.WallSurgery.Odd

open _root_.Novikov.SmoothCobordism (HandleSphere CompactManifold AttachingTube HandleAttachment
  openUnitBall handleCollar rimPoint cobordismModel)

universe u

variable {k n : ℕ} {X Y : CompactManifold.{u} (cobordismModel n)}
  {T : AttachingTube X (k + 1) (k + 1)} (h : HandleAttachment T Y)

local notation "V" => EuclideanSpace ℝ (Fin (k + 1))

theorem injective_cocoreDer {y : V} (hy : ‖y‖ ≤ 1) : Injective (cocoreDer h y) := by
  by_cases c : ‖y‖ ≤ 7 / 8
  · exact injective_cocoreDer_disc h hy c
  · exact injective_cocoreDer_rim h hy c

theorem bijective_cocoreDer (hn : n = 2 * k + 1) {y : V} (hy : ‖y‖ ≤ 1) :
    Bijective (cocoreDer h y) := by
  have d : Module.finrank ℝ (V × V) =
      Module.finrank ℝ ((Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)) := by
    rw [Module.finrank_prod, Module.finrank_prod, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin, Module.finrank_fin_fun]
    omega
  exact ⟨injective_cocoreDer h hy, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (cocoreDer h y).toLinearMap) d).1 (injective_cocoreDer h hy)⟩

end Novikov.WallSurgery.Odd
