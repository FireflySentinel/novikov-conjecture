module

public import Novikov.WallSurgery.Odd.DualBeltDerivDisc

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

theorem continuous_cocoreDer {Z : Type*} [TopologicalSpace Z] {y : Z → V} {v : Z → V × V}
    (hy : Continuous y) (hv : Continuous v) (h1 : ∀ z, ‖y z‖ ≤ 1) :
    Continuous fun z => (⟨cocoreMap h (0, y z), cocoreDer h (y z) (v z)⟩ :
      TangentBundle (cobordismModel n) Y) := by
  have u : UniqueMDiffOn 𝓘(ℝ, V × V) (cocoreDomain k) :=
    uniqueMDiffOn_iff_uniqueDiffOn.2 uniqueDiffOn_cocoreDomain
  have t : ContinuousOn (tangentMapWithin 𝓘(ℝ, V × V) (cobordismModel n) (cocoreMap h)
      (cocoreDomain k)) (Bundle.TotalSpace.proj ⁻¹' cocoreDomain k) :=
    (contMDiffOn_cocoreMap h).continuousOn_tangentMapWithin (by simp) u
  set s : Z → TangentBundle 𝓘(ℝ, V × V) (V × V) := fun z => ⟨((0 : V), y z), v z⟩ with hs
  have sc : Continuous s := by
    have e : s = fun z => (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V × V)).symm
        (((0 : V), y z), v z) := rfl
    rw [e]
    exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V × V)).symm.continuous.comp
      ((continuous_const.prodMk hy).prodMk hv)
  have c := t.comp_continuous sc fun z => mem_cocoreDomain (h1 z)
  exact c

end Novikov.WallSurgery.Odd
