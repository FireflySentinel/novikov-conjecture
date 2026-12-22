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

theorem injective_cocoreDer_rim {y : V} (hy : ‖y‖ ≤ 1) (c : ¬‖y‖ ≤ 7 / 8) :
    Injective (cocoreDer h y) := by
  set p : V × V := (0, y) with hp
  have ps : p ∈ cocoreDomain k := mem_cocoreDomain hy
  have hx : p.1 ∈ openUnitBall (k + 1) := mem_ball_self one_pos
  have hS : UniqueMDiffWithinAt 𝓘(ℝ, V × V) (cocoreDomain k) p :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_cocoreDomain p ps)
  change Injective (mfderivWithin 𝓘(ℝ, V × V) (cobordismModel n) (cocoreMap h) (cocoreDomain k) p)
  have hy' : 3 / 4 < ‖p.2‖ := by
    change 3 / 4 < ‖y‖
    linarith [not_le.1 c]
  set ρ : openUnitBall (k + 1) × handleCollar (k + 1) → V × V :=
    fun q => ((q.1 : V), rimPoint q.2) with hρ
  have e : cocoreMap h =ᶠ[𝓝[cocoreDomain k] p] h.rim ∘ cocoreRimLift :=
    cocoreMap_eventually_rim h hx hy'
  rw [e.mfderivWithin_eq (e.self_of_nhdsWithin ps)]
  have dρ : ContMDiff ((𝓡 (k + 1)).prod ((𝓡 (k + 1 - 1)).prod (𝓡∂ 1))) 𝓘(ℝ, V × V) ∞ ρ := by
    have a : ContMDiff ((𝓡 (k + 1)).prod ((𝓡 (k + 1 - 1)).prod (𝓡∂ 1))) (𝓡 (k + 1)) ∞
        (fun q : openUnitBall (k + 1) × handleCollar (k + 1) => (q.1 : V)) :=
      contMDiff_subtype_val.comp contMDiff_fst
    have b : ContMDiff ((𝓡 (k + 1)).prod ((𝓡 (k + 1 - 1)).prod (𝓡∂ 1))) (𝓡 (k + 1)) ∞
        (fun q : openUnitBall (k + 1) × handleCollar (k + 1) => rimPoint q.2) :=
      contMDiff_rimPoint.comp contMDiff_snd
    exact a.prodMk_space b
  have left : ∀ᶠ z in 𝓝[cocoreDomain k] p, ρ (cocoreRimLift z) = z := by
    have o : IsOpen ((openUnitBall (k + 1) : Set V) ×ˢ {y : V | 3 / 4 < ‖y‖}) :=
      (openUnitBall (k + 1)).isOpen.prod (isOpen_lt continuous_const continuous_norm)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (o.mem_nhds ⟨hx, hy'⟩),
      self_mem_nhdsWithin] with z hz hs
    exact Prod.ext (liftBall_val hz.1)
      (rimPoint_cocorePolar (le_of_lt hz.2) (mem_closedBall_zero_iff.1 hs.2))
  exact injective_mfderivWithin_of_leftInverse
    (I₁ := (𝓡 (k + 1)).prod ((𝓡 (k + 1 - 1)).prod (𝓡∂ 1)))
    (ρ := ρ) (h.rim_isSmoothOpenEmbedding.isLocalDiffeomorph _)
    ((contMDiffWithinAt_cocoreRimLift hx hy' hy).mdifferentiableWithinAt (by simp))
    ((dρ _).mdifferentiableAt (by simp)) left
    (Prod.ext (liftBall_val hx) (rimPoint_cocorePolar (le_of_lt hy') hy)) hS

end Novikov.WallSurgery.Odd
