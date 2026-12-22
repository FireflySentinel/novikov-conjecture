module

public import Novikov.WallSurgery.Odd.DualBeltSmooth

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

def cocoreDer (y : EuclideanSpace ℝ (Fin (k + 1))) :
    (EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1))) →L[ℝ]
      (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1) :=
  mfderivWithin 𝓘(ℝ, V × V) (cobordismModel n) (cocoreMap h) (cocoreDomain k) (0, y)

theorem mem_cocoreDomain {y : V} (hy : ‖y‖ ≤ 1) : ((0 : V), y) ∈ cocoreDomain k :=
  ⟨mem_ball_self one_pos, mem_closedBall_zero_iff.2 hy⟩

theorem injective_cocoreDer_disc {y : V} (hy : ‖y‖ ≤ 1) (c : ‖y‖ ≤ 7 / 8) : Injective (cocoreDer h y) := by
  set p : V × V := (0, y) with hp
  have ps : p ∈ cocoreDomain k := mem_cocoreDomain hy
  have hx : p.1 ∈ openUnitBall (k + 1) := mem_ball_self one_pos
  have hS : UniqueMDiffWithinAt 𝓘(ℝ, V × V) (cocoreDomain k) p :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_cocoreDomain p ps)
  change Injective (mfderivWithin 𝓘(ℝ, V × V) (cobordismModel n) (cocoreMap h) (cocoreDomain k) p)
  have hy' : p.2 ∈ openUnitBall (k + 1) := mem_ball_zero_iff.2 (c.trans_lt (by norm_num))
  set Q : V × V → openUnitBall (k + 1) × openUnitBall (k + 1) :=
    fun q => (liftBall q.1, liftBall q.2) with hQ
  set ρ : openUnitBall (k + 1) × openUnitBall (k + 1) → V × V :=
    fun q => ((q.1 : V), (q.2 : V)) with hρ
  have e : cocoreMap h =ᶠ[𝓝[cocoreDomain k] p] h.disc ∘ Q :=
    (cocoreMap_eventually_disc h hx hy').filter_mono nhdsWithin_le_nhds
  rw [e.mfderivWithin_eq (e.self_of_nhdsWithin ps)]
  have dQ : ContMDiffAt 𝓘(ℝ, V × V) ((𝓡 (k + 1)).prod (𝓡 (k + 1))) ∞ Q p :=
    (contMDiffAt_liftBall_fst hx).prodMk (contMDiffAt_liftBall_snd hy')
  have dρ : ContMDiff ((𝓡 (k + 1)).prod (𝓡 (k + 1))) 𝓘(ℝ, V × V) ∞ ρ := by
    have a : ContMDiff ((𝓡 (k + 1)).prod (𝓡 (k + 1))) (𝓡 (k + 1)) ∞
        (fun q : openUnitBall (k + 1) × openUnitBall (k + 1) => (q.1 : V)) :=
      contMDiff_subtype_val.comp contMDiff_fst
    have b : ContMDiff ((𝓡 (k + 1)).prod (𝓡 (k + 1))) (𝓡 (k + 1)) ∞
        (fun q : openUnitBall (k + 1) × openUnitBall (k + 1) => (q.2 : V)) :=
      contMDiff_subtype_val.comp contMDiff_snd
    exact a.prodMk_space b
  have left : ∀ᶠ z in 𝓝[cocoreDomain k] p, ρ (Q z) = z := by
    have o : IsOpen ((openUnitBall (k + 1) : Set V) ×ˢ (openUnitBall (k + 1) : Set V)) :=
      (openUnitBall (k + 1)).isOpen.prod (openUnitBall (k + 1)).isOpen
    filter_upwards [mem_nhdsWithin_of_mem_nhds (o.mem_nhds ⟨hx, hy'⟩)] with z hz
    exact Prod.ext (liftBall_val hz.1) (liftBall_val hz.2)
  exact injective_mfderivWithin_of_leftInverse (I₁ := (𝓡 (k + 1)).prod (𝓡 (k + 1)))
    (ρ := ρ) (h.disc_isSmoothOpenEmbedding.isLocalDiffeomorph _)
    (dQ.contMDiffWithinAt.mdifferentiableWithinAt (by simp))
    ((dρ _).mdifferentiableAt (by simp)) left
    (Prod.ext (liftBall_val hx) (liftBall_val hy')) hS
end Novikov.WallSurgery.Odd
