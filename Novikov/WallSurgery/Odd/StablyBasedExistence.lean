module

public import Novikov.WallSurgery.Odd.StablyBased
public import Novikov.WallSurgery.Odd.MiddleHandlesBased
public import Novikov.SmoothCobordism.Slide.LevelMarking
public import Novikov.SmoothCobordism.Slide.InverseHandles
public import Novikov.SmoothCobordism.Slide.ReverseEntry
public import Novikov.WallSurgery.Odd.SphereSurgery
public import Novikov.SmoothCobordism.Slide.InversePairs
public import Novikov.SmoothCobordism.Slide.Ordered
public import Novikov.SmoothCobordism.Slide.Elimination
public import Novikov.SmoothCobordism.Slide.PathConnected
public import Novikov.SmoothCobordism.Slide.CoverHomology
public import Novikov.SmoothCobordism.Fundamental.Represents
public import Novikov.Fibering.CircleCover
public import Novikov.Fibering.Whitehead.Connected
public import Novikov.WhiteheadGroup.BassHellerSwan
public import Novikov.WallSurgery.Odd.LagrangianEvenSphereCover

@[expose] public section

noncomputable section

open Set Function Topology Matrix MulOpposite ContinuousMap
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff Matrix unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality OAI.Topology.HomotopyGroup
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel IsPoincarePair)
open Novikov.SmoothCobordism (CompactManifold closedModel RelativeCobordism SurgeryTube Surgery)

universe u v

section Based

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}
theorem exists_isStablyBased [ConnectedSpace c.total] (hk : 4 ≤ k)
    {f : c.MorseFunction} (ξ : f.GradientLikeField) (hξ : ξ.IsOrdered)
    {s : ℕ} (hs : 3 ≤ s) (hs' : s ≤ k - 2)
    (honly : ∀ l, l ≠ s → l ≠ s + 1 → ξ.criticalOfIndex l = ∅) (x : c.total)
    (hupp : ∀ i ≤ k + 1 - s, Subsingleton (Relative.Homology ℤ
      (SmoothCobordism.Slide.Inverse.coverProj c x ⁻¹' range c.upper) i)) :
    ∃ t, IsStablyBased x s (2 * t) := by
  obtain ⟨q, rfl⟩ : ∃ q, s = q + 2 := ⟨s - 2, by omega⟩
  obtain ⟨g, η, -, -, hidx, hnice, -, -⟩ := ξ.exists_nice hξ
  obtain ⟨α, β, ζ, m, hζ, -, -⟩ := SmoothCobordism.Slide.exists_marking_of_nice η hnice (r := q)
    (s := k - 4 - q) (by omega) x (fun _ => False) fun _ _ h => h.elim
  have hζnice : ζ.IsNice := fun n p hp => hnice n p (hζ n ▸ hp)
  have honly' : ∀ l, l ≠ q + 2 → l ≠ q + 3 → ζ.criticalOfIndex l = ∅ := fun l h₁ h₂ => by
    rw [hζ, hidx]
    exact honly l h₁ h₂
  have : PathConnectedSpace c.total := RelativeCobordism.pathConnectedSpace_total
  have : SimplyConnectedSpace (Novikov.Fibering.PathCover x) :=
    Novikov.Fibering.simplyConnectedSpace_pathCover
  have hp := Novikov.Fibering.isQuotientCoveringMap_pathCover (x₀ := x)
  obtain ⟨N, hN⟩ := m.exists_rightInverse hζnice.isOrdered honly' (by omega)
    (SmoothCobordism.Slide.Inverse.coverProj c x) hp (hupp (k - 4 - q + 3) (by omega))
  obtain ⟨H, _, T, b, t, hb, ht, -, -, ψ, hψT, hψ, hψker⟩ :=
    SmoothCobordism.Slide.Inverse.exists_handle_data_cover m hζnice.isOrdered
      fun l hl => honly' l (by omega) (by omega)
  obtain ⟨e, he, hker⟩ := exists_coverPresentation (q + 2) T b t hb (Matrix.of m.entry) ht ψ
    hψT hψ hψker
  exact ⟨α, exists_bijective_coverCombination (range c.lower) (q + 2) (Matrix.of m.entry) N hN e
    he hker⟩
end Based

end Novikov.WallSurgery.Odd
