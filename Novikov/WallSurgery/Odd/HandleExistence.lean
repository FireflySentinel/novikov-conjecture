module

public import Novikov.WallSurgery.Odd.HandleSqueezeChart
public import Novikov.WallSurgery.Odd.HandleDrag

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Odd

open Novikov.Wall
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover IsPoincarePair sphereSign FramingExtendsIn)
open Novikov.SmoothCobordism (HandleSphere IsSmoothOpenEmbedding)

universe u v

section Existence

variable {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type v} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover π Y} {ξ : ProjectionBundle Y} {k : ℕ} {z : Chains ℤ U.space (2 * k + 1)}
  {ι : Type} [Fintype ι]

theorem exists_handleChart (hk : 2 ≤ k) (P : DegreeOneNormalMap.{u} w U A ξ k z)
    (hP : IsConnectedMap k P.map) (f : ι → FramedTube U P.map k) (hf : P.IsTubeSystem f)
    (i j : ι) (h : i ≠ j) :
    ∃ (g : ι → FramedTube U P.map k) (hg : P.IsTubeSystem g), coreClass g = coreClass f ∧
      hg.relations = hf.relations ∧ Nonempty (HandleChart P g i j) := by
  obtain ⟨H, Γ, r, δ, hHs, hHb, hHi, hHint, hΓ, hr, hδ, hfix, hgerm⟩ :=
    exists_handleDrag hk P hP f hf i j
  exact exists_handleChart_of_drag hk P f hf i j h H Γ hHs hHb hHi hHint hΓ hr hδ hfix hgerm

end Existence

end Novikov.WallSurgery.Odd
