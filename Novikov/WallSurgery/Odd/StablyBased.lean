module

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
def IsStablyBased (x : c.total) (n s : ℕ) : Prop :=
  ∃ (r : ℕ) (e : Fin r → Relative.Homology ℤ (SmoothCobordism.Slide.Inverse.coverProj c x ⁻¹'
      range c.lower) n)
    (v : Fin r → Fin s → MonoidAlgebra ℤ (FundamentalGroup c.total x)),
    Bijective fun a : Fin r → MonoidAlgebra ℤ (FundamentalGroup c.total x) =>
      (SmoothCobordism.Slide.coverCombination (range c.lower) n a e, ∑ i, a i • v i)

end Based

end Novikov.WallSurgery.Odd
