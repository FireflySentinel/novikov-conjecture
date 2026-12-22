module

public import Novikov.WallSurgery.Tori.Cobordism

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.WallSurgery.Even (Cover Orientation IsOrientationChain IsFramingOrientation)

variable {k n : ℕ} {y y' : StructureRep k n}

def dimensionCongr (k n : ℕ) :
    (Fin (k + n + 1) → ℝ) ≃L[ℝ] (Fin (k + 1 + n) → ℝ) :=
  ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => ℝ) (finCongr (Nat.add_right_comm k n 1))

abbrev Cobordism.boundarySet (c : Cobordism y y') : Set c.data.2.manifold :=
  (manifoldModel (k + 1 + n)).boundary c.data.2.manifold

def Cobordism.IsFundamentalChain (c : Cobordism y y')
    (z : Chains ℤ c.data.2.manifold (k + n + 1)) : Prop :=
  ∃ (o : Orientation (manifoldModel (k + 1 + n)) (1 : FreeAbelian n →* ℤˣ)
      (targetCover (k + 1) n) c.data.2.map)
    (lift : Chains ℤ (Cover (targetCover (k + 1) n) c.data.2.map) (k + n + 1)),
    IsFramingOrientation (targetCover (k + 1) n) c.data.2.framing o ∧
    IsOrientationChain (manifoldModel (k + 1 + n)) o (dimensionCongr k n) lift ∧
    z = push ℤ (Novikov.WallSurgery.Even.Cover.base (targetCover (k + 1) n) c.data.2.map)
      (k + n + 1) lift ∧
    boundary ℤ (k + n) z ∈ supportedIn ℤ c.boundarySet (k + n) ∧
    push ℤ c.data.2.map (k + n + 1) z -
        push ℤ (targetCover (k + 1) n).proj (k + n + 1) (targetChain (k + 1) n (k + n)) ∈
      LinearMap.range (boundary ℤ (k + n + 1)) ⊔
        supportedIn ℤ (targetBoundary (k + 1) n : Set (Target (k + 1) n)) (k + n + 1)

end Novikov.WallSurgery.Tori
