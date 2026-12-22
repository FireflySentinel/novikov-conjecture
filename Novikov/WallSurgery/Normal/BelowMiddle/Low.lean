module

public import Novikov.WallSurgery.Normal.BelowMiddle.LowGenerators
public import Novikov.WallSurgery.Normal.BelowMiddle.LowKernel

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Module
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Normal

universe u v w

open Novikov.TopologicalMicrobundle


variable {M : Type u} {X : Type v} [TopologicalSpace M] [TopologicalSpace X] [CompactSpace M]
  [T2Space M] [CompactSpace X] [T2Space X]

omit [CompactSpace M] [T2Space M] [T2Space X] in
theorem exists_isSphereGenerating_zero (hX : IsEuclideanNeighborhoodRetract X) (φ : C(M, X)) :
    ∃ (n : ℕ) (α : Fin n → SphereDatum φ 0), IsSphereGenerating φ α :=
  exists_sphereGenerators_zero hX φ

omit [T2Space M] [T2Space X] in
theorem exists_isSphereGenerating_one (hM : IsEuclideanNeighborhoodRetract M)
    (hX : IsEuclideanNeighborhoodRetract X) (φ : C(M, X)) (h : IsConnectedBelowMap 1 φ) :
    ∃ (n : ℕ) (α : Fin n → SphereDatum φ 1), IsSphereGenerating φ α :=
  exists_sphereGenerators_one hM hX φ h

end Novikov.WallSurgery.Normal
