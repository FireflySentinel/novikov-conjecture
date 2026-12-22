module

public import Novikov.WallSurgery.Odd.TrackSmoothing
public import Novikov.WallSurgery.Odd.TrackTransversality

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff Matrix unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.Wall
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover IsPoincarePair)
open Novikov.SmoothCobordism (HandleSphere)

universe u v

section

variable {d k : ℕ} {Y : Type v} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y}

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

local notation "Λ" => OrientedGroupRing w

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem exists_genericTrack
    (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z)
    {ι : Type} [Finite ι] (f g : ι → FramedTube U P.map k)
    (hf : P.IsTubeSystem f) (hg : P.IsTubeSystem g)
    (G : ι → C(I × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))), Cover U P.map))
    (h0 : ∀ i p, G i (0, p) = f i p) (h1 : ∀ i p, G i (1, p) = g i p)
    (hd : ∀ i t, IsLocalDiffeomorph (Normal.tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞
      fun p => (G i (t, p)).1.1)
    (hc : ∀ i, Continuous fun q : I × TangentBundle (Normal.tubeModel (k + 1) k)
      (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) =>
        tangentMap (Normal.tubeModel (k + 1) k) (manifoldModel (2 * k + 1))
          (fun p => (G i (q.1, p)).1.1) q.2) :
    ∃ K : ι → TubeTrack U P.map k, IsTubeTrack K ∧ IsGenericTrack K ∧
      (∀ i p, K i (0, p) = f i p) ∧ ∀ i p, K i (1, p) = g i p := by
  obtain ⟨K, hK, hK0, hK1⟩ := exists_tubeTrack_of_regularHomotopy P f g G h0 h1 hd hc
  exact exists_genericTrack_of_isTubeTrack P f g hf hg K hK hK0 hK1

end

end Novikov.WallSurgery.Odd
