module

public import Novikov.WallSurgery.Odd.LagrangianCellsModel

@[expose] public section

noncomputable section

open Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover toEquivariant chainBoundary)
open Novikov.SmoothCobordism (HandleSphere)

universe u

section

variable {d k : ℕ} {Y : Type u} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y} {ι : Type}

variable (P : DegreeOneNormalMap.{u} (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U A ξ k z)
  (f : ι → FramedTube U P.map k)

theorem core_chain_cycle (i : ι) :
    (toEquivariant (Multiplicative (Fin d → ℤ)) (Cover U P.map) k).symm (coreChain P f i) ∈
      (singularComplex ℤ (Cover U P.map)).cycles k := by
  change push ℤ (f i) k (push ℤ (coreSphere k) k (sphereChain k)) ∈
    (singularComplex ℤ (Cover U P.map)).cycles k
  rw [push_comp ℤ (coreSphere k) (f i)]
  exact (inducedMap ℤ ((f i).comp (coreSphere k))).maps_cycles (sphereChain_spec k).1

theorem tube_mem_exteriorCover (hf : P.IsTubeSystem f) (i : ι) (a : HandleSphere (k + 1))
    {b : EuclideanSpace ℝ (Fin (k + 1))} (hb : 1 ≤ ‖b‖) : f i (a, b) ∈ exteriorCover P f := by
  intro h
  obtain ⟨j, q, hq, e⟩ := mem_iUnion.1 h
  by_cases hij : i = j
  · subst hij
    have hqe : q = (a, b) := (hf.framed i).isSmoothOpenEmbedding.isOpenEmbedding.injective e
    rw [hqe] at hq
    exact not_lt.2 hb (mem_ball_zero_iff.1 hq.2)
  · exact Set.disjoint_left.1 (hf.disjoint hij) (mem_range_self (a, b)) ⟨q, e⟩

theorem tubeChain_mem_exteriorChains (hf : P.IsTubeSystem f) (i : ι)
    (s : C(HandleSphere (k + 1), HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))))
    (hs : ∀ a, 1 ≤ ‖(s a).2‖) :
    tubeChain P f (push ℤ s k (sphereChain k)) i ∈ exteriorChains P f k := by
  change push ℤ (f i) k (push ℤ s k (sphereChain k)) ∈ supportedIn ℤ (exteriorCover P f) k
  rw [push_comp ℤ s (f i)]
  exact push_supportedIn ℤ ((f i).comp s) (A := univ)
    (fun a _ => tube_mem_exteriorCover P f hf i _ (hs a)) k (mem_supportedIn_univ _)

theorem meridianChain_mem (hf : P.IsTubeSystem f) (i : ι) :
    meridianChain P f i ∈ exteriorChains P f k :=
  tubeChain_mem_exteriorChains P f hf i (meridian k)
    fun a => (mem_sphere_zero_iff_norm.1 a.2).ge

theorem parallelChain_mem (hf : P.IsTubeSystem f) (i : ι) :
    parallelChain P f i ∈ exteriorChains P f k :=
  tubeChain_mem_exteriorChains P f hf i (parallel k)
    fun _ => (mem_sphere_zero_iff_norm.1 (basePoint k).2).ge

theorem chainBoundary_discTubeChain (hk : 2 ≤ k) (i : ι) :
    chainBoundary k (discTubeChain P f i) = meridianChain P f i := by
  change boundary ℤ k (push ℤ (f i) (k + 1) (discChain k)) =
    push ℤ (f i) k (push ℤ (meridian k) k (sphereChain k))
  rw [← push_boundary, boundary_discChain (by omega)]

theorem chainBoundary_collarTubeChain (i : ι) :
    chainBoundary k (collarTubeChain P f i) = parallelChain P f i - coreChain P f i := by
  change boundary ℤ k (push ℤ (f i) (k + 1) (collarChain k)) =
    push ℤ (f i) k (push ℤ (parallel k) k (sphereChain k)) -
      push ℤ (f i) k (push ℤ (coreSphere k) k (sphereChain k))
  rw [← push_boundary, boundary_collarChain, map_sub]

end

end Novikov.WallSurgery.Odd
