module

public import Novikov.WallSurgery.Odd.LagrangianCellsSheets

@[expose] public section

noncomputable section

open Set Function Metric Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover EquivariantChains toEquivariant chainBoundary
  chainPush)
open Novikov.SmoothCobordism (HandleSphere)

universe u

variable {d k : ℕ} {Y : Type u} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y} {ι : Type} [Fintype ι]

variable (P : DegreeOneNormalMap.{u} (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U A ξ k z)
  (f : ι → FramedTube U P.map k)

theorem exists_exterior_homologous (hk : 2 ≤ k) (hf : P.IsTubeSystem f) (q : ℕ) (hq : q ≠ k)
    (hq' : q + 1 ≠ 2 * k + 1)
    (c : EquivariantChains (Multiplicative (Fin d → ℤ)) (Cover U P.map) (q + 1))
    (hc : chainBoundary q c ∈ exteriorChains P f q) :
    ∃ v : EquivariantChains (Multiplicative (Fin d → ℤ)) (Cover U P.map) (q + 1 + 1),
      c - chainBoundary (q + 1) v ∈ exteriorChains P f (q + 1) := by
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  let t := tubeSheets P f
  have ht := isOpenEmbedding_tubeSheets hf
  have hA := tubeSheets_mem_coreOff hf
  obtain ⟨y, hy, w, u, hu, hz⟩ := exists_excision_representative t (isOpen_coreOff (P := P) (f := f))
    ht (range_tubeSheets_union_coreOff (P := P) (f := f)) (x := c)
    (supportedComplex_mono exteriorCover_subset_coreOff q hc)
  obtain ⟨w', u', hu', hy'⟩ := model_exists_exterior hk hA q hq hq' y hy
  let u'' : Chains ℤ (Cover U P.map) (q + 1) := push ℤ t (q + 1) u' + u
  have hu'' : u'' ∈ supportedIn ℤ (coreOff P f) (q + 1) :=
    add_mem (push_supportedIn ℤ t (mapsTo_preimage t _) _ hu') hu
  have e : (show Chains ℤ (Cover U P.map) (q + 1) from c) =
      boundary ℤ (q + 1) (push ℤ t (q + 1 + 1) w' + w) + u'' := by
    refine hz.trans ?_
    rw [hy', map_add, push_boundary, map_add]
    simp only [u'']
    abel
  have hbu : boundary ℤ q u'' ∈ supportedIn ℤ (exteriorCover P f) q := by
    have e' : boundary ℤ q u'' = boundary ℤ q c := by
      have e'' := congrArg (boundary ℤ q) e
      rw [map_add, show boundary ℤ q (boundary ℤ (q + 1)
        (push ℤ t (q + 1 + 1) w' + w)) = 0 from (singularComplex ℤ _).d_sq q _, zero_add] at e''
      exact e''.symm
    rw [e']
    exact hc
  obtain ⟨e₀, he₀, w'', hw⟩ := exists_exterior_of_coreOff hf hu'' hbu
  refine ⟨push ℤ t (q + 1 + 1) w' + w + w'', ?_⟩
  have key : (show Chains ℤ (Cover U P.map) (q + 1) from c) -
      boundary ℤ (q + 1) (push ℤ t (q + 1 + 1) w' + w + w'') = e₀ := by
    rw [e, hw, map_add (boundary ℤ (q + 1)) (push ℤ t (q + 1 + 1) w' + w)]
    abel
  change _ ∈ supportedIn ℤ (exteriorCover P f) (q + 1)
  exact Eq.mpr (congrArg (· ∈ supportedIn ℤ (exteriorCover P f) (q + 1)) key) he₀

end Novikov.WallSurgery.Odd
