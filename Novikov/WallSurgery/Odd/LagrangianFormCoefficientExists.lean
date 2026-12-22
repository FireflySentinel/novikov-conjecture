module

public import Novikov.WallSurgery.Odd.LagrangianFormConverse

@[expose] public section

noncomputable section

open Set Function Metric Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover EquivariantChains toEquivariant chainBoundary)

universe u

section

variable {d k : ℕ} {Y : Type u} [TopologicalSpace Y] [T2Space Y] [CWComplex (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y} {ι : Type} [Fintype ι]

local notation "π" => Multiplicative (Fin d → ℤ)

local notation "R" => MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ))

variable (P : DegreeOneNormalMap.{u} (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U (A : Set Y) ξ
  k z) (f : ι → FramedTube U P.map k)

theorem exists_coefficient_tubeRelations (hk : 2 ≤ k) (hf : P.IsTubeSystem f) :
    ∃ c : ℤ, (Nonempty ι → c ≠ 0) ∧
      (∀ α : EquivariantChains π (Cover U P.map) k →ₗ[R] R,
        (∀ v ∈ exteriorChains P f (k + 1), α (chainBoundary k v) = 0) →
        (∀ b ∈ supportedChains (boundaryCover P) (smul_mem_boundaryCover P) k, α b = 0) →
        Sum.elim (fun i => ((-1) ^ k * c) • bar (α (parallelChain P f i)))
          (fun i => c • bar (α (meridianChain P f i))) ∈ tubeRelations P f) ∧
      ∀ x ∈ tubeRelations P f, ∃ α : EquivariantChains π (Cover U P.map) k →ₗ[R] R,
        (∀ v ∈ exteriorChains P f (k + 1), α (chainBoundary k v) = 0) ∧
          x = Sum.elim (fun i => ((-1) ^ k * c) • bar (α (parallelChain P f i)))
            (fun i => c • bar (α (meridianChain P f i))) := by
  by_cases hι : Nonempty ι
  swap
  · have : IsEmpty ι := not_nonempty_iff.1 hι
    refine ⟨0, fun h => absurd h hι, fun α _ _ => ?_, fun x _ =>
      ⟨0, fun _ _ => rfl, funext fun i => ?_⟩⟩
    · convert zero_mem (tubeRelations P f)
      funext i
      rcases i with i | i <;> exact isEmptyElim i
    · rcases i with i | i <;> exact isEmptyElim i
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have : CompactSpace ((removedTubes P f)ᶜ : Set P.manifold) := by
    refine isCompact_iff_compactSpace.1 (IsOpen.isClosed_compl ?_).isCompact
    exact isOpen_iUnion fun i =>
      (hf.framed i).isSmoothOpenEmbedding.isOpenEmbedding.isOpenMap _
        (isOpen_univ.prod isOpen_ball)
  obtain ⟨z0, τ, e, τi, hcol, hz0, hτf, hτi, he, hrel⟩ := exists_exterior_boundary P f hf
  have hτ0 : boundary ℤ (2 * m + 3) τ = 0 := by
    have h : supportedIn ℤ (∅ : Set (TubeTorus (m + 2))) (2 * m + 3) ≤ ⊥ :=
      supported_le fun σ hσ => (hσ (vertex 0)).elim
    exact (Submodule.mem_bot ℤ).1 (h hτf.boundary_mem)
  obtain ⟨c, hc⟩ := exists_torus_cap τ
    ((OAI.Topology.SingularHomology.Complex.mem_cycles_succ _ _ _).2 hτ0)
  obtain ⟨z1, ec, hz1, hec, hbd⟩ := exists_exterior_lift P f z0 e he τi hrel
  exact ⟨c, fun _ => torus_cap_coefficient_ne_zero τ hτf c hc,
    fun α hα hB => extendedCoefficient_mem_tubeRelations P f hf c τ hc τi hτi z1 ec hec hbd α
      hα hB,
    fun x hx => exists_extendedCoefficient_of_mem_tubeRelations P f hf c τ hc τi hτi hcol z0 hz0
      z1 hz1 ec hec hbd x hx⟩

end

end Novikov.WallSurgery.Odd
