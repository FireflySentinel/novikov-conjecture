module

public import Novikov.WallSurgery.Odd.LagrangianFormCoefficientExists

@[expose] public section

noncomputable section

open Set Function Metric Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover EquivariantChains toEquivariant
  chainBoundary)

universe u

section

variable {d k : ℕ} {Y : Type u} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y} {ι : Type} [Fintype ι]
  [DecidableEq ι]

local notation "π" => Multiplicative (Fin d → ℤ)

local notation "R" => MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ))

variable (P : DegreeOneNormalMap.{u} (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U (A : Set Y) ξ k z)
  (f : ι → FramedTube U P.map k)

def tubeCoefficient (c : ℤ)
    (α : EquivariantChains π (Cover U P.map) k →ₗ[R] R) : ι ⊕ ι → R :=
  Sum.elim (fun i => ((-1) ^ k * c) • bar (α (parallelChain P f i)))
    (fun i => c • bar (α (meridianChain P f i)))

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [Fintype ι] [DecidableEq ι] in
theorem bar_bar (a : R) : bar (bar a) = a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single g r => rw [bar_single, bar_single, inv_inv]

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [DecidableEq ι] in
theorem chainPairing_tubeCoefficient (c : ℤ)
    (α : EquivariantChains π (Cover U P.map) k →ₗ[R] R) (y : ι ⊕ ι → R) :
    chainPairing k (tubeCoefficient P f c α) y =
      ((-1) ^ k * c) • α ((∑ i, y (.inl i) • meridianChain P f i) +
        ∑ i, y (.inr i) • parallelChain P f i) := by
  have h1 : ∀ i, bar (tubeCoefficient P f c α (.inl i)) * y (.inr i) =
      ((-1) ^ k * c) • (y (.inr i) * α (parallelChain P f i)) := fun i => by
    change bar (((-1) ^ k * c) • bar (α (parallelChain P f i))) * y (.inr i) = _
    rw [map_zsmul, bar_bar, smul_mul_assoc, mul_comm (α (parallelChain P f i))]
  have h2 : ∀ i, Wall.sign k • (bar (tubeCoefficient P f c α (.inr i)) * y (.inl i)) =
      ((-1) ^ k * c) • (y (.inl i) * α (meridianChain P f i)) := fun i => by
    change Wall.sign k • (bar (c • bar (α (meridianChain P f i))) * y (.inl i)) = _
    rw [map_zsmul, bar_bar, smul_mul_assoc, smul_smul, mul_comm (α (meridianChain P f i)), Wall.sign]
  unfold chainPairing
  rw [Finset.smul_sum, Finset.sum_congr rfl fun i _ => h1 i,
    Finset.sum_congr rfl fun i _ => h2 i, map_add, map_sum, map_sum, smul_add,
    Finset.smul_sum, Finset.smul_sum, add_comm]
  simp only [map_smul, smul_eq_mul]

omit [RelCWComplex.Finite (univ : Set Y)] [DecidableEq ι] in
theorem exists_tubeCoefficient (hk : 2 ≤ k) (hf : P.IsTubeSystem f) :
    ∃ c : ℤ, (Nonempty ι → c ≠ 0) ∧
      (∀ α : EquivariantChains π (Cover U P.map) k →ₗ[R] R,
        (∀ w ∈ exteriorChains P f (k + 1), α (chainBoundary k w) = 0) →
        (∀ b ∈ Novikov.WallSurgery.Odd.supportedChains (boundaryCover P)
          (smul_mem_boundaryCover P) k, α b = 0) →
        tubeCoefficient P f c α ∈ tubeRelations P f) ∧
      ∀ x ∈ tubeRelations P f, ∃ α : EquivariantChains π (Cover U P.map) k →ₗ[R] R,
        (∀ w ∈ exteriorChains P f (k + 1), α (chainBoundary k w) = 0) ∧
          x = tubeCoefficient P f c α :=
  exists_coefficient_tubeRelations P f hk hf

end

end Novikov.WallSurgery.Odd
