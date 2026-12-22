module

public import Novikov.WallSurgery.Odd.StableSpan

@[expose] public section

noncomputable section

open Set Function Topology Matrix MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff Matrix

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover IsPoincarePair)

universe u

section Obstruction

variable {d k : ℕ} {Y : Type u} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y} {ι κ : Type} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

local notation "Λ" => OrientedGroupRing w

variable {P : DegreeOneNormalMap.{u} (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U (A : Set Y) ξ k z}

theorem HasStableClass.eq_of_span (hk : 2 ≤ k) (hX : IsPoincarePair w U (A : Set Y) (2 * k) z)
    (hP : IsConnectedMap k P.map) {r t : ℕ} {v : Fin r → Homology ℤ (Cover U P.map) k}
    {u : Fin t → Homology ℤ (Cover U P.map) k}
    (hvu : Submodule.span Λᵐᵒᵖ (range v) = Submodule.span Λᵐᵒᵖ (range u))
    {θ θ' : OddLGroup w k} (h : HasStableClass P v θ) (h' : HasStableClass P u θ') : θ = θ' := by
  have coords : ∀ {m n : ℕ} (a : Fin m → Homology ℤ (Cover U P.map) k)
      (b : Fin n → Homology ℤ (Cover U P.map) k),
      (∀ j, b j ∈ Submodule.span Λᵐᵒᵖ (range a)) →
        ∃ M : Matrix (Fin m) (Fin n) Λ, b = fun j => combination a fun i => M i j := by
    intro m n a b hb
    have h : ∀ j, ∃ x : Fin m → Λ, combination a x = b j := fun j => by
      have := hb j
      rwa [← range_combination] at this
    choose x hx using h
    exact ⟨fun i j => x j i, funext fun j => (hx j).symm⟩
  obtain ⟨M, hM⟩ := coords v u fun j => by
    rw [hvu]
    exact Submodule.subset_span (mem_range_self j)
  obtain ⟨N, hN⟩ := coords u v fun j => by
    rw [← hvu]
    exact Submodule.subset_span (mem_range_self j)
  have h₁ : HasStableClass P (Sum.elim v u) θ := by
    have := (h.sum_zero hk hP t).sum_combination hk hP M
    rwa [← hM] at this
  have h₂ : HasStableClass P (Sum.elim u v) θ' := by
    have := (h'.sum_zero hk hP r).sum_combination hk hP N
    rwa [← hN] at this
  have h₃ := h₂.reindex (Equiv.sumComm (Fin r) (Fin t))
  have e : Sum.elim u v ∘ Equiv.sumComm (Fin r) (Fin t) = Sum.elim v u := by
    funext i
    rcases i with i | i <;> rfl
  rw [e] at h₃
  exact h₁.unique hk hX hP h₃

end Obstruction

end Novikov.WallSurgery.Odd
