module

public import Novikov.WallSurgery.Odd.StableClass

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

theorem transvection_closure {R H ι : Type*} [CommRing R] [AddCommGroup H] [Module Rᵐᵒᵖ H]
    [Fintype ι] [DecidableEq ι] {t : ℕ} (C : (ι ⊕ Fin t → H) → Prop)
    (step : ∀ w (i j : ι ⊕ Fin t), i ≠ j → ∀ c : R, C w →
      C (Function.update w j (w j + op c • w i)))
    (v : ι → H) (M : Matrix ι (Fin t) R) (h : C (Sum.elim v 0)) :
    C (Sum.elim v fun j => combination v fun i => M i j) := by
  have key : ∀ S : Finset (ι × Fin t),
      C (Sum.elim v fun j => combination v fun i => if (i, j) ∈ S then M i j else 0) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have e : (fun j => combination v fun i =>
          if (i, j) ∈ (∅ : Finset (ι × Fin t)) then M i j else 0) = 0 := by
        funext j
        simp only [Finset.notMem_empty, ite_false]
        exact map_zero (combination v)
      rw [e]
      exact h
    | insert p S hp ih =>
      obtain ⟨i, j⟩ := p
      have h' := step _ (Sum.inl i) (Sum.inr j) Sum.inl_ne_inr (M i j) ih
      refine (congrArg C ?_).mpr h'
      funext l
      rcases l with l | l
      · rw [Function.update_of_ne Sum.inl_ne_inr]
        rfl
      · by_cases hl : l = j
        · subst hl
          rw [Function.update_self]
          have e : (fun a => if (a, l) ∈ insert (i, l) S then M a l else 0) =
              (fun a => if (a, l) ∈ S then M a l else 0) + Pi.single i (M i l) := by
            funext a
            by_cases ha : a = i
            · subst ha
              simp [hp]
            · simp [ha]
          have e' : combination v (Pi.single i (M i l)) = op (M i l) • v i := by
            rw [combination_apply, Finset.sum_eq_single i]
            · rw [Pi.single_eq_same]
            · intro a _ ha
              rw [Pi.single_eq_of_ne ha, op_zero, zero_smul]
            · exact fun h => absurd (Finset.mem_univ i) h
          change combination v (fun a => if (a, l) ∈ insert (i, l) S then M a l else 0) =
            combination v (fun a => if (a, l) ∈ S then M a l else 0) + op (M i l) • v i
          rw [e, map_add, e']
        · rw [Function.update_of_ne (fun e => hl (Sum.inr_injective e))]
          change combination v (fun a => if (a, l) ∈ insert (i, j) S then M a l else 0) =
            combination v fun a => if (a, l) ∈ S then M a l else 0
          exact congrArg _ (funext fun a => by simp [hl])
  have e : (fun j => combination v fun i =>
      if (i, j) ∈ (Finset.univ : Finset (ι × Fin t)) then M i j else 0) =
      fun j => combination v fun i => M i j := by
    simp
  rw [← e]
  exact key Finset.univ

section Obstruction

variable {d k : ℕ} {Y : Type u} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y} {ι κ : Type} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

local notation "Λ" => OrientedGroupRing w

variable {P : DegreeOneNormalMap.{u} (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U (A : Set Y) ξ k z}

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem HasStableClass.sum_combination (hk : 2 ≤ k)
    (hP : IsConnectedMap k P.map)
    {v : ι → Homology ℤ (Cover U P.map) k} {θ : OddLGroup w k} {t : ℕ}
    (M : Matrix ι (Fin t) Λ)
    (h : HasStableClass P (Sum.elim v (0 : Fin t → _)) θ) :
    HasStableClass P (Sum.elim v fun j => combination v fun i => M i j) θ :=
  transvection_closure (fun x => HasStableClass P x θ)
    (fun _ _ _ hij c h' => h'.add_smul hk hP hij c) v M h

end Obstruction

end Novikov.WallSurgery.Odd
