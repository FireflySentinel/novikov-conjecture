module

public import Novikov.WallSurgery.Odd.HasClass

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

variable (P) in
def HasStableClass (v : ι → Homology ℤ (Cover U P.map) k) (θ : OddLGroup w k) : Prop :=
  ∃ s : ℕ, HasClass P (Sum.elim v (0 : Fin s → _)) θ

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [DecidableEq ι] in
theorem HasClass.hasStableClass {v : ι → Homology ℤ (Cover U P.map) k} {θ : OddLGroup w k}
    (h : HasClass P v θ) : HasStableClass P v θ := by
  refine ⟨0, ?_⟩
  have e : Sum.elim v (0 : Fin 0 → Homology ℤ (Cover U P.map) k) =
      v ∘ Equiv.sumEmpty ι (Fin 0) := by
    funext i
    rcases i with i | i
    · rfl
    · exact i.elim0
  rw [e]
  exact h.reindex _

theorem HasStableClass.unique (hk : 2 ≤ k) (hX : IsPoincarePair w U (A : Set Y) (2 * k) z)
    (hP : IsConnectedMap k P.map) {v : ι → Homology ℤ (Cover U P.map) k} {θ θ' : OddLGroup w k}
    (h : HasStableClass P v θ) (h' : HasStableClass P v θ') : θ = θ' := by
  have pad : ∀ {θ : OddLGroup w k} {s : ℕ},
      HasClass P (Sum.elim v (0 : Fin s → _)) θ → ∀ t,
        HasClass P (Sum.elim v (0 : Fin (s + t) → _)) θ := by
    intro θ s h t
    have h' := (h.adjoin hk hP t).reindex
      (((Equiv.refl ι).sumCongr finSumFinEquiv.symm).trans (Equiv.sumAssoc _ _ _).symm)
    refine (congrArg (fun x => HasClass P x θ) ?_).mpr h'
    funext i
    rcases i with i | i
    · rfl
    · refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp
  obtain ⟨s, h⟩ := h
  obtain ⟨t, h'⟩ := h'
  have h₂ := pad h' s
  rw [Nat.add_comm] at h₂
  exact (pad h t).unique hk hX hP h₂

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [DecidableEq ι] [DecidableEq κ] in
theorem HasStableClass.reindex {v : ι → Homology ℤ (Cover U P.map) k} {θ : OddLGroup w k}
    (h : HasStableClass P v θ) (e : κ ≃ ι) : HasStableClass P (v ∘ e) θ := by
  obtain ⟨s, h⟩ := h
  refine ⟨s, ?_⟩
  have h' := h.reindex (e.sumCongr (Equiv.refl (Fin s)))
  refine (congrArg (fun x => HasClass P x θ) ?_).mpr h'
  funext i
  rcases i with i | i <;> rfl

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem HasStableClass.sum_zero (hk : 2 ≤ k)
    (hP : IsConnectedMap k P.map) {v : ι → Homology ℤ (Cover U P.map) k} {θ : OddLGroup w k}
    (h : HasStableClass P v θ) (t : ℕ) :
    HasStableClass P (Sum.elim v (0 : Fin t → _)) θ := by
  obtain ⟨s, h⟩ := h
  refine ⟨s, ?_⟩
  have h' := (h.adjoin hk hP t).reindex ((Equiv.sumAssoc ι (Fin t) (Fin s)).trans
    (((Equiv.refl ι).sumCongr (Equiv.sumComm (Fin t) (Fin s))).trans
      (Equiv.sumAssoc ι (Fin s) (Fin t)).symm))
  refine (congrArg (fun x => HasClass P x θ) ?_).mpr h'
  funext i
  rcases i with (i | i) | i <;> rfl

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem HasStableClass.add_smul (hk : 2 ≤ k)
    (hP : IsConnectedMap k P.map) {v : ι → Homology ℤ (Cover U P.map) k} {θ : OddLGroup w k}
    (h : HasStableClass P v θ) {i j : ι} (hij : i ≠ j) (c : Λ) :
    HasStableClass P (Function.update v j (v j + op c • v i)) θ := by
  obtain ⟨s, h⟩ := h
  refine ⟨s, ?_⟩
  have hij' : (Sum.inl i : ι ⊕ Fin s) ≠ Sum.inl j := fun e => hij (Sum.inl_injective e)
  have h' := h.changes (changes_transvection hk hP (Sum.inl i) (Sum.inl j) hij' c)
  refine (congrArg (fun x => HasClass P x θ) ?_).mpr h'
  funext l
  change _ = combination (Sum.elim v 0) fun m => transvection (Sum.inl i) (Sum.inl j) c m l
  rw [combination_transvection]
  rcases l with l | l
  · by_cases hl : l = j
    · subst hl
      simp
    · simp [hl]
  · simp

end Obstruction

end Novikov.WallSurgery.Odd
