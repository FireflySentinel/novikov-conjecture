module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Finite
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Abel

@[expose] public section

namespace Novikov.HomotopySphere

open QuotientAddGroup

theorem finite_quotient_of_classSets {Θ P : Type*} [AddCommGroup Θ] [AddCommGroup P] [Finite P]
    (H B : AddSubgroup Θ) [H.FiniteIndex] (p : Θ → Set P) (nonempty : ∀ c ∈ H, (p c).Nonempty)
    (add : ∀ c c' a a', a ∈ p c → a' ∈ p c' → a + a' ∈ p (c + c'))
    (mem_of_zero : ∀ c, 0 ∈ p c → c ∈ B) : Finite (Θ ⧸ B) := by
  have hadd : ∀ a ∈ p 0, ∀ b ∈ p 0, a + b ∈ p 0 := fun a ha b hb => by
    simpa using add 0 0 a b ha hb
  obtain ⟨s, hs⟩ := nonempty 0 H.zero_mem
  have hnsmul : ∀ a ∈ p 0, ∀ n : ℕ, (n + 1) • a ∈ p 0 := fun a ha n => by
    induction n with
    | zero => simpa using ha
    | succ n ih => rw [succ_nsmul]; exact hadd _ ih _ ha
  have hzero : ∀ a ∈ p 0, (0 : P) ∈ p 0 := fun a ha => by
    have h := hnsmul a ha (addOrderOf a - 1)
    rwa [Nat.sub_add_cancel (addOrderOf_pos a), addOrderOf_nsmul_eq_zero] at h
  have hneg : ∀ a ∈ p 0, -a ∈ p 0 := fun a ha => by
    have h2 : 2 ≤ addOrderOf a ∨ addOrderOf a = 1 := by
      have := addOrderOf_pos a
      omega
    rcases h2 with h2 | h1
    · have h := hnsmul a ha (addOrderOf a - 2)
      have e : (addOrderOf a - 2 + 1) • a = -a := by
        apply eq_neg_of_add_eq_zero_left
        rw [← succ_nsmul, show addOrderOf a - 2 + 1 + 1 = addOrderOf a by omega,
          addOrderOf_nsmul_eq_zero]
      rwa [e] at h
    · rw [AddMonoid.addOrderOf_eq_one_iff.mp h1, neg_zero]
      exact hzero a ha
  let S : AddSubgroup P :=
    { carrier := p 0
      add_mem' := fun ha hb => hadd _ ha _ hb
      zero_mem' := hzero s hs
      neg_mem' := fun ha => hneg _ ha }
  choose a ha using fun c : H => nonempty c.1 c.2
  let φ : H → P ⧸ S := fun c => (a c : P ⧸ S)
  have key : ∀ c c' : H, φ c = φ c' → c.1 - c'.1 ∈ B := by
    intro c c' h
    have hS : -a c + a c' ∈ S := QuotientAddGroup.eq.mp h
    obtain ⟨b, hb⟩ := nonempty (-c'.1) (H.neg_mem c'.2)
    have h0 : a c' + b ∈ S := by
      have := add c'.1 (-c'.1) _ _ (ha c') hb
      rwa [add_neg_cancel] at this
    have hsum : a c + b ∈ S := by
      have := S.add_mem (S.neg_mem hS) h0
      rwa [show -(-a c + a c') + (a c' + b) = a c + b by abel] at this
    have hmem : a c + b ∈ p (c.1 - c'.1) := by
      rw [sub_eq_add_neg]
      exact add _ _ _ _ (ha c) hb
    refine mem_of_zero _ ?_
    have := add (c.1 - c'.1) 0 _ _ hmem (S.neg_mem hsum)
    rwa [add_zero, add_neg_cancel] at this
  have hfin : Finite (H ⧸ B.addSubgroupOf H) := by
    refine Finite.of_injective (fun q => φ q.out) fun q q' h => ?_
    have h' := key _ _ h
    rw [← QuotientAddGroup.out_eq' q, ← QuotientAddGroup.out_eq' q', QuotientAddGroup.eq,
      AddSubgroup.mem_addSubgroupOf]
    have := B.neg_mem h'
    rwa [neg_sub, sub_eq_neg_add] at this
  have hrel : B.relIndex H ≠ 0 := by
    have : (B.addSubgroupOf H).FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
    exact AddSubgroup.FiniteIndex.index_ne_zero (H := B.addSubgroupOf H)
  have hindex : (B ⊓ H).index ≠ 0 := by
    rw [← AddSubgroup.relIndex_mul_index (inf_le_right : B ⊓ H ≤ H),
      AddSubgroup.inf_relIndex_right]
    exact mul_ne_zero hrel AddSubgroup.FiniteIndex.index_ne_zero
  have : (B ⊓ H).FiniteIndex := ⟨hindex⟩
  have : B.FiniteIndex := AddSubgroup.finiteIndex_of_le (inf_le_left : B ⊓ H ≤ B)
  exact AddSubgroup.finite_quotient_of_finiteIndex

end Novikov.HomotopySphere
