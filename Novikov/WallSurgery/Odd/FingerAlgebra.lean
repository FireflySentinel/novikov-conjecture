module

public import Novikov.WallSurgery.LGroup.Simple

@[expose] public section

open Matrix MulOpposite
open scoped Matrix

namespace Novikov.WallSurgery.Odd

theorem sum_single_mulVec_smul {R N ι : Type*} [Ring R] [AddCommGroup N] [Module Rᵐᵒᵖ N]
    [Fintype ι] [DecidableEq ι] (i j : ι) (c : R) (y : ι → R) (n : ι → N) :
    ∑ l, op ((single i j c *ᵥ y) l) • n l = op (c * y j) • n i := by
  have h : ∀ l, (single i j c *ᵥ y) l = if l = i then c * y j else 0 := by
    intro l
    rw [single_mulVec]
    by_cases hl : l = i
    · subst hl
      rw [Function.update_self, ite_eq_left rfl]
    · rw [Function.update_of_ne hl, ite_eq_right hl]
      rfl
  simp only [h, apply_ite op, op_zero, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

theorem relations_iff_of_finger {R N NH NG ι : Type*} [Ring R] [AddCommGroup N] [Module Rᵐᵒᵖ N]
    [AddCommGroup NH] [Module Rᵐᵒᵖ NH] [AddCommGroup NG] [Module Rᵐᵒᵖ NG] [Fintype ι]
    [DecidableEq ι] (jH : N →ₗ[Rᵐᵒᵖ] NH) (jG : N →ₗ[Rᵐᵒᵖ] NG) (hH : Function.Injective jH)
    (hG : Function.Injective jG) (mh qh : ι → N) (cI cJ : N) (i j : ι) (α β : R) (s : ℤ)
    (hα : op α • mh i = cJ) (hβ : -(s • (op β • mh j)) = cI) (vH : ι ⊕ ι → NH)
    (vG : ι ⊕ ι → NG) (h1 : ∀ l, vH (.inl l) = jH (mh l)) (h2 : ∀ l, vH (.inr l) = jH (qh l))
    (h3 : ∀ l, vG (.inl l) = jG (mh l))
    (h4 : ∀ l, vG (.inr l) = jG (qh l + ((if l = i then cI else 0) + if l = j then cJ else 0)))
    (x : ι ⊕ ι → R) :
    (∑ t, op (x t) • vG t) = 0 ↔
      (∑ t, op (((fromBlocks 1 (single i j α - s • single j i β) 0 1 : Matrix (ι ⊕ ι) (ι ⊕ ι) R)
        *ᵥ x) t) • vH t) = 0 := by
  set y : ι → R := fun l => x (.inr l) with hy
  set Y : Matrix ι ι R := single i j α - s • single j i β with hY
  set M := (fromBlocks 1 Y 0 1 : Matrix (ι ⊕ ι) (ι ⊕ ι) R) *ᵥ x with hM
  have hM1 : ∀ l, M (.inl l) = x (.inl l) + (Y *ᵥ y) l := by
    intro l
    rw [hM, fromBlocks_mulVec]
    change ((1 : Matrix ι ι R) *ᵥ (x ∘ Sum.inl) + Y *ᵥ (x ∘ Sum.inr)) l = _
    rw [one_mulVec]
    rfl
  have hM2 : ∀ l, M (.inr l) = y l := by
    intro l
    rw [hM, fromBlocks_mulVec]
    change ((0 : Matrix ι ι R) *ᵥ (x ∘ Sum.inl) + (1 : Matrix ι ι R) *ᵥ (x ∘ Sum.inr)) l = _
    rw [zero_mulVec, zero_add, one_mulVec]
    rfl
  set T : N := (∑ l, op (x (.inl l)) • mh l) + (∑ l, op (y l) • qh l) +
    (op (y i) • cI + op (y j) • cJ) with hT
  have hGs : (∑ t, op (x t) • vG t) = jG T := by
    have hs : ∑ l, op (y l) • ((if l = i then cI else 0) + if l = j then cJ else 0) =
        op (y i) • cI + op (y j) • cJ := by
      simp only [smul_add, smul_ite, smul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    have e1 : ∑ l, op (x (.inl l)) • vG (.inl l) = ∑ l, jG (op (x (.inl l)) • mh l) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [h3, map_smul]
    have e2 : ∑ l, op (x (.inr l)) • vG (.inr l) = (∑ l, jG (op (y l) • qh l)) +
        ∑ l, jG (op (y l) • ((if l = i then cI else 0) + if l = j then cJ else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [h4, ← map_add, ← smul_add, map_smul]
    rw [Fintype.sum_sum_type, e1, e2, hT, ← hs, map_add, map_add, map_sum, map_sum, map_sum]
    abel
  have hsum : ∑ l, op ((Y *ᵥ y) l) • mh l = op (y i) • cI + op (y j) • cJ := by
    have e : ∀ l, op ((Y *ᵥ y) l) • mh l = op ((single i j α *ᵥ y) l) • mh l -
        s • (op ((single j i β *ᵥ y) l) • mh l) := by
      intro l
      rw [hY, sub_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, op_sub, sub_smul, op_smul,
        smul_assoc]
    rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_sub_distrib, ← Finset.smul_sum,
      sum_single_mulVec_smul, sum_single_mulVec_smul, op_mul, op_mul, mul_smul, mul_smul, hα,
      add_comm (op (y i) • cI), sub_eq_add_neg, ← hβ, smul_neg, smul_comm s]
  have hHs : (∑ t, op (M t) • vH t) = jH T := by
    rw [Fintype.sum_sum_type, hT, ← hsum, map_add, map_add, map_sum, map_sum, map_sum]
    have e1 : ∑ l, op (M (.inl l)) • vH (.inl l) =
        (∑ l, jH (op (x (.inl l)) • mh l)) + ∑ l, jH (op ((Y *ᵥ y) l) • mh l) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hM1, h1, op_add, add_smul, map_smul, map_smul]
    have e2 : ∑ l, op (M (.inr l)) • vH (.inr l) = ∑ l, jH (op (y l) • qh l) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hM2, h2, map_smul]
    rw [e1, e2]
    abel
  rw [hGs, hHs, ← jG.map_zero, ← jH.map_zero]
  exact hG.eq_iff.trans hH.eq_iff.symm

end Novikov.WallSurgery.Odd
