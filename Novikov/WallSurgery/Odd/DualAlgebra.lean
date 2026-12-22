module

public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.Module.Opposite
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Int.Order.Units

@[expose] public section

namespace Novikov.WallSurgery.Odd

open Set Function MulOpposite

theorem span_and_relations_of_interchange {R ι M₀ M₁ N₀ N₁ V : Type*} [Ring R] [Fintype ι]
    [DecidableEq ι] [AddCommGroup M₀] [Module Rᵐᵒᵖ M₀] [AddCommGroup M₁] [Module Rᵐᵒᵖ M₁]
    [AddCommGroup N₀] [Module Rᵐᵒᵖ N₀] [AddCommGroup N₁] [Module Rᵐᵒᵖ N₁] [AddCommGroup V]
    (h : M₀ ≃ₗ[Rᵐᵒᵖ] M₁) (iP : M₀ →ₗ[Rᵐᵒᵖ] N₀) (iQ : M₁ →ₗ[Rᵐᵒᵖ] N₁) (mP : N₀ →+ V)
    (mQ : N₁ →+ V) (comm : ∀ y, mQ (iQ (h y)) = mP (iP y))
    (bf : ι ⊕ ι → M₀) (bg : ι ⊕ ι → M₁) (cf : ι → N₀) (cg : ι → N₁) (i0 : ι) (δ : ℤˣ) (s : ℤ)
    (hs : s * s = 1) (hm0 : bg (.inl i0) = ((δ : ℤ) * s) • h (bf (.inr i0)))
    (hp0 : bg (.inr i0) = (δ : ℤ) • h (bf (.inl i0)))
    (hrest : ∀ i, i ≠ i0 → bg (.inl i) = h (bf (.inl i)) ∧ bg (.inr i) = h (bf (.inr i)))
    (incP : ∀ i, iP (bf (.inr i)) = cf i) (incQ : ∀ i, iQ (bg (.inr i)) = cg i)
    (incPm : ∀ i, iP (bf (.inl i)) = 0) (incQm : ∀ i, iQ (bg (.inl i)) = 0)
    (kerP : ∀ y, iP y = 0 → y ∈ Submodule.span Rᵐᵒᵖ (range fun i => bf (.inl i)))
    (surjQ : Surjective iQ) (KP : Submodule Rᵐᵒᵖ N₀) (hKP : ∀ x, x ∈ KP ↔ mP x = 0)
    (KQ : Submodule Rᵐᵒᵖ N₁) (hKQ : ∀ x, x ∈ KQ ↔ mQ x = 0)
    (hfs : KP = Submodule.span Rᵐᵒᵖ (range cf)) :
    KQ = Submodule.span Rᵐᵒᵖ (range cg) ∧ ∀ x : ι ⊕ ι → R,
      ∑ t, op (x t) • bg t = 0 ↔
        ∑ t, op ((((Sum.elim (Pi.mulSingle i0 δ : ι → ℤˣ) (Pi.mulSingle i0 δ : ι → ℤˣ) t :
            ℤˣ) : ℤ) : R) *
          Sum.elim (fun i => if i = i0 then x (.inr i) else x (.inl i))
            (fun i => if i = i0 then (s : R) * x (.inl i) else x (.inr i)) t) • bf t = 0 := by
  have zs : ∀ (x : R) (e : ℤ) (v : M₁), op x • (e • v) = op ((e : R) * x) • v := by
    intro x e v
    rw [← Int.cast_smul_eq_zsmul Rᵐᵒᵖ e v, smul_smul, op_mul, op_intCast]
  have units : ∀ (e : ℤ), e * e = 1 → ∀ v w : M₁, v = e • w → w = e • v := by
    intro e he v w hv
    rw [hv, smul_smul, he, one_smul]
  have hd : (δ : ℤ) * δ = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hds : ((δ : ℤ) * s) * ((δ : ℤ) * s) = 1 := by
    rw [mul_mul_mul_comm, hd, hs, one_mul]
  have coreP : ∀ i, mP (cf i) = 0 := fun i =>
    (hKP _).1 (hfs ▸ Submodule.subset_span (mem_range_self i))
  have core : ∀ i, iQ (bg (.inr i)) ∈ Submodule.span Rᵐᵒᵖ (range cg) := fun i =>
    incQ i ▸ Submodule.subset_span (mem_range_self i)
  refine ⟨le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_), fun x => ?_⟩
  · obtain ⟨y, rfl⟩ := surjQ x
    obtain ⟨y0, rfl⟩ := h.surjective y
    have h1 : iP y0 ∈ KP := (hKP _).2 ((comm y0).symm.trans ((hKQ _).1 hx))
    have h2 : Submodule.span Rᵐᵒᵖ (range cf) =
        (Submodule.span Rᵐᵒᵖ (range fun i => bf (.inr i))).map iP := by
      rw [Submodule.map_span, ← range_comp]
      exact congrArg (fun v => Submodule.span _ (range v)) (funext fun i => (incP i).symm)
    rw [hfs, h2] at h1
    obtain ⟨v, hv, e⟩ := h1
    have h3 : y0 - v ∈ Submodule.span Rᵐᵒᵖ (range fun i => bf (.inl i)) :=
      kerP _ (by rw [map_sub, e, sub_self])
    have h4 : y0 ∈ Submodule.span Rᵐᵒᵖ (range bf) := by
      have h5 := add_mem
        (Submodule.span_mono (range_comp_subset_range Sum.inr bf) hv)
        (Submodule.span_mono (range_comp_subset_range Sum.inl bf) h3)
      rwa [add_sub_cancel] at h5
    have h6 : (Submodule.span Rᵐᵒᵖ (range bf)).map (iQ ∘ₗ h.toLinearMap) ≤
        Submodule.span Rᵐᵒᵖ (range cg) := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      change iQ (h (bf t)) ∈ Submodule.span Rᵐᵒᵖ (range cg)
      rcases t with i | i
      · by_cases hi : i = i0
        · rw [hi, units _ hd _ _ hp0, map_zsmul]
          exact zsmul_mem (core i0) _
        · rw [← (hrest i hi).1, incQm]
          exact zero_mem _
      · by_cases hi : i = i0
        · rw [hi, units _ hds _ _ hm0, map_zsmul, incQm, zsmul_zero]
          exact zero_mem _
        · rw [← (hrest i hi).2]
          exact core i
    exact h6 (Submodule.mem_map_of_mem h4)
  · rintro _ ⟨i, rfl⟩
    refine (hKQ _).2 ?_
    have val : ∀ t, mP (iP (bf t)) = 0 := by
      rintro (j | j)
      · rw [incPm, map_zero]
      · rw [incP, coreP]
    rw [← incQ]
    by_cases hi : i = i0
    · rw [hi, hp0, map_zsmul, map_zsmul, comm, val, zsmul_zero]
    · rw [(hrest i hi).2, comm, val]
  · have key : ∑ t, op (x t) • bg t =
        h (∑ t, op ((((Sum.elim (Pi.mulSingle i0 δ : ι → ℤˣ) (Pi.mulSingle i0 δ : ι → ℤˣ) t :
            ℤˣ) : ℤ) : R) *
          Sum.elim (fun i => if i = i0 then x (.inr i) else x (.inl i))
            (fun i => if i = i0 then (s : R) * x (.inl i) else x (.inr i)) t) • bf t) := by
      rw [map_sum, Fintype.sum_sum_type, Fintype.sum_sum_type, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i = i0
      · subst hi
        simp only [Sum.elim_inl, Sum.elim_inr, Pi.mulSingle_eq_same, ite_true, map_smul]
        rw [hm0, hp0, zs, zs, add_comm, ← mul_assoc, ← Int.cast_mul]
      · simp only [Sum.elim_inl, Sum.elim_inr, Pi.mulSingle_eq_of_ne hi, ite_eq_right hi,
          Units.val_one, Int.cast_one, one_mul, map_smul]
        rw [(hrest i hi).1, (hrest i hi).2]
    rw [key, h.map_eq_zero_iff]

end Novikov.WallSurgery.Odd
