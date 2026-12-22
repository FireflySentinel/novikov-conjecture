module

public import Novikov.WallSurgery.LGroup.OddGroup
public import Novikov.WhiteheadGroup.BassHellerSwan

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix

namespace Novikov.WallSurgery.Odd

open Novikov.Wall

section Simple

variable {n : ℕ} (w : Multiplicative (Fin n → ℤ) →* ℤˣ) (ι : Type*) [Fintype ι] [DecidableEq ι]

theorem simpleGL_eq_top : simpleGL (w := w) ι = ⊤ := by
  refine (Subgroup.eq_top_iff' _).2 fun A => ?_
  change whiteheadClass ι A = 1
  change Multiplicative.ofAdd (WhiteheadGroup.mk (groupRingGL ι A)) = 1
  rw [WhiteheadGroup.freeAbelian_eq_zero n (WhiteheadGroup.mk (groupRingGL ι A)), ofAdd_zero]

end Simple

section Class

variable {π : Type*} [Group π] {w : π →* ℤˣ} {k r : ℕ}

theorem oddClass_mul (A B : SU w k r) :
    OddLGroup.mk (A * B) = OddLGroup.mk A + OddLGroup.mk B := by
  unfold OddLGroup.mk
  rw [map_mul, QuotientGroup.mk_mul, ofMul_mul]
  rfl

theorem oddClass_of_mem_TU {A : SU w k r} (hA : A ∈ TU w k r) : OddLGroup.mk A = 0 := by
  unfold OddLGroup.mk
  rw [(QuotientGroup.eq_one_iff _).2 (StableSU.of_TU_mem_RU hA), ofMul_one]
  rfl

theorem oddClass_one : OddLGroup.mk (1 : SU w k r) = 0 :=
  oddClass_of_mem_TU (one_mem _)

end Class

section Lagrangian

variable {n : ℕ} {w : Multiplicative (Fin n → ℤ) →* ℤˣ} {k r : ℕ}

theorem toBlocks₂₁_eq_zero_of_lagrangian (T : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r)
    (OrientedGroupRing w))
    (h : ∀ y : Fin r → OrientedGroupRing w, ∃ y' : Fin r → OrientedGroupRing w,
      T *ᵥ Sum.elim y 0 = Sum.elim y' 0) : T.toBlocks₂₁ = 0 := by
  refine Matrix.ext fun i j => ?_
  obtain ⟨y', hy'⟩ := h (Pi.single j 1)
  have h' := congrFun hy' (Sum.inr i)
  have e : Sum.elim (Pi.single j 1) (0 : Fin r → OrientedGroupRing w) =
      Pi.single (Sum.inl j) 1 := by
    refine funext fun a => ?_
    rcases a with a | a
    · rw [Sum.elim_inl]
      by_cases haj : a = j
      · subst haj
        rw [Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne haj, Pi.single_eq_of_ne (by simpa using haj)]
    · rw [Sum.elim_inr, Pi.zero_apply, Pi.single_eq_of_ne (by simp)]
  rw [e, mulVec_single_one, col_apply, Sum.elim_inr] at h'
  exact h'

theorem oddClass_eq_of_lagrangian (A B : SU w k r)
    (h : ∀ x : Fin r ⊕ Fin r → OrientedGroupRing w,
      (∃ y : Fin r → OrientedGroupRing w, x = blockMatrix A.1 *ᵥ Sum.elim y 0) ↔
        ∃ y : Fin r → OrientedGroupRing w, x = blockMatrix B.1 *ᵥ Sum.elim y 0) :
    OddLGroup.mk A = OddLGroup.mk B := by
  have key : ∀ C D : SU w k r, (∀ y : Fin r → OrientedGroupRing w,
      ∃ y' : Fin r → OrientedGroupRing w,
        blockMatrix D.1 *ᵥ Sum.elim y 0 = blockMatrix C.1 *ᵥ Sum.elim y' 0) →
      (blockMatrix (C⁻¹ * D).1).toBlocks₂₁ = 0 := by
    intro C D hCD
    refine toBlocks₂₁_eq_zero_of_lagrangian _ fun y => ?_
    obtain ⟨y', hy'⟩ := hCD y
    refine ⟨y', ?_⟩
    change ((C⁻¹).1.val * D.1.val) *ᵥ Sum.elim y 0 = _
    rw [← mulVec_mulVec]
    change (C⁻¹).1.val *ᵥ (blockMatrix D.1 *ᵥ Sum.elim y 0) = _
    rw [hy']
    change (C⁻¹).1.val *ᵥ (C.1.val *ᵥ Sum.elim y' 0) = _
    rw [mulVec_mulVec]
    have e : (C⁻¹).1.val * C.1.val = 1 := Units.inv_mul C.1
    rw [e, one_mulVec]
  set T := A⁻¹ * B with hT
  have h₁ : (blockMatrix T.1).toBlocks₂₁ = 0 :=
    key A B fun y => (h _).2 ⟨y, rfl⟩
  have h₂ : (blockMatrix (T⁻¹).1).toBlocks₂₁ = 0 := by
    have e : T⁻¹ = B⁻¹ * A := by rw [hT, _root_.mul_inv_rev, inv_inv]
    rw [e]
    exact key B A fun y => (h _).1 ⟨y, rfl⟩
  have hTU : T ∈ TU w k r := by
    set M := blockMatrix T.1 with hM
    set N := blockMatrix (T⁻¹).1 with hN
    have hMN : M * N = 1 := Units.mul_inv T.1
    have hNM : N * M = 1 := Units.inv_mul T.1
    have hMb : M = fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ 0 M.toBlocks₂₂ := by
      conv_lhs => rw [← fromBlocks_toBlocks M, h₁]
    have hNb : N = fromBlocks N.toBlocks₁₁ N.toBlocks₁₂ 0 N.toBlocks₂₂ := by
      conv_lhs => rw [← fromBlocks_toBlocks N, h₂]
    have h₃ : M.toBlocks₁₁ * N.toBlocks₁₁ = 1 := by
      have := congrArg toBlocks₁₁ hMN
      rw [hMb, hNb, fromBlocks_multiply, ← fromBlocks_one, toBlocks_fromBlocks₁₁,
        toBlocks_fromBlocks₁₁] at this
      simpa using this
    have h₄ : N.toBlocks₁₁ * M.toBlocks₁₁ = 1 := by
      have := congrArg toBlocks₁₁ hNM
      rw [hMb, hNb, fromBlocks_multiply, ← fromBlocks_one, toBlocks_fromBlocks₁₁,
        toBlocks_fromBlocks₁₁] at this
      simpa using this
    refine ⟨h₁, ⟨M.toBlocks₁₁, N.toBlocks₁₁, h₃, h₄⟩, ?_, rfl⟩
    rw [simpleGL_eq_top]
    trivial
  have e : B = A * T := by rw [hT, mul_inv_cancel_left]
  rw [e, oddClass_mul, oddClass_of_mem_TU hTU, add_zero]

end Lagrangian

end Novikov.WallSurgery.Odd
