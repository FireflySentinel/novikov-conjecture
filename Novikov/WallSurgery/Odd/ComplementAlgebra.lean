module

public import Novikov.WallSurgery.Odd.Steps

@[expose] public section

namespace Novikov.WallSurgery.Odd

open Matrix Novikov.Wall

theorem exists_comap_upperGL_of_complement {n : ℕ} {w : Multiplicative (Fin n → ℤ) →* ℤˣ}
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (B : Matrix (κ ⊕ κ) (κ ⊕ κ) (OrientedGroupRing w)) (ρ : Matrix κ κ (OrientedGroupRing w))
    (M : (Matrix κ κ (OrientedGroupRing w))ˣ) (hM : M.val = B.toBlocks₁₁ - ρ * B.toBlocks₂₁)
    (L : Submodule (OrientedGroupRing w)ᵐᵒᵖ (ι ⊕ ι → OrientedGroupRing w))
    (hL : ∀ y : κ → OrientedGroupRing w, (B *ᵥ Sum.elim y 0) ∘ e.sumCongr e ∈ L)
    (x : ι → OrientedGroupRing w) :
    ∃ v ∈ L.comap (mulVecRight (upperGL (ρ.submatrix e e)).val), v ∘ Sum.inl = x := by
  obtain ⟨y, hy⟩ : ∃ y : κ → OrientedGroupRing w, y = M⁻¹.val *ᵥ (x ∘ e.symm) := ⟨_, rfl⟩
  refine ⟨((upperGL (ρ.submatrix e e))⁻¹).val *ᵥ ((B *ᵥ Sum.elim y 0) ∘ e.sumCongr e), ?_, ?_⟩
  · rw [Submodule.mem_comap, mulVecRight_apply, mulVec_mulVec, Units.mul_inv, one_mulVec]
    exact hL y
  have hW : ((upperGL (ρ.submatrix e e))⁻¹).val = fromBlocks 1 (-(ρ.submatrix e e)) 0 1 := rfl
  have hkey : B.toBlocks₁₁ *ᵥ y - ρ *ᵥ (B.toBlocks₂₁ *ᵥ y) = x ∘ e.symm := by
    rw [mulVec_mulVec y ρ B.toBlocks₂₁, ← sub_mulVec, ← hM, hy,
      mulVec_mulVec (x ∘ e.symm) M.val (M⁻¹).val, Units.mul_inv, one_mulVec]
  have hub : B *ᵥ Sum.elim y 0 = Sum.elim (B.toBlocks₁₁ *ᵥ y) (B.toBlocks₂₁ *ᵥ y) := by
    conv_lhs => rw [← fromBlocks_toBlocks B]
    rw [fromBlocks_mulVec]
    simp
  have h₁ : ((B *ᵥ Sum.elim y 0) ∘ e.sumCongr e) ∘ Sum.inl = (B.toBlocks₁₁ *ᵥ y) ∘ e := by
    rw [hub]
    rfl
  have h₂ : ((B *ᵥ Sum.elim y 0) ∘ e.sumCongr e) ∘ Sum.inr = (B.toBlocks₂₁ *ᵥ y) ∘ e := by
    rw [hub]
    rfl
  funext i
  have hi := congrFun hkey (e i)
  rw [Function.comp_apply, e.symm_apply_apply] at hi
  rw [Function.comp_apply, hW, fromBlocks_mulVec, Sum.elim_inl, h₁, h₂, one_mulVec, neg_mulVec,
    submatrix_mulVec_equiv]
  have h₃ : ((B.toBlocks₂₁ *ᵥ y) ∘ e) ∘ e.symm = B.toBlocks₂₁ *ᵥ y :=
    funext fun j => congrArg _ (e.apply_symm_apply j)
  rw [h₃, ← hi]
  exact (sub_eq_add_neg _ _).symm

end Novikov.WallSurgery.Odd
