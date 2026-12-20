module

public import Novikov.DiscardEstimate

@[expose] public section

noncomputable section

namespace Novikov.Cut

open Bost Function Matrix
open scoped Matrix.Norms.Operator Classical

variable {D d I X B : Type*} (e : I → d → D) (t : I × I)

def blockSlice (v : Matrix (X × X) (X × X) (Matrix D D B)) :
    Matrix (X × X) (X × X) (Matrix d d B) :=
  v.map (fun M => M.submatrix (e t.1) (e t.2))

theorem blockSlice_sub [Sub B] (v w : Matrix (X × X) (X × X) (Matrix D D B)) :
    blockSlice e t (v-w) = blockSlice e t v - blockSlice e t w := rfl

variable [Fintype d] [Fintype D] [Fintype I] [Fintype X] [NormedAddCommGroup B]

theorem domNorm_map_norm (M : Matrix (X × X) (X × X) B) :
    domNorm (M.map norm) = domNorm M := by
  apply le_antisymm <;> apply domNorm_mono <;>
    intro i j <;> simp

theorem domNorm_blockSlice_le (hc : ∀ j : D, ∃ k i, e k i = j)
    (v : Matrix (X × X) (X × X) (Matrix D D B)) :
    domNorm v ≤ (Fintype.card D : ℝ) * ∑ t, domNorm (blockSlice e t v) := by
  let W := fun a => (blockSlice e a v).map norm
  let M := ∑ a, W a
  have h (x y : X × X) (i j : D) : ‖v x y i j‖ ≤ M x y := by
    obtain ⟨s,i,rfl⟩ := hc i
    obtain ⟨t,j,rfl⟩ := hc j
    rw [show M x y = ∑ a, W a x y by simp only [M,Matrix.sum_apply]]
    exact (norm_entry_le_op (blockSlice e (s,t) v x y) i j).trans
      (Finset.single_le_sum (f:=fun a => W a x y) (fun a _ => norm_nonneg (blockSlice e a v x y))
        (Finset.mem_univ (s,t)))
  calc
    _ ≤ domNorm ((Fintype.card D : ℝ) • M) := by
      apply domNorm_mono
      intro x y
      rw [Matrix.smul_apply,norm_smul,Real.norm_natCast]
      refine row_bound_op (by positivity) _ fun i => ?_
      calc
        _ ≤ ∑ _ : D, ‖M x y‖ := Finset.sum_le_sum fun j _ =>
          (h x y i j).trans (Real.le_norm_self _)
        _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ ≤ _ := by
      apply (domNorm_smul_le _ _).trans
      rw [Real.norm_natCast]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply (domNorm_sum_le _ W).trans
      exact Finset.sum_le_sum fun a _ => le_of_eq (domNorm_map_norm _)

theorem domNorm_of_blockSlices (hc : ∀ j : D, ∃ k i, e k i = j)
    (v : Matrix (X × X) (X × X) (Matrix D D B))
    {b : ℝ} (hb : ∀ t, domNorm (blockSlice e t v) ≤ b) :
    domNorm v ≤ (Fintype.card D : ℝ) * (Fintype.card (I × I) * b) := by
  refine (domNorm_blockSlice_le e hc v).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    (Finset.sum_le_sum (s:=Finset.univ) fun a _ => hb a)

variable {G A : Type*} [Group G] [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}

omit [Fintype d] [Fintype D] [Fintype X] [Fintype I] in
theorem blockSlice_retain (S : X × X → X × X → Set G)
    (v : TransferMatrix α X D) :
    blockSlice e t (retain S v) = retain S (blockSlice e t v) := rfl

omit [Fintype I] in
theorem blockSlice_discard (S : X × X → X × X → Set G)
    (v : TransferMatrix α X D) :
    blockSlice e t (discardCLM S v) = discardCLM S (blockSlice e t v) := by
  rw [discardCLM_apply,discardCLM_apply,blockSlice_sub,blockSlice_retain]

end Novikov.Cut
