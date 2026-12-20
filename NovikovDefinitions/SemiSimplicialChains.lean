module

public import Mathlib

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Preadditive CategoryTheory.Limits Opposite
open scoped Classical Simplicial

namespace Novikov

universe u

def semiSimplexFace {n : ℕ} (i : Fin (n+2)) : ⦋n⦌ₛ ⟶ ⦋n+1⦌ₛ :=
  SemiSimplexCategory.homEquiv.symm (Fin.succAboveOrderEmb i)

variable (F : SemiSimplexCategoryᵒᵖ ⥤ ModuleCat.{u} ℚ)

def semiSimplicialD (n : ℕ) : F.obj (op ⦋n+1⦌ₛ) ⟶ F.obj (op ⦋n⦌ₛ) :=
  ∑ i : Fin (n+2), (-1 : ℤ) ^ (i : ℕ) • F.map (semiSimplexFace i).op

def semiSimplicialModuleChains : ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  ChainComplex.of (fun n => F.obj (op ⦋n⦌ₛ)) (semiSimplicialD F) (by
    intro n
    have semiSimplexFace_toSimplex {n : ℕ} (i : Fin (n+2)) :
        SemiSimplexCategory.toSimplexCategory.map (semiSimplexFace i) = SimplexCategory.δ i := rfl

    have semiSimplexFace_comp {n : ℕ} {i : Fin (n+3)} {j : Fin (n+2)} (h : i ≤ j.castSucc) :
        semiSimplexFace j ≫ semiSimplexFace i =
          semiSimplexFace (Fin.castLT i (lt_of_le_of_lt h j.isLt)) ≫ semiSimplexFace j.succ := by
      apply SemiSimplexCategory.toSimplexCategory.map_injective
      simp only [Functor.map_comp,semiSimplexFace_toSimplex]
      exact (SimplexCategory.δ_comp_δ'' h).symm

    unfold semiSimplicialD
    simp only [comp_sum,sum_comp,←Finset.sum_product']
    let P := Fin (n+2) × Fin (n+3)
    let S : Finset P := Finset.univ.filter (fun ij : P => (ij.2 : ℕ) ≤ (ij.1 : ℕ))
    rw [Finset.univ_product_univ,←Finset.sum_add_sum_compl S,←eq_neg_iff_add_eq_zero,
      ←Finset.sum_neg_distrib]
    let φ : ∀ ij : P, ij ∈ S → P := fun ij hij =>
      (Fin.castLT ij.2 (lt_of_le_of_lt (Finset.mem_filter.mp hij).right ij.1.isLt),ij.1.succ)
    apply Finset.sum_bij φ
    · intro ij hij
      simp_rw [S,φ,Finset.compl_filter,Finset.mem_filter_univ,Fin.val_succ,Fin.val_castLT] at hij ⊢
      omega
    · rintro ⟨i,j⟩ hij ⟨i',j'⟩ hij' h
      rw [Prod.mk_inj]
      exact ⟨by simpa [φ] using! congrArg Prod.snd h,
        by simpa [φ,Fin.castSucc_castLT] using! congrArg (fun x : P => Fin.castSucc x.1) h⟩
    · rintro ⟨i',j'⟩ hij'
      simp_rw [S,Finset.compl_filter,Finset.mem_filter_univ,not_le] at hij'
      refine ⟨(j'.pred <| ?_,Fin.castSucc i'),?_,?_⟩
      · rintro rfl
        simp only [Fin.val_zero,not_lt_zero] at hij'
      · simpa [S] using! Nat.le_sub_one_of_lt hij'
      · simp only [φ,Fin.castLT_castSucc,Fin.succ_pred]
    · rintro ⟨i,j⟩ hij
      dsimp
      simp only [zsmul_comp,comp_zsmul,smul_smul,←neg_smul]
      congr 1
      · simp only [φ,Fin.val_succ,pow_add,pow_one,mul_neg,neg_neg,mul_one]
        apply mul_comm
      · rw [←F.map_comp,←F.map_comp,←op_comp,←op_comp]
        congr 2
        exact semiSimplexFace_comp (by simpa [S] using! hij))

end Novikov
