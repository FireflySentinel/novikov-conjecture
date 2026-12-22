module

public import Novikov.WallSurgery.Tori.Laurent.BbarNonsing
public import Novikov.WallSurgery.Tori.Laurent.BbarIso

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori.EvenResidue

open _root_.Novikov.Wall
open Matrix
open scoped Matrix

variable {n k r : ℕ}

local notation "A" => LaurentCoeff n

local notation "R" => LaurentCoeff (n + 1)

def bClass (V : SU (1 : FreeAbelian n →* ℤˣ) k r) (lam lam1 : Matrix (Fin r) (Fin r) A)
    (h : (V.1.val.toBlocks₁₁)ᴴ * V.1.val.toBlocks₂₁ = lam - sign k • lamᴴ)
    (h1 : (V.1.val.toBlocks₁₂)ᴴ * V.1.val.toBlocks₂₂ = lam1 - sign k • lam1ᴴ) :
    EvenLGroup (1 : FreeAbelian (n + 1) →* ℤˣ) (k + 1) :=
  EvenLGroup.mk (k := k + 1) ⟨r + r, (HermitianForm.ofMatrix (k + 1)
    (bbarMatrix V lam lam1)).reindex finSumFinEquiv,
    (bbar_isNonsingular V lam lam1 h h1).reindex _⟩

def Vanishes (V : SU (1 : FreeAbelian n →* ℤˣ) k r) : Prop :=
  ∀ lam lam1 h h1, bClass V lam lam1 h h1 = 0

theorem bClass_eq_of_qEquiv {V V' : SU (1 : FreeAbelian n →* ℤˣ) k r}
    {lam lam1 lam' lam1' : Matrix (Fin r) (Fin r) A} {h h1 h' h1'}
    (E E' : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) R) (hE : E * E' = 1)
    (q : QEquiv (k + 1) (Eᴴ * bbarMatrix V lam lam1 * E) (bbarMatrix V' lam' lam1')) :
    bClass V lam lam1 h h1 = bClass V' lam' lam1' h' h1' := by
  refine EvenLGroup.mk_eq_mk (SimpleHermitianForm.isStablyIsometric_of_isIsometric ?_)
  exact isIsometric_reindex_of_qEquiv E E' hE (mul_eq_one_comm.1 hE) q finSumFinEquiv

theorem exists_quadratic (V : SU (1 : FreeAbelian n →* ℤˣ) k r) :
    ∃ lam lam1 : Matrix (Fin r) (Fin r) A,
      (V.1.val.toBlocks₁₁)ᴴ * V.1.val.toBlocks₂₁ = lam - sign k • lamᴴ ∧
        (V.1.val.toBlocks₁₂)ᴴ * V.1.val.toBlocks₂₂ = lam1 - sign k • lam1ᴴ := by
  obtain ⟨⟨χ, hχ⟩, ⟨χ', hχ'⟩⟩ := exists_toBlocks_eq_sub V
  exact ⟨χ, χ', hχ, hχ'⟩

theorem sign_of_hyp_rel {M lam : Matrix (Fin r) (Fin r) A}
    (h : M = lam + ((sign (k + 1) : ℤ) : A) • lamᴴ) : M = lam - sign k • lamᴴ := by
  rw [h, sign_smul_eq_neg, sub_neg_eq_add]

theorem qEquiv_of_eq_add {N : ℕ} {I : Type} {M M' χ : Matrix I I R}
    (h : M = M' + (χ - ((sign N : ℤ) : R) • χᴴ)) : QEquiv N M M' :=
  ⟨χ, by rw [h, ← Int.cast_smul_eq_zsmul R (sign N)]⟩

end Novikov.WallSurgery.Tori.EvenResidue
