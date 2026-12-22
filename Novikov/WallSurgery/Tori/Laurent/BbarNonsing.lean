module

public import Novikov.WallSurgery.Tori.Laurent.BbarBasic

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori.EvenResidue

open _root_.Novikov.Wall
open Matrix
open scoped Matrix

variable {n k r : ℕ}

local notation "A" => LaurentCoeff n

local notation "R" => LaurentCoeff (n + 1)

theorem bbar_isNonsingular (V : SU (1 : FreeAbelian n →* ℤˣ) k r)
    (lam lam1 : Matrix (Fin r) (Fin r) A)
    (h : (V.1.val.toBlocks₁₁)ᴴ * V.1.val.toBlocks₂₁ = lam - sign k • lamᴴ)
    (h1 : (V.1.val.toBlocks₁₂)ᴴ * V.1.val.toBlocks₂₂ = lam1 - sign k • lam1ᴴ) :
    (HermitianForm.ofMatrix (w := (1 : FreeAbelian (n + 1) →* ℤˣ)) (k + 1)
      (bbarMatrix V lam lam1)).IsNonsingular := by
  have he : incl n ((sign (k + 1) : ℤ) : A) = ((sign (k + 1) : ℤ) : R) := incl_sign _
  have rel := relations_map he (relations V)
  obtain ⟨H, hH⟩ := isNonsingular_of_relations (sign_cast_mul_self (n := n + 1) (k + 1))
    one_sub_zMon_mul rel
  have hP := map_hyp_rel he (hyp_rel_of_sign h)
  have hQ := map_hyp_rel he (hyp_rel_of_sign h1)
  rw [Matrix.map_mul, map_incl_conjTranspose'] at hP hQ
  have hg : (HermitianForm.ofMatrix (w := (1 : FreeAbelian (n + 1) →* ℤˣ)) (k + 1)
      (bbarMatrix V lam lam1)).gram = gramMatrix ((sign (k + 1) : ℤ) : R) (1 - zMon n 1) (1 - zMon n (-1))
        (((V.1.val.toBlocks₁₁).map (incl n))ᴴ * (V.1.val.toBlocks₂₁).map (incl n))
        (((V.1.val.toBlocks₁₂).map (incl n))ᴴ * (V.1.val.toBlocks₂₂).map (incl n))
        (((V.1.val.toBlocks₁₁).map (incl n))ᴴ * (V.1.val.toBlocks₂₂).map (incl n))
        (((V.1.val.toBlocks₂₂).map (incl n))ᴴ * (V.1.val.toBlocks₁₁).map (incl n)) := by
    rw [HermitianForm.gram_ofMatrix, sign_smul_eq, bbarMatrix_eq]
    refine psi_add_smul_conjTranspose (star_one_sub_zMon 1) ?_ hP hQ ?_
    · rw [star_one_sub_zMon, neg_neg]
    · rw [conjTranspose_mul, conjTranspose_conjTranspose]
  exact ⟨⟨_, H, hH, mul_eq_one_comm.1 hH⟩, all_simple _, hg.symm⟩

end Novikov.WallSurgery.Tori.EvenResidue
