module

public import Novikov.WallSurgery.LGroup.Simple
public import Novikov.WallSurgery.LGroup.Unitary
public import Mathlib.Algebra.Colimit.DirectLimit

@[expose] public section

noncomputable section

namespace Novikov.Wall

open Matrix
open scoped Matrix

variable {π : Type*} [Group π] {w : π →* ℤˣ}

def suInclusion (w : π →* ℤˣ) (k : ℕ) {r s : ℕ} (h : r ≤ s) : SU w k r →* SU w k s :=
  ((extendGL (planeEmbedding h)).comp (SU w k r).subtype).codRestrict (SU w k s)
    fun U => extendGL_mem_SU h U.2

instance (w : π →* ℤˣ) (k : ℕ) :
    DirectedSystem (fun r => SU w k r) (fun _ _ h => suInclusion w k h) where
  map_self r U := by
    refine Subtype.ext (Units.ext ?_)
    change extendMatrix (planeEmbedding le_rfl) U.1.val = U.1.val
    have h : planeEmbedding (le_refl r) = Function.Embedding.refl _ := by
      ext (a | a) <;> rfl
    rw [h, extendMatrix_refl]
  map_map l n m hmn hnl U := by
    refine Subtype.ext (Units.ext ?_)
    change extendMatrix (planeEmbedding hnl) (extendMatrix (planeEmbedding hmn) U.1.val) =
      extendMatrix (planeEmbedding (hmn.trans hnl)) U.1.val
    rw [extendMatrix_trans]
    congr 2
    ext (a | a) <;> rfl

abbrev StableSU (w : π →* ℤˣ) (k : ℕ) :=
  DirectLimit (fun r => SU w k r) (fun _ _ h => suInclusion w k h)

def StableSU.of (w : π →* ℤˣ) (k r : ℕ) : SU w k r →* StableSU w k where
  toFun U := ⟦⟨r, U⟩⟧
  map_one' := (DirectLimit.one_def r).symm
  map_mul' U V := by rw [DirectLimit.mul_def]

def sigmaGL (w : π →* ℤˣ) (k r : ℕ) : GL (Fin r ⊕ Fin r) (OrientedGroupRing w) where
  val := fromBlocks 0 1 (sign k • 1) 0
  inv := fromBlocks 0 (sign k • 1) 1 0
  val_inv := by
    simp [fromBlocks_multiply, ← Int.cast_mul, QuadraticQuotient.sign_mul_sign, fromBlocks_one]
  inv_val := by
    simp [fromBlocks_multiply, ← Int.cast_mul, QuadraticQuotient.sign_mul_sign, fromBlocks_one]

theorem sigmaGL_mem_SU (w : π →* ℤˣ) (k r : ℕ) : sigmaGL w k r ∈ SU w k r := by
  refine ⟨HermitianForm.mem_unitaryGroup_ofMatrix_iff.2
    (HermitianForm.ofMatrix_eq_ofMatrix_iff.2 ⟨fromBlocks 0 (-1) 0 0, ?_⟩), ?_⟩
  · change (fromBlocks 0 1 (sign k • 1) 0 :
          Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) (OrientedGroupRing w))ᴴ *
      fromBlocks 0 1 0 0 * fromBlocks 0 1 (sign k • 1) 0 =
      fromBlocks 0 1 0 0 + (fromBlocks 0 (-1) 0 0 - sign k • (fromBlocks 0 (-1) 0 0)ᴴ)
    simp only [fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_zero, conjTranspose_one,
      conjTranspose_zsmul, conjTranspose_neg, Matrix.mul_zero, Matrix.mul_one, add_zero,
      zero_add, Matrix.mul_smul, smul_zero, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg,
      fromBlocks_add, neg_zero, smul_neg, neg_neg, add_neg_cancel]
  · obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, (ε : ℤ) = sign k :=
      ⟨(-1) ^ k, by rw [sign, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]⟩
    have h : sigmaGL w k r = blockGL (diagonalSignGL fun _ => -1) (diagonalSignGL fun _ => ε) *
        (upperGL (-1) * lowerGL 1 * upperGL (-1)) := by
      refine Units.ext ?_
      have h1 : ((diagonalSignGL fun _ => -1 : GL (Fin r) (OrientedGroupRing w)) :
          Matrix (Fin r) (Fin r) (OrientedGroupRing w)) = -1 := by
        change diagonal _ = _
        rw [← diagonal_one, diagonal_neg]
        simp
      have h2 : ((diagonalSignGL fun _ => ε : GL (Fin r) (OrientedGroupRing w)) :
          Matrix (Fin r) (Fin r) (OrientedGroupRing w)) = sign k • 1 := by
        change diagonal _ = _
        rw [← hε, zsmul_one, ← diagonal_intCast]
      rw [Units.val_mul, val_blockGL, h1, h2]
      change fromBlocks 0 1 (sign k • 1) 0 = fromBlocks (-1) 0 0 (sign k • 1) *
        (fromBlocks 1 (-1) 0 1 * fromBlocks 1 0 1 1 * fromBlocks 1 (-1) 0 1)
      simp [fromBlocks_multiply]
    change sigmaGL w k r ∈ simpleGL (Fin r ⊕ Fin r)
    rw [h]
    exact mul_mem (blockGL_mem_simpleGL (diagonalSignGL_mem_simpleGL _)
      (diagonalSignGL_mem_simpleGL _)) (mul_mem (mul_mem (upperGL_mem_simpleGL _)
        (lowerGL_mem_simpleGL _)) (upperGL_mem_simpleGL _))

def sigmaSU (w : π →* ℤˣ) (k r : ℕ) : SU w k r := ⟨sigmaGL w k r, sigmaGL_mem_SU w k r⟩

def sigma (w : π →* ℤˣ) (k : ℕ) : SU w k 1 := sigmaSU w k 1

def RU (w : π →* ℤˣ) (k : ℕ) : Subgroup (StableSU w k) :=
  Subgroup.closure
    ((⋃ r, StableSU.of w k r '' (TU w k r : Set (SU w k r))) ∪ {StableSU.of w k 1 (sigma w k)})

def OddLGroup (w : π →* ℤˣ) (k : ℕ) := Additive (StableSU w k ⧸ RU w k)

end Novikov.Wall
