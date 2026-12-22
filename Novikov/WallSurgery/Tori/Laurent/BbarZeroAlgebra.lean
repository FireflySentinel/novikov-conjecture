module

public import Novikov.WallSurgery.Tori.Laurent.BbarUnipAlgebra

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori.EvenResidue

open Matrix
open scoped Matrix

variable {S : Type*} [CommRing S] [StarRing S] {m : Type*} [Fintype m] [DecidableEq m]

theorem right_unip_quadratic {e : S} (he : e * e = 1) (hse : star e = e)
    {a b c d lam lam1 D κ : Matrix m m S} (h : Relations e a b c d)
    (hP : aᴴ * c = lam + e • lamᴴ) (hQ : bᴴ * d = lam1 + e • lam1ᴴ) (hκ : κ = D + e • Dᴴ) :
    (a * κ + b)ᴴ * (c * κ + d) =
      (κᴴ * lam * κ + κᴴ * (aᴴ * d) + lam1 - e • D) +
        e • (κᴴ * lam * κ + κᴴ * (aᴴ * d) + lam1 - e • D)ᴴ := by
  have cancel (M : Matrix m m S) : e • e • M = M := by rw [smul_smul, he, one_smul]
  have hκH : κᴴ = e • κ := by rw [hκ, conjTranspose_add_sign he hse]
  have hX : (aᴴ * d)ᴴ = 1 + e • (bᴴ * c) := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, ← h.r1]
    abel
  have hL : (κᴴ * lam * κ + κᴴ * (aᴴ * d) + lam1 - e • D)ᴴ =
      κᴴ * lamᴴ * κ + (1 + e • (bᴴ * c)) * κ + lam1ᴴ - e • Dᴴ := by
    rw [conjTranspose_sub, conjTranspose_add, conjTranspose_add, conjTranspose_smul, hse,
      conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hX,
      Matrix.mul_assoc]
  have hκD : e • κ = e • D + Dᴴ := by rw [hκ, smul_add, cancel]
  have hmid : κᴴ * (aᴴ * c) * κ = κᴴ * lam * κ + e • (κᴴ * lamᴴ * κ) := by
    rw [hP, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hlhs : (a * κ + b)ᴴ * (c * κ + d) =
      κᴴ * (aᴴ * c) * κ + κᴴ * (aᴴ * d) + bᴴ * c * κ + bᴴ * d := by
    rw [conjTranspose_add, conjTranspose_mul]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  rw [hlhs, hL, hmid, hQ]
  simp only [smul_sub, smul_add, cancel, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, hκD]
  abel

omit [DecidableEq m] in
theorem left_unip_quadratic {e : S} (he : e * e = 1) (hse : star e = e)
    {a c lam D κ : Matrix m m S} (hP : aᴴ * c = lam + e • lamᴴ) (hκ : κ = D + e • Dᴴ) :
    (a + κ * c)ᴴ * c =
      (lam + e • (cᴴ * D * c)) + e • (lam + e • (cᴴ * D * c))ᴴ := by
  have cancel (M : Matrix m m S) : e • e • M = M := by rw [smul_smul, he, one_smul]
  rw [conjTranspose_add, conjTranspose_mul, hκ, conjTranspose_add_sign he hse,
    conjTranspose_add, conjTranspose_smul, hse]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_smul, Matrix.smul_mul, smul_add, cancel, hP, Matrix.mul_assoc]
  abel

omit [Fintype m] in
theorem psiMatrix_indep {e w wb : S} (he : e * e = 1) (hww : w * wb = w + wb) (hwb : star w = wb)
    {lam lam1 X : Matrix m m S} (h : 0 = lam1 + e • lam1ᴴ) :
    psiMatrix w wb lam lam1 X = psiMatrix w wb lam 0 X +
      (fromBlocks 0 0 0 (w • lam1) - e • (fromBlocks 0 0 0 (w • lam1))ᴴ) := by
  have h1 : lam1ᴴ = -(e • lam1) := by
    have := congrArg (e • ·) (eq_neg_of_add_eq_zero_right h.symm)
    simpa only [smul_smul, he, one_smul, smul_neg] using this
  have h2 : e • (w • lam1)ᴴ = -(wb • lam1) := by
    rw [conjTranspose_smul, hwb, h1, smul_neg, smul_neg, smul_comm e wb, smul_smul e e, he,
      one_smul]
  rw [psiMatrix, psiMatrix, fromBlocks_conjTranspose, fromBlocks_smul]
  simp only [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  refine fromBlocks_inj.2 ⟨?_, ?_, ?_, ?_⟩
  · simp only [conjTranspose_zero, smul_zero, neg_zero, add_zero]
  · simp only [conjTranspose_zero, smul_zero, neg_zero, add_zero]
  · simp only [conjTranspose_zero, smul_zero, neg_zero, add_zero]
  · rw [h2, neg_neg, smul_zero, zero_add, ← add_smul, ← hww]

theorem psiMatrix_b_zero {w wb z zi : S} (hz : z * zi = 1) (hw : w = 1 - z) (hzi : star zi = z)
    (lam : Matrix m m S) :
    ∃ E E' : Matrix (m ⊕ m) (m ⊕ m) S, E * E' = 1 ∧ E' * E = 1 ∧
      Eᴴ * psiMatrix w wb lam 0 1 * E = fromBlocks 0 1 0 0 := by
  have hz' : zi * z = 1 := by rw [mul_comm, hz]
  have h12 : w • (1 : Matrix m m S) - 1 = -(z • 1) := by
    rw [hw, sub_smul, one_smul]
    abel
  have hE : (fromBlocks 1 0 (zi • lam) (-(zi • 1)) : Matrix (m ⊕ m) (m ⊕ m) S) *
      fromBlocks 1 0 lam (-(z • 1)) = 1 := by
    rw [fromBlocks_multiply, ← fromBlocks_one]
    refine fromBlocks_inj.2 ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.one_mul, Matrix.zero_mul, add_zero]
    · rw [Matrix.mul_zero, Matrix.zero_mul, add_zero]
    · rw [Matrix.mul_one, Matrix.neg_mul, Matrix.smul_mul, Matrix.one_mul, add_neg_cancel]
    · rw [Matrix.mul_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.smul_mul,
        Matrix.one_mul, smul_smul, hz', one_smul]
  refine ⟨_, _, hE, mul_eq_one_comm.1 hE, ?_⟩
  have hmid : psiMatrix w wb lam 0 1 * fromBlocks 1 0 (zi • lam) (-(zi • 1)) =
      fromBlocks 0 1 0 0 := by
    rw [psiMatrix, h12, smul_zero, fromBlocks_multiply]
    refine fromBlocks_inj.2 ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.mul_one, Matrix.neg_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul, hz,
        one_smul, add_neg_cancel]
    · rw [Matrix.mul_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.smul_mul,
        Matrix.one_mul, smul_smul, hz, one_smul]
    · rw [Matrix.zero_mul, Matrix.zero_mul, add_zero]
    · rw [Matrix.zero_mul, Matrix.zero_mul, add_zero]
  have hH : (fromBlocks 1 0 (zi • lam) (-(zi • 1)) : Matrix (m ⊕ m) (m ⊕ m) S)ᴴ =
      fromBlocks 1 (z • lamᴴ) 0 (-(z • 1)) := by
    rw [fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_zero, conjTranspose_smul,
      conjTranspose_neg, conjTranspose_smul, conjTranspose_one, hzi]
  rw [Matrix.mul_assoc, hmid, hH, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, add_zero]

theorem psiMatrix_sigma {w wb : S} :
    ∃ E E' : Matrix (m ⊕ m) (m ⊕ m) S, E * E' = 1 ∧ E' * E = 1 ∧
      Eᴴ * psiMatrix w wb 0 0 0 * E = fromBlocks 0 1 0 0 := by
  have hE : (fromBlocks 1 0 0 (-1) : Matrix (m ⊕ m) (m ⊕ m) S) * fromBlocks 1 0 0 (-1) = 1 := by
    rw [fromBlocks_multiply, ← fromBlocks_one]
    simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_zero]
  refine ⟨_, _, hE, hE, ?_⟩
  rw [psiMatrix, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
  simp only [smul_zero, zero_sub, conjTranspose_one, conjTranspose_zero, conjTranspose_neg,
    Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg, neg_zero]

end Novikov.WallSurgery.Tori.EvenResidue
