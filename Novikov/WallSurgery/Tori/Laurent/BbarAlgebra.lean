module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Data.Matrix.Block
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori.EvenResidue

open Matrix
open scoped Matrix

section Algebra

variable {S : Type*} [CommRing S] [StarRing S] {m : Type*} [Fintype m] [DecidableEq m]

def psiMatrix (w wb : S) (lam lam1 X : Matrix m m S) : Matrix (m ⊕ m) (m ⊕ m) S :=
  fromBlocks lam (w • X - 1) 0 ((w * wb) • lam1)

def gramMatrix (e w wb : S) (P Q X Y : Matrix m m S) : Matrix (m ⊕ m) (m ⊕ m) S :=
  fromBlocks P (w • X - 1) (e • (wb • Y - 1)) ((w * wb) • Q)

omit [Fintype m] in
theorem psi_add_smul_conjTranspose {e w wb : S} (hw : star w = wb) (hwb : star wb = w)
    {lam lam1 X P Q Y : Matrix m m S} (hP : P = lam + e • lamᴴ) (hQ : Q = lam1 + e • lam1ᴴ)
    (hY : Y = Xᴴ) :
    psiMatrix w wb lam lam1 X + e • (psiMatrix w wb lam lam1 X)ᴴ = gramMatrix e w wb P Q X Y := by
  rw [psiMatrix, gramMatrix, fromBlocks_conjTranspose, fromBlocks_smul, fromBlocks_add]
  refine fromBlocks_inj.2 ⟨hP.symm, ?_, ?_, ?_⟩
  · rw [conjTranspose_zero, smul_zero, add_zero]
  · rw [zero_add, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hw, hY]
  · rw [conjTranspose_smul, star_mul, hw, hwb, hQ]
    module

omit [StarRing S] in
theorem gramMatrix_mul_eq_one {e w wb : S} (he : e * e = 1) (hww : w * wb = w + wb)
    {P Q X Y : Matrix m m S} (hPQ : P * Q = -e • (X - X * X)) (hPY : P * Y = X * P)
    (hQX : Q * X = Y * Q) (hQP : Q * P = -e • (Y - Y * Y)) :
    gramMatrix e w wb P Q X Y *
      fromBlocks (-(e * (w * wb)) • Q) (e • (w • Y - 1)) (wb • X - 1) (-e • P) = 1 := by
  rw [gramMatrix, fromBlocks_multiply, ← fromBlocks_one]
  refine fromBlocks_inj.2 ⟨?_, ?_, ?_, ?_⟩
  · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_sub, smul_smul, hPQ]
    match_scalars
    all_goals first
      | ring1
      | linear_combination (w * wb) * he + hww
      | linear_combination (-(w * wb)) * he
  · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_sub, smul_smul, hPY]
    module
  · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_sub, smul_smul, hQX]
    match_scalars
    all_goals first
      | linear_combination (w * wb) * he
      | linear_combination (-(w * wb)) * he
      | linear_combination (w * wb * wb) * he
      | linear_combination (-(w * wb * wb)) * he
  · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_sub, smul_smul, hQP]
    match_scalars
    all_goals first
      | ring1
      | linear_combination he
      | linear_combination (e * e) * hww

structure Relations (e : S) (a b c d : Matrix m m S) : Prop where
  r1 : dᴴ * a - e • (bᴴ * c) = 1
  r2 : dᴴ * b = e • (bᴴ * d)
  r3 : aᴴ * c = e • (cᴴ * a)
  r4 : aᴴ * d - e • (cᴴ * b) = 1
  r5 : a * dᴴ - e • (b * cᴴ) = 1
  r6 : a * bᴴ = e • (b * aᴴ)
  r7 : c * dᴴ = e • (d * cᴴ)
  r8 : d * aᴴ - e • (c * bᴴ) = 1

theorem isNonsingular_of_relations {e w wb : S} (he : e * e = 1) (hww : w * wb = w + wb)
    {a b c d : Matrix m m S} (h : Relations e a b c d) :
    ∃ H, gramMatrix e w wb (aᴴ * c) (bᴴ * d) (aᴴ * d) (dᴴ * a) * H = 1 := by
  have cancel (M : Matrix m m S) : e • e • M = M := by rw [smul_smul, he, one_smul]
  have hcb : c * bᴴ = e • (d * aᴴ - 1) := by
    rw [← h.r8, sub_sub_cancel, cancel]
  have hbc : bᴴ * c = e • (dᴴ * a - 1) := by
    rw [← h.r1, sub_sub_cancel, cancel]
  have hda : d * aᴴ = 1 + e • (c * bᴴ) := by
    rw [← h.r8]
    abel
  have hca : cᴴ * a = e • (aᴴ * c) := by rw [h.r3, cancel]
  refine ⟨_, gramMatrix_mul_eq_one he hww ?_ ?_ ?_ ?_⟩
  · have e1 : aᴴ * c * (bᴴ * d) = aᴴ * (c * bᴴ) * d := by simp only [Matrix.mul_assoc]
    rw [e1, hcb]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_assoc]
    module
  · have e1 : aᴴ * c * (dᴴ * a) = aᴴ * (c * dᴴ) * a := by simp only [Matrix.mul_assoc]
    have e2 : aᴴ * (d * cᴴ) * a = aᴴ * d * (cᴴ * a) := by simp only [Matrix.mul_assoc]
    rw [e1, h.r7, Matrix.mul_smul, Matrix.smul_mul, e2, hca, Matrix.mul_smul, cancel]
  · have e1 : dᴴ * a * (bᴴ * d) = dᴴ * (a * bᴴ) * d := by simp only [Matrix.mul_assoc]
    have e2 : dᴴ * (b * aᴴ) * d = dᴴ * b * (aᴴ * d) := by simp only [Matrix.mul_assoc]
    rw [e1, h.r6, Matrix.mul_smul, Matrix.smul_mul, e2, h.r2, Matrix.smul_mul, cancel]
  · have e1 : bᴴ * d * (aᴴ * c) = bᴴ * (d * aᴴ) * c := by simp only [Matrix.mul_assoc]
    have e2 : bᴴ * (c * bᴴ) * c = bᴴ * c * (bᴴ * c) := by simp only [Matrix.mul_assoc]
    rw [e1, hda, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      e2, hbc]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.one_mul, smul_smul, smul_sub]
    match_scalars
    all_goals first
      | linear_combination he
      | linear_combination (-1 : S) * he
      | linear_combination e * he
      | linear_combination (-e) * he
      | linear_combination (2 * e) * he
      | linear_combination (-2 * e) * he

end Algebra

end Novikov.WallSurgery.Tori.EvenResidue
