module

public import NovikovDefinitions.Column
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

namespace Novikov.Column

open Matrix

variable {A : Type*} [Ring A] [Algebra ℝ A]

local notation "½" => (1 / 2 : ℝ)

theorem inner (a d : A) : row a d ⬝ᵥ col a d = 1 := by
  simp only [row, col, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, sub_eq_add_neg, add_mul, mul_add, mul_assoc,
    one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, mul_neg,
    neg_mul, neg_neg, smul_neg]
  module

theorem proj_mul_self (a d : A) : proj a d * proj a d = proj a d := by
  rw [proj, vecMulVec_mul_vecMulVec, inner]
  simp

end Novikov.Column
