module

public import Novikov.BottClutchTransport

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator
open Matrix

namespace Novikov.BottIndex

section Commute

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

omit [NormedAlgebra ℝ A] in
theorem diag_commute_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : A) (X : Matrix ι ι A) :
    Commute (diagonal fun _ => E) X ↔ ∀ i j, Commute E (X i j) := by
  constructor
  · intro h i j
    have hh := congrArg (fun Y : Matrix ι ι A => Y i j) h.eq
    change E*X i j = X i j*E
    simpa [Matrix.diagonal_mul,Matrix.mul_diagonal] using hh
  · intro h
    show (diagonal fun _ => E)*X=X*(diagonal fun _ => E)
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    exact (h i j).eq

omit [NormedAlgebra ℝ A] in
theorem finite_commute (E : A) (a : Laurent A) (h : ∀ k : ℤ, Commute E (coeff a k)) (n : ℕ) :
    Commute (diag n E) (finite n a) :=
  (diag_commute_iff _ _).mpr (fun _ _ => h _)

theorem column_commute (E a d : A) (ha : Commute E a) (hd : Commute E d) :
    Commute (diagonal fun _ : Fin 3 => E) (Column.proj a d) := by
  let r := 1-d*a
  have hr : Commute E r := (Commute.one_right E).sub_right (hd.mul_right ha)
  have hc (i : Fin 3) : Commute E (Column.col a d i) := by
    fin_cases i
    · exact hr
    · exact (ha.mul_right hr).smul_right _
    · exact ha.add_right ((ha.mul_right hr).smul_right _)
  have hd' (j : Fin 3) : Commute E (Column.row a d j) := by
    fin_cases j
    · exact hr
    · exact ((hr.mul_right hd).smul_right (1/2:ℝ)).neg_right
    · exact hd.add_right ((hr.mul_right hd).smul_right _)
  apply (diag_commute_iff _ _).mpr
  intro i j
  exact (hc i).mul_right (hd' j)

omit [NormedAlgebra ℝ A] in
theorem leftCompress_commute (m : ℕ) (E : A)
    (X : Matrix (Fin 3) (Fin 3) (Matrix (Fin (m+m)) (Fin (m+m)) A))
    (h : Commute (diagonal fun _ : Fin 3 => diag (m+m) E) X) :
    Commute (diagonal fun _ : Fin 3 => diag m E) (leftCompress m X) := by
  apply (diag_commute_iff _ _).mpr
  intro s t
  apply (diag_commute_iff _ _).mpr
  intro i j
  have hst := (diag_commute_iff _ _).mp h s t
  exact (diag_commute_iff _ _).mp hst (Fin.castAdd m i) (Fin.castAdd m j)

theorem compressedColumn_commute (m : ℕ) (E : A) (a b : Laurent A)
    (ha : ∀ k, Commute E (coeff a k)) (hb : ∀ k, Commute E (coeff b k)) :
    Commute (diagonal fun _ : Fin 3 => diag m E) (compressedColumn m a b) :=
  leftCompress_commute _ _ _ (column_commute _ _ _ (finite_commute E a ha _) (finite_commute E b hb _))

theorem correctedColumn_commute [CompleteSpace A] (m : ℕ) (E : A) (a b : Laurent A)
    (ha : ∀ k, Commute E (coeff a k)) (hb : ∀ k, Commute E (coeff b k)) :
    Commute (diagonal fun _ : Fin 3 => diag m E) (correctedColumn m a b) :=
  commute_idemFix (compressedColumn_commute m E a b ha hb)

end Commute

end Novikov.BottIndex
