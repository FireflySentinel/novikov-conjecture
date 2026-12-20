module

public import Novikov.BottIndexPath
public import Novikov.FlatDiagonal

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator
open Matrix Bost

namespace Novikov.BottIndex

section MapMatrix

variable {A B : Type*} [NormedRing A] [NormedRing B]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem continuous_mapMatrix (f : A →+* B) (hf : Continuous f) :
    Continuous (f.mapMatrix : Matrix ι ι A → Matrix ι ι B) := by
  apply continuous_matrix
  intro i j
  exact hf.comp (continuous_apply j |>.comp (continuous_apply i))

end MapMatrix

section MapColumn

variable {A B : Type*} [NormedRing A] [NormedRing B] [NormedAlgebra ℝ A] [NormedAlgebra ℝ B]
variable (f : A →+* B) (hlin : ∀ (r : ℝ) (x : A), f (r • x)=r • f x)

omit [NormedAlgebra ℝ A] [NormedAlgebra ℝ B] in
theorem finite_map (hf : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C*‖x‖) [CompleteSpace A] [CompleteSpace B]
    (n : ℕ) (a : Laurent A) : finite n (Ell1.map (Multiplicative ℤ) f hf a)=f.mapMatrix (finite n a) := rfl

include hlin in
theorem column_proj_map (a b : A) : f.mapMatrix (Column.proj a b)=Column.proj (f a) (f b) := by
  have hc (i : Fin 3) : f (Column.col a b i)=Column.col (f a) (f b) i := by
    fin_cases i <;> simp [Column.col,hlin]
  have hr (i : Fin 3) : f (Column.row a b i)=Column.row (f a) (f b) i := by
    fin_cases i <;> simp [Column.row,hlin]
  ext i j : 1
  change f (Column.col a b i*Column.row a b j)=_
  rw [map_mul,hc,hr]
  rfl

include hlin in
theorem compressedColumn_map [CompleteSpace A] [CompleteSpace B]
    (hf : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C*‖x‖) (m : ℕ) (a b : Laurent A) :
    f.mapMatrix.mapMatrix (compressedColumn m a b)=
      compressedColumn m (Ell1.map (Multiplicative ℤ) f hf a) (Ell1.map (Multiplicative ℤ) f hf b) := by
  have hlin' (r : ℝ) (x : Matrix (Fin (m+m)) (Fin (m+m)) A) :
      f.mapMatrix (r • x)=r • f.mapMatrix x := by
    ext i j : 1
    exact hlin _ _
  unfold compressedColumn
  rw [finite_map f hf,finite_map f hf]
  exact congrArg (leftCompress m) (column_proj_map f.mapMatrix hlin' (finite (m+m) a) (finite (m+m) b))

include hlin in
theorem correctedColumn_map [CompleteSpace A] [CompleteSpace B]
    (hf : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C*‖x‖) (hcont : Continuous f)
    (m : ℕ) (a b : Laurent A)
    (hdef : 4*‖compressedColumn m a b-compressedColumn m a b*compressedColumn m a b‖<1) :
    f.mapMatrix.mapMatrix (correctedColumn m a b)=
      correctedColumn m (Ell1.map (Multiplicative ℤ) f hf a) (Ell1.map (Multiplicative ℤ) f hf b) := by
  unfold correctedColumn
  rw [Sampling.idemFix_map _ (continuous_mapMatrix _ (continuous_mapMatrix _ hcont)) _
    (summable_norm_tc hdef).of_norm,compressedColumn_map f hlin hf]

end MapColumn

end Novikov.BottIndex
