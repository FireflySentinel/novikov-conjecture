module

public import NovikovDefinitions.Projection

@[expose] public section

noncomputable section

namespace Novikov

open scoped Matrix

variable {A B : Type*} [Ring A] [Ring B] [StarRing A] [StarRing B] [Algebra ℝ A] [Algebra ℝ B]
    (f : A →+* B) (fs : ∀ x, f (star x) = star (f x))
    (fr : ∀ (r : ℝ) (x : A), f (r • x) = r • f x)

include fs fr

theorem projectionColumn_map (b a : A) (i : Fin 4) (j : Fin 1) :
    f (projectionColumn b a i j) = projectionColumn (f b) (f a) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [projectionColumn,projectionR,fs,fr]

theorem projectionRow_map (b a : A) (i : Fin 1) (j : Fin 4) :
    f (projectionRow b a i j) = projectionRow (f b) (f a) i j := by
  have hf (k l : Fin 4) : f ((projectionForm : Matrix (Fin 4) (Fin 4) A) k l) =
      (projectionForm : Matrix (Fin 4) (Fin 4) B) k l := by
    fin_cases k <;> fin_cases l <;> simp [projectionForm]
  fin_cases i
  simp only [projectionRow,Matrix.mul_apply, Fintype.sum_unique, Matrix.conjTranspose_apply,
    map_sum,map_mul,fs,projectionColumn_map f fs fr,hf]
  rfl

theorem projectionFromA_map (b a : A) (i j : Fin 4) :
    f (projectionFromA b a i j) = projectionFromA (f b) (f a) i j := by
  simp only [projectionFromA,Matrix.mul_apply,map_sum,map_mul,
    projectionColumn_map f fs fr,projectionRow_map f fs fr]

theorem projectionPath_map (p q g u zx zy r : A) (t : ℝ) (i j : Fin 4) :
    f (projectionPath p q g u zx zy r t i j) =
      projectionPath (f p) (f q) (f g) (f u) (f zx) (f zy) (f r) t i j := by
  simp only [projectionPath,projectionFromA_map f fs fr,projectionB,projectionA,
    projectionX,projectionApart,projectionSzero,projectionCinv,projectionSinv,projectionS,
    projectionEven,projectionOdd,fs,fr,map_add,map_neg,map_one,map_sub,map_mul]

omit fs fr [StarRing A] [StarRing B] [Algebra ℝ A] [Algebra ℝ B] in
theorem projectionZero_map (i j : Fin 4) :
    f ((projectionZero : Matrix (Fin 4) (Fin 4) A) i j) =
      (projectionZero : Matrix (Fin 4) (Fin 4) B) i j := by
  fin_cases i <;> fin_cases j <;> simp [projectionZero]

end Novikov
