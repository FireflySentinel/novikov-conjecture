module

public import Mathlib.Algebra.Star.Free
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

noncomputable section

namespace Novikov.Formal

inductive Letter
  | h
  | y
  | o
  deriving DecidableEq

abbrev Word := FreeAlgebra ℝ Letter

namespace Word

abbrev gen (l : Letter) : Word := FreeAlgebra.ι ℝ l

def parGen : Letter → Word
  | .h => -gen .h
  | .y => gen .y
  | .o => gen .o

def par : Word →ₐ[ℝ] Word := FreeAlgebra.lift ℝ parGen

def twistGen (v : Letter → Word) (l : Letter) : Matrix (Fin 2) (Fin 2) Word :=
  !![par (gen l), v l; 0, gen l]

def twist (v : Letter → Word) : Word →ₐ[ℝ] Matrix (Fin 2) (Fin 2) Word :=
  FreeAlgebra.lift ℝ (twistGen v)

def der (v : Letter → Word) : Word →ₗ[ℝ] Word where
  toFun a := twist v a 0 1
  map_add' a b := by simp
  map_smul' r a := by simp

def d₀Gen : Letter → Word
  | .h => gen .y
  | .y => gen .o * gen .h - gen .h * gen .o
  | .o => 0

def d₁Gen : Letter → Word
  | .h => -1
  | .y => 0
  | .o => 0

abbrev d₀ : Word →ₗ[ℝ] Word := der d₀Gen

abbrev d₁ : Word →ₗ[ℝ] Word := der d₁Gen

end Word

open PowerSeries Word

abbrev Ser := PowerSeries Word

namespace Ser

def D (a : Ser) : Ser := mk fun n => d₀ (coeff n a) + d₁ (coeff (n + 1) a)

def E : Ser →+* Ser := PowerSeries.map (par : Word →+* Word)

def hh : Ser := X * C (gen .h)

def oo : Ser := C (gen .o)

def rev (a : Ser) : Ser := mk fun n => star (coeff n a)

abbrev odd (a : Ser) : Prop := E a = -a

abbrev sa (a : Ser) : Prop := rev a = a

def ord (m : ℕ) (a : Ser) : Prop := ∀ n < m, coeff n a = 0

def cnt (l : Letter) (u : FreeMonoid Letter) : ℕ := u.toList.count l

def len (u : FreeMonoid Letter) : ℕ := cnt .h u + cnt .y u

def weight (u : FreeMonoid Letter) : ℕ := cnt .y u + 2 * cnt .o u

def grade (d : ℤ) (u : FreeMonoid Letter) : Prop := (weight u : ℤ) ≤ (len u : ℤ) + d

open scoped MonoidAlgebra in
def layer (a : Ser) (n : ℕ) : FreeMonoid Letter →₀ ℝ :=
  MonoidAlgebra.coeff (FreeAlgebra.equivMonoidAlgebraFreeMonoid (coeff n a))

def mass (f : FreeMonoid Letter →₀ ℝ) : ℝ := f.sum fun _ c => |c|

def SeriesBound (a : Ser) (d : ℤ) : Prop := ∀ n, mass (layer a n) ≤ (16:ℝ)^n ∧
  ∀ u ∈ (layer a n).support, len u = n ∧ grade d u

def flatWord : Word →ₐ[ℝ] Word := FreeAlgebra.lift ℝ fun l => match l with
  | .h => gen .h
  | _ => 0

def flatMap : Ser →+* Ser := PowerSeries.map (flatWord : Word →+* Word)

end Ser

end Novikov.Formal
