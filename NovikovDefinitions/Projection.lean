module

public import Mathlib.Algebra.Star.Module
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Star
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Novikov

open Matrix

variable {A : Type*} [Ring A] [Algebra ℝ A] [StarRing A] [StarModule ℝ A]

local notation "½" => (1 / 2 : ℝ)

noncomputable def projectionEven (g : A) : A := ½ • (1 + g)
noncomputable def projectionOdd (g : A) : A := ½ • (1 - g)

noncomputable def projectionB (p g : A) : A := g*(p+p-1)
noncomputable def projectionS (q g : A) : A :=
  (1+projectionEven g*q)*(1-projectionOdd g*q)*(1+projectionEven g*q)
noncomputable def projectionSinv (q g : A) : A :=
  (1-projectionEven g*q)*(1+projectionOdd g*q)*(1-projectionEven g*q)
noncomputable def projectionSzero (p q g : A) : A := 1-p+g*q
noncomputable def projectionC (q g : A) : A := star (projectionS q g)*(-g)*projectionS q g
noncomputable def projectionCinv (q g : A) : A :=
  projectionSinv q g*(-g)*star (projectionSinv q g)

def projectionForm : Matrix (Fin 4) (Fin 4) A :=
  !![0,1,0,0;1,0,0,0;0,0,1,0;0,0,0,-1]

def projectionZero : Matrix (Fin 4) (Fin 4) A :=
  !![0,0,0,0;0,0,0,0;0,0,0,0;0,0,0,1]

noncomputable def projectionHalfRoot : ℝ := (Real.sqrt 2)⁻¹

noncomputable def projectionR (B a : A) : A := 1+B*star a*a
noncomputable def projectionT (B a : A) : A := 1+a*B*star a

noncomputable def projectionColumn (B a : A) : Matrix (Fin 4) (Fin 1) A :=
  let r := projectionR B a
  !![projectionHalfRoot • r;
      projectionHalfRoot • (B*r);
      ½ • (a*r);
      a*(1+½ • r)]

noncomputable def projectionRow (B a : A) : Matrix (Fin 1) (Fin 4) A :=
  (!![B] : Matrix (Fin 1) (Fin 1) A) *
    (projectionColumn B a)ᴴ * projectionForm

noncomputable def projectionFromA (B a : A) : Matrix (Fin 4) (Fin 4) A :=
  projectionColumn B a * projectionRow B a

def isProjection (E : Matrix (Fin 4) (Fin 4) A) : Prop :=
  E*E=E ∧ Eᴴ*projectionForm = projectionForm*E

def projectionCongruent (J : Ideal A) (E : Matrix (Fin 4) (Fin 4) A) : Prop :=
  ∀ i j, (E-(projectionZero : Matrix (Fin 4) (Fin 4) A)) i j ∈ J

def projectionIdeal (Ix Iy : Ideal A) : Ideal A := Ix*Iy ⊔ Iy*Ix

noncomputable def projectionApart (p q g zx zy : A) : A :=
  g*zx + star ((1+projectionEven g*q)*zy)*g*projectionS q g
    + star (projectionSzero p q g)*g*((1+projectionEven g*q)*zx)

noncomputable def projectionX (p q g zx zy : A) : A :=
  ½ • (projectionApart p q g zx zy + star (projectionApart p q g zy zx))

noncomputable def projectionA (q g u X : A) : A :=
  u*projectionS q g*(1+projectionCinv q g*X)

noncomputable def projectionConstruct (p q g u zx zy : A) : Matrix (Fin 4) (Fin 4) A :=
  projectionFromA (projectionB p g) (projectionA q g u (projectionX p q g zx zy))

noncomputable def projectionFlat (R : A) : Matrix (Fin 4) (Fin 4) A :=
  !![½ • R, ½ • R, 0, 0; ½ • R, ½ • R, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1-R]

def ProjectionPolynomial (f : ℝ → A) : Prop :=
  ∃ p : Polynomial A, ∀ t, p.eval (algebraMap ℝ A t)=f t

noncomputable def projectionPath (p q g u zx zy R : A) (t : ℝ) :
    Matrix (Fin 4) (Fin 4) A :=
  projectionFromA (projectionB p g)
    (projectionA q g u ((1-t) • projectionX p q g zx zy + t • R))

end Novikov
