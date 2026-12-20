module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Star.Module
public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Basic.Real.Star
public import Mathlib.Tactic.Abel

@[expose] public section

noncomputable section

namespace Novikov.Column

variable {R E F : Type*} [Ring R] [Algebra ℝ R] [AddCommGroup E] [AddCommGroup F]
  [Module R E] [Module R F] [Module ℝ E] [Module ℝ F] [IsScalarTower ℝ R E]
  [IsScalarTower ℝ R F]

local notation "½" => (1 / 2 : ℝ)

def r (a : E →ₗ[R] F) (d : F →ₗ[R] E) : Module.End R E := 1 - d.comp a

def s (a : E →ₗ[R] F) (d : F →ₗ[R] E) : Module.End R F := 1 - a.comp d

def thirdIn (R E F : Type*) [Ring R] [AddCommGroup E] [AddCommGroup F]
    [Module R E] [Module R F] : F →ₗ[R] E × F × F :=
  (LinearMap.inr R E (F × F)).comp (LinearMap.inr R F F)

def thirdOut (R E F : Type*) [Ring R] [AddCommGroup E] [AddCommGroup F]
    [Module R E] [Module R F] : E × F × F →ₗ[R] F :=
  (LinearMap.snd R F F).comp (LinearMap.snd R E (F × F))

def auxCol (a : E →ₗ[R] F) : E →ₗ[R] E × F × F :=
  LinearMap.id.prod ((½ • a).prod (½ • a))

def auxRow (d : F →ₗ[R] E) : E × F × F →ₗ[R] E :=
  (LinearMap.fst R E (F × F)) + ½ • d.comp
    (thirdOut R E F - (LinearMap.fst R F F).comp (LinearMap.snd R E (F × F)))

def W (a : E →ₗ[R] F) (d : F →ₗ[R] E) : E →ₗ[R] E × F × F :=
  (thirdIn R E F).comp a + (auxCol a).comp (r a d)

def Wdag (a : E →ₗ[R] F) (d : F →ₗ[R] E) : E × F × F →ₗ[R] E :=
  d.comp (thirdOut R E F) + (r a d).comp (auxRow d)

def blockL (F : Type*) [AddCommGroup F] [Module R F] (f : Module.End R E) :
    Module.End R (E × F) :=
  (LinearMap.inl R E F).comp (f.comp (LinearMap.fst R E F))

def blockR (E : Type*) [AddCommGroup E] [Module R E] (f : Module.End R F) :
    Module.End R (E × F) :=
  (LinearMap.inr R E F).comp (f.comp (LinearMap.snd R E F))

def defects (a : E →ₗ[R] F) (d : F →ₗ[R] E) : TwoSidedIdeal (Module.End R (E × F)) :=
  TwoSidedIdeal.span {blockL F (r a d), blockR E (s a d)}

def projDiff (a : E →ₗ[R] F) (d : F →ₗ[R] E) : Module.End R (E × F × F) :=
  (W a d).comp (Wdag a d) - (thirdIn R E F).comp (thirdOut R E F)

end Novikov.Column

namespace Novikov

open MulOpposite

structure NonsingularHermitian (R E : Type*) [Ring R] [Algebra ℝ R] [StarRing R]
    [AddCommGroup E] [Module ℝ E] [Module Rᵐᵒᵖ E] where
  form : E →ₗ[ℝ] E →ₗ[ℝ] R
  right_mul : ∀ x y c, form x (op c • y) = form x y * c
  symmetry : ∀ x y, star (form x y) = form y x
  nonsingular : ∀ φ : E →ₗ[Rᵐᵒᵖ] R, ∃! x : E, ∀ y, form x y = φ y

variable {R E F : Type*} [Ring R] [Algebra ℝ R] [StarRing R] [AddCommGroup E]
  [AddCommGroup F] [Module Rᵐᵒᵖ E] [Module Rᵐᵒᵖ F] [Module ℝ E] [Module ℝ F]
  [IsScalarTower ℝ Rᵐᵒᵖ E] [IsScalarTower ℝ Rᵐᵒᵖ F]

namespace Column

def orthogonal (B : NonsingularHermitian R E) (C : NonsingularHermitian R F)
    (z w : E × F × F) : R :=
  B.form z.1 w.1 - C.form z.2.1 w.2.1 + C.form z.2.2 w.2.2

end Column

end Novikov

namespace Novikov.Column

open Matrix

variable {A : Type*} [Ring A] [Algebra ℝ A]

local notation "½" => (1 / 2 : ℝ)

def col (a d : A) : Fin 3 → A :=
  let r := 1 - d * a
  ![r, ½ • (a * r), a + ½ • (a * r)]

def row (a d : A) : Fin 3 → A :=
  let r := 1 - d * a
  ![r, -(½ • (r * d)), d + ½ • (r * d)]

def proj (a d : A) : Matrix (Fin 3) (Fin 3) A := Matrix.vecMulVec (col a d) (row a d)

def third (A : Type*) [Ring A] : Matrix (Fin 3) (Fin 3) A :=
  Matrix.single 2 2 1

end Novikov.Column
