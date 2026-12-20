module

public import NovikovDefinitions.CoefficientLift
public import Novikov.CrossedProduct.Basic
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section

noncomputable section
open scoped Matrix.Norms.Operator

namespace Bost.CrossedProduct

variable {𝕜 G A : Type*} [NormedField 𝕜] [Group G]
variable [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (α : IsometricAction 𝕜 G A)

omit [CompleteSpace A] in
@[simp] theorem matrixAction_apply (g : G) (a : Matrix ι ι A) (i j : ι) :
    matrixAction α ι g a i j = α g (a i j) := rfl

omit [CompleteSpace A] in
@[simp] theorem matrixEntries_apply (a : CrossedProduct (matrixAction α ι)) (i j : ι) (g : G) :
    matrixEntries α a i j g = a g i j := rfl

omit [CompleteSpace A] in
@[simp] theorem matrixCoefficients_apply (a : Matrix ι ι (CrossedProduct α)) (g : G) (i j : ι) :
    matrixCoefficients α a g i j = a i j g := rfl

theorem matrixEntries_mul (a b : CrossedProduct (matrixAction α ι)) :
    matrixEntries α (a * b) = matrixEntries α a * matrixEntries α b :=
  (matrixCrossedRingEquiv α).map_mul a b

end Bost.CrossedProduct
