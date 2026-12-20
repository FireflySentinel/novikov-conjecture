module

public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products

@[expose] public section

namespace OAI.AlgebraicTopology.Cohomology.Singular.Basic

noncomputable section

open _root_.CategoryTheory Opposite
open scoped Simplicial

variable {R : Type} [Ring R]

abbrev oppositeSimplicialChains (K : SSet.{0}) (M : ModuleCat.{0} R) :
    ChainComplex (ModuleCat.{0} R)ᵒᵖ ℕ :=
  K.chainComplex (op M)

abbrev simplicialCochains (K : SSet.{0}) (M : ModuleCat.{0} R) :
    CochainComplex (ModuleCat.{0} R) ℕ :=
  (oppositeSimplicialChains K M).unop

abbrev singularSimplices (X : TopCat.{0}) (n : ℕ) : Type :=
  (TopCat.toSSet.obj X) _⦋n⦌

abbrev singularCochains (M : ModuleCat.{0} R) (X : TopCat.{0}) :
    CochainComplex (ModuleCat.{0} R) ℕ :=
  simplicialCochains (TopCat.toSSet.obj X) M

abbrev singularCohomology (M : ModuleCat.{0} R) (X : TopCat.{0}) (n : ℕ) :
    ModuleCat.{0} R :=
  (singularCochains M X).homology n

def singularCohomologyOppositeIso (M : ModuleCat.{0} R) (X : TopCat.{0}) (n : ℕ) :
    singularCohomology M X n ≅
      unop (((TopCat.toSSet.obj X).chainComplex (op M)).homology n) :=
  ((TopCat.toSSet.obj X).chainComplex (op M)).homologyUnop n

end

end OAI.AlgebraicTopology.Cohomology.Singular.Basic
