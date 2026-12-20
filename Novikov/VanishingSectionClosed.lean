module

public import Novikov.VanishingSections

@[expose] public section

noncomputable section

open Bost WithLp
open scoped Classical

namespace Novikov.Cut

variable {G A X Y ι : Type*} [Group G] [MulAction G X] [TopologicalSpace Y] [Fintype ι] [DecidableEq ι]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [CompleteSpace A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] [CStarRing A] [StarModule ℂ A]
  (α : IsometricAction ℂ G A) [α.PreservesStar]

omit [DecidableEq ι] [StarModule ℂ A] in
theorem matchingSectionIdeal_closed (x : Y→ι→X) (Z : Set Y) :
    IsClosed (matchingSectionIdeal α x Z : Set C(Y,Matrix ι ι (CrossedProduct α))) := by
  change IsClosed {a : C(Y,Matrix ι ι (CrossedProduct α)) |
    (∀ y, CrossedProduct.Matches α (x y) (a y)) ∧ ∀ y ∈ Z, a y=0}
  simp only [Set.ofPred_and,Set.ofPred_forall]
  apply IsClosed.inter
  · refine isClosed_iInter fun y => ?_
    exact (CrossedProduct.isClosed_matchingAlgebra α (x y)).preimage (continuous_eval_const y)
  · exact isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_eq (continuous_eval_const y) continuous_const

theorem matchingSectionAlgebra_closed (x : Y→ι→X) (Z : Set Y) :
    IsClosed (matchingSectionAlgebra α x Z : Set C(Y,Matrix ι ι (CutAlgebra α))) := by
  change IsClosed {a : C(Y,Matrix ι ι (CutAlgebra α)) |
    (∀ y, MatrixSupported (labelSupport x y) (a y)) ∧ IsScalarOn α Z a}
  simp only [Set.ofPred_and,Set.ofPred_forall,MatrixSupported,IsScalarOn]
  apply IsClosed.inter
  · refine isClosed_iInter fun y => isClosed_iInter fun i => isClosed_iInter fun j => ?_
    change IsClosed ((fun a : C(Y,Matrix ι ι (CutAlgebra α)) => a y i j) ⁻¹'
      {b : CutAlgebra α | EntrySupported (labelSupport x y i j) b})
    exact (entry_isClosed (α := α) (labelSupport x y i j)).preimage
      ((continuous_apply_apply i j).comp (continuous_eval_const y))
  · exact isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (continuous_banachUnitizationSnd.comp ((continuous_apply_apply i j).comp (continuous_eval_const y)))
        continuous_const

theorem scalarMatchingAlgebra_closed (x : Y→ι→X) :
    IsClosed (scalarMatchingAlgebra x : Set C(Y,Matrix ι ι ℂ)) := by
  change IsClosed {a : C(Y,Matrix ι ι ℂ) | ∀ y, ScalarMatches x y (a y)}
  simp only [Set.ofPred_forall,ScalarMatches]
  exact isClosed_iInter fun y => isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply_apply i j).comp (continuous_eval_const y)) continuous_const

end Novikov.Cut
