module

public import Novikov.ResolvedWittLimit

@[expose] public section

noncomputable section

open Bost Bost.CrossedProduct
open scoped Classical Matrix.Norms.Operator

namespace Novikov

variable {G A S : Type*} [Group G] [NonUnitalCStarAlgebra A] [MulAction G S]
variable (H : Subgroup G) (β : IsometricAction ℂ H A) [β.PreservesStar]
variable {ι : Type*} [Fintype ι]

theorem finiteTransportRationalWittLift (x : ι → S)
    (a : ReducedRationalWitt (matchingAlgebra (inducedAction H β) x)) :
    ∃ (L : Finset (DiscreteCosets H))
      (b : ReducedRationalWitt (matchingAlgebra β (reducedPoint H ∘ positionedCosets H x L))),
        reducedRationalWittMap (resolvedCornerStageMap H β x L) b = a := by
  let e := resolvedWittLimitEquiv H β x
  let v : ResolvedWittLimit H β x := e.symm a
  let P (z : ResolvedWittLimit H β x) : Prop :=
    ∃ (L : Finset (DiscreteCosets H))
      (b : ReducedRationalWitt (matchingAlgebra β (reducedPoint H ∘ positionedCosets H x L))),
        reducedRationalWittMap (resolvedCornerStageMap H β x L) b = e z
  have hv : P v := by
    refine AddCommGroup.DirectLimit.induction_on (C := P) (f := resolvedWittStageTransition H β x) v ?_
    intro L b
    exact ⟨L,b,(resolvedWittLimitEquiv_of H β x L b).symm⟩
  have he : e v = a := e.apply_symm_apply a
  obtain ⟨L,b,hb⟩ := hv
  exact ⟨L,b,hb.trans he⟩

end Novikov
