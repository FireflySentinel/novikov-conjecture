module

public import Novikov.BaseTransportCorner
public import Novikov.DirectedBase
public import Novikov.ResolvedWittSystem
public import Novikov.FiniteResolvedWitt

@[expose] public section

noncomputable section

open Bost Bost.CrossedProduct
open scoped Classical Matrix.Norms.Operator

namespace Novikov



variable {G A S : Type*} [Group G] [NonUnitalCStarAlgebra A] [MulAction G S] [Fintype S]
variable (H : Subgroup G) (β : IsometricAction ℂ H A) [β.PreservesStar]

theorem inductionCornerWitt_bijective_ofStages
    (hstage : ∀ (L : Finset (DiscreteCosets H)) (h : coset H 1 ∈ L),
      Function.Bijective (reducedRationalWittMap (baseResolvedStageMapOfMem H β (id : S → S) L h))) :
    Function.Bijective (reducedRationalWittMap (baseTransportMatrixMap H β (id : S → S))) := by
  let x : S → S := id
  let L₀ : Finset (DiscreteCosets H) := {coset H 1}
  let hbase (L : Finset (DiscreteCosets H)) (h : L₀ ≤ L) : coset H 1 ∈ L := h (Finset.mem_singleton_self _)
  let g (L : Finset (DiscreteCosets H)) (h : L₀ ≤ L) := reducedRationalWittMap (baseResolvedStageMapOfMem H β x L (hbase L h))
  have hg L h : Function.Bijective (g L h) := hstage L (hbase L h)
  have htrans L h : (resolvedWittStageTransition H β x L₀ L h).comp (g L₀ le_rfl) = g L h := by
    change (reducedRationalWittMap (resolvedStageTransition H β x h)).comp
      (reducedRationalWittMap (baseResolvedStageMap H β x)) =
      reducedRationalWittMap (baseResolvedStageMapOfMem H β x L (hbase L h))
    exact reducedWittMap_comp_eq (baseResolvedStageMap H β x) (resolvedStageTransition H β x h)
      (baseResolvedStageMapOfMem H β x L (hbase L h))
      (baseResolvedStageMapOfMem_transition H β x L (hbase L h))
  have hf L h a : resolvedWittLimitEquiv H β x
      (AddCommGroup.DirectLimit.of _ (resolvedWittStageTransition H β x) L (g L h a)) =
        reducedRationalWittMap (baseTransportMatrixMap H β x) a := by
    calc
      _ = reducedRationalWittMap (resolvedCornerStageMap H β x L) (g L h a) :=
        resolvedWittLimitEquiv_of H β x L (g L h a)
      _ = _ := reducedWittMap_comp_apply_eq (baseResolvedStageMapOfMem H β x L (hbase L h))
        (resolvedCornerStageMap H β x L) (baseTransportMatrixMap H β x) (baseResolvedStageMapOfMem_eq H β x L (hbase L h)) a
  exact directedBase_bijective (fun L : Finset (DiscreteCosets H) =>
    ReducedRationalWitt (matchingAlgebra β (reducedPoint H ∘ positionedCosets H x L)))
    (resolvedWittStageTransition H β x) L₀ g hg htrans
    (resolvedWittLimitEquiv H β x) (reducedRationalWittMap (baseTransportMatrixMap H β x)) hf




end Novikov
