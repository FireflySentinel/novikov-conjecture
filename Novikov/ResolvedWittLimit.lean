module

public import Novikov.ResolvedStageNaturality
public import Novikov.ReducedWittMonotoneLimit

@[expose] public section

noncomputable section

open Bost Bost.CrossedProduct
open scoped Classical Matrix.Norms.Operator

namespace Novikov

section NaturalEquiv

variable {P Q R T : Type*}
  [NonUnitalRing P] [StarRing P] [Module ℂ P] [IsScalarTower ℂ P P] [SMulCommClass ℂ P P] [StarModule ℂ P]
  [NonUnitalRing Q] [StarRing Q] [Module ℂ Q] [IsScalarTower ℂ Q Q] [SMulCommClass ℂ Q Q] [StarModule ℂ Q]
  [NonUnitalRing R] [StarRing R] [Module ℂ R] [IsScalarTower ℂ R R] [SMulCommClass ℂ R R] [StarModule ℂ R]
  [NonUnitalRing T] [StarRing T] [Module ℂ T] [IsScalarTower ℂ T T] [SMulCommClass ℂ T T] [StarModule ℂ T]

theorem reducedRationalWittEquiv_natural (e : P ≃⋆ₐ[ℂ] Q) (e' : R ≃⋆ₐ[ℂ] T)
    (f : P →⋆ₙₐ[ℂ] R) (g : Q →⋆ₙₐ[ℂ] T)
    (h : e'.toNonUnitalStarAlgHom.comp f = g.comp e.toNonUnitalStarAlgHom) :
    (reducedRationalWittEquiv e').toAddMonoidHom.comp (reducedRationalWittMap f) =
      (reducedRationalWittMap g).comp (reducedRationalWittEquiv e).toAddMonoidHom := by
  change (reducedRationalWittMap e'.toNonUnitalStarAlgHom).comp (reducedRationalWittMap f) =
    (reducedRationalWittMap g).comp (reducedRationalWittMap e.toNonUnitalStarAlgHom)
  rw [← reducedRationalWittMap_comp, ← reducedRationalWittMap_comp, h]

end NaturalEquiv

variable {G A S : Type*} [Group G] [NonUnitalCStarAlgebra A] [MulAction G S]
variable (H : Subgroup G) (β : IsometricAction ℂ H A) [β.PreservesStar]
variable {ι : Type*} [Fintype ι]

def resolvedWittStageTransition (x : ι → S) (K L : Finset (DiscreteCosets H)) (h : K ≤ L) :
    ReducedRationalWitt (matchingAlgebra β (reducedPoint H ∘ positionedCosets H x K)) →+
      ReducedRationalWitt (matchingAlgebra β (reducedPoint H ∘ positionedCosets H x L)) :=
  reducedRationalWittMap (resolvedStageTransition H β x h)

abbrev ResolvedWittLimit (x : ι → S) := AddCommGroup.DirectLimit
  (fun L : Finset (DiscreteCosets H) =>
    ReducedRationalWitt (matchingAlgebra β (reducedPoint H ∘ positionedCosets H x L)))
  (resolvedWittStageTransition H β x)

def resolvedStageWittEquiv (x : ι → S) (L : Finset (DiscreteCosets H)) :
    ReducedRationalWitt (matchingAlgebra β (reducedPoint H ∘ positionedCosets H x L)) ≃+
      ReducedRationalWitt (collapsedAlgebra H β x L) :=
  reducedRationalWittEquiv (resolvedStageEquiv H β x L)

theorem resolvedStageWittEquiv_natural (x : ι → S) (K L : Finset (DiscreteCosets H)) (h : K ≤ L) :
    (resolvedStageWittEquiv H β x L).toAddMonoidHom.comp (resolvedWittStageTransition H β x K L h) =
      (monotoneReducedWittTransition (collapsedAlgebra H β x) (fun _ _ h => collapsedAlgebra_mono H β x h) K L h).comp
        (resolvedStageWittEquiv H β x K).toAddMonoidHom :=
  reducedRationalWittEquiv_natural (resolvedStageEquiv H β x K) (resolvedStageEquiv H β x L)
    (resolvedStageTransition H β x h)
    (nonUnitalStageTransition (collapsedAlgebra H β x) (collapsedAlgebra_mono H β x h))
    (resolvedStageEquiv_natural H β x h)

set_option backward.isDefEq.respectTransparency false in
def collapsedWittLimitEquiv (x : ι → S) :
    MonotoneReducedWittLimit (collapsedAlgebra H β x) (fun _ _ h => collapsedAlgebra_mono H β x h) ≃+
      ReducedRationalWitt (matchingAlgebra (inducedAction H β) x) := by
  letI : ContinuousStar (matchingAlgebra (inducedAction H β) x) := by
    constructor
    apply continuous_induced_rng.mpr
    exact continuous_subtype_val.star
  letI : CompleteSpace (InducedAlgebra H (A := A)) := ZeroAtInftyContinuousMap.instCompleteSpace
  letI : CompleteSpace (CrossedProduct (inducedAction H β)) := Bost.CrossedProduct.instCompleteSpace
  letI : CompleteSpace (Matrix ι ι (CrossedProduct (inducedAction H β))) :=
    Matrix.instCompleteSpace ι ι (CrossedProduct (inducedAction H β))
  letI : CompleteSpace (matchingAlgebra (inducedAction H β) x) :=
    (isClosed_matchingAlgebra (inducedAction H β) x).isComplete.completeSpace_coe
  exact monotoneReducedWittLimitEquiv (collapsedAlgebra H β x)
    (fun _ _ h => collapsedAlgebra_mono H β x h) (collapsedAlgebra_dense H β x)
    (collapsedAlgebra_closed H β x)

def resolvedWittLimitEquiv (x : ι → S) : ResolvedWittLimit H β x ≃+
    ReducedRationalWitt (matchingAlgebra (inducedAction H β) x) :=
  (AddCommGroup.DirectLimit.congr (resolvedStageWittEquiv H β x) (resolvedStageWittEquiv_natural H β x)).trans
    (collapsedWittLimitEquiv H β x)

set_option backward.isDefEq.respectTransparency false in
theorem collapsedWittLimitEquiv_of (x : ι → S) (L : Finset (DiscreteCosets H))
    (a : ReducedRationalWitt (collapsedAlgebra H β x L)) :
    collapsedWittLimitEquiv H β x
      (AddCommGroup.DirectLimit.of _ (monotoneReducedWittTransition (collapsedAlgebra H β x)
        (fun _ _ h => collapsedAlgebra_mono H β x h)) L a) =
      reducedRationalWittMap (nonUnitalStageInclusion (collapsedAlgebra H β x) L) a := by
  let : ContinuousStar (matchingAlgebra (inducedAction H β) x) := by
    constructor
    apply continuous_induced_rng.mpr
    exact continuous_subtype_val.star
  let : CompleteSpace (InducedAlgebra H (A := A)) := ZeroAtInftyContinuousMap.instCompleteSpace
  let : CompleteSpace (CrossedProduct (inducedAction H β)) := Bost.CrossedProduct.instCompleteSpace
  let : CompleteSpace (Matrix ι ι (CrossedProduct (inducedAction H β))) :=
    Matrix.instCompleteSpace ι ι (CrossedProduct (inducedAction H β))
  let : CompleteSpace (matchingAlgebra (inducedAction H β) x) :=
    (isClosed_matchingAlgebra (inducedAction H β) x).isComplete.completeSpace_coe
  exact monotoneReducedWittLimitEquiv_of (collapsedAlgebra H β x)
    (fun _ _ h => collapsedAlgebra_mono H β x h) (collapsedAlgebra_dense H β x)
    (collapsedAlgebra_closed H β x) L a

theorem resolvedWittLimitEquiv_of (x : ι → S) (L : Finset (DiscreteCosets H))
    (a : ReducedRationalWitt (matchingAlgebra β (reducedPoint H ∘ positionedCosets H x L))) :
    resolvedWittLimitEquiv H β x (AddCommGroup.DirectLimit.of _ (resolvedWittStageTransition H β x) L a) =
      reducedRationalWittMap (resolvedCornerStageMap H β x L) a := by
  let e := AddCommGroup.DirectLimit.congr (resolvedStageWittEquiv H β x) (resolvedStageWittEquiv_natural H β x)
  let f := collapsedWittLimitEquiv H β x
  let b := resolvedStageWittEquiv H β x L a
  have h₁ : e (AddCommGroup.DirectLimit.of _ (resolvedWittStageTransition H β x) L a) =
      AddCommGroup.DirectLimit.of _ (monotoneReducedWittTransition (collapsedAlgebra H β x)
        (fun _ _ h => collapsedAlgebra_mono H β x h)) L b :=
    AddCommGroup.DirectLimit.congr_apply_of (resolvedStageWittEquiv H β x) (resolvedStageWittEquiv_natural H β x) a
  have h₂ : f (AddCommGroup.DirectLimit.of _ (monotoneReducedWittTransition (collapsedAlgebra H β x)
      (fun _ _ h => collapsedAlgebra_mono H β x h)) L b) =
      reducedRationalWittMap (nonUnitalStageInclusion (collapsedAlgebra H β x) L) b :=
    collapsedWittLimitEquiv_of H β x L b
  calc
    _ = f (e (AddCommGroup.DirectLimit.of _ (resolvedWittStageTransition H β x) L a)) := rfl
    _ = f (AddCommGroup.DirectLimit.of _ (monotoneReducedWittTransition (collapsedAlgebra H β x)
      (fun _ _ h => collapsedAlgebra_mono H β x h)) L b) := congrArg f h₁
    _ = reducedRationalWittMap (nonUnitalStageInclusion (collapsedAlgebra H β x) L) b := h₂
    _ = reducedRationalWittMap ((nonUnitalStageInclusion (collapsedAlgebra H β x) L).comp
      (resolvedStageEquiv H β x L).toNonUnitalStarAlgHom) a :=
      (DFunLike.congr_fun (reducedRationalWittMap_comp _ _) a).symm
    _ = _ := congrArg (fun m => reducedRationalWittMap m a) (resolvedStageEquiv_inclusion H β x L)

end Novikov
