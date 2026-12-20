module

public import OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology
public import OAI.AlgebraicGeometry.CycleClass.Geometric.ContractibleModel

@[expose] public section

namespace OAI.AlgebraicGeometry.CycleClass.Geometric.Point.Cycles

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicTopology

theorem integralSingularChains_isZero_of_isEmpty (X : TopCat.{0}) [IsEmpty X] :
    IsZero (LocalHomology.Cycles.integralSingularChains X) := by
  have hs : IsZero (∐ fun _ : X ↦ ModuleCat.of ℤ ℤ) := by
    rw [IsZero.iff_id_eq_zero]
    apply Sigma.hom_ext
    intro x
    exact isEmptyElim x
  have hc : IsZero (ChainComplex.alternatingConst.obj (∐ fun _ : X ↦ ModuleCat.of ℤ ℤ)) := by
    rw [IsZero.iff_id_eq_zero]
    apply HomologicalComplex.hom_ext
    intro n
    exact hs.eq_zero_of_src _
  exact hc.of_iso
    (singularChainComplexFunctorIsoOfTotallyDisconnectedSpace
      (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) X)

theorem subspaceChainInclusion_empty (X : TopCat.{0}) :
    LocalHomology.Cycles.subspaceChainInclusion X ∅ = 0 :=
  (integralSingularChains_isZero_of_isEmpty (TopCat.of (∅ : Set X))).eq_zero_of_src _

def relativeEmptyChainsIso (X : TopCat.{0}) :
    LocalHomology.Cycles.relativeSingularChains X ∅ ≅ LocalHomology.Cycles.integralSingularChains X := by
  letI : IsIso (LocalHomology.Cycles.relativeChainProjection X ∅) :=
    cokernel.π_of_zero (subspaceChainInclusion_empty X)
  exact (asIso (LocalHomology.Cycles.relativeChainProjection X ∅)).symm

def relativeEmptyHomologyIso (X : TopCat.{0}) (n : ℕ) :
    LocalHomology.Cycles.relativeSingularHomology X ∅ n ≅ (LocalHomology.Cycles.integralSingularChains X).homology n :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n).mapIso
    (relativeEmptyChainsIso X)

end

end OAI.AlgebraicGeometry.CycleClass.Geometric.Point.Cycles
