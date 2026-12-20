module

public import OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section

namespace OAI.AlgebraicGeometry.CycleClass.Geometric.ContractibleModel.Cycles

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicTopology

variable {R : Type} [Ring R]

def singularChainsHomotopyEquiv (M : ModuleCat.{0} R)
    {X Y : TopCat.{0}} (e : ContinuousMap.HomotopyEquiv X Y) :
    _root_.HomotopyEquiv
      (((singularChainComplexFunctor (ModuleCat.{0} R)).obj M).obj X)
      (((singularChainComplexFunctor (ModuleCat.{0} R)).obj M).obj Y) where
  hom := ((singularChainComplexFunctor (ModuleCat.{0} R)).obj M).map
    (TopCat.ofHom e.toFun)
  inv := ((singularChainComplexFunctor (ModuleCat.{0} R)).obj M).map
    (TopCat.ofHom e.invFun)
  homotopyHomInvId := by
    have H : TopCat.Homotopy
        (TopCat.ofHom e.toFun ≫ TopCat.ofHom e.invFun) (𝟙 X) := e.left_inv.some
    simpa only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] using
      H.singularChainComplexFunctorObjMap M
  homotopyInvHomId := by
    have H : TopCat.Homotopy
        (TopCat.ofHom e.invFun ≫ TopCat.ofHom e.toFun) (𝟙 Y) := e.right_inv.some
    simpa only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] using
      H.singularChainComplexFunctorObjMap M

def singularHomologyIsoOfHomotopyEquiv (M : ModuleCat.{0} R)
    {X Y : TopCat.{0}} (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{0} R) n).obj M).obj X ≅
      ((singularHomologyFunctor (ModuleCat.{0} R) n).obj M).obj Y :=
  (singularChainsHomotopyEquiv M e).toHomologyIso n

theorem isZero_singularHomology_of_contractible (M : ModuleCat.{0} R)
    (X : TopCat.{0}) [ContractibleSpace X] (n : ℕ) (hn : n ≠ 0) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} R) n).obj M).obj X) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  exact (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat.{0} R) n M (TopCat.of Unit) hn).of_iso
      (singularHomologyIsoOfHomotopyEquiv M (Y := TopCat.of Unit) e n)

theorem isZero_integralSingularHomology_of_contractible
    (X : TopCat.{0}) [ContractibleSpace X] (n : ℕ) (hn : n ≠ 0) :
    IsZero ((LocalHomology.Cycles.integralSingularChains X).homology n) :=
  isZero_singularHomology_of_contractible (ModuleCat.of ℤ ℤ) X n hn

theorem integralSingularChains_exactAt_of_contractible
    (X : TopCat.{0}) [ContractibleSpace X] (n : ℕ) (hn : n ≠ 0) :
    (LocalHomology.Cycles.integralSingularChains X).ExactAt n := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact isZero_integralSingularHomology_of_contractible X n hn

def integralSingularH0Iso (X : TopCat.{0}) [PathConnectedSpace X] :
    (LocalHomology.Cycles.integralSingularChains X).homology 0 ≅ ModuleCat.of ℤ ℤ := by
  let e := asIso (X.singularHomology₀ε (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ))
  exact e

end

end OAI.AlgebraicGeometry.CycleClass.Geometric.ContractibleModel.Cycles
