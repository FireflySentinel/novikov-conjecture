module

public import Novikov.CrossAWChainHomotopy
public import Novikov.AWCrossChainHomotopy
public import Novikov.ChainHomotopySuccessors
public import Novikov.ChainClassNaturality

@[expose] public section

noncomputable section

open CategoryTheory Opposite HomologicalComplex
open scoped Classical Simplicial

namespace Novikov

universe u

def tensorTotalComplex (S T : SSet.{u}) : ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of ℚ (tensorTotal S T n))
    (fun n => ModuleCat.ofHom (tensorTotalBoundary S T n)) (by
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      exact tensorTotalBoundary_sq_zero S T n)

@[simp] lemma tensorTotalComplex_d (S T : SSet.{u}) (n : ℕ) : (tensorTotalComplex S T).d (n+1) n = ModuleCat.ofHom (tensorTotalBoundary S T n) := by simp [tensorTotalComplex]

def tensorTotalComplexMap {S T S' T' : SSet.{u}} (f : S ⟶ S') (g : T ⟶ T') : tensorTotalComplex S T ⟶ tensorTotalComplex S' T' :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (tensorTotalMap f g n)) (by
    intro n
    rw [tensorTotalComplex_d,tensorTotalComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact fun z => (tensorTotalMap_boundary f g n z).symm)

def eilenbergZilberAW (S T : SSet.{u}) : freeSimplicialComplex (simplicialProduct S T) ⟶ tensorTotalComplex S T :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (tensorAlexanderWhitney S T n)) (by
    intro n
    rw [freeSimplicialComplex_d,tensorTotalComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact tensorAlexanderWhitney_boundary S T n)

def eilenbergZilberCross (S T : SSet.{u}) : tensorTotalComplex S T ⟶ freeSimplicialComplex (simplicialProduct S T) :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (simplicialCrossProduct S T n)) (by
    intro n
    rw [tensorTotalComplex_d,freeSimplicialComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact simplicialCrossProduct_boundary n S T)

set_option backward.isDefEq.respectTransparency false in
def eilenbergZilberHomotopyEquiv (S T : SSet.{u}) : HomotopyEquiv (freeSimplicialComplex (simplicialProduct S T)) (tensorTotalComplex S T) where
  hom := eilenbergZilberAW S T
  inv := eilenbergZilberCross S T
  homotopyHomInvId := chainHomotopyFromSuccessors _ _ (fun n => ModuleCat.ofHom (crossAWHomotopy S T n)) (by
    intro x
    rw [freeSimplicialComplex_d]
    change freeSimplicialBoundary (simplicialProduct S T) 0 (crossAWHomotopy S T 0 x) = crossAWDifference S T 0 x
    rw [crossAWHomotopy_zero,map_zero,crossAWDifference_zero]) (by
    intro n x
    rw [freeSimplicialComplex_d,freeSimplicialComplex_d]
    change freeSimplicialBoundary (simplicialProduct S T) (n+1) (crossAWHomotopy S T (n+1) x) +
      crossAWHomotopy S T n (freeSimplicialBoundary (simplicialProduct S T) n x) = crossAWDifference S T (n+1) x
    exact crossAWHomotopy_boundary n S T x)
  homotopyInvHomId := chainHomotopyFromSuccessors _ _ (fun n => ModuleCat.ofHom (awCrossHomotopy S T n)) (by
    intro x
    rw [tensorTotalComplex_d]
    change tensorTotalBoundary S T 0 (awCrossHomotopy S T 0 x) = awCrossDifference S T 0 x
    rw [awCrossHomotopy_zero,map_zero,awCrossDifference_zero]) (by
    intro n x
    rw [tensorTotalComplex_d,tensorTotalComplex_d]
    change tensorTotalBoundary S T (n+1) (awCrossHomotopy S T (n+1) x) + awCrossHomotopy S T n (tensorTotalBoundary S T n x) = awCrossDifference S T (n+1) x
    exact awCrossHomotopy_boundary n S T x)

def eilenbergZilberHomologyEquiv (S T : SSet.{u}) (n : ℕ) :
    (freeSimplicialComplex (simplicialProduct S T)).homology n ≅ (tensorTotalComplex S T).homology n :=
  (eilenbergZilberHomotopyEquiv S T).toHomologyIso n

lemma eilenbergZilberAW_natural {S T S' T' : SSet.{u}} (f : S ⟶ S') (g : T ⟶ T') :
    eilenbergZilberAW S T ≫ tensorTotalComplexMap f g = freeSimplicialComplexMap (simplicialProductMap f g) ≫ eilenbergZilberAW S' T' := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact tensorAlexanderWhitney_natural f g n

lemma eilenbergZilberCross_natural {S T S' T' : SSet.{u}} (f : S ⟶ S') (g : T ⟶ T') :
    eilenbergZilberCross S T ≫ freeSimplicialComplexMap (simplicialProductMap f g) = tensorTotalComplexMap f g ≫ eilenbergZilberCross S' T' := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact simplicialCrossProduct_natural f g n

end Novikov
