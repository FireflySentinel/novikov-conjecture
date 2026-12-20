module

public import Novikov.TensorKunneth
public import Novikov.TensorSimplicialComparison

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex TensorProduct
open scoped Classical Simplicial TensorProduct

namespace Novikov

universe u

variable (S T : SSet.{u})

abbrev simplicialHomologyTensorTotal (n : ℕ) := ∀ p q : ℕ, PLift (p+q=n) →
  ((freeSimplicialComplex S).homology p) ⊗[ℚ] ((freeSimplicialComplex T).homology q)

def simplicialKunnethEquiv (n : ℕ) : (freeSimplicialComplex (simplicialProduct S T)).homology n ≃ₗ[ℚ] simplicialHomologyTensorTotal S T n :=
  (eilenbergZilberHomologyEquiv S T n).toLinearEquiv.trans
    (((homologyFunctor (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) n).mapIso (tensorSimplicialComparison S T).symm).toLinearEquiv.trans
      (tensorKunnethEquiv (freeSimplicialComplex S) (freeSimplicialComplex T) n))

def simplicialCrossCycle (n : ℕ) (z : LinearMap.ker (chainDegreeShortComplex (tensorTotalComplex S T) n).g.hom) :
    LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex (simplicialProduct S T)) n).g.hom :=
  shortComplexCycleMap ((shortComplexFunctor' _ _ (n+1) n (n-1)).map (eilenbergZilberCross S T)) z

set_option backward.isDefEq.respectTransparency false in
theorem simplicialKunnethEquiv_crossClass (n : ℕ) (z : LinearMap.ker (chainDegreeShortComplex (tensorTotalComplex S T) n).g.hom) :
    simplicialKunnethEquiv S T n (chainClass (freeSimplicialComplex (simplicialProduct S T)) n (simplicialCrossCycle S T n z)) =
      tensorComplexTotalMap (chainProjectionToHomology (freeSimplicialComplex S)) (chainProjectionToHomology (freeSimplicialComplex T)) n
        ((tensorSimplicialTotalEquiv S T n).symm z.1) := by
  let C := freeSimplicialComplex S
  let D := freeSimplicialComplex T
  let P := freeSimplicialComplex (simplicialProduct S T)
  let W := tensorTotalComplex S T
  let E := eilenbergZilberHomotopyEquiv S T
  let F := tensorSimplicialComparison S T
  change tensorKunnethEquiv C D n (HomologicalComplex.homologyMap F.inv n (HomologicalComplex.homologyMap E.hom n (chainClass P n (simplicialCrossCycle S T n z)))) = _
  rw [simplicialCrossCycle,←chainClass_natural]
  change tensorKunnethEquiv C D n (HomologicalComplex.homologyMap F.inv n (HomologicalComplex.homologyMap E.hom n (HomologicalComplex.homologyMap E.inv n (chainClass W n z)))) = _
  rw [←CategoryTheory.comp_apply (HomologicalComplex.homologyMap E.inv n),←HomologicalComplex.homologyMap_comp,E.homotopyInvHomId.homologyMap_eq,HomologicalComplex.homologyMap_id,CategoryTheory.id_apply,chainClass_natural,tensorKunnethEquiv_on_class]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem simplicialKunnethEquiv_pureClass (p q n : ℕ) (h : p+q=n)
    (a : LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex S) p).g.hom)
    (b : LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex T) q).g.hom) :
    let z : LinearMap.ker (chainDegreeShortComplex (tensorTotalComplex S T) n).g.hom := ⟨tensorTotalInsert S T p q n h (tensorPureChain S T p q a.1 b.1),tensorPureCycle_closed a.1 b.1 a.2 b.2 n h⟩
    simplicialKunnethEquiv S T n (chainClass (freeSimplicialComplex (simplicialProduct S T)) n (simplicialCrossCycle S T n z)) p q ⟨h⟩ =
      chainClass (freeSimplicialComplex S) p a ⊗ₜ[ℚ] chainClass (freeSimplicialComplex T) q b := by
  dsimp only
  rw [simplicialKunnethEquiv_crossClass]
  change tensorComplexDegreeMap (chainProjectionToHomology (freeSimplicialComplex S)) (chainProjectionToHomology (freeSimplicialComplex T)) p q
    ((tensorPairTensorEquiv S T p q).symm (tensorTotalInsert S T p q n h (tensorPureChain S T p q a.1 b.1) p q ⟨h⟩)) = _
  rw [tensorTotalInsert_same,tensorPureChain,LinearEquiv.symm_apply_apply]
  change chainSplitProjection (freeSimplicialComplex S) p a.1 ⊗ₜ[ℚ] chainSplitProjection (freeSimplicialComplex T) q b.1 = _
  unfold chainSplitProjection
  change chainClass (freeSimplicialComplex S) p (chainCycleRetract (freeSimplicialComplex S) p a.1) ⊗ₜ[ℚ]
    chainClass (freeSimplicialComplex T) q (chainCycleRetract (freeSimplicialComplex T) q b.1) = _
  rw [chainCycleRetract_apply,chainCycleRetract_apply]

set_option backward.isDefEq.respectTransparency false in
theorem simplicialKunnethEquiv_pureClass_off (p q n i j : ℕ) (h : p+q=n) (h' : i+j=n) (hi : p ≠ i)
    (a : LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex S) p).g.hom)
    (b : LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex T) q).g.hom) :
    let z : LinearMap.ker (chainDegreeShortComplex (tensorTotalComplex S T) n).g.hom := ⟨tensorTotalInsert S T p q n h (tensorPureChain S T p q a.1 b.1),tensorPureCycle_closed a.1 b.1 a.2 b.2 n h⟩
    simplicialKunnethEquiv S T n (chainClass (freeSimplicialComplex (simplicialProduct S T)) n (simplicialCrossCycle S T n z)) i j ⟨h'⟩ = 0 := by
  dsimp only
  rw [simplicialKunnethEquiv_crossClass]
  change tensorComplexDegreeMap (chainProjectionToHomology (freeSimplicialComplex S)) (chainProjectionToHomology (freeSimplicialComplex T)) i j
    ((tensorPairTensorEquiv S T i j).symm (tensorTotalInsert S T p q n h (tensorPureChain S T p q a.1 b.1) i j ⟨h'⟩)) = 0
  rw [tensorTotalInsert_off S T p q n i j h h' _ hi,map_zero,map_zero]

end Novikov
