module

public import Novikov.CapExcisiveSupport
public import Novikov.ChainClassNaturality
public import Novikov.EuclideanLocalHomology

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical Simplicial Topology

namespace Novikov

universe u

set_option backward.isDefEq.respectTransparency false in
def freeSingularCapCycle (X : TopCat.{u}) (p q r : ℕ) (h : p+q=r) (φ : rationalCocycle X q)
    (z : LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex (TopCat.toSSet.obj X)) r).g.hom) :
    LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex (TopCat.toSSet.obj X)) p).g.hom := by
  let c := freeSingularCapAt X p q r h φ.1 z.1
  refine ⟨c,LinearMap.mem_ker.mpr ?_⟩
  cases p with
  | zero =>
    change (freeSimplicialComplex (TopCat.toSSet.obj X)).d 0 0 c = 0
    rw [(freeSimplicialComplex (TopCat.toSSet.obj X)).shape _ _ (by simp)]
    rfl
  | succ p =>
    have hr : r=p+q+1 := by omega
    cases hr
    change (freeSimplicialComplex (TopCat.toSSet.obj X)).d (p+1) p c = 0
    rw [freeSimplicialComplex_d]
    have hz := LinearMap.mem_ker.mp z.2
    change ((freeSimplicialComplex (TopCat.toSSet.obj X)).d (p+q+1) (p+q)) z.1 = 0 at hz
    rw [freeSimplicialComplex_d] at hz
    change freeSimplicialBoundary (TopCat.toSSet.obj X) (p+q) z.1 = 0 at hz
    change freeSimplicialBoundary (TopCat.toSSet.obj X) p (freeSingularCapAt X (p+1) q (p+q+1) h φ.1 z.1) = 0
    rw [freeSingularCapAt_boundary X p q (p+q) rfl φ,hz,map_zero]

set_option backward.isDefEq.respectTransparency false in
theorem freeSingularCapCycle_homology (X : TopCat.{u}) (p q r : ℕ) (h : p+q=r) (φ : rationalCocycle X q)
    (z : LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex (TopCat.toSSet.obj X)) r).g.hom) :
    (freeSingularHomologyIso X p).hom (chainClass _ p (freeSingularCapCycle X p q r h φ z)) =
      rationalCapProduct X p q r h (rationalCohomologyClass X q φ) ((freeSingularHomologyIso X r).hom (chainClass _ r z)) := by
  let e := simpChainFreeComplexIso (TopCat.toSSet.obj X)
  let a := freeSingularCapCycle X p q r h φ z
  have hp := chainClass_natural e.inv p a
  have hr := chainClass_natural e.inv r z
  let b := shortComplexCycleMap ((shortComplexFunctor' _ _ (r+1) r (r-1)).map e.inv) z
  let a' := shortComplexCycleMap ((shortComplexFunctor' _ _ (p+1) p (p-1)).map e.inv) a
  change (freeSingularHomologyIso X p).hom (chainClass _ p a) = rationalHomologyClass X p a' at hp
  change (freeSingularHomologyIso X r).hom (chainClass _ r z) = rationalHomologyClass X r b at hr
  rw [hp,hr]
  apply rationalHomology_eq_of_pairings_eq
  intro ψ
  obtain ⟨ψ,rfl⟩ := rationalCohomologyClass_surjective X p ψ
  rw [rationalCapProduct_pairing,rationalCupProduct_classes,rationalCohomologyClass_eval_homologyClass,rationalCohomologyClass_eval_homologyClass]
  exact freeSingularCapAt_pairing X p q r h φ.1 ψ.1 z.1

end Novikov
