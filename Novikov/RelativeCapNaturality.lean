module

public import Novikov.RelativeCapCohomology
public import Novikov.CupNaturality

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical Simplicial BigOperators Topology

namespace Novikov

universe u

variable {X Y : TopCat.{u}}

lemma freeSingularCap_natural (f : X ⟶ Y) (p q : ℕ) (φ : (rationalCochainComplex Y).X q)
    (c : freeSimplicialChain (TopCat.toSSet.obj X) (p+q)) :
    freeSimplicialMap (TopCat.toSSet.map f) p (freeSingularCap X p q ((rationalCochainPullback f).f q φ) c) =
      freeSingularCap Y p q φ (freeSimplicialMap (TopCat.toSSet.map f) (p+q) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add,ha,hb]
  | single s a =>
    rw [freeSingularCap_single,freeSimplicialMap_single,freeSingularCap_single,map_smul,freeSimplicialMap_single]
    rw [simplicialCochainValues_pullback]
    simp only [simplexRestriction_map]

lemma freeSingularCapAt_natural (f : X ⟶ Y) (p q r : ℕ) (h : p+q=r) (φ : (rationalCochainComplex Y).X q)
    (c : freeSimplicialChain (TopCat.toSSet.obj X) r) :
    freeSimplicialMap (TopCat.toSSet.map f) p (freeSingularCapAt X p q r h ((rationalCochainPullback f).f q φ) c) =
      freeSingularCapAt Y p q r h φ (freeSimplicialMap (TopCat.toSSet.map f) r c) := by
  subst r
  exact freeSingularCap_natural f p q φ c

lemma relativeCochain_pullback (f : X ⟶ Y) (A : Set X) (B : Set Y) (hf : Set.MapsTo f A B) (q : ℕ)
    (φ : (rationalCochainComplex Y).X q) (hφ : IsRelativeCochain B q φ) :
    IsRelativeCochain A q ((rationalCochainPullback f).f q φ) := by
  intro s hs
  rw [simplicialCochainValues_pullback]
  apply hφ
  rintro _ ⟨t,rfl⟩
  exact hf (hs ⟨t,rfl⟩)

lemma relativeSingularCapAt_natural (f : X ⟶ Y) (A : Set X) (B : Set Y) (hf : Set.MapsTo f A B)
    (p q r : ℕ) (h : p+q=r) (φ : (rationalCochainComplex Y).X q) (hφ : IsRelativeCochain B q φ)
    (c : relativeSingularDegree A r) :
    freeSimplicialMap (TopCat.toSSet.map f) p (relativeSingularCapAt A p q r h ((rationalCochainPullback f).f q φ) c) =
      relativeSingularCapAt B p q r h φ (relativePairDegreeMap f A B r c) := by
  rw [←basisProjection_retract (singularInside A r) c,relativePairDegreeMap_project f A B hf,
    relativeSingularCapAt_project _ _ _ _ _ _ hφ,relativeSingularCapAt_project _ _ _ _ _ _ (relativeCochain_pullback f A B hf q φ hφ)]
  exact freeSingularCapAt_natural f p q r h φ c.1

set_option backward.isDefEq.respectTransparency false in
lemma relativeCapOnAbsoluteClass_projection (A : Set X) (p q r : ℕ) (h : p+q=r)
    (z : rationalCycle X r) (φ : relativeCocycle A q) :
    relativeCapOnAbsoluteClass A p q r h (shortComplexCycleMap
      ((shortComplexFunctor' _ _ (r+1) r (r-1)).map ((simpChainFreeComplexIso (TopCat.toSSet.obj X)).hom ≫ relativeSingularComplexProjection A)) z) φ =
    rationalCapProduct X p q r h (rationalCohomologyClass X q (relativeCocycleInclusion A q φ)) (rationalHomologyClass X r z) := by
  apply rationalHomology_eq_of_pairings_eq
  intro ψ
  obtain ⟨ψ,rfl⟩ := rationalCohomologyClass_surjective X p ψ
  rw [relativeCapOnAbsoluteClass_pairing,rationalCapProduct_pairing,rationalCupProduct_classes,rationalCohomologyClass_eval_homologyClass]
  let η := rationalCupCochainsAt X p q r h ψ.1 (relativeCochainInclusionDegree A q φ.1)
  let b := simpChainToFree (TopCat.toSSet.obj X) r z.1
  change η (freeToSimpChain (TopCat.toSSet.obj X) r (relativeSingularProject A r b).1) = η z.1
  have hη := relativeCupCochains_zero_inside A p q r h ψ.1 (relativeCochainInclusionDegree A q φ.1) (relativeCochainInclusionDegree_relative A q φ.1)
  have he := relativeCochain_zero_inside A r η hη (b-(relativeSingularProject A r b).1) (basisProjection_difference_inside _ b)
  have hb : freeToSimpChain (TopCat.toSSet.obj X) r b = z.1 := ConcreteCategory.congr_hom (simpChainFreeIso (TopCat.toSSet.obj X) r).hom_inv_id _
  rw [map_sub,map_sub,hb,sub_eq_zero] at he
  exact he.symm

end Novikov
