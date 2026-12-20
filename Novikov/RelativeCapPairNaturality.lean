module

public import Novikov.RelativeCapHomologyClass
public import Novikov.ChainClassNaturality

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical Simplicial Topology

namespace Novikov

universe u

variable {X Y : TopCat.{u}}

set_option backward.isDefEq.respectTransparency false in
lemma relativeCochainInclusion_pullback_degree (f : X ⟶ Y) (A : Set X) (B : Set Y) (hf : Set.MapsTo f A B) (n : ℕ)
    (φ : (relativeCochainComplex B).X n) :
    relativeCochainInclusionDegree A n ((dualRationalChainMap (relativePairComplexMap f A B hf)).f n φ) =
      (rationalCochainPullback f).f n (relativeCochainInclusionDegree B n φ) := by
  apply LinearMap.ext
  intro c
  have hn := ConcreteCategory.congr_hom (congrArg (fun g : rationalSingularChains X ⟶ freeSimplicialComplex (TopCat.toSSet.obj Y) => g.f n)
    (simpChainFreeComplexIso_natural (TopCat.toSSet.map f))) c
  change simpChainToFree (TopCat.toSSet.obj Y) n ((SSet.chainComplexMap (TopCat.toSSet.map f) rationalCoefficient).f n c) =
    freeSimplicialMap (TopCat.toSSet.map f) n (simpChainToFree (TopCat.toSSet.obj X) n c) at hn
  change φ (relativePairDegreeMap f A B n (relativeSingularProject A n (simpChainToFree (TopCat.toSSet.obj X) n c))) =
    φ (relativeSingularProject B n (simpChainToFree (TopCat.toSSet.obj Y) n ((SSet.chainComplexMap (TopCat.toSSet.map f) rationalCoefficient).f n c)))
  rw [relativePairDegreeMap_project f A B hf,hn]

set_option backward.isDefEq.respectTransparency false in
lemma freeToSimpChain_natural (f : X ⟶ Y) (n : ℕ) (c : freeSimplicialChain (TopCat.toSSet.obj X) n) :
    (SSet.chainComplexMap (TopCat.toSSet.map f) rationalCoefficient).f n (freeToSimpChain (TopCat.toSSet.obj X) n c) =
      freeToSimpChain (TopCat.toSSet.obj Y) n (freeSimplicialMap (TopCat.toSSet.map f) n c) := by
  let eX := simpChainFreeComplexIso (TopCat.toSSet.obj X)
  let eY := simpChainFreeComplexIso (TopCat.toSSet.obj Y)
  have hn : eX.inv ≫ SSet.chainComplexMap (TopCat.toSSet.map f) rationalCoefficient = freeSimplicialComplexMap (TopCat.toSSet.map f) ≫ eY.inv := by
    rw [←cancel_mono eY.hom,Category.assoc,simpChainFreeComplexIso_natural,←Category.assoc,Iso.inv_hom_id,Category.id_comp,
      Category.assoc,Iso.inv_hom_id,Category.comp_id]
  exact ConcreteCategory.congr_hom (congrArg (fun g : freeSimplicialComplex (TopCat.toSSet.obj X) ⟶ rationalSingularChains Y => g.f n) hn) c

set_option backward.isDefEq.respectTransparency false in
lemma relativeCapOnAbsoluteClass_natural (f : X ⟶ Y) (A : Set X) (B : Set Y) (hf : Set.MapsTo f A B)
    (p q r : ℕ) (h : p+q=r) (z : relativeCycle A r) (φ : relativeCocycle B q) :
    rationalHomologyMap f p (relativeCapOnAbsoluteClass A p q r h z
      (shortComplexCycleMap ((shortComplexFunctor' _ _ (q-1) q (q+1)).map (dualRationalChainMap (relativePairComplexMap f A B hf))) φ)) =
      relativeCapOnAbsoluteClass B p q r h (shortComplexCycleMap ((shortComplexFunctor' _ _ (r+1) r (r-1)).map (relativePairComplexMap f A B hf)) z) φ := by
  let χ := shortComplexCycleMap ((shortComplexFunctor' _ _ (q-1) q (q+1)).map (dualRationalChainMap (relativePairComplexMap f A B hf))) φ
  let w := shortComplexCycleMap ((shortComplexFunctor' _ _ (r+1) r (r-1)).map (relativePairComplexMap f A B hf)) z
  let g := rationalSingularChainFunctor.map f
  let s := relativeCapToAbsoluteShortMap A p q r h (relativeCocycleInclusion A q χ) (relativeCochainInclusionDegree_relative A q χ.1)
  let t := relativeCapToAbsoluteShortMap B p q r h (relativeCocycleInclusion B q φ) (relativeCochainInclusionDegree_relative B q φ.1)
  change HomologicalComplex.homologyMap g p (chainClass (rationalSingularChainFunctor.obj X) p (shortComplexCycleMap s z)) =
    chainClass (rationalSingularChainFunctor.obj Y) p (shortComplexCycleMap t w)
  rw [chainClass_natural g p (shortComplexCycleMap s z)]
  apply congrArg (chainClass (rationalSingularChainFunctor.obj Y) p)
  apply Subtype.ext
  change (SSet.chainComplexMap (TopCat.toSSet.map f) rationalCoefficient.{u}).f p (freeToSimpChain (TopCat.toSSet.obj X) p
    (relativeSingularCapAt A p q r h (relativeCochainInclusionDegree A q ((dualRationalChainMap (relativePairComplexMap f A B hf)).f q φ.1)) z.1)) =
    freeToSimpChain (TopCat.toSSet.obj Y) p (relativeSingularCapAt B p q r h (relativeCochainInclusionDegree B q φ.1) (relativePairDegreeMap f A B r z.1))
  rw [relativeCochainInclusion_pullback_degree f A B hf,freeToSimpChain_natural,
    relativeSingularCapAt_natural f A B hf p q r h _ (relativeCochainInclusionDegree_relative B q φ.1)]

set_option backward.isDefEq.respectTransparency false in
theorem relativeCapProduct_natural (f : X ⟶ Y) (A : Set X) (B : Set Y) (hf : Set.MapsTo f A B)
    (p q r : ℕ) (h : p+q=r) (z : (relativeSingularComplex A).homology r) (a : relativeCohomology B q) :
    rationalHomologyMap f p (relativeCapProduct A p q r h z
      (HomologicalComplex.homologyMap (dualRationalChainMap (relativePairComplexMap f A B hf)) q a)) =
      relativeCapProduct B p q r h (HomologicalComplex.homologyMap (relativePairComplexMap f A B hf) r z) a := by
  obtain ⟨z,rfl⟩ := relativeHomologyClass_surjective A r z
  obtain ⟨φ,rfl⟩ := cochainClass_surjective (relativeCochainComplex B) q a
  rw [cochainClass_natural,relativeCapProduct_on_classes]
  have hz := chainClass_natural (relativePairComplexMap f A B hf) r z
  change HomologicalComplex.homologyMap (relativePairComplexMap f A B hf) r (relativeHomologyClass A r z) =
    relativeHomologyClass B r (shortComplexCycleMap ((shortComplexFunctor' _ _ (r+1) r (r-1)).map (relativePairComplexMap f A B hf)) z) at hz
  rw [hz,relativeCapProduct_on_classes]
  exact relativeCapOnAbsoluteClass_natural f A B hf p q r h z φ

end Novikov
