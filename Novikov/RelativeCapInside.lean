module

public import Novikov.ExcisiveCycleLift
public import Novikov.RelativeCapPairNaturality
public import Novikov.MayerVietorisHomology

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical Simplicial BigOperators Topology

namespace Novikov

universe u

variable {X : TopCat.{u}}

set_option backward.isDefEq.respectTransparency false in
theorem relativeCapProduct_inside_representative (A W : Set X) (p q d : ℕ) (h : p+q=d)
    (a : relativeCycle A d) (ha : a.1.1 ∈ insideChainDegree W d) (φ : relativeCocycle A q) :
    let A' := (Subtype.val : W → X) ⁻¹' A
    let f := relativeSubspaceComplexMap A W
    ∃ (b : relativeCycle (X := TopCat.of W) A' d)
      (c : LinearMap.ker (chainDegreeShortComplex (insideChainComplex W) p).g.hom),
      HomologicalComplex.homologyMap f d (relativeHomologyClass (X := TopCat.of W) A' d b) = relativeHomologyClass (X := X) A d a ∧
      c.1.1 = relativeSingularCapAt A p q d h (relativeCochainInclusionDegree A q φ.1) a.1 ∧
      (mayerVietorisSubspaceHomologyIso W p).hom (chainClass (insideChainComplex W) p c) =
        relativeCapProduct (X := TopCat.of W) A' p q d h (relativeHomologyClass (X := TopCat.of W) A' d b)
          (HomologicalComplex.homologyMap (dualRationalChainMap f) q (cochainClass (relativeCochainComplex (X := X) A) q φ)) := by
  let A' := (Subtype.val : W → X) ⁻¹' A
  let f := relativeSubspaceComplexMap A W
  let j := singularSubspaceIncl W
  have hmap : Set.MapsTo j A' A := fun _ hx => hx
  have hf : relativePairComplexMap j A' A hmap = f := rfl
  obtain ⟨b,hb⟩ := relativeSubspaceCycle_lift_inside A W d a ha
  let χ := shortComplexCycleMap ((shortComplexFunctor' _ _ (q-1) q (q+1)).map (dualRationalChainMap f)) φ
  let l := relativeCapShortComplexMap (X := TopCat.of W) A' p q d h (relativeCocycleInclusion (X := TopCat.of W) A' q χ) (relativeCochainInclusionDegree_relative (X := TopCat.of W) A' q χ.1)
  let c' := shortComplexCycleMap l b
  let k := singularSubspaceInsideIso W
  let c := shortComplexCycleMap ((shortComplexFunctor' _ _ (p+1) p (p-1)).map k.hom) c'
  refine ⟨b,c,?_,?_,?_⟩
  · have he := chainClass_natural f d b
    change HomologicalComplex.homologyMap f d (relativeHomologyClass (X := TopCat.of W) A' d b) =
      relativeHomologyClass A d (shortComplexCycleMap ((shortComplexFunctor' _ _ (d+1) d (d-1)).map f) b) at he
    rw [he,hb]
  · change freeSimplicialMap (TopCat.toSSet.map j) p (relativeSingularCapAt (X := TopCat.of W) A' p q d h
      (relativeCochainInclusionDegree A' q ((dualRationalChainMap (relativePairComplexMap j A' A hmap)).f q φ.1)) b.1) = _
    rw [relativeCochainInclusion_pullback_degree j A' A hmap,relativeSingularCapAt_natural j A' A hmap p q d h _ (relativeCochainInclusionDegree_relative A q φ.1)]
    have hba := congrArg Subtype.val hb
    change relativePairDegreeMap j A' A d b.1 = a.1 at hba
    rw [hba]
  · let e := simpChainFreeComplexIso (TopCat.toSSet.obj (TopCat.of W))
    have he := chainClass_natural k.hom p c'
    change HomologicalComplex.homologyMap k.hom p (chainClass _ p c') = chainClass _ p c at he
    rw [←he,cochainClass_natural,relativeCapProduct_on_classes]
    change (mayerVietorisSubspaceHomologyIso W p).hom (HomologicalComplex.homologyMap k.hom p (chainClass _ p c')) =
      chainClass (rationalSingularChainFunctor.obj (TopCat.of W)) p (shortComplexCycleMap (relativeCapToAbsoluteShortMap (X := TopCat.of W) A' p q d h
        (relativeCocycleInclusion (X := TopCat.of W) A' q χ) (relativeCochainInclusionDegree_relative (X := TopCat.of W) A' q χ.1)) b)
    have he' := chainClass_natural e.inv p c'
    change HomologicalComplex.homologyMap e.inv p (chainClass _ p c') =
      chainClass (rationalSingularChainFunctor.obj (TopCat.of W)) p (shortComplexCycleMap ((shortComplexFunctor' _ _ (p+1) p (p-1)).map e.inv) c') at he'
    have hl : shortComplexCycleMap (relativeCapToAbsoluteShortMap (X := TopCat.of W) A' p q d h (relativeCocycleInclusion (X := TopCat.of W) A' q χ) (relativeCochainInclusionDegree_relative (X := TopCat.of W) A' q χ.1)) b =
      shortComplexCycleMap ((shortComplexFunctor' _ _ (p+1) p (p-1)).map e.inv) c' := by
      apply Subtype.ext
      rfl
    rw [hl,←he']
    have hcomp : k.hom ≫ (e ≪≫ k).inv = e.inv := by
      change k.hom ≫ k.inv ≫ e.inv = e.inv
      rw [Iso.hom_inv_id_assoc]
    have hm := congrArg (fun f => HomologicalComplex.homologyMap f p) hcomp
    rw [HomologicalComplex.homologyMap_comp] at hm
    exact ConcreteCategory.congr_hom hm (chainClass _ p c')

end Novikov
