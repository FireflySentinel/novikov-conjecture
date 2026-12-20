module

public import Novikov.CapMayerVietorisFiniteSupport
public import Novikov.CompactSupportCapNaturality

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex TopologicalSpace
open scoped Classical Simplicial Topology

namespace Novikov

universe u

variable {X : TopCat.{u}} [T2Space X]

set_option backward.isDefEq.respectTransparency false in
omit [T2Space X] in
lemma relativeSubspaceComplexMap_transport (U J : Set X) (B : Set U) (h : B = (Subtype.val : U → X) ⁻¹' J)
    (hb : Set.MapsTo (singularSubspaceIncl U) B J) :
    relativeSubspaceComplexMap J U = relativePairComplexMap (𝟙 (TopCat.of U)) ((Subtype.val : U → X) ⁻¹' J) B h.ge ≫
      relativePairComplexMap (singularSubspaceIncl U) B J hb := by
  subst B
  rw [relativePairComplexMap_id,Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma compactSupportCap_restrict_relative (U : Set X) (hU : IsOpen U) (K : Compacts U) (p q d : ℕ) (h : p+q=d)
    (z : CompactHomologyClasses X d) (a : relativeCohomology ((ambientCompact U K : Set X)ᶜ) q) :
    let J := (ambientCompact U K : Set X)
    let A := (Subtype.val : U → X) ⁻¹' Jᶜ
    let e := relativeCapExcisionHomologyIso U J hU (ambientCompact U K).isCompact (ambientCompact_subset U K) d
    relativeCapProduct (X := TopCat.of U) A p q d h (e.inv (z.value (ambientCompact U K)))
        (HomologicalComplex.homologyMap (dualRationalChainMap (relativeSubspaceComplexMap Jᶜ U)) q a) =
      compactSupportCap (X := TopCat.of U) (z.restrict U hU) p q h
        (compactRelativeCohomologyMap (X := TopCat.of U) (K : Set U) K.isCompact q ((openCompactCohomologyIso U hU K q).hom a)) := by
  let J := (ambientCompact U K : Set X)
  let A := (Subtype.val : U → X) ⁻¹' Jᶜ
  let B := (K : Set U)ᶜ
  let e := relativeCapExcisionHomologyIso U J hU (ambientCompact U K).isCompact (ambientCompact_subset U K) d
  let e' := openCompactHomologyIso U hU K d
  have hAB : A = B := congrArg Set.compl (preimage_ambientCompact U K)
  let r := relativePairComplexMap (𝟙 (TopCat.of U)) A B hAB.le
  let s := openCompactChainMap U K
  have hrs : relativeSubspaceComplexMap Jᶜ U = r ≫ s :=
    relativeSubspaceComplexMap_transport U Jᶜ B hAB.symm (ambientCompact_mapsTo_compl U K)
  let v := e.inv (z.value (ambientCompact U K))
  let a' := (openCompactCohomologyIso U hU K q).hom a
  have ha : HomologicalComplex.homologyMap (dualRationalChainMap (relativeSubspaceComplexMap Jᶜ U)) q a =
      HomologicalComplex.homologyMap (dualRationalChainMap r) q a' := by
    rw [hrs,dualRationalChainMap_comp,HomologicalComplex.homologyMap_comp]
    rfl
  have hv : HomologicalComplex.homologyMap r d v = e'.inv (z.value (ambientCompact U K)) := by
    apply e'.toLinearEquiv.injective
    change (HomologicalComplex.homologyMap s d) (HomologicalComplex.homologyMap r d v) = e'.hom (e'.inv (z.value (ambientCompact U K)))
    rw [←CategoryTheory.comp_apply,←HomologicalComplex.homologyMap_comp,←hrs]
    change e.hom (e.inv (z.value (ambientCompact U K))) = e'.hom (e'.inv (z.value (ambientCompact U K)))
    exact (ConcreteCategory.congr_hom e.inv_hom_id _).trans (ConcreteCategory.congr_hom e'.inv_hom_id _).symm
  change relativeCapProduct (X := TopCat.of U) A p q d h v
    (HomologicalComplex.homologyMap (dualRationalChainMap (relativeSubspaceComplexMap Jᶜ U)) q a) = _
  rw [compactSupportCap_on_relative,ha]
  have he := relativeCapProduct_natural (X := TopCat.of U) (Y := TopCat.of U) (𝟙 (TopCat.of U)) A B hAB.le p q d h v a'
  rw [rationalHomologyMap_id,LinearMap.id_apply] at he
  change relativeCapProduct (X := TopCat.of U) A p q d h v (HomologicalComplex.homologyMap (dualRationalChainMap r) q a') =
    relativeCapProduct (X := TopCat.of U) B p q d h (HomologicalComplex.homologyMap r d v) a' at he
  rw [he,hv]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma compactSupportCap_restrict_relative_transport (U : Set X) (hU : IsOpen U) (K : Compacts U)
    (J : Set X) (hJ : J = (ambientCompact U K : Set X)) (hJc : IsCompact J) (hJU : J ⊆ U) (p q d : ℕ) (h : p+q=d)
    (z : CompactHomologyClasses X d) (a : relativeCohomology Jᶜ q) :
    let A := (Subtype.val : U → X) ⁻¹' Jᶜ
    let e := relativeCapExcisionHomologyIso U J hU hJc hJU d
    let ea := eqToIso (congrArg (fun S : Set X => relativeCohomology Sᶜ q) hJ)
    relativeCapProduct (X := TopCat.of U) A p q d h (e.inv (z.value ⟨J,hJc⟩))
        (HomologicalComplex.homologyMap (dualRationalChainMap (relativeSubspaceComplexMap Jᶜ U)) q a) =
      compactSupportCap (X := TopCat.of U) (z.restrict U hU) p q h
        (compactRelativeCohomologyMap (X := TopCat.of U) (K : Set U) K.isCompact q ((openCompactCohomologyIso U hU K q).hom (ea.hom a))) := by
  subst J
  exact compactSupportCap_restrict_relative U hU K p q d h z a

end Novikov
