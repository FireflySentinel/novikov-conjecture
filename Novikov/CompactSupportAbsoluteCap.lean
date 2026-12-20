module

public import Novikov.CompactSupportCap

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex TopologicalSpace
open scoped Classical Simplicial Topology

namespace Novikov

universe u

variable {X : TopCat.{u}}

set_option backward.isDefEq.respectTransparency false in
lemma rationalCohomologyEquiv_on_class (X : TopCat.{u}) (n : ℕ) (a : rationalCocycle X n) :
    rationalCohomologyEquiv X n (cochainClass (rationalCochainComplex X) n a) = rationalCohomologyClass X n a := by
  let S := rationalDegreeShortComplex X n
  have he : S.moduleCatHomologyIso.inv (Submodule.Quotient.mk a) = shortComplexHomologyClass S a := rfl
  change (rationalCohomologyEquiv X n) ((cochainDegreeHomologyIso (rationalCochainComplex X) n).inv (shortComplexHomologyClass S a)) =
    (rationalCohomologyEquiv X n) ((cochainDegreeHomologyIso (rationalCochainComplex X) n).inv (S.moduleCatHomologyIso.inv (Submodule.Quotient.mk a)))
  rw [he]

set_option backward.isDefEq.respectTransparency false in
lemma compactlySupportedCohomologyEquiv_on_relative [CompactSpace X] (K : Set X) (hK : IsCompact K) (q : ℕ) (φ : relativeCocycle Kᶜ q) :
    compactlySupportedCohomologyEquiv X q (compactRelativeCohomologyMap K hK q (cochainClass (relativeCochainComplex Kᶜ) q φ)) =
      rationalCohomologyClass X q (relativeCocycleInclusion Kᶜ q φ) := by
  have hm : compactRelativeCochainMap K hK ≫ compactlySupportedCochainInclusion X = relativeCochainInclusion Kᶜ := by
    ext n : 1
    rfl
  change rationalCohomologyEquiv X q (HomologicalComplex.homologyMap (compactlySupportedCochainInclusion X) q
    (HomologicalComplex.homologyMap (compactRelativeCochainMap K hK) q (cochainClass (relativeCochainComplex Kᶜ) q φ))) = _
  rw [←CategoryTheory.comp_apply,←HomologicalComplex.homologyMap_comp,hm,cochainClass_natural,rationalCohomologyEquiv_on_class]
  congr 1

set_option backward.isDefEq.respectTransparency false in
theorem compactSupportCap_of_absolute_on_relative (p q d : ℕ) (h : p+q=d) (z : rationalHomology X d)
    (K : Compacts X) (φ : relativeCocycle ((K : Set X)ᶜ) q) :
    compactSupportCap (CompactHomologyClasses.ofAbsolute X d z) p q h
      (compactRelativeCohomologyMap (X := X) (K : Set X) K.isCompact q (cochainClass (relativeCochainComplex ((K : Set X)ᶜ)) q φ)) =
      rationalCapProduct X p q d h (rationalCohomologyClass X q (relativeCocycleInclusion ((K : Set X)ᶜ) q φ)) z := by
  obtain ⟨z,rfl⟩ := rationalHomologyClass_surjective X d z
  let J := (K : Set X)
  rw [compactSupportCap_on_relative]
  let F := (simpChainFreeComplexIso (TopCat.toSSet.obj X)).hom ≫ relativeSingularComplexProjection Jᶜ
  have hz := chainClass_natural F d z
  change homologyToSupported X d J (rationalHomologyClass X d z) =
    relativeHomologyClass Jᶜ d (shortComplexCycleMap ((shortComplexFunctor' _ _ (d+1) d (d-1)).map F) z) at hz
  change relativeCapProduct Jᶜ p q d h (homologyToSupported X d J (rationalHomologyClass X d z)) (cochainClass (relativeCochainComplex Jᶜ) q φ) = _
  rw [hz,relativeCapProduct_on_classes]
  exact relativeCapOnAbsoluteClass_projection Jᶜ p q d h z φ

set_option backward.isDefEq.respectTransparency false in
theorem compactSupportCap_of_absolute [CompactSpace X] (p q d : ℕ) (h : p+q=d) (z : rationalHomology X d)
    (a : compactlySupportedCohomology X q) :
    compactSupportCap (CompactHomologyClasses.ofAbsolute X d z) p q h a =
      rationalCapProduct X p q d h (compactlySupportedCohomologyEquiv X q a) z := by
  obtain ⟨J,hJ,b,rfl⟩ := compactlySupportedCohomology_relative_surjective X q a
  obtain ⟨φ,rfl⟩ := cochainClass_surjective (relativeCochainComplex Jᶜ) q b
  rw [compactlySupportedCohomologyEquiv_on_relative]
  exact compactSupportCap_of_absolute_on_relative p q d h z ⟨J,hJ⟩ φ

end Novikov
