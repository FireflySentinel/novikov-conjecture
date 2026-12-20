module

public import Novikov.CompactSupportCap
public import Novikov.CompactSupportExtension

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex TopologicalSpace
open scoped Classical Simplicial Topology

namespace Novikov

universe u

variable {X : TopCat.{u}} [T2Space X]

def openCompactHomologyIso (U : Set X) (hU : IsOpen U) (K : Compacts U) (n : ℕ) :
    homologySupportedIn (TopCat.of U) n K ≅ homologySupportedIn X n (ambientCompact U K) := by
  have : QuasiIso (openCompactChainMap U K) := openCompactChainMap_quasiIso U hU K
  exact asIso (HomologicalComplex.homologyMap (openCompactChainMap U K) n)

set_option backward.isDefEq.respectTransparency false in
lemma openCompactHomologyIso_natural (U : Set X) (hU : IsOpen U) {K L : Compacts U} (h : K ≤ L) (n : ℕ) :
    (openCompactHomologyIso U hU L n).hom ≫ supportedHomologyRestriction (X := X) n (ambientCompact_mono U h) =
      supportedHomologyRestriction (X := TopCat.of U) n h ≫ (openCompactHomologyIso U hU K n).hom := by
  change HomologicalComplex.homologyMap (openCompactChainMap U L) n ≫ _ = _ ≫ HomologicalComplex.homologyMap (openCompactChainMap U K) n
  unfold supportedHomologyRestriction
  rw [←HomologicalComplex.homologyMap_comp,←HomologicalComplex.homologyMap_comp,openCompactChainMap_natural U h]

set_option backward.isDefEq.respectTransparency false in
def CompactHomologyClasses.restrict {d : ℕ} (z : CompactHomologyClasses X d) (U : Set X) (hU : IsOpen U) : CompactHomologyClasses (TopCat.of U) d where
  value K := (openCompactHomologyIso U hU K d).inv (z.value (ambientCompact U K))
  compatible K L h := by
    apply (openCompactHomologyIso U hU K d).toLinearEquiv.injective
    change (openCompactHomologyIso U hU K d).hom (supportedHomologyRestriction (X := TopCat.of U) d h
      ((openCompactHomologyIso U hU L d).inv (z.value (ambientCompact U L)))) =
      (openCompactHomologyIso U hU K d).hom ((openCompactHomologyIso U hU K d).inv (z.value (ambientCompact U K)))
    have he := ConcreteCategory.congr_hom (openCompactHomologyIso_natural U hU h d) ((openCompactHomologyIso U hU L d).inv (z.value (ambientCompact U L)))
    change supportedHomologyRestriction (X := X) d (ambientCompact_mono U h)
      ((openCompactHomologyIso U hU L d).hom ((openCompactHomologyIso U hU L d).inv (z.value (ambientCompact U L)))) = _ at he
    rw [show (openCompactHomologyIso U hU L d).hom ((openCompactHomologyIso U hU L d).inv (z.value (ambientCompact U L))) = z.value (ambientCompact U L) from
      ConcreteCategory.congr_hom (openCompactHomologyIso U hU L d).inv_hom_id _] at he
    refine he.symm.trans ?_
    rw [z.compatible _ _ (ambientCompact_mono U h)]
    exact (ConcreteCategory.congr_hom (openCompactHomologyIso U hU K d).inv_hom_id _).symm

set_option backward.isDefEq.respectTransparency false in
lemma relativeCapProduct_open_natural {d : ℕ} (z : CompactHomologyClasses X d) (U : Set X) (hU : IsOpen U)
    (p q : ℕ) (h : p+q=d) (K : Compacts U) (b : cohomologySupportedIn (TopCat.of U) q (K : Set U)) :
    rationalHomologyMap (singularSubspaceIncl U) p (relativeCapProduct (X := TopCat.of U) ((K : Set U)ᶜ) p q d h ((z.restrict U hU).value K) b) =
      relativeCapProduct (X := X) ((ambientCompact U K : Set X)ᶜ) p q d h (z.value (ambientCompact U K)) ((openCompactCohomologyIso U hU K q).inv b) := by
  let K' := ambientCompact U K
  let a := (openCompactCohomologyIso U hU K q).inv b
  let v := (openCompactHomologyIso U hU K d).inv (z.value K')
  have ha : HomologicalComplex.homologyMap (openCompactCochainMap U K) q a = b :=
    ConcreteCategory.congr_hom (openCompactCohomologyIso U hU K q).inv_hom_id b
  have hv : HomologicalComplex.homologyMap (openCompactChainMap U K) d v = z.value K' :=
    ConcreteCategory.congr_hom (openCompactHomologyIso U hU K d).inv_hom_id (z.value K')
  have he := relativeCapProduct_natural (X := TopCat.of U) (Y := X) (singularSubspaceIncl U) ((K : Set U)ᶜ) ((K' : Set X)ᶜ) (ambientCompact_mapsTo_compl U K)
    p q d h v a
  change rationalHomologyMap (singularSubspaceIncl U) p (relativeCapProduct (X := TopCat.of U) ((K : Set U)ᶜ) p q d h v
    (HomologicalComplex.homologyMap (openCompactCochainMap U K) q a)) =
    relativeCapProduct (X := X) ((K' : Set X)ᶜ) p q d h (HomologicalComplex.homologyMap (openCompactChainMap U K) d v) a at he
  rw [ha,hv] at he
  exact he

set_option backward.isDefEq.respectTransparency false in
theorem compactSupportCap_open_natural {d : ℕ} (z : CompactHomologyClasses X d) (U : Set X) (hU : IsOpen U)
    (p q : ℕ) (h : p+q=d) (a : compactlySupportedCohomology (TopCat.of U) q) :
    rationalHomologyMap (singularSubspaceIncl U) p (compactSupportCap (X := TopCat.of U) (z.restrict U hU) p q h a) =
      compactSupportCap (X := X) z p q h (compactSupportExtension (X := X) U hU q a) := by
  obtain ⟨J,hJ,b,hb⟩ := compactlySupportedCohomology_relative_surjective (TopCat.of U) q a
  let K : Compacts U := ⟨J,hJ⟩
  change compactRelativeCohomologyMap (X := TopCat.of U) (K : Set U) K.isCompact q b = a at hb
  rw [←hb,compactSupportExtension_on_relative (X := X) U hU q K b,
    compactSupportCap_on_relative (X := TopCat.of U) (z.restrict U hU) p q h K b,
    compactSupportCap_on_relative (X := X) z p q h (ambientCompact U K) ((openCompactCohomologyIso U hU K q).inv b)]
  exact relativeCapProduct_open_natural z U hU p q h K b

end Novikov
