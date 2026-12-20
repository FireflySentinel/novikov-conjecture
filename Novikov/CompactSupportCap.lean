module

public import Novikov.CompactSupportOpenNaturality
public import Novikov.RelativeCapPairNaturality

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex TopologicalSpace
open scoped Classical Simplicial Topology

namespace Novikov

universe u

variable {X : TopCat.{u}}

abbrev homologySupportedIn (X : TopCat.{u}) (n : ℕ) (K : Set X) :=
  (relativeSingularComplex (X := X) Kᶜ).homology n

def supportedHomologyRestriction (n : ℕ) {K L : Set X} (h : K ⊆ L) :
    homologySupportedIn X n L ⟶ homologySupportedIn X n K :=
  HomologicalComplex.homologyMap (relativePairComplexMap (𝟙 X) Lᶜ Kᶜ (Set.compl_subset_compl.mpr h)) n

structure CompactHomologyClasses (X : TopCat.{u}) (d : ℕ) where
  value (K : Compacts X) : homologySupportedIn X d K
  compatible (K L : Compacts X) (h : K ≤ L) : supportedHomologyRestriction d (X := X) h (value L) = value K

def homologyToSupported (X : TopCat.{u}) (n : ℕ) (K : Set X) : rationalHomology X n ⟶ homologySupportedIn X n K :=
  HomologicalComplex.homologyMap ((simpChainFreeComplexIso (TopCat.toSSet.obj X)).hom ≫ relativeSingularComplexProjection Kᶜ) n

set_option backward.isDefEq.respectTransparency false in
lemma homologyToSupported_natural (n : ℕ) {K L : Set X} (h : K ⊆ L) :
    homologyToSupported X n L ≫ supportedHomologyRestriction n h = homologyToSupported X n K := by
  unfold supportedHomologyRestriction homologyToSupported
  rw [←HomologicalComplex.homologyMap_comp,Category.assoc,relativePairComplexMap_projection,TopCat.toSSet.map_id]
  congr 2
  ext m : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  change relativeSingularProject Kᶜ m (freeSimplicialMap (𝟙 (TopCat.toSSet.obj X)) m c) = relativeSingularProject Kᶜ m c
  rw [freeSimplicialMap_id_apply]

set_option backward.isDefEq.respectTransparency false in
def CompactHomologyClasses.ofAbsolute (X : TopCat.{u}) (d : ℕ) (z : rationalHomology X d) : CompactHomologyClasses X d where
  value K := homologyToSupported X d K z
  compatible K L h := ConcreteCategory.congr_hom (homologyToSupported_natural (X := X) d (K := (K : Set X)) (L := (L : Set X)) h) z

set_option backward.isDefEq.respectTransparency false in
lemma relativeCapProduct_supportRestriction (p q d : ℕ) (h : p+q=d) {K L : Set X} (hKL : K ⊆ L)
    (z : homologySupportedIn X d L) (a : relativeCohomology Kᶜ q) :
    relativeCapProduct Lᶜ p q d h z (HomologicalComplex.homologyMap (relativeSupportCochainMap (X := X) K L hKL) q a) =
      relativeCapProduct Kᶜ p q d h (supportedHomologyRestriction d hKL z) a := by
  have he := relativeCapProduct_natural (𝟙 X) Lᶜ Kᶜ (Set.compl_subset_compl.mpr hKL) p q d h z a
  rw [rationalHomologyMap_id,LinearMap.id_apply] at he
  exact he

set_option backward.isDefEq.respectTransparency false in
def compactSupportCapFromColimit {d : ℕ} (z : CompactHomologyClasses X d) (p q : ℕ) (h : p+q=d) :
    compactSupportColimit X q →ₗ[ℚ] rationalHomology X p :=
  Module.DirectLimit.lift ℚ (Compacts X) _ (compactSupportCohomologySystem X q)
    (fun K => relativeCapProduct ((K : Set X)ᶜ) p q d h (z.value K)) (by
      intro K L hKL a
      change relativeCapProduct ((L : Set X)ᶜ) p q d h (z.value L)
        (HomologicalComplex.homologyMap (relativeSupportCochainMap (X := X) (K : Set X) (L : Set X) hKL) q a) = _
      rw [relativeCapProduct_supportRestriction p q d h hKL, z.compatible K L hKL])

def compactSupportCap {d : ℕ} (z : CompactHomologyClasses X d) (p q : ℕ) (h : p+q=d) :
    compactlySupportedCohomology X q →ₗ[ℚ] rationalHomology X p :=
  (compactSupportCapFromColimit z p q h).comp (compactSupportColimitEquiv X q).symm.toLinearMap

set_option backward.isDefEq.respectTransparency false in
lemma compactSupportCap_on_relative {d : ℕ} (z : CompactHomologyClasses X d) (p q : ℕ) (h : p+q=d)
    (K : Compacts X) (a : relativeCohomology ((K : Set X)ᶜ) q) :
    compactSupportCap z p q h (compactRelativeCohomologyMap (X := X) (K : Set X) K.isCompact q a) =
      relativeCapProduct ((K : Set X)ᶜ) p q d h (z.value K) a := by
  let i := Module.DirectLimit.of ℚ (Compacts X) _ (compactSupportCohomologySystem X q) K a
  have hi : compactSupportColimitEquiv X q i = compactRelativeCohomologyMap (X := X) (K : Set X) K.isCompact q a := by
    simp only [compactSupportColimitEquiv,LinearEquiv.ofBijective_apply,i,compactSupportColimitMap,Module.DirectLimit.lift_of]
  rw [←hi]
  simp only [compactSupportCap,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,compactSupportCapFromColimit,i,
    Module.DirectLimit.lift_of]

end Novikov
