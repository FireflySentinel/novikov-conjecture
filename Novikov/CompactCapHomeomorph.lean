module

public import Novikov.CompactSupportHomeomorph
public import Novikov.CompactSupportCap

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex TopologicalSpace
open scoped Classical Simplicial Topology

namespace Novikov

universe u

variable {X Y : TopCat.{u}}

def supportedHomologyHomeomorphIso (e : X ≃ₜ Y) (K : Compacts X) (d : ℕ) :
    homologySupportedIn X d K ≅ homologySupportedIn Y d (Compacts.equiv e K) :=
  (homologyFunctor _ _ d).mapIso (compactRelativeHomeomorphIso e K)

set_option backward.isDefEq.respectTransparency false in
lemma supportedHomologyHomeomorphIso_natural (e : X ≃ₜ Y) {K L : Compacts X} (h : K ≤ L) (d : ℕ) :
    (supportedHomologyHomeomorphIso e L d).hom ≫ supportedHomologyRestriction d (X := Y) (compactHomeomorph_mono e h) =
      supportedHomologyRestriction d (X := X) h ≫ (supportedHomologyHomeomorphIso e K d).hom := by
  change HomologicalComplex.homologyMap (compactRelativeHomeomorphIso e L).hom d ≫ _ = _ ≫ HomologicalComplex.homologyMap (compactRelativeHomeomorphIso e K).hom d
  unfold supportedHomologyRestriction
  rw [←HomologicalComplex.homologyMap_comp,←HomologicalComplex.homologyMap_comp,compactRelativeHomeomorphIso_natural e h]

set_option backward.isDefEq.respectTransparency false in
def CompactHomologyClasses.homeomorphPullback {d : ℕ} (z : CompactHomologyClasses Y d) (e : X ≃ₜ Y) : CompactHomologyClasses X d where
  value K := (supportedHomologyHomeomorphIso e K d).inv (z.value (Compacts.equiv e K))
  compatible K L h := by
    apply (supportedHomologyHomeomorphIso e K d).toLinearEquiv.injective
    let a := z.value (Compacts.equiv e L)
    let b := z.value (Compacts.equiv e K)
    let eL := supportedHomologyHomeomorphIso e L d
    let eK := supportedHomologyHomeomorphIso e K d
    have he := ConcreteCategory.congr_hom (supportedHomologyHomeomorphIso_natural e h d) (eL.inv a)
    change supportedHomologyRestriction (X := Y) d (compactHomeomorph_mono e h) (eL.hom (eL.inv a)) =
      eK.hom (supportedHomologyRestriction (X := X) d h (eL.inv a)) at he
    rw [show eL.hom (eL.inv a) = a from ConcreteCategory.congr_hom eL.inv_hom_id _] at he
    change eK.hom (supportedHomologyRestriction (X := X) d h (eL.inv a)) = eK.hom (eK.inv b)
    rw [show eK.hom (eK.inv b) = b from ConcreteCategory.congr_hom eK.inv_hom_id _]
    exact he.symm.trans (z.compatible _ _ (compactHomeomorph_mono e h))

set_option backward.isDefEq.respectTransparency false in
theorem compactSupportCap_homeomorph_natural {d : ℕ} (z : CompactHomologyClasses Y d) (e : X ≃ₜ Y) (p q : ℕ) (h : p+q=d)
    (a : compactlySupportedCohomology Y q) :
    rationalHomologyMap (TopCat.ofHom ⟨e,e.continuous⟩) p
      (compactSupportCap (X := X) (z.homeomorphPullback e) p q h (compactSupportCohomologyHomeomorphEquiv e q a)) = compactSupportCap (X := Y) z p q h a := by
  obtain ⟨J,hJ,b,hb⟩ := compactlySupportedCohomology_relative_surjective Y q a
  let L : Compacts Y := ⟨J,hJ⟩
  have hb' : ∃ b : relativeCohomology ((L : Set Y)ᶜ) q, compactRelativeCohomologyMap (X := Y) (L : Set Y) L.isCompact q b = a := ⟨b,hb⟩
  obtain ⟨K,hK⟩ := (Compacts.equiv e).surjective L
  rw [←hK] at hb'
  obtain ⟨b,hb⟩ := hb'
  rw [←hb,compactSupportCohomologyHomeomorphEquiv_on_relative e q K b,
    compactSupportCap_on_relative (X := X),compactSupportCap_on_relative (X := Y)]
  let eK := supportedHomologyHomeomorphIso e K d
  let v := eK.inv (z.value (Compacts.equiv e K))
  have hv : eK.hom v = z.value (Compacts.equiv e K) := ConcreteCategory.congr_hom eK.inv_hom_id _
  have he := relativeCapProduct_natural (X := X) (Y := Y) (TopCat.ofHom ⟨e,e.continuous⟩) ((K : Set X)ᶜ) ((Compacts.equiv e K : Set Y)ᶜ)
    (compactHomeomorph_mapsTo_compl e K) p q d h v b
  change rationalHomologyMap (TopCat.ofHom ⟨e,e.continuous⟩) p
    (relativeCapProduct (X := X) ((K : Set X)ᶜ) p q d h v ((compactRelativeCohomologyHomeomorphIso e K q).hom b)) =
    relativeCapProduct (X := Y) ((Compacts.equiv e K : Set Y)ᶜ) p q d h (eK.hom v) b at he
  rw [hv] at he
  exact he

end Novikov
