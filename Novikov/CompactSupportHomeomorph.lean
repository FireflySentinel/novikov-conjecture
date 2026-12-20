module

public import Novikov.CompactSupportCofinal
public import Novikov.CompactMayerVietorisMiddle

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex TopologicalSpace
open scoped Classical Simplicial Topology

namespace Novikov

universe u

variable {X Y : TopCat.{u}}

lemma compactHomeomorph_mono (e : X ≃ₜ Y) : Monotone (Compacts.equiv e) := fun _ _ h => Set.image_mono h

lemma compactHomeomorph_mapsTo_compl (e : X ≃ₜ Y) (K : Compacts X) : Set.MapsTo e ((K : Set X)ᶜ) (((Compacts.equiv e K : Compacts Y) : Set Y)ᶜ) := by
  intro x hx
  rintro ⟨y,hy,h⟩
  exact hx (e.injective h ▸ hy)

lemma compactHomeomorph_symm_mapsTo_compl (e : X ≃ₜ Y) (K : Compacts X) : Set.MapsTo e.symm (((Compacts.equiv e K : Compacts Y) : Set Y)ᶜ) ((K : Set X)ᶜ) := by
  intro y hy hx
  exact hy ⟨e.symm y,hx,e.apply_symm_apply y⟩

def compactRelativeHomeomorphIso (e : X ≃ₜ Y) (K : Compacts X) :
    relativeSingularComplex ((K : Set X)ᶜ) ≅ relativeSingularComplex ((Compacts.equiv e K : Set Y)ᶜ) :=
  relativePairHomeomorphIso e _ _ (compactHomeomorph_mapsTo_compl e K) (compactHomeomorph_symm_mapsTo_compl e K)

set_option backward.isDefEq.respectTransparency false in
lemma compactRelativeHomeomorphIso_natural (e : X ≃ₜ Y) {K L : Compacts X} (h : K ≤ L) :
    (compactRelativeHomeomorphIso e L).hom ≫ relativePairComplexMap (𝟙 Y) ((Compacts.equiv e L : Set Y)ᶜ) ((Compacts.equiv e K : Set Y)ᶜ)
      (Set.compl_subset_compl.mpr (compactHomeomorph_mono e h)) =
      relativePairComplexMap (𝟙 X) ((L : Set X)ᶜ) ((K : Set X)ᶜ) (Set.compl_subset_compl.mpr h) ≫ (compactRelativeHomeomorphIso e K).hom := by
  let f : X ⟶ Y := TopCat.ofHom ⟨e,e.continuous⟩
  have h₁ := relativePairComplexMap_comp f (𝟙 Y) ((L : Set X)ᶜ) ((Compacts.equiv e L : Set Y)ᶜ) ((Compacts.equiv e K : Set Y)ᶜ)
    (compactHomeomorph_mapsTo_compl e L) (Set.compl_subset_compl.mpr (compactHomeomorph_mono e h))
  have h₂ := relativePairComplexMap_comp (𝟙 X) f ((L : Set X)ᶜ) ((K : Set X)ᶜ) ((Compacts.equiv e K : Set Y)ᶜ)
    (Set.compl_subset_compl.mpr h) (compactHomeomorph_mapsTo_compl e K)
  have hc (f g : X ⟶ Y) (hfg : f = g) (hf : Set.MapsTo f ((L : Set X)ᶜ) ((Compacts.equiv e K : Set Y)ᶜ))
      (hg : Set.MapsTo g ((L : Set X)ᶜ) ((Compacts.equiv e K : Set Y)ᶜ)) :
      relativePairComplexMap f _ _ hf = relativePairComplexMap g _ _ hg := by
    subst g
    rfl
  exact h₁.symm.trans ((hc _ _ ((Category.comp_id f).trans (Category.id_comp f).symm) _ _).trans h₂)

def compactRelativeCohomologyHomeomorphIso (e : X ≃ₜ Y) (K : Compacts X) (n : ℕ) :
    relativeCohomology ((Compacts.equiv e K : Set Y)ᶜ) n ≅ relativeCohomology ((K : Set X)ᶜ) n :=
  (homologyFunctor _ _ n).mapIso (dualRationalChainIso (compactRelativeHomeomorphIso e K))

set_option backward.isDefEq.respectTransparency false in
lemma compactRelativeCohomologyHomeomorphIso_natural (e : X ≃ₜ Y) {K L : Compacts X} (h : K ≤ L) (n : ℕ) :
    HomologicalComplex.homologyMap (relativeSupportCochainMap (X := Y) (Compacts.equiv e K : Set Y) (Compacts.equiv e L : Set Y) (compactHomeomorph_mono e h)) n ≫
      (compactRelativeCohomologyHomeomorphIso e L n).hom = (compactRelativeCohomologyHomeomorphIso e K n).hom ≫
        HomologicalComplex.homologyMap (relativeSupportCochainMap (X := X) (K : Set X) (L : Set X) h) n := by
  change _ ≫ HomologicalComplex.homologyMap (dualRationalChainMap (compactRelativeHomeomorphIso e L).hom) n =
    HomologicalComplex.homologyMap (dualRationalChainMap (compactRelativeHomeomorphIso e K).hom) n ≫ _
  unfold relativeSupportCochainMap
  rw [←HomologicalComplex.homologyMap_comp,←HomologicalComplex.homologyMap_comp,←dualRationalChainMap_comp,←dualRationalChainMap_comp,
    compactRelativeHomeomorphIso_natural e h]

set_option backward.isDefEq.respectTransparency false in
def compactHomeomorphCohomologyFunctorIso (e : X ≃ₜ Y) (n : ℕ) :
    compactSupportCohomologyFunctor (X := Y) (Compacts.equiv e) (compactHomeomorph_mono e) n ≅ compactSupportCohomologyFunctor (X := X) id monotone_id n :=
  NatIso.ofComponents (fun K => compactRelativeCohomologyHomeomorphIso e K n) (fun {_ _} f => compactRelativeCohomologyHomeomorphIso_natural e (leOfHom f) n)

def compactSupportCohomologyHomeomorphEquiv (e : X ≃ₜ Y) (n : ℕ) : compactlySupportedCohomology Y n ≃ₗ[ℚ] compactlySupportedCohomology X n :=
  (compactSupportCofinalEquiv (X := Y) (Compacts.equiv e) (compactHomeomorph_mono e) (fun K => ⟨(Compacts.equiv e).symm K,le_of_eq ((Compacts.equiv e).apply_symm_apply K).symm⟩) n).symm.trans
    ((moduleFunctorDirectLimitEquiv (compactHomeomorphCohomologyFunctorIso e n)).trans
      (compactSupportCofinalEquiv (X := X) id monotone_id (fun K => ⟨K,le_rfl⟩) n))

set_option backward.isDefEq.respectTransparency false in
lemma compactSupportCohomologyHomeomorphEquiv_on_relative (e : X ≃ₜ Y) (n : ℕ) (K : Compacts X) (a : relativeCohomology ((Compacts.equiv e K : Set Y)ᶜ) n) :
    compactSupportCohomologyHomeomorphEquiv e n (compactRelativeCohomologyMap (X := Y) (Compacts.equiv e K : Set Y) (Compacts.equiv e K).isCompact n a) =
      compactRelativeCohomologyMap (X := X) (K : Set X) K.isCompact n ((compactRelativeCohomologyHomeomorphIso e K n).hom a) := by
  let eY := compactSupportCofinalEquiv (X := Y) (Compacts.equiv e) (compactHomeomorph_mono e)
    (fun K => ⟨(Compacts.equiv e).symm K,le_of_eq ((Compacts.equiv e).apply_symm_apply K).symm⟩) n
  let eX := compactSupportCofinalEquiv (X := X) id monotone_id (fun K => ⟨K,le_rfl⟩) n
  let j := Module.DirectLimit.of ℚ (Compacts X) _ (moduleFunctorTransition (compactSupportCohomologyFunctor (X := Y) (Compacts.equiv e) (compactHomeomorph_mono e) n)) K a
  have hj : eY j = compactRelativeCohomologyMap (X := Y) (Compacts.equiv e K : Set Y) (Compacts.equiv e K).isCompact n a :=
    compactSupportCofinalMap_of (X := Y) (Compacts.equiv e) (compactHomeomorph_mono e) n K a
  change eX (moduleFunctorDirectLimitEquiv (compactHomeomorphCohomologyFunctorIso e n)
    (eY.symm (compactRelativeCohomologyMap (X := Y) (Compacts.equiv e K : Set Y) (Compacts.equiv e K).isCompact n a))) = _
  rw [←hj,eY.symm_apply_apply]
  have he := moduleFunctorDirectLimitEquiv_of (compactHomeomorphCohomologyFunctorIso e n) K a
  change moduleFunctorDirectLimitEquiv (compactHomeomorphCohomologyFunctorIso e n) j = _ at he
  rw [he]
  exact compactSupportCofinalMap_of (X := X) id monotone_id n K ((compactRelativeCohomologyHomeomorphIso e K n).hom a)

end Novikov
