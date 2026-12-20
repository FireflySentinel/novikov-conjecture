module

public import Novikov.CompactCohomologyMayerVietoris
public import Novikov.RelativeMayerVietorisInclusions
public import Novikov.CompactSupportNested

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex TopologicalSpace
open scoped Classical Topology

namespace Novikov

universe u

variable {X : TopCat.{u}} [T2Space X]

set_option backward.isDefEq.respectTransparency false in
omit [T2Space X] in
lemma relativeCohomologySetIso_homologyMap {A B : Set X} (h : A = B) (n : ℕ) :
    HomologicalComplex.homologyMap (relativeCochainSetIso h).hom n =
      (eqToIso (congrArg (fun S : Set X => relativeCohomology S n) h)).hom := by
  subst B
  simp [relativeCochainSetIso]

set_option backward.isDefEq.respectTransparency false in
lemma compactMVFirst_on_relative (K L : Compacts X) (n : ℕ) (a : relativeCohomology (((K⊓L : Compacts X) : Set X)ᶜ) n) :
    let A := (K : Set X)ᶜ
    let B := (L : Set X)ᶜ
    let e := relativeCochainSetIso (compactMeet_compl K L)
    relativeMayerVietorisMiddleEquiv A B n (HomologicalComplex.homologyMap (relativeCohomologyMayerVietorisShortComplex A B).f n
      (HomologicalComplex.homologyMap (e.hom ≫ relativeOpenUnionCochainMap A B) n a)) =
      (HomologicalComplex.homologyMap (relativeSupportCochainMap (X := X) (K⊓L : Compacts X) (K : Set X) inf_le_left) n a,
        -(HomologicalComplex.homologyMap (relativeSupportCochainMap (X := X) (K⊓L : Compacts X) (L : Set X) inf_le_right) n a)) := by
  dsimp only
  rw [HomologicalComplex.homologyMap_comp,CategoryTheory.comp_apply,relativeMayerVietorisFirst_inclusions]
  apply Prod.ext
  · have he := relativeCochainSetIso_natural (rfl : (K : Set X)ᶜ = (K : Set X)ᶜ) (compactMeet_compl K L)
      (Set.compl_subset_compl.mpr (inf_le_left : K⊓L ≤ K)) Set.subset_union_left
    have he' : relativeSupportCochainMap (X := X) ((K⊓L : Compacts X) : Set X) (K : Set X) inf_le_left =
      (relativeCochainSetIso (compactMeet_compl K L)).hom ≫ relativeSetRestriction (X := X) Set.subset_union_left := by
      simpa only [relativeSupportCochainMap,relativeCochainSetIso,eqToIso_refl,Iso.refl_hom,Category.comp_id] using he
    rw [he',HomologicalComplex.homologyMap_comp]
    rfl
  · have he := relativeCochainSetIso_natural (rfl : (L : Set X)ᶜ = (L : Set X)ᶜ) (compactMeet_compl K L)
      (Set.compl_subset_compl.mpr (inf_le_right : K⊓L ≤ L)) Set.subset_union_right
    have he' : relativeSupportCochainMap (X := X) ((K⊓L : Compacts X) : Set X) (L : Set X) inf_le_right =
      (relativeCochainSetIso (compactMeet_compl K L)).hom ≫ relativeSetRestriction (X := X) Set.subset_union_right := by
      simpa only [relativeSupportCochainMap,relativeCochainSetIso,eqToIso_refl,Iso.refl_hom,Category.comp_id] using he
    rw [he',HomologicalComplex.homologyMap_comp]
    rfl

set_option backward.isDefEq.respectTransparency false in
omit [T2Space X] in
lemma compactMVSecond_on_relative (K L : Compacts X) (n : ℕ) (a : relativeCohomology ((K : Set X)ᶜ) n)
    (b : relativeCohomology ((L : Set X)ᶜ) n) :
    let A := (K : Set X)ᶜ
    let B := (L : Set X)ᶜ
    let e := relativeCochainSetIso (compactJoin_compl K L)
    HomologicalComplex.homologyMap (relativeCohomologyMayerVietorisShortComplex A B).g n
      ((relativeMayerVietorisMiddleEquiv A B n).symm (a,b)) =
    HomologicalComplex.homologyMap (e.hom ≫ relativeInterCochainComparison A B) n
      (HomologicalComplex.homologyMap (relativeSupportCochainMap (X := X) (K : Set X) ((K⊔L : Compacts X) : Set X) le_sup_left) n a +
        HomologicalComplex.homologyMap (relativeSupportCochainMap (X := X) (L : Set X) ((K⊔L : Compacts X) : Set X) le_sup_right) n b) := by
  dsimp only
  rw [relativeMayerVietorisSecond_inclusions,HomologicalComplex.homologyMap_comp,CategoryTheory.comp_apply]
  apply congrArg (HomologicalComplex.homologyMap (relativeInterCochainComparison ((K : Set X)ᶜ) ((L : Set X)ᶜ)) n)
  rw [map_add]
  apply congrArg₂ (· + ·)
  · have he := relativeCochainSetIso_natural (compactJoin_compl K L) (rfl : (K : Set X)ᶜ = (K : Set X)ᶜ)
      (Set.compl_subset_compl.mpr (le_sup_left : K ≤ K⊔L)) Set.inter_subset_left
    have he' : relativeSupportCochainMap (X := X) (K : Set X) ((K⊔L : Compacts X) : Set X) le_sup_left ≫
      (relativeCochainSetIso (compactJoin_compl K L)).hom = relativeSetRestriction (X := X) Set.inter_subset_left := by
      simpa only [relativeSupportCochainMap,relativeCochainSetIso,eqToIso_refl,Iso.refl_hom,Category.id_comp] using he
    rw [←CategoryTheory.comp_apply,←HomologicalComplex.homologyMap_comp,he']
  · have he := relativeCochainSetIso_natural (compactJoin_compl K L) (rfl : (L : Set X)ᶜ = (L : Set X)ᶜ)
      (Set.compl_subset_compl.mpr (le_sup_right : L ≤ K⊔L)) Set.inter_subset_right
    have he' : relativeSupportCochainMap (X := X) (L : Set X) ((K⊔L : Compacts X) : Set X) le_sup_right ≫
      (relativeCochainSetIso (compactJoin_compl K L)).hom = relativeSetRestriction (X := X) Set.inter_subset_right := by
      simpa only [relativeSupportCochainMap,relativeCochainSetIso,eqToIso_refl,Iso.refl_hom,Category.id_comp] using he
    rw [←CategoryTheory.comp_apply,←HomologicalComplex.homologyMap_comp,he']

set_option backward.isDefEq.respectTransparency false in
theorem compactCohomologyMVFirst_on_relative (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (n : ℕ) (i : coverCompacts U V) (a : relativeCohomology (((coverAmbientLeft U V i ⊓ coverAmbientRight U V i : Compacts X) : Set X)ᶜ) n) :
    let W := U∩V
    let J := intersectCompactSupports U V i.1 i.2
    let K := coverAmbientLeft U V i
    let L := coverAmbientRight U V i
    let e := eqToIso (congrArg (fun J' : Compacts X => relativeCohomology ((J' : Set X)ᶜ) n) (congrFun (coverAmbientMeet_eq U V) i))
    let b := HomologicalComplex.homologyMap (relativeSupportCochainMap (X := X) ((K⊓L : Compacts X) : Set X) (K : Set X) inf_le_left) n a
    let c := HomologicalComplex.homologyMap (relativeSupportCochainMap (X := X) ((K⊓L : Compacts X) : Set X) (L : Set X) inf_le_right) n a
    compactCohomologyMVFirst U V hU hV n
      (compactRelativeCohomologyMap (X := TopCat.of W) (J : Set W) J.isCompact n ((openCompactCohomologyIso W (hU.inter hV) J n).hom (e.hom a))) =
      (compactRelativeCohomologyMap (X := TopCat.of U) (i.1 : Set U) i.1.isCompact n ((openCompactCohomologyIso U hU i.1 n).hom b),
        -(compactRelativeCohomologyMap (X := TopCat.of V) (i.2 : Set V) i.2.isCompact n ((openCompactCohomologyIso V hV i.2 n).hom c))) := by
  dsimp only
  rw [←compactCoverMV₁Equiv_of U V hU hV n i a]
  simp only [compactCohomologyMVFirst,exactTransportMap,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  rw [moduleFunctorDirectLimitMap_of']
  let K := coverAmbientLeft U V i
  let L := coverAmbientRight U V i
  let x := HomologicalComplex.homologyMap (compactMV₁Comparison (coverAmbientLeft U V) (coverAmbientRight U V) i) n a
  let y := HomologicalComplex.homologyMap (relativeCohomologyMayerVietorisShortComplex ((K : Set X)ᶜ) ((L : Set X)ᶜ)).f n x
  change compactCoverMV₂Equiv U V hU hV n (moduleFunctorDirectLimitOf _ i y) = _
  rw [compactCoverMV₂Equiv_of U V hU hV n i y]
  have h := compactMVFirst_on_relative K L n a
  change relativeMayerVietorisMiddleEquiv ((K : Set X)ᶜ) ((L : Set X)ᶜ) n y = _ at h
  rw [h]
  simp only [map_neg]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem compactCohomologyMVSecond_on_relative (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcov : U∪V = Set.univ)
    (n : ℕ) (i : coverCompacts U V) (a : relativeCohomology ((coverAmbientLeft U V i : Set X)ᶜ) n)
    (b : relativeCohomology ((coverAmbientRight U V i : Set X)ᶜ) n) :
    let K := coverAmbientLeft U V i
    let L := coverAmbientRight U V i
    compactCohomologyMVSecond U V hU hV hcov n
      (compactRelativeCohomologyMap (X := TopCat.of U) (i.1 : Set U) i.1.isCompact n ((openCompactCohomologyIso U hU i.1 n).hom a),
        compactRelativeCohomologyMap (X := TopCat.of V) (i.2 : Set V) i.2.isCompact n ((openCompactCohomologyIso V hV i.2 n).hom b)) =
      compactRelativeCohomologyMap (X := X) (K : Set X) K.isCompact n a +
        compactRelativeCohomologyMap (X := X) (L : Set X) L.isCompact n b := by
  let K := coverAmbientLeft U V i
  let L := coverAmbientRight U V i
  let x := (relativeMayerVietorisMiddleEquiv ((K : Set X)ᶜ) ((L : Set X)ᶜ) n).symm (a,b)
  have he := compactCoverMV₂Equiv_of U V hU hV n i x
  change _ = (compactRelativeCohomologyMap (X := TopCat.of U) (i.1 : Set U) i.1.isCompact n
    ((openCompactCohomologyIso U hU i.1 n).hom ((relativeMayerVietorisMiddleEquiv _ _ n) x).1),
      compactRelativeCohomologyMap (X := TopCat.of V) (i.2 : Set V) i.2.isCompact n
    ((openCompactCohomologyIso V hV i.2 n).hom ((relativeMayerVietorisMiddleEquiv _ _ n) x).2)) at he
  dsimp only [x] at he
  rw [LinearEquiv.apply_symm_apply] at he
  rw [←he]
  simp only [compactCohomologyMVSecond,exactTransportMap,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  rw [moduleFunctorDirectLimitMap_of']
  have h := compactMVSecond_on_relative K L n a b
  change HomologicalComplex.homologyMap (relativeCohomologyMayerVietorisShortComplex ((K : Set X)ᶜ) ((L : Set X)ᶜ)).g n x = _ at h
  change compactCoverMV₃Equiv U V hU hV hcov n (moduleFunctorDirectLimitOf _ i
    (HomologicalComplex.homologyMap (relativeCohomologyMayerVietorisShortComplex ((K : Set X)ᶜ) ((L : Set X)ᶜ)).g n x)) = _
  rw [h]
  let t := HomologicalComplex.homologyMap (relativeSupportCochainMap (K : Set X) ((K⊔L : Compacts X) : Set X) le_sup_left) n a +
    HomologicalComplex.homologyMap (relativeSupportCochainMap (L : Set X) ((K⊔L : Compacts X) : Set X) le_sup_right) n b
  change compactCoverMV₃Equiv U V hU hV hcov n (moduleFunctorDirectLimitOf _ i
    (HomologicalComplex.homologyMap (compactMV₃Comparison (coverAmbientLeft U V) (coverAmbientRight U V) i) n t)) = _
  rw [compactCoverMV₃Equiv_of U V hU hV hcov n i t]
  change compactRelativeCohomologyMap (X := X) ((K⊔L : Compacts X) : Set X) (K⊔L).isCompact n t = _
  dsimp only [t]
  rw [map_add]
  apply congrArg₂ (· + ·)
  · change (HomologicalComplex.homologyMap (relativeSupportCochainMap (K : Set X) ((K⊔L : Compacts X) : Set X) le_sup_left) n ≫
      HomologicalComplex.homologyMap (compactRelativeCochainMap ((K⊔L : Compacts X) : Set X) (K⊔L).isCompact) n) a = _
    rw [←HomologicalComplex.homologyMap_comp,relativeSupportCochainMap_compatible]
    rfl
  · change (HomologicalComplex.homologyMap (relativeSupportCochainMap (L : Set X) ((K⊔L : Compacts X) : Set X) le_sup_right) n ≫
      HomologicalComplex.homologyMap (compactRelativeCochainMap ((K⊔L : Compacts X) : Set X) (K⊔L).isCompact) n) b = _
    rw [←HomologicalComplex.homologyMap_comp,relativeSupportCochainMap_compatible]
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem compactCohomologyMVSecond_extension (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcov : U∪V = Set.univ)
    (n : ℕ) (a : compactlySupportedCohomology (TopCat.of U) n) (b : compactlySupportedCohomology (TopCat.of V) n) :
    compactCohomologyMVSecond U V hU hV hcov n (a,b) = compactSupportExtension U hU n a + compactSupportExtension V hV n b := by
  obtain ⟨K,hK,x,rfl⟩ := compactlySupportedCohomology_relative_surjective (TopCat.of U) n a
  obtain ⟨L,hL,y,rfl⟩ := compactlySupportedCohomology_relative_surjective (TopCat.of V) n b
  let i : coverCompacts U V := ⟨⟨K,hK⟩,⟨L,hL⟩⟩
  obtain ⟨a,ha⟩ := (openCompactCohomologyIso U hU i.1 n).toLinearEquiv.surjective x
  obtain ⟨b,hb⟩ := (openCompactCohomologyIso V hV i.2 n).toLinearEquiv.surjective y
  change (openCompactCohomologyIso U hU i.1 n).hom a = x at ha
  change (openCompactCohomologyIso V hV i.2 n).hom b = y at hb
  change compactCohomologyMVSecond U V hU hV hcov n
    (compactRelativeCohomologyMap (X := TopCat.of U) (i.1 : Set U) i.1.isCompact n x,
      compactRelativeCohomologyMap (X := TopCat.of V) (i.2 : Set V) i.2.isCompact n y) =
    compactSupportExtension U hU n (compactRelativeCohomologyMap (X := TopCat.of U) (i.1 : Set U) i.1.isCompact n x) +
      compactSupportExtension V hV n (compactRelativeCohomologyMap (X := TopCat.of V) (i.2 : Set V) i.2.isCompact n y)
  rw [←ha,←hb,compactCohomologyMVSecond_on_relative U V hU hV hcov n i a b,
    compactSupportExtension_on_relative U hU n i.1,compactSupportExtension_on_relative V hV n i.2]
  rw [show (openCompactCohomologyIso U hU i.1 n).inv ((openCompactCohomologyIso U hU i.1 n).hom a) = a from ConcreteCategory.congr_hom (openCompactCohomologyIso U hU i.1 n).hom_inv_id a,
    show (openCompactCohomologyIso V hV i.2 n).inv ((openCompactCohomologyIso V hV i.2 n).hom b) = b from ConcreteCategory.congr_hom (openCompactCohomologyIso V hV i.2 n).hom_inv_id b]
  rfl

end Novikov
