module

public import Novikov.CompactSupportOpenNaturality

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex TopologicalSpace
open scoped Classical Topology

namespace Novikov

universe u

variable {X : TopCat.{u}}

def ambientCompact (U : Set X) (K : Compacts U) : Compacts X :=
  K.map Subtype.val continuous_subtype_val

lemma ambientCompact_subset (U : Set X) (K : Compacts U) : (ambientCompact U K : Set X) ⊆ U := by
  rintro x ⟨y,hy,rfl⟩
  exact y.property

lemma ambientCompact_mono (U : Set X) {K L : Compacts U} (h : K ≤ L) : ambientCompact U K ≤ ambientCompact U L :=
  Set.image_mono h

lemma preimage_ambientCompact (U : Set X) (K : Compacts U) : (Subtype.val : U → X) ⁻¹' (ambientCompact U K : Set X) = K :=
  Set.preimage_image_eq _ Subtype.val_injective

abbrev cohomologySupportedIn (X : TopCat.{u}) (n : ℕ) (K : Set X) :=
  relativeCohomology (X := X) Kᶜ n

lemma ambientCompact_mapsTo_compl (U : Set X) (K : Compacts U) : Set.MapsTo (singularSubspaceIncl U)
    ((K : Set U)ᶜ) ((ambientCompact U K : Set X)ᶜ) := by
  have he := congrArg Set.compl (preimage_ambientCompact U K)
  change (Subtype.val : U → X) ⁻¹' ((ambientCompact U K : Set X)ᶜ) = (K : Set U)ᶜ at he
  intro x hx
  change x ∈ (Subtype.val : U → X) ⁻¹' ((ambientCompact U K : Set X)ᶜ)
  rw [he]
  exact hx

def openCompactChainMap (U : Set X) (K : Compacts U) :
    relativeSingularComplex (X := TopCat.of U) ((K : Set U)ᶜ) ⟶ relativeSingularComplex ((ambientCompact U K : Set X)ᶜ) :=
  relativePairComplexMap (singularSubspaceIncl U) _ _ (ambientCompact_mapsTo_compl U K)

set_option backward.isDefEq.respectTransparency false in
lemma relativePairComplexMap_subspace_quasiIso (U A : Set X) (K : Set U) (he : (Subtype.val : U → X) ⁻¹' A = K)
    (hK : Set.MapsTo (singularSubspaceIncl U) K A) (h : QuasiIso (relativeSubspaceComplexMap A U)) :
    QuasiIso (relativePairComplexMap (singularSubspaceIncl U) K A hK) := by
  subst K
  exact h

theorem openCompactChainMap_quasiIso [T2Space X] (U : Set X) (hU : IsOpen U) (K : Compacts U) : QuasiIso (openCompactChainMap U K) := by
  have hk : (Subtype.val : U → X) ⁻¹' ((ambientCompact U K : Set X)ᶜ) = (K : Set U)ᶜ :=
    congrArg Set.compl (preimage_ambientCompact U K)
  exact relativePairComplexMap_subspace_quasiIso U _ _ hk (ambientCompact_mapsTo_compl U K) (by
    have he : closure Uᶜ ⊆ interior ((ambientCompact U K : Set X)ᶜ) := by
      rw [hU.isClosed_compl.closure_eq,(ambientCompact U K).isCompact.isClosed.isOpen_compl.interior_eq]
      exact Set.compl_subset_compl.mpr (ambientCompact_subset U K)
    have hQ := relativeSingularExcision ((ambientCompact U K : Set X)ᶜ) Uᶜ he
    rwa [compl_compl] at hQ)

def openCompactCochainMap (U : Set X) (K : Compacts U) : relativeCochainComplex ((ambientCompact U K : Set X)ᶜ) ⟶
    relativeCochainComplex (X := TopCat.of U) ((K : Set U)ᶜ) :=
  dualRationalChainMap (openCompactChainMap U K)

def openCompactCohomologyIso [T2Space X] (U : Set X) (hU : IsOpen U) (K : Compacts U) (n : ℕ) :
    cohomologySupportedIn X n (ambientCompact U K) ≅ cohomologySupportedIn (TopCat.of U) n K := by
  have : QuasiIso (openCompactCochainMap U K) := dualRationalChainMap_quasiIso _ (openCompactChainMap_quasiIso U hU K)
  exact asIso (HomologicalComplex.homologyMap (openCompactCochainMap U K) n)

set_option backward.isDefEq.respectTransparency false in
lemma openCompactChainMap_natural (U : Set X) {K L : Compacts U} (h : K ≤ L) :
    openCompactChainMap U L ≫ relativePairComplexMap (𝟙 X) ((ambientCompact U L : Set X)ᶜ) ((ambientCompact U K : Set X)ᶜ)
        (Set.compl_subset_compl.mpr (ambientCompact_mono U h)) =
      relativePairComplexMap (𝟙 (TopCat.of U)) ((L : Set U)ᶜ) ((K : Set U)ᶜ) (Set.compl_subset_compl.mpr h) ≫ openCompactChainMap U K := by
  let m := singularSubspaceIncl U
  let K' := (ambientCompact U K : Set X)
  let L' := (ambientCompact U L : Set X)
  have h' : Set.MapsTo (𝟙 X) L'ᶜ K'ᶜ := Set.compl_subset_compl.mpr (ambientCompact_mono U h)
  have hUL : Set.MapsTo (𝟙 (TopCat.of U)) ((L : Set U)ᶜ) ((K : Set U)ᶜ) := Set.compl_subset_compl.mpr h
  have h₁ := relativePairComplexMap_comp m (𝟙 X) ((L : Set U)ᶜ) L'ᶜ K'ᶜ (ambientCompact_mapsTo_compl U L) h'
  have h₂ := relativePairComplexMap_comp (𝟙 (TopCat.of U)) m ((L : Set U)ᶜ) ((K : Set U)ᶜ) K'ᶜ hUL (ambientCompact_mapsTo_compl U K)
  have he (f g : TopCat.of U ⟶ X) (hfg : f = g) (hf : Set.MapsTo f ((L : Set U)ᶜ) K'ᶜ)
      (hg : Set.MapsTo g ((L : Set U)ᶜ) K'ᶜ) :
      relativePairComplexMap f ((L : Set U)ᶜ) K'ᶜ hf = relativePairComplexMap g ((L : Set U)ᶜ) K'ᶜ hg := by
    subst g
    rfl
  exact h₁.symm.trans ((he _ _ ((Category.comp_id m).trans (Category.id_comp m).symm) _ _).trans h₂)

set_option backward.isDefEq.respectTransparency false in
lemma openCompactCochainMap_natural (U : Set X) {K L : Compacts U} (h : K ≤ L) :
    relativeSupportCochainMap (X := X) (ambientCompact U K : Set X) (ambientCompact U L : Set X) (ambientCompact_mono U h) ≫ openCompactCochainMap U L =
      openCompactCochainMap U K ≫ relativeSupportCochainMap (X := TopCat.of U) K L h := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro c
  let m := singularSubspaceIncl U
  let K' := (ambientCompact U K : Set X)
  let L' := (ambientCompact U L : Set X)
  change φ (relativePairDegreeMap (𝟙 X) L'ᶜ K'ᶜ n (relativePairDegreeMap m ((L : Set U)ᶜ) L'ᶜ n c)) =
    φ (relativePairDegreeMap m ((K : Set U)ᶜ) K'ᶜ n (relativePairDegreeMap (𝟙 (TopCat.of U)) ((L : Set U)ᶜ) ((K : Set U)ᶜ) n c))
  have he := openCompactChainMap_natural U h
  exact congrArg φ (ConcreteCategory.congr_hom (congrArg (fun f : relativeSingularComplex (X := TopCat.of U) ((L : Set U)ᶜ) ⟶ relativeSingularComplex K'ᶜ => f.f n) he) c)

set_option backward.isDefEq.respectTransparency false in
lemma openCompactCohomologyIso_natural [T2Space X] (U : Set X) (hU : IsOpen U) {K L : Compacts U} (h : K ≤ L) (n : ℕ) :
    HomologicalComplex.homologyMap (relativeSupportCochainMap (X := X) (ambientCompact U K : Set X) (ambientCompact U L : Set X) (ambientCompact_mono U h)) n ≫
        (openCompactCohomologyIso U hU L n).hom = (openCompactCohomologyIso U hU K n).hom ≫
          HomologicalComplex.homologyMap (relativeSupportCochainMap (X := TopCat.of U) K L h) n := by
  change _ ≫ HomologicalComplex.homologyMap (openCompactCochainMap U L) n = HomologicalComplex.homologyMap (openCompactCochainMap U K) n ≫ _
  rw [←HomologicalComplex.homologyMap_comp,←HomologicalComplex.homologyMap_comp,openCompactCochainMap_natural U h]

set_option backward.isDefEq.respectTransparency false in
lemma openCompactCohomologyIso_inv_natural [T2Space X] (U : Set X) (hU : IsOpen U) {K L : Compacts U} (h : K ≤ L) (n : ℕ) :
    HomologicalComplex.homologyMap (relativeSupportCochainMap (X := TopCat.of U) K L h) n ≫ (openCompactCohomologyIso U hU L n).inv =
      (openCompactCohomologyIso U hU K n).inv ≫
        HomologicalComplex.homologyMap (relativeSupportCochainMap (X := X) (ambientCompact U K : Set X) (ambientCompact U L : Set X) (ambientCompact_mono U h)) n := by
  rw [←cancel_mono (openCompactCohomologyIso U hU L n).hom,Category.assoc,Iso.inv_hom_id,Category.comp_id,
    Category.assoc,openCompactCohomologyIso_natural U hU h n,←Category.assoc,Iso.inv_hom_id,Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
def compactSupportExtensionFromColimit [T2Space X] (U : Set X) (hU : IsOpen U) (n : ℕ) :
    compactSupportColimit (TopCat.of U) n →ₗ[ℚ] compactlySupportedCohomology X n :=
  Module.DirectLimit.lift ℚ (Compacts U) _ (compactSupportCohomologySystem (TopCat.of U) n)
    (fun K => ((openCompactCohomologyIso U hU K n).inv ≫ compactRelativeCohomologyMap (X := X) (ambientCompact U K : Set X) (ambientCompact U K).isCompact n).hom)
    (by
      intro K L h a
      let K' := ambientCompact U K
      let L' := ambientCompact U L
      have he := congrArg (fun f => HomologicalComplex.homologyMap f n) (relativeSupportCochainMap_compatible (X := X) (K' : Set X) (L' : Set X) K'.isCompact L'.isCompact (ambientCompact_mono U h))
      rw [HomologicalComplex.homologyMap_comp] at he
      change HomologicalComplex.homologyMap (relativeSupportCochainMap (X := X) (ambientCompact U K : Set X) (ambientCompact U L : Set X) (ambientCompact_mono U h)) n ≫
        compactRelativeCohomologyMap (X := X) (L' : Set X) L'.isCompact n = compactRelativeCohomologyMap (X := X) (K' : Set X) K'.isCompact n at he
      have hh := openCompactCohomologyIso_inv_natural U hU h n
      have hc := Category.assoc (HomologicalComplex.homologyMap (relativeSupportCochainMap (X := TopCat.of U) K L h) n)
        (openCompactCohomologyIso U hU L n).inv (compactRelativeCohomologyMap (X := X) (L' : Set X) L'.isCompact n)
      rw [hh,Category.assoc,he] at hc
      exact ConcreteCategory.congr_hom hc.symm a)

def compactSupportExtension [T2Space X] (U : Set X) (hU : IsOpen U) (n : ℕ) :
    compactlySupportedCohomology (TopCat.of U) n →ₗ[ℚ] compactlySupportedCohomology X n :=
  (compactSupportExtensionFromColimit U hU n).comp (compactSupportColimitEquiv (TopCat.of U) n).symm.toLinearMap

set_option backward.isDefEq.respectTransparency false in
lemma compactSupportExtension_on_relative [T2Space X] (U : Set X) (hU : IsOpen U) (n : ℕ)
    (K : Compacts U) (a : cohomologySupportedIn (TopCat.of U) n K) :
    compactSupportExtension U hU n (compactRelativeCohomologyMap (X := TopCat.of U) (K : Set U) K.isCompact n a) =
      compactRelativeCohomologyMap (X := X) (ambientCompact U K : Set X) (ambientCompact U K).isCompact n ((openCompactCohomologyIso U hU K n).inv a) := by
  let i := Module.DirectLimit.of ℚ (Compacts U) _ (compactSupportCohomologySystem (TopCat.of U) n) K a
  have hi : compactSupportColimitEquiv (TopCat.of U) n i = compactRelativeCohomologyMap (X := TopCat.of U) (K : Set U) K.isCompact n a := by
    simp only [compactSupportColimitEquiv,LinearEquiv.ofBijective_apply,i,compactSupportColimitMap,Module.DirectLimit.lift_of]
  rw [←hi]
  simp only [compactSupportExtension,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,compactSupportExtensionFromColimit,i,
    Module.DirectLimit.lift_of]
  rfl

end Novikov
