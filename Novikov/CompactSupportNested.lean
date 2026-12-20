module

public import Novikov.CompactSupportCapNaturality
public import Novikov.MayerVietorisInclusions
public import Novikov.CompactCoverSupports
public import Novikov.MayerVietorisTransition

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex TopologicalSpace
open scoped Classical Topology

namespace Novikov

universe u

variable {X : TopCat.{u}} [T2Space X]

set_option backward.isDefEq.respectTransparency false in
omit [T2Space X] in
lemma compactHomologyClasses_ext {d : ℕ} {z w : CompactHomologyClasses X d} (h : ∀ K, z.value K = w.value K) : z = w := by
  cases z
  cases w
  congr
  funext K
  exact h K

omit [T2Space X] in
def nestedOpenHomeomorph (U W : Set X) (h : W ⊆ U) : W ≃ₜ ((Subtype.val : U → X) ⁻¹' W) where
  toFun x := ⟨⟨x.1,h x.2⟩,x.2⟩
  invFun x := ⟨x.1.1,x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk (fun x => h x.2)).subtype_mk (fun x => x.2)
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk (fun x => x.2)

omit [T2Space X] in
def nestedCompact (U W : Set X) (h : W ⊆ U) (K : Compacts W) : Compacts U :=
  K.map (Set.inclusion h) (continuous_subtype_val.subtype_mk (fun x => h x.2))

omit [T2Space X] in
lemma ambientCompact_nestedCompact (U W : Set X) (h : W ⊆ U) (K : Compacts W) :
    ambientCompact U (nestedCompact U W h K) = ambientCompact W K := by
  ext x
  constructor
  · rintro ⟨y,⟨w,hw,rfl⟩,rfl⟩
    exact ⟨w,hw,rfl⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨_,⟨w,hw,rfl⟩,rfl⟩

omit [T2Space X] in
lemma nestedCompact_preimage (U W : Set X) (h : W ⊆ U) (K : Compacts W) :
    (Set.inclusion h) ⁻¹' (nestedCompact U W h K : Set U) = (K : Set W) :=
  Set.preimage_image_eq _ (Set.inclusion_injective h)

omit [T2Space X] in
lemma nestedCompact_mapsTo_compl (U W : Set X) (h : W ⊆ U) (K : Compacts W) :
    Set.MapsTo (singularSubspaceInclusion h) ((K : Set W)ᶜ) ((nestedCompact U W h K : Set U)ᶜ) := by
  intro x hx hh
  have he : x ∈ (Set.inclusion h) ⁻¹' (nestedCompact U W h K : Set U) := hh
  rw [nestedCompact_preimage] at he
  exact hx he

def nestedCompactChainMap (U W : Set X) (h : W ⊆ U) (K : Compacts W) :
    relativeSingularComplex (X := TopCat.of W) ((K : Set W)ᶜ) ⟶
      relativeSingularComplex (X := TopCat.of U) ((nestedCompact U W h K : Set U)ᶜ) :=
  relativePairComplexMap (singularSubspaceInclusion h) _ _ (nestedCompact_mapsTo_compl U W h K)

set_option backward.isDefEq.respectTransparency false in
omit [T2Space X] in
lemma relativeChainSetIso_eq {A B : Set X} (h : A = B) (hAB : Set.MapsTo (𝟙 X : X ⟶ X) A B) :
    (eqToIso (congrArg (relativeSingularComplex (X := X)) h)).hom = relativePairComplexMap (𝟙 X) A B hAB := by
  subst B
  simp [relativePairComplexMap_id]

set_option backward.isDefEq.respectTransparency false in
omit [T2Space X] in
lemma nestedCompactChainMap_comp (U W : Set X) (h : W ⊆ U) (K : Compacts W) :
    nestedCompactChainMap U W h K ≫ openCompactChainMap U (nestedCompact U W h K) =
    openCompactChainMap W K ≫ (eqToIso (congrArg (fun J : Compacts X => relativeSingularComplex ((J : Set X)ᶜ))
      (ambientCompact_nestedCompact U W h K).symm)).hom := by
  let e := ambientCompact_nestedCompact U W h K
  have hA : Set.MapsTo (𝟙 X : X ⟶ X) ((ambientCompact W K : Set X)ᶜ) ((ambientCompact U (nestedCompact U W h K) : Set X)ᶜ) := by
    change ((ambientCompact W K : Set X)ᶜ) ⊆ ((ambientCompact U (nestedCompact U W h K) : Set X)ᶜ)
    rw [e]
  have he := relativeChainSetIso_eq (congrArg (fun J : Compacts X => (J : Set X)ᶜ) e.symm) hA
  have he' : (eqToIso (congrArg (fun J : Compacts X => relativeSingularComplex ((J : Set X)ᶜ)) e.symm)).hom =
      relativePairComplexMap (𝟙 X) ((ambientCompact W K : Set X)ᶜ) ((ambientCompact U (nestedCompact U W h K) : Set X)ᶜ) hA := he
  rw [he']
  unfold nestedCompactChainMap openCompactChainMap
  rw [←relativePairComplexMap_comp,←relativePairComplexMap_comp]
  have hfg : singularSubspaceInclusion h ≫ singularSubspaceIncl U = singularSubspaceIncl W ≫ 𝟙 X :=
    (singularSubspaceInclusion_comp h).trans (Category.comp_id _).symm
  congr

set_option backward.isDefEq.respectTransparency false in
theorem nestedCompactChainMap_quasiIso (U W : Set X) (hU : IsOpen U) (hW : IsOpen W) (h : W ⊆ U) (K : Compacts W) :
    QuasiIso (nestedCompactChainMap U W h K) := by
  have h1 := openCompactChainMap_quasiIso U hU (nestedCompact U W h K)
  apply (_root_.quasiIso_iff_comp_right (nestedCompactChainMap U W h K) (openCompactChainMap U (nestedCompact U W h K))).mp
  rw [nestedCompactChainMap_comp]
  have h2 := openCompactChainMap_quasiIso W hW K
  infer_instance

set_option backward.isDefEq.respectTransparency false in
omit [T2Space X] in
lemma relativeChainSetIso_homology_value {d : ℕ} (z : CompactHomologyClasses X d) {J L : Compacts X} (h : J = L) :
    HomologicalComplex.homologyMap (eqToIso (congrArg (fun K : Compacts X => relativeSingularComplex ((K : Set X)ᶜ)) h)).hom d (z.value J) =
      z.value L := by
  subst L
  simp

set_option backward.isDefEq.respectTransparency false in
omit [T2Space X] in
lemma relativeChainSetIso_dual_homology {J L : Compacts X} (h : J = L) (n : ℕ) :
    HomologicalComplex.homologyMap (dualRationalChainMap (eqToIso (congrArg (fun K : Compacts X => relativeSingularComplex ((K : Set X)ᶜ)) h)).hom) n =
      (eqToIso (congrArg (fun K : Compacts X => relativeCohomology ((K : Set X)ᶜ) n) h.symm)).hom := by
  subst L
  simp [dualRationalChainMap_id]

set_option backward.isDefEq.respectTransparency false in
lemma nestedCompactHomology_natural {d : ℕ} (z : CompactHomologyClasses X d) (U W : Set X) (hU : IsOpen U) (hW : IsOpen W)
    (h : W ⊆ U) (K : Compacts W) :
    HomologicalComplex.homologyMap (nestedCompactChainMap U W h K) d ((z.restrict W hW).value K) =
      (z.restrict U hU).value (nestedCompact U W h K) := by
  let L := nestedCompact U W h K
  let e := ambientCompact_nestedCompact U W h K
  let C := (eqToIso (congrArg (fun K : Compacts X => relativeSingularComplex ((K : Set X)ᶜ)) e.symm)).hom
  let f := nestedCompactChainMap U W h K
  have hcomp : f ≫ openCompactChainMap U L = openCompactChainMap W K ≫ C := nestedCompactChainMap_comp U W h K
  apply (openCompactHomologyIso U hU L d).toLinearEquiv.injective
  change HomologicalComplex.homologyMap (openCompactChainMap U L) d (HomologicalComplex.homologyMap f d ((z.restrict W hW).value K)) =
    (openCompactHomologyIso U hU L d).hom ((openCompactHomologyIso U hU L d).inv (z.value (ambientCompact U L)))
  rw [←CategoryTheory.comp_apply,←HomologicalComplex.homologyMap_comp,hcomp,HomologicalComplex.homologyMap_comp,CategoryTheory.comp_apply]
  change HomologicalComplex.homologyMap C d ((openCompactHomologyIso W hW K d).hom ((openCompactHomologyIso W hW K d).inv (z.value (ambientCompact W K)))) = _
  rw [show (openCompactHomologyIso W hW K d).hom ((openCompactHomologyIso W hW K d).inv _) = z.value (ambientCompact W K) from ConcreteCategory.congr_hom (openCompactHomologyIso W hW K d).inv_hom_id _,
    show (openCompactHomologyIso U hU L d).hom ((openCompactHomologyIso U hU L d).inv _) = z.value (ambientCompact U L) from ConcreteCategory.congr_hom (openCompactHomologyIso U hU L d).inv_hom_id _]
  exact relativeChainSetIso_homology_value z e.symm

set_option backward.isDefEq.respectTransparency false in
lemma nestedCompactCohomology_natural (U W : Set X) (hU : IsOpen U) (hW : IsOpen W) (h : W ⊆ U)
    (K : Compacts W) (q : ℕ) (a : relativeCohomology ((ambientCompact W K : Set X)ᶜ) q) :
    let L := nestedCompact U W h K
    let E := eqToIso (congrArg (fun K : Compacts X => relativeCohomology ((K : Set X)ᶜ) q) (ambientCompact_nestedCompact U W h K).symm)
    HomologicalComplex.homologyMap (dualRationalChainMap (nestedCompactChainMap U W h K)) q ((openCompactCohomologyIso U hU L q).hom (E.hom a)) =
      (openCompactCohomologyIso W hW K q).hom a := by
  let L := nestedCompact U W h K
  let e := ambientCompact_nestedCompact U W h K
  let C := (eqToIso (congrArg (fun K : Compacts X => relativeSingularComplex ((K : Set X)ᶜ)) e.symm)).hom
  let f := nestedCompactChainMap U W h K
  have hcomp : f ≫ openCompactChainMap U L = openCompactChainMap W K ≫ C := nestedCompactChainMap_comp U W h K
  let E := eqToIso (congrArg (fun K : Compacts X => relativeCohomology ((K : Set X)ᶜ) q) e.symm)
  change HomologicalComplex.homologyMap (dualRationalChainMap f) q
    (HomologicalComplex.homologyMap (dualRationalChainMap (openCompactChainMap U L)) q (E.hom a)) = _
  rw [←CategoryTheory.comp_apply,←HomologicalComplex.homologyMap_comp,←dualRationalChainMap_comp,hcomp,
    dualRationalChainMap_comp,HomologicalComplex.homologyMap_comp,CategoryTheory.comp_apply]
  rw [relativeChainSetIso_dual_homology e.symm q]
  have he : (eqToIso (congrArg (fun K : Compacts X => relativeCohomology ((K : Set X)ᶜ) q) e)).hom (E.hom a) = a := by
    exact ConcreteCategory.congr_hom E.hom_inv_id a
  rw [he]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma nestedRelativeCap_natural {d : ℕ} (z : CompactHomologyClasses X d) (U W : Set X)
    (hU : IsOpen U) (hW : IsOpen W) (h : W ⊆ U) (p q : ℕ) (hpq : p+q=d)
    (K : Compacts W) (b : relativeCohomology (X := TopCat.of U) ((nestedCompact U W h K : Set U)ᶜ) q) :
    let L := nestedCompact U W h K
    let f := nestedCompactChainMap U W h K
    rationalHomologyMap (singularSubspaceInclusion h) p
      (relativeCapProduct (X := TopCat.of W) ((K : Set W)ᶜ) p q d hpq ((z.restrict W hW).value K)
        (HomologicalComplex.homologyMap (dualRationalChainMap f) q b)) =
      relativeCapProduct (X := TopCat.of U) ((L : Set U)ᶜ) p q d hpq ((z.restrict U hU).value L) b := by
  let L := nestedCompact U W h K
  let f := nestedCompactChainMap U W h K
  have hz : HomologicalComplex.homologyMap f d ((z.restrict W hW).value K) = (z.restrict U hU).value L :=
    nestedCompactHomology_natural z U W hU hW h K
  have hn := relativeCapProduct_natural (X := TopCat.of W) (Y := TopCat.of U) (singularSubspaceInclusion h) ((K : Set W)ᶜ) ((L : Set U)ᶜ)
    (nestedCompact_mapsTo_compl U W h K) p q d hpq ((z.restrict W hW).value K) b
  change rationalHomologyMap (singularSubspaceInclusion h) p
    (relativeCapProduct (X := TopCat.of W) ((K : Set W)ᶜ) p q d hpq ((z.restrict W hW).value K)
      (HomologicalComplex.homologyMap (dualRationalChainMap f) q b)) =
    relativeCapProduct (X := TopCat.of U) ((L : Set U)ᶜ) p q d hpq (HomologicalComplex.homologyMap f d ((z.restrict W hW).value K)) b at hn
  rw [hz] at hn
  exact hn

set_option backward.isDefEq.respectTransparency false in
theorem nestedCompactCap_natural {d : ℕ} (z : CompactHomologyClasses X d) (U W : Set X)
    (hU : IsOpen U) (hW : IsOpen W) (h : W ⊆ U) (p q : ℕ) (hpq : p+q=d)
    (K : Compacts W) (a : relativeCohomology ((ambientCompact W K : Set X)ᶜ) q) :
    let L := nestedCompact U W h K
    let E := eqToIso (congrArg (fun K : Compacts X => relativeCohomology ((K : Set X)ᶜ) q) (ambientCompact_nestedCompact U W h K).symm)
    rationalHomologyMap (singularSubspaceInclusion h) p
      (compactSupportCap (X := TopCat.of W) (z.restrict W hW) p q hpq
        (compactRelativeCohomologyMap (X := TopCat.of W) (K : Set W) K.isCompact q ((openCompactCohomologyIso W hW K q).hom a))) =
      compactSupportCap (X := TopCat.of U) (z.restrict U hU) p q hpq
        (compactRelativeCohomologyMap (X := TopCat.of U) (L : Set U) L.isCompact q ((openCompactCohomologyIso U hU L q).hom (E.hom a))) := by
  dsimp only
  rw [compactSupportCap_on_relative,compactSupportCap_on_relative]
  have ha := nestedCompactCohomology_natural U W hU hW h K q a
  let L := nestedCompact U W h K
  let E := eqToIso (congrArg (fun K : Compacts X => relativeCohomology ((K : Set X)ᶜ) q) (ambientCompact_nestedCompact U W h K).symm)
  let b := (openCompactCohomologyIso U hU L q).hom (E.hom a)
  change HomologicalComplex.homologyMap (dualRationalChainMap (nestedCompactChainMap U W h K)) q b = _ at ha
  change _ = relativeCapProduct (X := TopCat.of U) ((L : Set U)ᶜ) p q d hpq ((z.restrict U hU).value L) b
  rw [←ha]
  exact nestedRelativeCap_natural z U W hU hW h p q hpq K b

end Novikov
