module

public import Novikov.CompactSupportColimit

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex TopologicalSpace
open scoped Classical Simplicial BigOperators Topology

namespace Novikov

universe u

variable {X : TopCat.{u}}

lemma freeSimplicialMap_id_apply (S : SSet.{u}) (n : ℕ) (c : freeSimplicialChain S n) : freeSimplicialMap (𝟙 S) n c = c := by
  rw [freeSimplicialMap_eq_mapDomain]
  change Finsupp.mapDomain id c = c
  exact Finsupp.mapDomain_id

lemma relativePairDegreeMap_id_project (A B : Set X) (h : A ⊆ B) (n : ℕ) (c : freeSimplicialChain (TopCat.toSSet.obj X) n) :
    relativePairDegreeMap (𝟙 X) A B n (relativeSingularProject A n c) = relativeSingularProject B n c := by
  have hm : Set.MapsTo (𝟙 X) A B := h
  rw [relativePairDegreeMap_project (𝟙 X) A B hm,TopCat.toSSet.map_id,freeSimplicialMap_id_apply]

lemma relativeSubspaceMap_support_square (U K L : Set X) (h : K ⊆ L) (n : ℕ)
    (c : relativeSingularDegree (X := TopCat.of U) ((Subtype.val : U → X) ⁻¹' Lᶜ) n) :
    relativePairDegreeMap (𝟙 X) Lᶜ Kᶜ n (relativeSubspaceMap Lᶜ U n c) =
      relativeSubspaceMap Kᶜ U n (relativePairDegreeMap (𝟙 (TopCat.of U)) ((Subtype.val : U → X) ⁻¹' Lᶜ) ((Subtype.val : U → X) ⁻¹' Kᶜ) n c) := by
  let A := (Subtype.val : U → X) ⁻¹' Lᶜ
  let B := (Subtype.val : U → X) ⁻¹' Kᶜ
  have hLK : Lᶜ ⊆ Kᶜ := Set.compl_subset_compl.mpr h
  have hAB : A ⊆ B := Set.preimage_mono hLK
  rw [←basisProjection_retract (singularInside (X := TopCat.of U) A n) c,relativeSubspaceMap_project,
    relativePairDegreeMap_id_project _ _ hLK,relativePairDegreeMap_id_project _ _ hAB,relativeSubspaceMap_project]

set_option backward.isDefEq.respectTransparency false in
lemma compactSupportRelativeRestriction_natural (U K L : Set X) (h : K ⊆ L) :
    relativeSupportCochainMap K L h ≫ compactSupportRelativeRestriction X U L =
      compactSupportRelativeRestriction X U K ≫
        relativeSupportCochainMap (X := TopCat.of U) ((Subtype.val : U → X) ⁻¹' K) ((Subtype.val : U → X) ⁻¹' L) (Set.preimage_mono h) := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  change Module.Dual ℚ (relativeSingularDegree Kᶜ n) at φ
  apply LinearMap.ext
  intro c
  change φ (relativePairDegreeMap (𝟙 X) Lᶜ Kᶜ n (relativeSubspaceMap Lᶜ U n c)) =
    φ (relativeSubspaceMap Kᶜ U n (relativePairDegreeMap (𝟙 (TopCat.of U)) ((Subtype.val : U → X) ⁻¹' Lᶜ) ((Subtype.val : U → X) ⁻¹' Kᶜ) n c))
  exact congrArg φ (relativeSubspaceMap_support_square U K L h n c)

set_option backward.isDefEq.respectTransparency false in
lemma compactSupportRelativeExcision_natural (U K L : Set X) [T2Space X] (hU : IsOpen U) (hK : IsCompact K) (hL : IsCompact L)
    (hKU : K ⊆ U) (hLU : L ⊆ U) (h : K ⊆ L) (n : ℕ) :
    HomologicalComplex.homologyMap (relativeSupportCochainMap K L h) n ≫ (compactSupportRelativeExcision X U L hU hL hLU n).hom =
      (compactSupportRelativeExcision X U K hU hK hKU n).hom ≫
        HomologicalComplex.homologyMap (relativeSupportCochainMap (X := TopCat.of U) ((Subtype.val : U → X) ⁻¹' K) ((Subtype.val : U → X) ⁻¹' L) (Set.preimage_mono h)) n := by
  change HomologicalComplex.homologyMap (relativeSupportCochainMap K L h) n ≫ HomologicalComplex.homologyMap (compactSupportRelativeRestriction X U L) n =
    HomologicalComplex.homologyMap (compactSupportRelativeRestriction X U K) n ≫ _
  rw [←HomologicalComplex.homologyMap_comp,←HomologicalComplex.homologyMap_comp,compactSupportRelativeRestriction_natural U K L h]

end Novikov
