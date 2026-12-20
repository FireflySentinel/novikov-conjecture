module

public import Novikov.SingularSubspace

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open scoped Classical Simplicial BigOperators Topology

namespace Novikov

universe u v

variable {X : TopCat.{u}}

def relativeSubspaceMap (A B : Set X) (n : ℕ) :
    relativeSingularDegree (X := TopCat.of B) ((Subtype.val : B → X) ⁻¹' A) n →ₗ[ℚ] relativeSingularDegree A n :=
  basisQuotientMap _ _ (freeSimplicialMap (singularSubspaceMap B) n)

lemma singularSubspaceMap_preserves_inside (A B : Set X) (n : ℕ)
    (c : freeSimplicialChain (TopCat.toSSet.obj (TopCat.of B)) n)
    (hc : c ∈ Finsupp.supported ℚ ℚ (singularInside (X := TopCat.of B) ((Subtype.val : B → X) ⁻¹' A) n)) :
    freeSimplicialMap (singularSubspaceMap B) n c ∈ Finsupp.supported ℚ ℚ (singularInside A n) := by
  rw [Finsupp.mem_supported]
  intro s hs
  obtain ⟨t,ht,rfl⟩ := freeSimplicialMap_support _ _ _ _ hs
  exact (singularSubspaceMap_inside_iff A B n t).mp ((Finsupp.mem_supported ℚ c).mp hc ht)

lemma relativeSubspaceMap_project (A B : Set X) (n : ℕ)
    (c : freeSimplicialChain (TopCat.toSSet.obj (TopCat.of B)) n) :
    relativeSubspaceMap A B n (relativeSingularProject (X := TopCat.of B) ((Subtype.val : B → X) ⁻¹' A) n c) =
      relativeSingularProject A n (freeSimplicialMap (singularSubspaceMap B) n c) :=
  basisQuotientMap_project _ _ _ (singularSubspaceMap_preserves_inside A B n) c

lemma relativeSubspaceMap_boundary (A B : Set X) (n : ℕ)
    (c : relativeSingularDegree (X := TopCat.of B) ((Subtype.val : B → X) ⁻¹' A) (n+1)) :
    relativeSingularBoundary A n (relativeSubspaceMap A B (n+1) c) =
      relativeSubspaceMap A B n (relativeSingularBoundary (X := TopCat.of B) ((Subtype.val : B → X) ⁻¹' A) n c) := by
  rw [←basisProjection_retract (singularInside (X := TopCat.of B) ((Subtype.val : B → X) ⁻¹' A) (n+1)) c,
    relativeSubspaceMap_project,relativeSingularBoundary_project,relativeSingularBoundary_project,
    relativeSubspaceMap_project,freeSimplicialMap_boundary]

def relativeSubspaceComplexMap (A B : Set X) :
    relativeSingularComplex (X := TopCat.of B) ((Subtype.val : B → X) ⁻¹' A) ⟶ relativeSingularComplex A :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (relativeSubspaceMap A B n)) (by
    intro n
    rw [relativeSingularComplex_d,relativeSingularComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact relativeSubspaceMap_boundary A B n)

lemma relativeSubspaceMap_coe (A B : Set X) (n : ℕ)
    (c : relativeSingularDegree (X := TopCat.of B) ((Subtype.val : B → X) ⁻¹' A) n) :
    (relativeSubspaceMap A B n c).1 = freeSimplicialMap (singularSubspaceMap B) n c.1 := by
  have h : freeSimplicialMap (singularSubspaceMap B) n c.1 ∈ relativeSingularDegree A n := by
    rw [Finsupp.mem_supported]
    intro s hs
    obtain ⟨t,ht,rfl⟩ := freeSimplicialMap_support _ _ _ _ hs
    exact fun h => (Finsupp.mem_supported ℚ c.1).mp c.2 ht ((singularSubspaceMap_inside_iff A B n t).mpr h)
  change (basisProjection (singularInside A n) (freeSimplicialMap (singularSubspaceMap B) n c.1)).1 = _
  exact congrArg Subtype.val (basisProjection_retract (singularInside A n) ⟨_,h⟩)

lemma relativeSubspaceMap_injective (A B : Set X) (n : ℕ) : Function.Injective (relativeSubspaceMap A B n) := by
  intro c d h
  apply Subtype.ext
  have h' := congrArg Subtype.val h
  rw [relativeSubspaceMap_coe,relativeSubspaceMap_coe,freeSimplicialMap_eq_mapDomain,freeSimplicialMap_eq_mapDomain] at h'
  exact Finsupp.mapDomain_injective (singularSubspaceMap_injective B n) h'

lemma relativeSubspaceMap_small (A B : Set X) {ι : Type v} (U : ι → Set X) (n : ℕ)
    (c : relativeSingularDegree (X := TopCat.of B) ((Subtype.val : B → X) ⁻¹' A) n)
    (hc : c ∈ relativeSmallSubmodule (X := TopCat.of B) ((Subtype.val : B → X) ⁻¹' A) (fun i => (Subtype.val : B → X) ⁻¹' U i) n) :
    relativeSubspaceMap A B n c ∈ relativeSmallSubmodule A U n := by
  change c.1 ∈ smallSingularSubmodule _ _ at hc
  change (relativeSubspaceMap A B n c).1 ∈ smallSingularSubmodule U n
  rw [relativeSubspaceMap_coe,mem_smallSingularSubmodule]
  intro s hs
  obtain ⟨t,ht,rfl⟩ := freeSimplicialMap_support _ _ _ _ hs
  exact (singularSubspaceMap_small_iff B U n t).mp ((mem_smallSingularSubmodule _ _ _).mp hc t ht)

def relativeSmallSubspaceMap (A B : Set X) {ι : Type v} (U : ι → Set X) (n : ℕ) :
    relativeSmallSubmodule (X := TopCat.of B) ((Subtype.val : B → X) ⁻¹' A) (fun i => (Subtype.val : B → X) ⁻¹' U i) n →ₗ[ℚ]
      relativeSmallSubmodule A U n :=
  (relativeSubspaceMap A B n).restrict (relativeSubspaceMap_small A B U n)

def relativeSmallSubspaceComplexMap (A B : Set X) {ι : Type v} (U : ι → Set X) :
    relativeSmallComplex (X := TopCat.of B) ((Subtype.val : B → X) ⁻¹' A) (fun i => (Subtype.val : B → X) ⁻¹' U i) ⟶
      relativeSmallComplex A U :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (relativeSmallSubspaceMap A B U n)) (by
    intro n
    rw [relativeSmallComplex_d,relativeSmallComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact relativeSubspaceMap_boundary A B n c.1)

lemma relativeSmallSubspaceMap_bijective (A B : Set X) {ι : Type v} (U : ι → Set X)
    (hU : ∀ i, U i ⊆ A ∨ U i ⊆ B) (n : ℕ) : Function.Bijective (relativeSmallSubspaceMap A B U n) := by
  constructor
  · intro c d h
    apply Subtype.ext
    exact relativeSubspaceMap_injective A B n (congrArg Subtype.val h)
  · intro c
    let f := (singularSubspaceMap B).app (op ⦋n⦌)
    have hf := singularSubspaceMap_injective B n
    have hc : c.1.1 ∈ smallSingularSubmodule U n := c.2
    have hfin : ↑c.1.1.support ⊆ Set.range f := by
      intro s hs
      obtain ⟨i,hi⟩ := (mem_smallSingularSubmodule U n c.1.1).mp hc s hs
      rcases hU i with hA | hB
      · exact False.elim ((Finsupp.mem_supported ℚ c.1.1).mp c.1.2 hs (hi.trans hA))
      · exact singularSubspaceMap_exists_lift B n s (hi.trans hB)
    let d := Finsupp.comapDomain f c.1.1 hf.injOn
    have hd : Finsupp.mapDomain f d = c.1.1 := Finsupp.mapDomain_comapDomain f hf c.1.1 hfin
    have hsupport : ∀ t ∈ d.support, f t ∈ c.1.1.support := by
      intro t ht
      rw [Finsupp.mem_support_iff] at ht ⊢
      exact ht
    have hout : d ∈ relativeSingularDegree (X := TopCat.of B) ((Subtype.val : B → X) ⁻¹' A) n := by
      rw [Finsupp.mem_supported]
      intro t ht h
      exact (Finsupp.mem_supported ℚ c.1.1).mp c.1.2 (hsupport t ht) ((singularSubspaceMap_inside_iff A B n t).mp h)
    have hsmall : (⟨d,hout⟩ : relativeSingularDegree (X := TopCat.of B) ((Subtype.val : B → X) ⁻¹' A) n) ∈
        relativeSmallSubmodule (X := TopCat.of B) ((Subtype.val : B → X) ⁻¹' A) (fun i => (Subtype.val : B → X) ⁻¹' U i) n := by
      change d ∈ smallSingularSubmodule _ n
      rw [mem_smallSingularSubmodule]
      intro t ht
      exact (singularSubspaceMap_small_iff B U n t).mpr ((mem_smallSingularSubmodule U n c.1.1).mp hc _ (hsupport t ht))
    refine ⟨⟨⟨d,hout⟩,hsmall⟩,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change (relativeSubspaceMap A B n ⟨d,hout⟩).1 = c.1.1
    rw [relativeSubspaceMap_coe,freeSimplicialMap_eq_mapDomain]
    exact hd

lemma relativeSmallSubspace_natural (A B : Set X) {ι : Type v} (U : ι → Set X) :
    relativeSmallSubspaceComplexMap A B U ≫ relativeSmallInclusion A U =
      relativeSmallInclusion (X := TopCat.of B) ((Subtype.val : B → X) ⁻¹' A) (fun i => (Subtype.val : B → X) ⁻¹' U i) ≫
        relativeSubspaceComplexMap A B := by
  ext n : 1
  rfl

theorem relativeSubspace_excision_of_cover (A B : Set X) {ι : Type v} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcov : (Set.univ : Set X) ⊆ ⋃ i, U i)
    (hsub : ∀ i, U i ⊆ A ∨ U i ⊆ B) : QuasiIso (relativeSubspaceComplexMap A B) := by
  have hcov' : (Set.univ : Set B) ⊆ ⋃ i, (Subtype.val : B → X) ⁻¹' U i := by
    intro x _
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ x.1))
    exact Set.mem_iUnion.mpr ⟨i,hi⟩
  let : QuasiIso (relativeSmallInclusion (X := TopCat.of B) ((Subtype.val : B → X) ⁻¹' A) (fun i => (Subtype.val : B → X) ⁻¹' U i)) :=
    relativeSmallInclusion_quasiIso (X := TopCat.of B) _ _ (fun i => (hU i).preimage continuous_subtype_val) hcov'
  let : QuasiIso (relativeSmallInclusion A U) := relativeSmallInclusion_quasiIso A U hU hcov
  have (n : ℕ) : IsIso ((relativeSmallSubspaceComplexMap A B U).f n) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact relativeSmallSubspaceMap_bijective A B U hsub n
  have : IsIso (relativeSmallSubspaceComplexMap A B U) := HomologicalComplex.Hom.isIso_of_components _
  rw [←quasiIso_iff_comp_left (relativeSmallInclusion (X := TopCat.of B) ((Subtype.val : B → X) ⁻¹' A) (fun i => (Subtype.val : B → X) ⁻¹' U i)),
    ←relativeSmallSubspace_natural]
  infer_instance

def excisionCover (A Z : Set X) (b : Bool) : Set X :=
  if b then interior A else (closure Z)ᶜ

theorem relativeSingularExcision (A Z : Set X) (hZ : closure Z ⊆ interior A) :
    QuasiIso (relativeSubspaceComplexMap A Zᶜ) := by
  apply relativeSubspace_excision_of_cover A Zᶜ (excisionCover A Z)
  · intro i
    cases i with
    | false => simp [excisionCover]
    | true => simp [excisionCover]
  · intro x _
    by_cases hx : x ∈ closure Z
    · exact Set.mem_iUnion.mpr ⟨true,by simpa [excisionCover] using hZ hx⟩
    · exact Set.mem_iUnion.mpr ⟨false,by simpa [excisionCover] using hx⟩
  · intro i
    cases i with
    | false =>
      apply Or.inr
      simpa [excisionCover] using (Set.compl_subset_compl.mpr (subset_closure : Z ⊆ closure Z))
    | true =>
      apply Or.inl
      simpa [excisionCover] using (interior_subset : interior A ⊆ A)

end Novikov
