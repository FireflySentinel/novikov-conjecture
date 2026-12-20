module

public import Novikov.RelativeExcision

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open scoped Classical Simplicial BigOperators Topology

namespace Novikov

universe u

variable {X Y Z : TopCat.{u}}

lemma singularMap_preserves_inside (f : X ⟶ Y) (A : Set X) (B : Set Y) (h : Set.MapsTo f A B) (n : ℕ)
    (c : freeSimplicialChain (TopCat.toSSet.obj X) n) (hc : c ∈ Finsupp.supported ℚ ℚ (singularInside A n)) :
    freeSimplicialMap (TopCat.toSSet.map f) n c ∈ Finsupp.supported ℚ ℚ (singularInside B n) := by
  rw [Finsupp.mem_supported]
  intro s hs
  obtain ⟨t,ht,rfl⟩ := freeSimplicialMap_support _ _ _ _ hs
  have ht' := (Finsupp.mem_supported ℚ c).mp hc ht
  rintro _ ⟨v,rfl⟩
  exact h (ht' ⟨v,rfl⟩)

def relativePairDegreeMap (f : X ⟶ Y) (A : Set X) (B : Set Y) (n : ℕ) : relativeSingularDegree A n →ₗ[ℚ] relativeSingularDegree B n :=
  basisQuotientMap _ _ (freeSimplicialMap (TopCat.toSSet.map f) n)

lemma relativePairDegreeMap_project (f : X ⟶ Y) (A : Set X) (B : Set Y) (h : Set.MapsTo f A B) (n : ℕ)
    (c : freeSimplicialChain (TopCat.toSSet.obj X) n) :
    relativePairDegreeMap f A B n (relativeSingularProject A n c) = relativeSingularProject B n (freeSimplicialMap (TopCat.toSSet.map f) n c) :=
  basisQuotientMap_project _ _ _ (singularMap_preserves_inside f A B h n) c

lemma relativePairDegreeMap_boundary (f : X ⟶ Y) (A : Set X) (B : Set Y) (h : Set.MapsTo f A B) (n : ℕ)
    (c : relativeSingularDegree A (n+1)) :
    relativeSingularBoundary B n (relativePairDegreeMap f A B (n+1) c) = relativePairDegreeMap f A B n (relativeSingularBoundary A n c) := by
  rw [←basisProjection_retract (singularInside A (n+1)) c,relativePairDegreeMap_project _ _ _ h,
    relativeSingularBoundary_project,relativeSingularBoundary_project,relativePairDegreeMap_project _ _ _ h,freeSimplicialMap_boundary]

def relativePairComplexMap (f : X ⟶ Y) (A : Set X) (B : Set Y) (h : Set.MapsTo f A B) : relativeSingularComplex A ⟶ relativeSingularComplex B :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (relativePairDegreeMap f A B n)) (by
    intro n
    rw [relativeSingularComplex_d,relativeSingularComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact relativePairDegreeMap_boundary f A B h n)

lemma relativePairComplexMap_projection (f : X ⟶ Y) (A : Set X) (B : Set Y) (h : Set.MapsTo f A B) :
    relativeSingularComplexProjection A ≫ relativePairComplexMap f A B h =
      freeSimplicialComplexMap (TopCat.toSSet.map f) ≫ relativeSingularComplexProjection B := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact relativePairDegreeMap_project f A B h n

lemma relativePairDegreeMap_id (A : Set X) (n : ℕ) (c : relativeSingularDegree A n) :
    relativePairDegreeMap (𝟙 X) A A n c = c := by
  rw [←basisProjection_retract (singularInside A n) c,relativePairDegreeMap_project _ _ _ (Set.mapsTo_id A)]
  rw [TopCat.toSSet.map_id]
  have he : freeSimplicialMap (𝟙 (TopCat.toSSet.obj X)) n c.1 = c.1 := by
    induction c.1 using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add,ha,hb]
    | single s a => simp [freeSimplicialMap_single]
  rw [he]

lemma relativePairComplexMap_id (A : Set X) : relativePairComplexMap (𝟙 X) A A (Set.mapsTo_id A) = 𝟙 _ := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact relativePairDegreeMap_id A n

lemma relativePairComplexMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (A : Set X) (B : Set Y) (C : Set Z)
    (hf : Set.MapsTo f A B) (hg : Set.MapsTo g B C) :
    relativePairComplexMap (f ≫ g) A C (hg.comp hf) = relativePairComplexMap f A B hf ≫ relativePairComplexMap g B C hg := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  change relativePairDegreeMap (f ≫ g) A C n c = relativePairDegreeMap g B C n (relativePairDegreeMap f A B n c)
  have hfg : Set.MapsTo (f ≫ g) A C := hg.comp hf
  rw [←basisProjection_retract (singularInside A n) c,relativePairDegreeMap_project (f ≫ g) A C hfg,relativePairDegreeMap_project f A B hf,
    relativePairDegreeMap_project g B C hg,TopCat.toSSet.map_comp,freeSimplicialMap_comp]

def relativePairHomeomorphIso (e : X ≃ₜ Y) (A : Set X) (B : Set Y)
    (he : Set.MapsTo e A B) (he' : Set.MapsTo e.symm B A) : relativeSingularComplex A ≅ relativeSingularComplex B where
  hom := relativePairComplexMap (TopCat.ofHom ⟨e,e.continuous⟩) A B he
  inv := relativePairComplexMap (TopCat.ofHom ⟨e.symm,e.symm.continuous⟩) B A he'
  hom_inv_id := by
    rw [←relativePairComplexMap_comp]
    have h : TopCat.ofHom ⟨e,e.continuous⟩ ≫ TopCat.ofHom ⟨e.symm,e.symm.continuous⟩ = 𝟙 X := by ext x; exact e.symm_apply_apply x
    ext n : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    change relativePairDegreeMap (TopCat.ofHom ⟨e,e.continuous⟩ ≫ TopCat.ofHom ⟨e.symm,e.symm.continuous⟩) A A n c = c
    rw [h]
    exact relativePairDegreeMap_id A n c
  inv_hom_id := by
    rw [←relativePairComplexMap_comp]
    have h : TopCat.ofHom ⟨e.symm,e.symm.continuous⟩ ≫ TopCat.ofHom ⟨e,e.continuous⟩ = 𝟙 Y := by ext x; exact e.apply_symm_apply x
    ext n : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    change relativePairDegreeMap (TopCat.ofHom ⟨e.symm,e.symm.continuous⟩ ≫ TopCat.ofHom ⟨e,e.continuous⟩) B B n c = c
    rw [h]
    exact relativePairDegreeMap_id B n c

def puncturedPairHomeomorphIso (e : X ≃ₜ Y) (x : X) :
    relativeSingularComplex ({x}ᶜ : Set X) ≅ relativeSingularComplex ({e x}ᶜ : Set Y) :=
  relativePairHomeomorphIso e _ _ (fun _ hy h => hy (e.injective h))
    (fun y hy h => hy (Set.mem_singleton_iff.mpr ((e.apply_symm_apply y).symm.trans (congrArg e (Set.mem_singleton_iff.mp h)))))

end Novikov
