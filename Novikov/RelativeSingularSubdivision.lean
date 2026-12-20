module

public import Novikov.FinsuppRelativeQuotient
public import Novikov.SmallChainComparison

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open scoped Classical Simplicial BigOperators

namespace Novikov

universe u v

variable {X : TopCat.{u}}

def singularInside (A : Set X) (n : ℕ) : Set ((TopCat.toSSet.obj X) _⦋n⦌) :=
  {s | singularSimplexRange X n s ⊆ A}

lemma singularBoundary_preserves_inside (A : Set X) (n : ℕ)
    (c : freeSimplicialChain (TopCat.toSSet.obj X) (n+1))
    (hc : c ∈ Finsupp.supported ℚ ℚ (singularInside A (n+1))) :
    freeSimplicialBoundary (TopCat.toSSet.obj X) n c ∈ Finsupp.supported ℚ ℚ (singularInside A n) := by
  apply linearMap_preserves_supported _ _ _ _ c hc
  intro s hs a
  rw [freeSimplicialBoundary_single]
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.smul_mem
  apply Finsupp.single_mem_supported
  exact (singularSimplex_face_range_subset X n s i).trans hs

lemma singularSubdivision_preserves_inside (A : Set X) (n : ℕ)
    (c : freeSimplicialChain (TopCat.toSSet.obj X) n)
    (hc : c ∈ Finsupp.supported ℚ ℚ (singularInside A n)) :
    singularSubdivisionChain X n c ∈ Finsupp.supported ℚ ℚ (singularInside A n) := by
  apply linearMap_preserves_supported _ _ _ _ c hc
  intro s hs a
  rw [Finsupp.mem_supported]
  intro t ht
  exact (singularSubdivisionChain_single_support_range X n s a t ht).trans hs

lemma singularSubdivisionHomotopy_preserves_inside (A : Set X) (n : ℕ)
    (c : freeSimplicialChain (TopCat.toSSet.obj X) n)
    (hc : c ∈ Finsupp.supported ℚ ℚ (singularInside A n)) :
    singularSubdivisionHomotopyChain X n c ∈ Finsupp.supported ℚ ℚ (singularInside A (n+1)) := by
  apply linearMap_preserves_supported _ _ _ _ c hc
  intro s hs a
  rw [Finsupp.mem_supported]
  intro t ht
  exact (singularSubdivisionHomotopyChain_single_support_range X n s a t ht).trans hs

abbrev relativeSingularDegree (A : Set X) (n : ℕ) := basisOutside (singularInside A n)

abbrev relativeSingularProject (A : Set X) (n : ℕ) := basisProjection (singularInside A n)

def relativeSingularBoundary (A : Set X) (n : ℕ) :
    relativeSingularDegree A (n+1) →ₗ[ℚ] relativeSingularDegree A n :=
  basisQuotientMap (singularInside A (n+1)) (singularInside A n) (freeSimplicialBoundary (TopCat.toSSet.obj X) n)

lemma relativeSingularBoundary_project (A : Set X) (n : ℕ)
    (c : freeSimplicialChain (TopCat.toSSet.obj X) (n+1)) :
    relativeSingularBoundary A n (relativeSingularProject A (n+1) c) =
      relativeSingularProject A n (freeSimplicialBoundary (TopCat.toSSet.obj X) n c) :=
  basisQuotientMap_project _ _ _ (singularBoundary_preserves_inside A n) c

def relativeSingularComplex (A : Set X) : ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of ℚ (relativeSingularDegree A n))
    (fun n => ModuleCat.ofHom (relativeSingularBoundary A n)) (by
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      change relativeSingularBoundary A n (relativeSingularBoundary A (n+1) c) = 0
      rw [←basisProjection_retract (singularInside A (n+2)) c,relativeSingularBoundary_project,relativeSingularBoundary_project,
        freeSimplicialBoundary_sq_zero,map_zero])

@[simp] lemma relativeSingularComplex_d (A : Set X) (n : ℕ) :
    (relativeSingularComplex A).d (n+1) n = ModuleCat.ofHom (relativeSingularBoundary A n) := by
  simp [relativeSingularComplex]

def relativeSingularComplexProjection (A : Set X) :
    freeSimplicialComplex (TopCat.toSSet.obj X) ⟶ relativeSingularComplex A :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (relativeSingularProject A n)) (by
    intro n
    rw [freeSimplicialComplex_d,relativeSingularComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact relativeSingularBoundary_project A n)

def relativeSingularSubdivision (A : Set X) (n : ℕ) :
    relativeSingularDegree A n →ₗ[ℚ] relativeSingularDegree A n :=
  basisQuotientMap _ _ (singularSubdivisionChain X n)

lemma relativeSingularSubdivision_project (A : Set X) (n : ℕ) (c : freeSimplicialChain (TopCat.toSSet.obj X) n) :
    relativeSingularSubdivision A n (relativeSingularProject A n c) =
      relativeSingularProject A n (singularSubdivisionChain X n c) :=
  basisQuotientMap_project _ _ _ (singularSubdivision_preserves_inside A n) c

def relativeSingularSubdivisionHomotopy (A : Set X) (n : ℕ) :
    relativeSingularDegree A n →ₗ[ℚ] relativeSingularDegree A (n+1) :=
  basisQuotientMap _ _ (singularSubdivisionHomotopyChain X n)

lemma relativeSingularSubdivisionHomotopy_project (A : Set X) (n : ℕ) (c : freeSimplicialChain (TopCat.toSSet.obj X) n) :
    relativeSingularSubdivisionHomotopy A n (relativeSingularProject A n c) =
      relativeSingularProject A (n+1) (singularSubdivisionHomotopyChain X n c) :=
  basisQuotientMap_project _ _ _ (singularSubdivisionHomotopy_preserves_inside A n) c

lemma relativeSingularSubdivision_boundary (A : Set X) (n : ℕ) (c : relativeSingularDegree A (n+1)) :
    relativeSingularBoundary A n (relativeSingularSubdivision A (n+1) c) =
      relativeSingularSubdivision A n (relativeSingularBoundary A n c) := by
  rw [←basisProjection_retract (singularInside A (n+1)) c,relativeSingularSubdivision_project,
    relativeSingularBoundary_project,relativeSingularBoundary_project,relativeSingularSubdivision_project,
    singularSubdivisionChain_boundary]

lemma relativeSingularSubdivisionHomotopy_identity (A : Set X) (n : ℕ) (c : relativeSingularDegree A (n+1)) :
    relativeSingularBoundary A (n+1) (relativeSingularSubdivisionHomotopy A (n+1) c) +
      relativeSingularSubdivisionHomotopy A n (relativeSingularBoundary A n c) =
      relativeSingularSubdivision A (n+1) c - c := by
  rw [←basisProjection_retract (singularInside A (n+1)) c,relativeSingularSubdivisionHomotopy_project,
    relativeSingularBoundary_project,relativeSingularBoundary_project,relativeSingularSubdivisionHomotopy_project,
    relativeSingularSubdivision_project,←map_add,←map_sub,singularSubdivisionHomotopyChain_identity]

@[simp] lemma relativeSingularSubdivision_zero (A : Set X) (c : relativeSingularDegree A 0) :
    relativeSingularSubdivision A 0 c = c := by
  rw [←basisProjection_retract (singularInside A 0) c,relativeSingularSubdivision_project,singularSubdivisionChain_zero]

@[simp] lemma relativeSingularSubdivisionHomotopy_zero (A : Set X) (c : relativeSingularDegree A 0) :
    relativeSingularSubdivisionHomotopy A 0 c = 0 := by
  rw [←basisProjection_retract (singularInside A 0) c,relativeSingularSubdivisionHomotopy_project,
    singularSubdivisionHomotopyChain_zero,map_zero]

def relativeSingularSubdivisionIterate (A : Set X) (n k : ℕ) :
    relativeSingularDegree A n →ₗ[ℚ] relativeSingularDegree A n :=
  match k with
  | 0 => LinearMap.id
  | k+1 => (relativeSingularSubdivision A n).comp (relativeSingularSubdivisionIterate A n k)

lemma relativeSingularSubdivisionIterate_project (A : Set X) (n k : ℕ) (c : freeSimplicialChain (TopCat.toSSet.obj X) n) :
    relativeSingularSubdivisionIterate A n k (relativeSingularProject A n c) =
      relativeSingularProject A n (singularSubdivisionIterate X n k c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change relativeSingularSubdivision A n (relativeSingularSubdivisionIterate A n k (relativeSingularProject A n c)) =
      relativeSingularProject A n (singularSubdivisionChain X n (singularSubdivisionIterate X n k c))
    rw [ih,relativeSingularSubdivision_project]

end Novikov
