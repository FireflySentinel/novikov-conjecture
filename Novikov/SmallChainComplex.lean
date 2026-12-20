module

public import Novikov.SmallSingularChains
public import Mathlib.LinearAlgebra.Finsupp.Supported

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open scoped Classical Simplicial BigOperators

namespace Novikov

universe u v

variable {X : TopCat.{u}} {ι : Type v}

def smallSingularSubmodule (U : ι → Set X) (n : ℕ) :
    Submodule ℚ (freeSimplicialChain (TopCat.toSSet.obj X) n) :=
  Finsupp.supported ℚ ℚ {s | IsSmallSingularSimplex U n s}

lemma mem_smallSingularSubmodule (U : ι → Set X) (n : ℕ)
    (c : freeSimplicialChain (TopCat.toSSet.obj X) n) :
    c ∈ smallSingularSubmodule U n ↔ ∀ s ∈ c.support, IsSmallSingularSimplex U n s :=
  Finsupp.mem_supported _ _

lemma linearMap_preserves_supported {S T : Type u} (P : Set S) (Q : Set T)
    (L : (S →₀ ℚ) →ₗ[ℚ] T →₀ ℚ)
    (h : ∀ x ∈ P, ∀ a : ℚ, L (Finsupp.single x a) ∈ Finsupp.supported ℚ ℚ Q)
    (c : S →₀ ℚ) (hc : c ∈ Finsupp.supported ℚ ℚ P) :
    L c ∈ Finsupp.supported ℚ ℚ Q := by
  rw [←Finsupp.sum_single c]
  unfold Finsupp.sum
  rw [map_sum]
  exact Submodule.sum_mem _ (fun s hs => h s ((Finsupp.mem_supported _ c).mp hc hs) _)

lemma smallBoundary (U : ι → Set X) (n : ℕ) (c : freeSimplicialChain (TopCat.toSSet.obj X) (n+1))
    (hc : c ∈ smallSingularSubmodule U (n+1)) :
    freeSimplicialBoundary (TopCat.toSSet.obj X) n c ∈ smallSingularSubmodule U n := by
  apply linearMap_preserves_supported _ _ _ _ c hc
  intro s hs a
  have hs' : IsSmallSingularSimplex U (n+1) s := hs
  obtain ⟨i,hi⟩ := hs'
  rw [freeSimplicialBoundary_single]
  apply Submodule.sum_mem
  intro j hj
  apply Submodule.smul_mem
  apply Finsupp.single_mem_supported
  exact ⟨i,(singularSimplex_face_range_subset X n s j).trans hi⟩

lemma smallSubdivision (U : ι → Set X) (n : ℕ) (c : freeSimplicialChain (TopCat.toSSet.obj X) n)
    (hc : c ∈ smallSingularSubmodule U n) :
    singularSubdivisionChain X n c ∈ smallSingularSubmodule U n := by
  apply linearMap_preserves_supported _ _ _ _ c hc
  intro s hs a
  have hs' : IsSmallSingularSimplex U n s := hs
  obtain ⟨i,hi⟩ := hs'
  apply (mem_smallSingularSubmodule U n _).mpr
  intro t ht
  exact ⟨i,(singularSubdivisionChain_single_support_range X n s a t ht).trans hi⟩

lemma smallSubdivisionHomotopy (U : ι → Set X) (n : ℕ) (c : freeSimplicialChain (TopCat.toSSet.obj X) n)
    (hc : c ∈ smallSingularSubmodule U n) :
    singularSubdivisionHomotopyChain X n c ∈ smallSingularSubmodule U (n+1) := by
  apply linearMap_preserves_supported _ _ _ _ c hc
  intro s hs a
  have hs' : IsSmallSingularSimplex U n s := hs
  obtain ⟨i,hi⟩ := hs'
  apply (mem_smallSingularSubmodule U (n+1) _).mpr
  intro t ht
  exact ⟨i,(singularSubdivisionHomotopyChain_single_support_range X n s a t ht).trans hi⟩

lemma smallSubdivisionIterate (U : ι → Set X) (n k : ℕ) (c : freeSimplicialChain (TopCat.toSSet.obj X) n)
    (hc : c ∈ smallSingularSubmodule U n) :
    singularSubdivisionIterate X n k c ∈ smallSingularSubmodule U n := by
  induction k with
  | zero => simpa
  | succ k ih => rw [singularSubdivisionIterate_succ]; exact smallSubdivision U n _ ih

def smallSingularBoundary (U : ι → Set X) (n : ℕ) :
    smallSingularSubmodule U (n+1) →ₗ[ℚ] smallSingularSubmodule U n :=
  (freeSimplicialBoundary (TopCat.toSSet.obj X) n).restrict (smallBoundary U n)

def smallSingularComplex (U : ι → Set X) : ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of ℚ (smallSingularSubmodule U n))
    (fun n => ModuleCat.ofHom (smallSingularBoundary U n)) (by
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      apply Subtype.ext
      exact freeSimplicialBoundary_sq_zero (TopCat.toSSet.obj X) n c.1)

@[simp] lemma smallSingularComplex_d (U : ι → Set X) (n : ℕ) :
    (smallSingularComplex U).d (n+1) n = ModuleCat.ofHom (smallSingularBoundary U n) := by
  simp [smallSingularComplex]

def smallSingularInclusion (U : ι → Set X) : smallSingularComplex U ⟶ freeSimplicialComplex (TopCat.toSSet.obj X) :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (smallSingularSubmodule U n).subtype) (by
    intro n
    rw [smallSingularComplex_d,freeSimplicialComplex_d]
    rfl)

lemma singularSubdivisionIterate_boundary (X : TopCat.{u}) (n k : ℕ) (c : freeSimplicialChain (TopCat.toSSet.obj X) (n+1)) :
    freeSimplicialBoundary (TopCat.toSSet.obj X) n (singularSubdivisionIterate X (n+1) k c) =
      singularSubdivisionIterate X n k (freeSimplicialBoundary (TopCat.toSSet.obj X) n c) := by
  induction k with
  | zero => simp
  | succ k ih => rw [singularSubdivisionIterate_succ,singularSubdivisionChain_boundary,ih,singularSubdivisionIterate_succ]

def singularSubdivisionCorrection (X : TopCat.{u}) (n k : ℕ)
    (c : freeSimplicialChain (TopCat.toSSet.obj X) n) : freeSimplicialChain (TopCat.toSSet.obj X) (n+1) :=
  ∑ j ∈ Finset.range k, singularSubdivisionHomotopyChain X n (singularSubdivisionIterate X n j c)

lemma singularSubdivisionCorrection_small (U : ι → Set X) (n k : ℕ)
    (c : freeSimplicialChain (TopCat.toSSet.obj X) n) (hc : c ∈ smallSingularSubmodule U n) :
    singularSubdivisionCorrection X n k c ∈ smallSingularSubmodule U (n+1) :=
  Submodule.sum_mem _ (fun j _ => smallSubdivisionHomotopy U n _ (smallSubdivisionIterate U n j c hc))

lemma singularSubdivisionCorrection_zero (X : TopCat.{u}) (k : ℕ) (c : freeSimplicialChain (TopCat.toSSet.obj X) 0) :
    singularSubdivisionCorrection X 0 k c = 0 := by simp [singularSubdivisionCorrection]

lemma singularSubdivisionIterate_degree_zero (X : TopCat.{u}) (k : ℕ) (c : freeSimplicialChain (TopCat.toSSet.obj X) 0) :
    singularSubdivisionIterate X 0 k c = c := by
  induction k with
  | zero => rfl
  | succ k ih => rw [singularSubdivisionIterate_succ,singularSubdivisionChain_zero,ih]

lemma singularSubdivisionCorrection_boundary_of_cycle (X : TopCat.{u}) (n k : ℕ)
    (c : freeSimplicialChain (TopCat.toSSet.obj X) (n+1))
    (hc : freeSimplicialBoundary (TopCat.toSSet.obj X) n c = 0) :
    freeSimplicialBoundary (TopCat.toSSet.obj X) (n+1) (singularSubdivisionCorrection X (n+1) k c) =
      singularSubdivisionIterate X (n+1) k c - c := by
  induction k with
  | zero => simp [singularSubdivisionCorrection]
  | succ k ih =>
    rw [singularSubdivisionCorrection,Finset.sum_range_succ,map_add,←singularSubdivisionCorrection,ih]
    have h := singularSubdivisionHomotopyChain_identity X n (singularSubdivisionIterate X (n+1) k c)
    rw [singularSubdivisionIterate_boundary,hc,map_zero,map_zero,add_zero] at h
    rw [h,singularSubdivisionIterate_succ]
    abel

end Novikov
