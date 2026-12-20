module

public import Novikov.RelativeSingularSubdivision

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical Simplicial BigOperators

namespace Novikov

universe u v

variable {X : TopCat.{u}} {ι : Type v}

def relativeSmallSubmodule (A : Set X) (U : ι → Set X) (n : ℕ) :
    Submodule ℚ (relativeSingularDegree A n) :=
  (smallSingularSubmodule U n).comap (relativeSingularDegree A n).subtype

lemma relativeSmallBoundary_mem (A : Set X) (U : ι → Set X) (n : ℕ) (c : relativeSingularDegree A (n+1))
    (hc : c ∈ relativeSmallSubmodule A U (n+1)) :
    relativeSingularBoundary A n c ∈ relativeSmallSubmodule A U n :=
  basisQuotientMap_preserve_supported _ _ _ _ _ (smallBoundary U n) c hc

lemma relativeSmallSubdivision_mem (A : Set X) (U : ι → Set X) (n : ℕ) (c : relativeSingularDegree A n)
    (hc : c ∈ relativeSmallSubmodule A U n) :
    relativeSingularSubdivision A n c ∈ relativeSmallSubmodule A U n :=
  basisQuotientMap_preserve_supported _ _ _ _ _ (smallSubdivision U n) c hc

lemma relativeSmallSubdivisionHomotopy_mem (A : Set X) (U : ι → Set X) (n : ℕ) (c : relativeSingularDegree A n)
    (hc : c ∈ relativeSmallSubmodule A U n) :
    relativeSingularSubdivisionHomotopy A n c ∈ relativeSmallSubmodule A U (n+1) :=
  basisQuotientMap_preserve_supported _ _ _ _ _ (smallSubdivisionHomotopy U n) c hc

def relativeSmallBoundary (A : Set X) (U : ι → Set X) (n : ℕ) :
    relativeSmallSubmodule A U (n+1) →ₗ[ℚ] relativeSmallSubmodule A U n :=
  (relativeSingularBoundary A n).restrict (relativeSmallBoundary_mem A U n)

def relativeSmallComplex (A : Set X) (U : ι → Set X) : ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of ℚ (relativeSmallSubmodule A U n))
    (fun n => ModuleCat.ofHom (relativeSmallBoundary A U n)) (by
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      apply Subtype.ext
      change relativeSingularBoundary A n (relativeSingularBoundary A (n+1) c.1) = 0
      have h := ConcreteCategory.congr_hom ((relativeSingularComplex A).d_comp_d (n+2) (n+1) n) c.1
      rw [relativeSingularComplex_d,relativeSingularComplex_d] at h
      exact h)

@[simp] lemma relativeSmallComplex_d (A : Set X) (U : ι → Set X) (n : ℕ) :
    (relativeSmallComplex A U).d (n+1) n = ModuleCat.ofHom (relativeSmallBoundary A U n) := by
  simp [relativeSmallComplex]

def relativeSmallInclusion (A : Set X) (U : ι → Set X) : relativeSmallComplex A U ⟶ relativeSingularComplex A :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (relativeSmallSubmodule A U n).subtype) (by
    intro n
    rw [relativeSmallComplex_d,relativeSingularComplex_d]
    rfl)

lemma relativeSingularSubdivisionIterate_boundary (A : Set X) (n k : ℕ) (c : relativeSingularDegree A (n+1)) :
    relativeSingularBoundary A n (relativeSingularSubdivisionIterate A (n+1) k c) =
      relativeSingularSubdivisionIterate A n k (relativeSingularBoundary A n c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change relativeSingularBoundary A n (relativeSingularSubdivision A (n+1) (relativeSingularSubdivisionIterate A (n+1) k c)) =
      relativeSingularSubdivision A n (relativeSingularSubdivisionIterate A n k (relativeSingularBoundary A n c))
    rw [relativeSingularSubdivision_boundary,ih]

lemma relativeSmallSubdivisionIterate_mem (A : Set X) (U : ι → Set X) (n k : ℕ) (c : relativeSingularDegree A n)
    (hc : c ∈ relativeSmallSubmodule A U n) :
    relativeSingularSubdivisionIterate A n k c ∈ relativeSmallSubmodule A U n := by
  induction k with
  | zero => exact hc
  | succ k ih => exact relativeSmallSubdivision_mem A U n _ ih

theorem relativeSingularSubdivisionIterate_small (A : Set X) (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcov : (Set.univ : Set X) ⊆ ⋃ i, U i) (n : ℕ) (c : relativeSingularDegree A n) :
    ∃ K : ℕ, ∀ k ≥ K, relativeSingularSubdivisionIterate A n k c ∈ relativeSmallSubmodule A U n := by
  obtain ⟨K,hK⟩ := singularSubdivisionIterate_small_chain U hU hcov n c.1
  refine ⟨K,?_⟩
  intro k hk
  rw [←basisProjection_retract (singularInside A n) c,relativeSingularSubdivisionIterate_project]
  change (relativeSingularProject A n (singularSubdivisionIterate X n k c.1)).1 ∈ smallSingularSubmodule U n
  rw [mem_smallSingularSubmodule,basisProjection_apply,Finsupp.support_filter]
  intro s hs
  exact hK k hk s (Finset.mem_filter.mp hs).1

def relativeSingularCorrection (A : Set X) (n k : ℕ) (c : relativeSingularDegree A n) : relativeSingularDegree A (n+1) :=
  ∑ j ∈ Finset.range k, relativeSingularSubdivisionHomotopy A n (relativeSingularSubdivisionIterate A n j c)

lemma relativeSingularCorrection_small (A : Set X) (U : ι → Set X) (n k : ℕ) (c : relativeSingularDegree A n)
    (hc : c ∈ relativeSmallSubmodule A U n) :
    relativeSingularCorrection A n k c ∈ relativeSmallSubmodule A U (n+1) :=
  Submodule.sum_mem _ (fun j _ => relativeSmallSubdivisionHomotopy_mem A U n _ (relativeSmallSubdivisionIterate_mem A U n j c hc))

lemma relativeSingularSubdivisionIterate_degree_zero (A : Set X) (k : ℕ) (c : relativeSingularDegree A 0) :
    relativeSingularSubdivisionIterate A 0 k c = c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change relativeSingularSubdivision A 0 (relativeSingularSubdivisionIterate A 0 k c) = c
    rw [relativeSingularSubdivision_zero,ih]

lemma relativeSingularSubdivisionCorrection_boundary_of_cycle (A : Set X) (n k : ℕ)
    (c : relativeSingularDegree A (n+1)) (hc : relativeSingularBoundary A n c = 0) :
    relativeSingularBoundary A (n+1) (relativeSingularCorrection A (n+1) k c) =
      relativeSingularSubdivisionIterate A (n+1) k c - c := by
  induction k with
  | zero => simp [relativeSingularCorrection,relativeSingularSubdivisionIterate]
  | succ k ih =>
    rw [relativeSingularCorrection,Finset.sum_range_succ,map_add,←relativeSingularCorrection,ih]
    have h := relativeSingularSubdivisionHomotopy_identity A n (relativeSingularSubdivisionIterate A (n+1) k c)
    rw [relativeSingularSubdivisionIterate_boundary,hc,map_zero,map_zero,add_zero] at h
    rw [h]
    change relativeSingularSubdivisionIterate A (n+1) k c - c +
      (relativeSingularSubdivision A (n+1) (relativeSingularSubdivisionIterate A (n+1) k c) -
        relativeSingularSubdivisionIterate A (n+1) k c) =
      relativeSingularSubdivision A (n+1) (relativeSingularSubdivisionIterate A (n+1) k c) - c
    abel

lemma relativeSingularSubdivisionIterate_d (A : Set X) (n k : ℕ) (c : relativeSingularDegree A n) :
    (relativeSingularComplex A).d n (n-1) (relativeSingularSubdivisionIterate A n k c) =
      relativeSingularSubdivisionIterate A (n-1) k ((relativeSingularComplex A).d n (n-1) c) := by
  cases n with
  | zero =>
    have he : (relativeSingularComplex A).d 0 0 = 0 := (relativeSingularComplex A).shape _ _ (by simp)
    rw [he]
    change (0 : relativeSingularDegree A 0 →ₗ[ℚ] relativeSingularDegree A 0) _ =
      relativeSingularSubdivisionIterate A 0 k 0
    rw [map_zero,LinearMap.zero_apply]
  | succ n =>
    rw [Nat.succ_sub_one,relativeSingularComplex_d]
    exact relativeSingularSubdivisionIterate_boundary A n k c

lemma relativeSingularCorrection_boundary (A : Set X) (n k : ℕ) (c : relativeSingularDegree A n)
    (hc : (relativeSingularComplex A).d n (n-1) c = 0) :
    relativeSingularBoundary A n (relativeSingularCorrection A n k c) =
      relativeSingularSubdivisionIterate A n k c - c := by
  cases n with
  | zero => simp [relativeSingularCorrection,relativeSingularSubdivisionIterate_degree_zero]
  | succ n =>
    rw [Nat.succ_sub_one,relativeSingularComplex_d] at hc
    exact relativeSingularSubdivisionCorrection_boundary_of_cycle A n k c hc

lemma relativeSmallComplex_d_generic (A : Set X) (U : ι → Set X) (n : ℕ) (c : relativeSmallSubmodule A U n) :
    ((relativeSmallComplex A U).d n (n-1) c).1 = (relativeSingularComplex A).d n (n-1) c.1 := by
  cases n with
  | zero =>
    have h₁ : (relativeSmallComplex A U).d 0 0 = 0 := (relativeSmallComplex A U).shape _ _ (by simp)
    have h₂ : (relativeSingularComplex A).d 0 0 = 0 := (relativeSingularComplex A).shape _ _ (by simp)
    rw [h₁,h₂]
    change ((0 : relativeSmallSubmodule A U 0 →ₗ[ℚ] relativeSmallSubmodule A U 0) c).1 =
      (0 : relativeSingularDegree A 0 →ₗ[ℚ] relativeSingularDegree A 0) c.1
    simp
  | succ n =>
    rw [Nat.succ_sub_one,relativeSmallComplex_d,relativeSingularComplex_d]
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem relativeSmallInclusion_quasiIso (A : Set X) (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hc : (Set.univ : Set X) ⊆ ⋃ i, U i) : QuasiIso (relativeSmallInclusion A U) := by
  rw [_root_.quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff' _ (n+1) n (n-1) (by simp) (by cases n <;> simp)]
  apply shortComplex_quasiIso_of_cycle_lift
  · intro z
    let c : relativeSingularDegree A n := z.1
    have hz : (relativeSingularComplex A).d n (n-1) c = 0 := z.2
    obtain ⟨K,hK⟩ := relativeSingularSubdivisionIterate_small A U hU hc n c
    let a : relativeSmallSubmodule A U n := ⟨relativeSingularSubdivisionIterate A n K c,hK K le_rfl⟩
    have ha : (relativeSmallComplex A U).d n (n-1) a = 0 := by
      apply Subtype.ext
      rw [relativeSmallComplex_d_generic]
      change (relativeSingularComplex A).d n (n-1) (relativeSingularSubdivisionIterate A n K c) = 0
      rw [relativeSingularSubdivisionIterate_d,hz,map_zero]
    refine ⟨⟨a,ha⟩,-relativeSingularCorrection A n K c,?_⟩
    change (relativeSingularComplex A).d (n+1) n (-relativeSingularCorrection A n K c) = c-a.1
    rw [relativeSingularComplex_d,map_neg]
    change -relativeSingularBoundary A n (relativeSingularCorrection A n K c) = c-a.1
    rw [relativeSingularCorrection_boundary A n K c hz]
    change -(relativeSingularSubdivisionIterate A n K c-c) = c-relativeSingularSubdivisionIterate A n K c
    abel
  · intro z hz
    obtain ⟨c,hc'⟩ := hz
    let a : relativeSmallSubmodule A U n := z.1
    have hz' : (relativeSmallComplex A U).d n (n-1) a = 0 := z.2
    have ha : (relativeSingularComplex A).d n (n-1) a.1 = 0 := by
      rw [←relativeSmallComplex_d_generic,hz']
      rfl
    change (relativeSingularComplex A).d (n+1) n c = a.1 at hc'
    obtain ⟨K,hK⟩ := relativeSingularSubdivisionIterate_small A U hU hc (n+1) c
    have hsmall : relativeSingularSubdivisionIterate A (n+1) K c-relativeSingularCorrection A n K a.1 ∈
        relativeSmallSubmodule A U (n+1) :=
      Submodule.sub_mem _ (hK K le_rfl) (relativeSingularCorrection_small A U n K a.1 a.2)
    refine ⟨⟨_,hsmall⟩,?_⟩
    apply Subtype.ext
    simp only [shortComplexFunctor'_obj_f,relativeSmallComplex_d]
    change relativeSingularBoundary A n
      (relativeSingularSubdivisionIterate A (n+1) K c-relativeSingularCorrection A n K a.1) = a.1
    have hd : relativeSingularBoundary A n c = a.1 := by
      rw [relativeSingularComplex_d] at hc'
      exact hc'
    rw [map_sub,relativeSingularSubdivisionIterate_boundary,relativeSingularCorrection_boundary A n K a.1 ha,hd]
    abel

end Novikov
