module

public import Novikov.SingularSubspace
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical Simplicial BigOperators

namespace Novikov

universe u

variable {X : TopCat.{u}}

abbrev singularSubspaceChainMap (A : Set X) := freeSimplicialComplexMap (singularSubspaceMap A)

lemma singularSubspaceChainMap_projection (A : Set X) :
    singularSubspaceChainMap A ≫ relativeSingularComplexProjection A = 0 := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  change relativeSingularProject A n (freeSimplicialMap (singularSubspaceMap A) n c) = 0
  rw [basisProjection_eq_zero_iff,←singularSubspaceChain_range]
  exact ⟨c,rfl⟩

def relativeSingularShortComplex (A : Set X) : ShortComplex (ChainComplex (ModuleCat.{u} ℚ) ℕ) :=
  ShortComplex.mk (singularSubspaceChainMap A) (relativeSingularComplexProjection A) (singularSubspaceChainMap_projection A)

set_option backward.isDefEq.respectTransparency false in
theorem relativeSingularShortExact (A : Set X) : (relativeSingularShortComplex A).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    change LinearMap.range (freeSimplicialMap (singularSubspaceMap A) n) = LinearMap.ker (relativeSingularProject A n)
    rw [singularSubspaceChain_range,basisProjection_ker]
  · apply (ModuleCat.mono_iff_injective _).mpr
    intro c d h
    change freeSimplicialChain (TopCat.toSSet.obj (TopCat.of A)) n at c d
    change freeSimplicialMap (singularSubspaceMap A) n c = freeSimplicialMap (singularSubspaceMap A) n d at h
    rw [freeSimplicialMap_eq_mapDomain,freeSimplicialMap_eq_mapDomain] at h
    exact Finsupp.mapDomain_injective (singularSubspaceMap_injective A n) h
  · apply (ModuleCat.epi_iff_surjective _).mpr
    intro c
    exact ⟨c.1,basisProjection_retract (singularInside A n) c⟩

def relativeHomologyConnecting (A : Set X) (n : ℕ) :
    (relativeSingularComplex A).homology (n+1) ⟶ (freeSimplicialComplex (TopCat.toSSet.obj (TopCat.of A))).homology n :=
  (relativeSingularShortExact A).δ (n+1) n (by simp)

theorem relativeSingularHomology_exact_subspace (A : Set X) (n : ℕ) :
    (ShortComplex.mk (relativeHomologyConnecting A n) (homologyMap (singularSubspaceChainMap A) n)
      ((relativeSingularShortExact A).δ_comp (n+1) n (by simp))).Exact :=
  (relativeSingularShortExact A).homology_exact₁ (n+1) n (by simp)

theorem relativeSingularHomology_exact_absolute (A : Set X) (n : ℕ) :
    (ShortComplex.mk (homologyMap (singularSubspaceChainMap A) n) (homologyMap (relativeSingularComplexProjection A) n)
      (by rw [←HomologicalComplex.homologyMap_comp,singularSubspaceChainMap_projection,HomologicalComplex.homologyMap_zero])).Exact :=
  (relativeSingularShortExact A).homology_exact₂ n

theorem relativeSingularHomology_exact_relative (A : Set X) (n : ℕ) :
    (ShortComplex.mk (homologyMap (relativeSingularComplexProjection A) (n+1)) (relativeHomologyConnecting A n)
      ((relativeSingularShortExact A).comp_δ (n+1) n (by simp))).Exact :=
  (relativeSingularShortExact A).homology_exact₃ (n+1) n (by simp)

end Novikov
