module

public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import Mathlib.AlgebraicTopology.SingularSet

@[expose] public section

namespace OAI.AlgebraicTopology.DeRham.Comparison.CechCoverRows

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicTopology
open scoped Simplicial

universe u

variable {α ι : Type u}

def coverProjection (U : ι → Set α) : (Σ i, U i) ⟶ α :=
  TypeCat.ofHom (fun z => z.2.1)

theorem coverProjection_surjective (U : ι → Set α)
    (hU : ∀ x, ∃ i, x ∈ U i) : Function.Surjective (coverProjection U) := by
  intro x
  obtain ⟨i, hi⟩ := hU x
  exact ⟨⟨i, x, hi⟩, rfl⟩

def coverProjectionSplit (U : ι → Set α) (hU : ∀ x, ∃ i, x ∈ U i) :
    SplitEpi (coverProjection U) where
  section_ := TypeCat.ofHom (fun x =>
    ⟨Classical.choose (hU x), x, Classical.choose_spec (hU x)⟩)
  id := by
    ext x
    rfl

def coverCechNerve (U : ι → Set α) : SimplicialObject.Augmented (Type u) :=
  (Arrow.mk (coverProjection U)).augmentedCechNerve

def coverCechExtraDegeneracy (U : ι → Set α) (hU : ∀ x, ∃ i, x ∈ U i) :
    SimplicialObject.Augmented.ExtraDegeneracy (coverCechNerve U) :=
  Arrow.AugmentedCechNerve.extraDegeneracy
    (Arrow.mk (coverProjection U)) (coverProjectionSplit U hU)

variable (R : Type u) [Ring R]

def coverCechModuleNerve (U : ι → Set α) :
    SimplicialObject.Augmented (ModuleCat R) :=
  ((SimplicialObject.Augmented.whiskering _ _).obj (ModuleCat.free R)).obj
    (coverCechNerve U)

def coverCechChains (U : ι → Set α) : ChainComplex (ModuleCat R) ℕ :=
  AlternatingFaceMapComplex.obj (coverCechModuleNerve R U).left

def coverCechHomotopyEquiv (U : ι → Set α) (hU : ∀ x, ∃ i, x ∈ U i) :
    HomotopyEquiv (coverCechChains R U)
      ((ChainComplex.single₀ (ModuleCat R)).obj ((ModuleCat.free R).obj α)) :=
  ((coverCechExtraDegeneracy U hU).map (ModuleCat.free R)).homotopyEquiv

theorem coverCech_exactAt_succ (U : ι → Set α)
    (hU : ∀ x, ∃ i, x ∈ U i) (k : ℕ) :
    (coverCechChains R U).ExactAt (k + 1) := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact IsZero.of_iso
    (ChainComplex.exactAt_succ_single_obj ((ModuleCat.free R).obj α) k).isZero_homology
    ((coverCechHomotopyEquiv R U hU).toHomologyIso (k + 1))

def coverCechHomologyZeroIso (U : ι → Set α) (hU : ∀ x, ∃ i, x ∈ U i) :
    (coverCechChains R U).homology 0 ≅ (ModuleCat.free R).obj α :=
  (coverCechHomotopyEquiv R U hU).toHomologyIso 0 ≪≫
    HomologicalComplex.singleObjHomologySelfIso (.down ℕ) 0 ((ModuleCat.free R).obj α)

variable (X : TopCat.{u}) (U : ι → Set X) (n : ℕ)

def SmallSingularSimplex :=
  {σ : (TopCat.toSSet.obj X).obj (.op ⦋n⦌) //
    ∃ i, Set.range (X.toSSetObjEquiv (.op ⦋n⦌) σ) ⊆ U i}

def smallSingularSimplexCover (i : ι) : Set (SmallSingularSimplex X U n) :=
  {σ | Set.range (X.toSSetObjEquiv (.op ⦋n⦌) σ.1) ⊆ U i}

theorem smallSingularSimplexCover_covers (σ : SmallSingularSimplex X U n) :
    ∃ i, σ ∈ smallSingularSimplexCover X U n i :=
  σ.2

def smallSingularCechHomotopyEquiv :
    HomotopyEquiv (coverCechChains R (smallSingularSimplexCover X U n))
      ((ChainComplex.single₀ (ModuleCat R)).obj
        ((ModuleCat.free R).obj (SmallSingularSimplex X U n))) :=
  coverCechHomotopyEquiv R (smallSingularSimplexCover X U n)
    (smallSingularSimplexCover_covers X U n)

theorem smallSingularCech_exactAt_succ (k : ℕ) :
    (coverCechChains R (smallSingularSimplexCover X U n)).ExactAt (k + 1) :=
  coverCech_exactAt_succ R (smallSingularSimplexCover X U n)
    (smallSingularSimplexCover_covers X U n) k

end

end OAI.AlgebraicTopology.DeRham.Comparison.CechCoverRows
