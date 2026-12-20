module

public import Novikov.MatchingCorner
public import Novikov.ReducedMoritaAlgebra

@[expose] public section

noncomputable section

open scoped Classical Matrix
open Matrix

namespace Novikov

variable {ι κ R : Type*} [Fintype ι] [Fintype κ] [NonUnitalRing R] [StarRing R]
  [Module ℂ R] [IsScalarTower ℂ R R] [SMulCommClass ℂ R R] [StarModule ℂ R]

def matrixEmbeddingMap (e : ι ↪ κ) : Matrix ι ι R →⋆ₙₐ[ℂ] Matrix κ κ R where
  toFun := extendMatrix e
  map_zero' := extendMatrix_zero e
  map_add' := extendMatrix_add e
  map_mul' := extendMatrix_mul e
  map_smul' := extendMatrix_smul e
  map_star' := extendMatrix_star e

omit [Fintype ι] [Fintype κ] [StarRing R] [Module ℂ R] [IsScalarTower ℂ R R]
  [SMulCommClass ℂ R R] [StarModule ℂ R] in
theorem extendMatrix_single (e : ι ↪ κ) (i : ι) (a : R) :
    extendMatrix e (Matrix.single i i a) = Matrix.single (e i) (e i) a := by
  apply Matrix.ext
  intro k l
  by_cases hk : k ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hk
    by_cases hl : l ∈ Set.range e
    · obtain ⟨q, rfl⟩ := hl
      rw [extendMatrix_apply]
      simp [Matrix.single, e.injective.eq_iff]
    · rw [extendMatrix_right_zero _ _ _ _ hl, Matrix.single_apply_of_col_ne]
      intro h
      exact hl ⟨i,h⟩
  · rw [extendMatrix_left_zero _ _ _ _ hk, Matrix.single_apply_of_row_ne]
    intro h
    exact hk ⟨i,h⟩

omit [IsScalarTower ℂ R R] [SMulCommClass ℂ R R] [StarModule ℂ R] in
theorem matrixEmbedding_corner (e : ι ↪ κ) (i : ι) :
    (matrixEmbeddingMap (R := R) e).comp (nonUnitalCorner i) = nonUnitalCorner (e i) := by
  apply NonUnitalStarAlgHom.ext
  intro a
  exact extendMatrix_single e i a

variable {D : Type*} [NonUnitalNormedRing D] [NormedSpace ℂ D] [CompleteSpace D]
  [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [StarRing D] [StarModule ℂ D] [ContinuousStar D]

theorem reducedMatrixEmbedding_bijective (e : ι ↪ κ) (i : ι) :
    Function.Bijective (reducedRationalWittMap (matrixEmbeddingMap (R := D) e)) := by
  let e₁ := reducedMatrixCornerEquiv (D := D) i
  let e₂ := reducedMatrixCornerEquiv (D := D) (e i)
  have h (x : ReducedRationalWitt D) : reducedRationalWittMap (matrixEmbeddingMap e) (e₁ x) = e₂ x := by
    change reducedRationalWittMap (matrixEmbeddingMap e)
      (reducedRationalWittMap (nonUnitalCorner i) x) = reducedRationalWittMap (nonUnitalCorner (e i)) x
    rw [← AddMonoidHom.comp_apply, ← reducedRationalWittMap_comp, matrixEmbedding_corner]
  constructor
  · intro a b hab
    obtain ⟨x,rfl⟩ := e₁.surjective a
    obtain ⟨y,rfl⟩ := e₁.surjective b
    rw [h,h] at hab
    exact congrArg e₁ (e₂.injective hab)
  · intro a
    obtain ⟨x,rfl⟩ := e₂.surjective a
    exact ⟨e₁ x, h x⟩

def reducedMatrixEmbeddingEquiv (e : ι ↪ κ) (i : ι) :
    ReducedRationalWitt (Matrix ι ι D) ≃+ ReducedRationalWitt (Matrix κ κ D) :=
  AddEquiv.ofBijective (reducedRationalWittMap (matrixEmbeddingMap (R := D) e))
    (reducedMatrixEmbedding_bijective (D := D) e i)


end Novikov
