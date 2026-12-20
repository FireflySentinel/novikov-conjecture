module

public import Mathlib.Topology.ContinuousMap.Star
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Algebra.Star.StarRingHom

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix

namespace Novikov.Cut

def sectionMatrix {Y R ι : Type*} [TopologicalSpace Y] [TopologicalSpace R]
    (a : Matrix ι ι C(Y,R)) : C(Y, Matrix ι ι R) where
  toFun y i j := a i j y
  continuous_toFun := continuous_matrix fun i j => (a i j).continuous

section MatrixSections

variable {Y R d : Type*} [TopologicalSpace Y] [Ring R] [TopologicalSpace R]
  [IsTopologicalRing R] [StarRing R] [ContinuousStar R] [Fintype d]

def sectionMatrixEquiv : Matrix d d C(Y,R) ≃⋆+* C(Y, Matrix d d R) where
  toFun := sectionMatrix
  invFun a i j := ⟨fun y => a y i j,a.continuous.matrix_elem i j⟩
  left_inv _ := by ext i j y; rfl
  right_inv _ := by ext y i j; rfl
  map_add' _ _ := by ext y i j; rfl
  map_mul' a b := by
    apply ContinuousMap.ext
    intro y
    apply Matrix.ext
    intro i j
    change ((a*b) i j) y = ∑ k, a i k y*b k j y
    simp [Matrix.mul_apply]
  map_star' _ := by ext y i j; rfl

end MatrixSections

end Novikov.Cut
