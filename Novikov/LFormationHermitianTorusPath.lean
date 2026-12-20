module

public import Novikov.LFormationHermitianTorus
public import Novikov.LFormationHomotopy
public import Novikov.WittStable
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Star

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open Matrix
open scoped Classical Matrix

namespace Novikov

open ProjectiveLFunctor AdditiveAdjoint

universe u
variable {R : Type u} [Ring R] [StarRing R]
  {ι κ : Type} [Fintype ι] [Fintype κ]
  {a : HermitianFormData R ι} {b : HermitianFormData R κ}

theorem hermitianTorus_conj (H : ProjectiveHomUniqueHalf (C:=RingFree R))
    (e : a.Isometry b) (U : a.Isometry a) (V : b.Isometry b)
    (h : e.forward*U.forward=V.forward*e.forward) :
    hermitianTorusClass a U H=hermitianTorusClass b V H := by
  change (hermitianTorusFormation a U H).lClass=(hermitianTorusFormation b V H).lClass
  apply torus_isometry_class _ _ _ _ _ _
    (hermitianTorus_symmetric a) (hermitianTorus_symmetric b)
    (hermitianTorus_unitary a U) (hermitianTorus_unitary b V) (hermitianProjectiveIso e)
  · apply Karoubi.hom_ext
    change matrixAsMorphism (e.forwardᴴ)≫matrixAsMorphism a.inverse≫matrixAsMorphism e.forward=
      matrixAsMorphism b.inverse
    rw [matrixAsMorphism_comp,matrixAsMorphism_comp,e.preserves_inverse]
  · apply Karoubi.hom_ext
    change matrixAsMorphism U.forward≫matrixAsMorphism e.forward=
      matrixAsMorphism e.forward≫matrixAsMorphism V.forward
    rw [matrixAsMorphism_comp,matrixAsMorphism_comp,h]

section Evaluation

variable {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
  {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [StarRing A] [ContinuousStar A] [CompleteSpace A]

def torusEvaluation (t : X) : C(X,A)→⋆ₙ+* A where
  toFun f := f t
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

theorem hermitianTorus_eval_eq (b : HermitianFormData C(X,A) ι) (V : b.Isometry b)
    (H : ProjectiveHomUniqueHalf (C:=RingFree C(X,A))) (H' : ProjectiveHomUniqueHalf (C:=RingFree A))
    (t₀ t₁ : X) :
    hermitianTorusClass (b.map (torusEvaluation t₀)) (V.map (torusEvaluation t₀)) H'=
      hermitianTorusClass (b.map (torusEvaluation t₁)) (V.map (torusEvaluation t₁)) H' := by
  have h₀ := hermitianTorus_map b V (torusEvaluation t₀) H H'
  have h₁ := hermitianTorus_map b V (torusEvaluation t₁) H H'
  have h := ringLMap_one_eq_of_homotopy (fun t : X => torusEvaluation (A:=A) t)
    (fun f : C(X,A) => f.continuous) t₀ t₁
  exact h₀.symm.trans ((DFunLike.congr_fun h (hermitianTorusClass b V H)).trans h₁)

end Evaluation

end Novikov
