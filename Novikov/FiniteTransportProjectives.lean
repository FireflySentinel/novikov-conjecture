module

public import Novikov.FiniteCategoryProjectives
public import Novikov.Vanishing
public import Novikov.ProjectiveRingEquivalence
public import Mathlib.Algebra.Star.Subalgebra

@[expose] public section

noncomputable section

open CategoryTheory Bost Bost.CrossedProduct
open scoped Classical TensorProduct

namespace Novikov.FiniteTransportProjectives

open FiniteCategoryProjectives

variable {G A : Type*} {S : Type} [Group G] [MulAction G S] [NormedRing A] [NormedAlgebra ℂ A]
  [CompleteSpace A] [StarRing A] [CStarRing A] [StarModule ℂ A]
variable (α : IsometricAction ℂ G A) [α.PreservesStar]

omit [StarRing A] [CStarRing A] [StarModule ℂ A] [α.PreservesStar] in
theorem matches_one {ι : Type*} [Fintype ι] (x : ι → S) : Matches α x (1 : Matrix ι ι (CrossedProduct α)) := by
  intro i j g h
  by_cases h' : i=j
  · subst j
    rw [Matrix.one_apply_eq]
    exact TransportCategory.Matches.one (α := α) _ g h
  · rw [Matrix.one_apply_ne h']
    rfl

def matchingUnitalAlgebra {ι : Type*} [Fintype ι] (x : ι → S) : StarSubalgebra ℂ (Matrix ι ι (CrossedProduct α)) :=
  (matchingAlgebra α x).toStarSubalgebra (matches_one α x)

variable [Fintype S]

def transportObjectEquiv : TransportCategory.Obj α S ≃ S where
  toFun s := s.point
  invFun s := ⟨s⟩
  left_inv s := by cases s; rfl
  right_inv _ := rfl

instance : Fintype (TransportCategory.Obj α S) := Fintype.ofEquiv S (transportObjectEquiv α).symm

abbrev EndRing := GeneratorRing (transportAdjointData (S := S) α)

def generatorMatchingEquiv : EndRing (S:=S) α ≃⋆+* matchingUnitalAlgebra α (transportObjectEquiv (S:=S) α) := by
  let d := transportAdjointData (S := S) α
  refine {
    toFun a := ⟨fun i j => ((generatorHom d a) j i).val,fun i j g h => ((generatorHom d a) j i).property g h⟩
    invFun a := ofGeneratorHom d (fun i j => ⟨a.val j i,a.property j i⟩)
    left_inv a := by
      apply (Function.LeftInverse.injective (ofGeneratorHom_hom d))
      apply Mat_.hom_ext
      intro i j
      rfl
    right_inv a := Subtype.ext rfl
    map_add' a b := Subtype.ext rfl
    map_mul' a b := by
      apply Subtype.ext
      apply Matrix.ext
      intro i j
      change ((∑ k, (generatorHom d b) j k≫(generatorHom d a) k i) : _ ⟶ _).val =
        ∑ k, ((generatorHom d a) k i).val * ((generatorHom d b) j k).val
      rw [Submodule.coe_sum]
      rfl
    map_star' a := by
      apply Subtype.ext
      apply Matrix.ext
      intro i j
      change (d.matrixAdjoint (generatorHom d a) j i).val = star ((generatorHom d a) i j).val
      rfl }

def finiteTransportProjectiveLEquiv (n : ℤ) : TransportProjectiveL (S:=S) α n ≃+
    RingProjectiveL (matchingUnitalAlgebra α (transportObjectEquiv (S:=S) α)) n :=
  (finiteCategoryProjectiveLEquiv (transportAdjointData (S:=S) α) n).trans (projectiveRingLStarEquiv (generatorMatchingEquiv (S:=S) α) n)

def finiteTransportRationalProjectiveLEquiv (n : ℤ) :
    (ℚ ⊗[ℤ] TransportProjectiveL (S:=S) α n) ≃ₗ[ℤ]
      rationalProjectiveRingL (matchingUnitalAlgebra α (transportObjectEquiv (S:=S) α)) n :=
  TensorProduct.congr (LinearEquiv.refl ℤ ℚ) (finiteTransportProjectiveLEquiv (S:=S) α n).toIntLinearEquiv

end Novikov.FiniteTransportProjectives
