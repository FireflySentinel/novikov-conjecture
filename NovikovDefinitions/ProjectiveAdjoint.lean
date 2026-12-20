module

public import Mathlib

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents
open scoped Classical

namespace Novikov

universe u v w

structure AdditiveAdjoint (C : Type u) [Category.{v} C] [Preadditive C] where
  adj (X Y : C) : (X ⟶ Y) →+ (Y ⟶ X)
  adj_id (X : C) : adj X X (𝟙 X) = 𝟙 X
  adj_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    adj X Z (f ≫ g) = adj Y Z g ≫ adj X Y f
  adj_adj {X Y : C} (f : X ⟶ Y) : adj Y X (adj X Y f) = f

namespace AdditiveAdjoint

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)

def matrixAdjoint {X Y : Mat_ C} (f : X ⟶ Y) : Y ⟶ X :=
  fun j i => d.adj (X.X i) (Y.X j) (f i j)

def matrixAdjointData : AdditiveAdjoint (Mat_ C) where
  adj _ _ := {
    toFun := matrixAdjoint d
    map_zero' := by apply Mat_.hom_ext; intro i j; exact map_zero _
    map_add' f g := by apply Mat_.hom_ext; intro i j; exact map_add _ _ _ }
  adj_id X := by
    apply Mat_.hom_ext
    intro i j
    by_cases h : i = j
    · subst j
      change d.adj (X.X i) (X.X i) ((𝟙 X : X ⟶ X) i i) = _
      rw [Mat_.id_apply_self, d.adj_id]
    · change d.adj (X.X j) (X.X i) ((𝟙 X : X ⟶ X) j i) = _
      rw [Mat_.id_apply_of_ne X j i (Ne.symm h), map_zero, Mat_.id_apply_of_ne X i j h]
  adj_comp {X Y Z} f g := by
    apply Mat_.hom_ext
    intro i j
    change d.adj (X.X j) (Z.X i) (∑ k : Y.ι, f j k ≫ g k i) =
      ∑ k : Y.ι, d.adj (Y.X k) (Z.X i) (g k i) ≫ d.adj (X.X j) (Y.X k) (f j k)
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => d.adj_comp _ _
  adj_adj f := by
    apply Mat_.hom_ext
    intro i j
    exact d.adj_adj _

def projectiveDualObj (P : Karoubi C) : Karoubi C where
  X := P.X
  p := d.adj P.X P.X P.p
  idem := by rw [← d.adj_comp, P.idem]

def projectiveAdjoint {P Q : Karoubi C} (f : P ⟶ Q) : projectiveDualObj d Q ⟶ projectiveDualObj d P where
  f := d.adj P.X Q.X f.f
  comm := by
    change d.adj Q.X Q.X Q.p ≫ d.adj P.X Q.X f.f ≫ d.adj P.X P.X P.p = d.adj P.X Q.X f.f
    rw [← d.adj_comp, ← d.adj_comp, Category.assoc, f.comm]

end AdditiveAdjoint

def singleObjAdjointData (R : Type*) [Ring R] [StarRing R] : AdditiveAdjoint (SingleObj R) where
  adj _ _ := {
    toFun := star
    map_zero' := star_zero _
    map_add' := star_add }
  adj_id _ := star_one _
  adj_comp f g := star_mul g f
  adj_adj f := star_star f

end Novikov
