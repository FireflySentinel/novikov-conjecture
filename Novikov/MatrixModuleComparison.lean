module

public import Mathlib.CategoryTheory.Preadditive.Mat
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.Idempotents.Karoubi
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.Star.BigOperators

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents
open scoped Classical Matrix

namespace Novikov

universe u

variable (R : Type) [Ring R] [StarRing R]

abbrev matrixFreeObject (X : Mat_ (SingleObj R)) := ModuleCat.of R (X.ι → R)

def matrixLeftModuleMatrix {X Y : Mat_ (SingleObj R)} (f : X ⟶ Y) : Matrix X.ι Y.ι R :=
  fun i j=>star (f i j)

theorem matrixLeftModuleMatrix_comp {X Y Z : Mat_ (SingleObj R)} (f : X ⟶ Y) (g : Y ⟶ Z) :
    matrixLeftModuleMatrix R (f ≫ g)=matrixLeftModuleMatrix R f * matrixLeftModuleMatrix R g := by
  ext i k
  change star (∑ j : Y.ι, g j k * f i j) = ∑ j : Y.ι, star (f i j)*star (g j k)
  simp only [star_sum,star_mul]

theorem matrixLeftModuleMatrix_id (X : Mat_ (SingleObj R)) :
    matrixLeftModuleMatrix R (𝟙 X)=1 := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [matrixLeftModuleMatrix]
    change star (1:R)=1
    exact star_one R
  · simp [matrixLeftModuleMatrix,h]

abbrev matrixLeftModuleFunctor : Mat_ (SingleObj R) ⥤ ModuleCat R where
  obj := matrixFreeObject R
  map f := ModuleCat.ofHom (Matrix.toLinearMapRight' (matrixLeftModuleMatrix R f))
  map_id X := by
    apply ModuleCat.hom_ext
    change Matrix.toLinearMapRight' (matrixLeftModuleMatrix R (𝟙 X))=LinearMap.id
    rw [matrixLeftModuleMatrix_id,Matrix.toLinearMapRight'_one]
  map_comp f g := by
    apply ModuleCat.hom_ext
    change Matrix.toLinearMapRight' (matrixLeftModuleMatrix R (f ≫ g)) =
      (Matrix.toLinearMapRight' (matrixLeftModuleMatrix R g)).comp (Matrix.toLinearMapRight' (matrixLeftModuleMatrix R f))
    rw [matrixLeftModuleMatrix_comp,Matrix.toLinearMapRight'_mul]

def matrixLeftModulePreimage {X Y : Mat_ (SingleObj R)}
    (f : (matrixLeftModuleFunctor R).obj X ⟶ (matrixLeftModuleFunctor R).obj Y) : X ⟶ Y :=
  fun i j=>star (LinearMap.toMatrixRight' f.hom i j)

theorem matrixLeftModuleFunctor_map_preimage {X Y : Mat_ (SingleObj R)}
    (f : (matrixLeftModuleFunctor R).obj X ⟶ (matrixLeftModuleFunctor R).obj Y) :
    (matrixLeftModuleFunctor R).map (matrixLeftModulePreimage R f)=f := by
  apply ModuleCat.hom_ext
  change Matrix.toLinearMapRight' (matrixLeftModuleMatrix R (matrixLeftModulePreimage R f))=f.hom
  have h : matrixLeftModuleMatrix R (matrixLeftModulePreimage R f)=LinearMap.toMatrixRight' f.hom := by
    ext i j
    exact star_star _
  rw [h]
  exact LinearEquiv.symm_apply_apply _ _

instance matrixLeftModuleFunctor_full : (matrixLeftModuleFunctor R).Full where
  map_surjective := fun f => ⟨matrixLeftModulePreimage R f,matrixLeftModuleFunctor_map_preimage R f⟩

instance matrixLeftModuleFunctor_faithful : (matrixLeftModuleFunctor R).Faithful where
  map_injective {X Y} := by
    intro f g h
    have h' : Matrix.toLinearMapRight' (matrixLeftModuleMatrix R f)=
      Matrix.toLinearMapRight' (matrixLeftModuleMatrix R g) :=
      congrArg ModuleCat.Hom.hom h
    have hm := Matrix.toLinearMapRight'.injective h'
    apply Mat_.hom_ext
    intro i j
    exact star_injective (congrFun (congrFun hm i) j)

instance matrixLeftModuleFunctor_additive : (matrixLeftModuleFunctor R).Additive where
  map_add {_ _} f g := by
    apply ModuleCat.hom_ext
    change Matrix.toLinearMapRight' (matrixLeftModuleMatrix R (f+g)) =
      Matrix.toLinearMapRight' (matrixLeftModuleMatrix R f)+Matrix.toLinearMapRight' (matrixLeftModuleMatrix R g)
    rw [← map_add]
    congr 1
    ext i j
    exact star_add _ _

end Novikov
