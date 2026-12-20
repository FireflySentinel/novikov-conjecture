module

public import Bost.Criterion.Universal.Properties
public import Novikov.ReducedWittHomotopy
public import Novikov.ReducedProductEquiv
public import Mathlib.Algebra.Category.Grp.Preadditive

@[expose] public section

noncomputable section

open CategoryTheory Bost

namespace Novikov.KK

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

open Bost.KK Bost.Statement Bost.Criterion

instance coefficientCStar (X : Obj.{u} ℂ G) : NonUnitalCStarAlgebra X.alg.carrier where

abbrev representative (X : StarObj.{u} ℂ G) := CrossedProduct (X : Obj.{u} ℂ G).alg.action

def crossedMap {X Y : StarObj.{u} ℂ G} (f : X ⟶ Y) :
    representative X →⋆ₙₐ[ℂ] representative Y :=
  CrossedProduct.mapStarCoefficients (EquivHom.toHom f) (EquivHom.norm_le f) (EquivHom.equivariant f)

@[simp] theorem crossedMap_apply {X Y : StarObj.{u} ℂ G} (f : X ⟶ Y)
    (a : representative X) (g : G) : crossedMap f a g = EquivHom.toHom f (a g) := rfl

theorem crossedMap_id (X : StarObj.{u} ℂ G) :
    crossedMap (𝟙 X) = NonUnitalStarAlgHom.id ℂ (representative X) := by
  apply NonUnitalStarAlgHom.ext
  intro a
  apply CrossedProduct.ext
  intro g
  rfl

theorem crossedMap_comp {X Y Z : StarObj.{u} ℂ G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    crossedMap (f≫g) = (crossedMap g).comp (crossedMap f) := by
  apply NonUnitalStarAlgHom.ext
  intro a
  apply CrossedProduct.ext
  intro k
  rfl

def F0 : StarObj.{u} ℂ G ⥤ AddCommGrpCat.{max u v} where
  obj X := AddCommGrpCat.of (ReducedRationalWitt (representative X))
  map f := AddCommGrpCat.ofHom (reducedRationalWittMap (crossedMap f))
  map_id X := by
    rw [crossedMap_id,reducedRationalWittMap_id]
    rfl
  map_comp f g := by
    rw [crossedMap_comp,reducedRationalWittMap_comp]
    rfl

theorem F0_homotopyInvariant : HomotopyInvariant (F0 (G:=G)) := by
  intro X Y H hc he
  change AddCommGrpCat.ofHom (reducedRationalWittMap (crossedMap (EquivHom.mk (H 0) (he 0) : X ⟶ Y))) =
    AddCommGrpCat.ofHom (reducedRationalWittMap (crossedMap (EquivHom.mk (H 1) (he 1) : X ⟶ Y)))
  congr 1
  exact CrossedProduct.reducedCrossedWittMap_eq_of_homotopy H hc
    (fun t=>EquivHom.norm_le (EquivHom.mk (H t) (he t))) he 0 1

theorem crossedMap_surjective {X Y : StarObj.{u} ℂ G} (f : X ⟶ Y)
    (hf : Function.Surjective (EquivHom.toHom f)) : Function.Surjective (crossedMap f) :=
  CrossedProduct.mapCoefficients_surjective (EquivHom.toHom f).toNonUnitalAlgHom
    (EquivHom.norm_le f) (EquivHom.equivariant f) hf

end Novikov.KK
