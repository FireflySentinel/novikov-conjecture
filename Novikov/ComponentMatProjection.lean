module

public import Novikov.ProjectiveAdjointMap
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open scoped Classical

namespace Novikov

universe u v w

variable {C : Type u} [Category.{v} C] [Preadditive C] {I : Type w} (κ : C → I)
    (hzero : ∀ {X Y : C}, κ X≠κ Y → ∀ f : X ⟶ Y, f=0)

abbrev componentProperty (c : I) : ObjectProperty C := fun X => κ X=c

abbrev ComponentCategory (c : I) := (componentProperty κ c).FullSubcategory

def componentAdjoint (d : AdditiveAdjoint C) (c : I) : AdditiveAdjoint (ComponentCategory κ c) where
  adj X Y := {
    toFun f := ObjectProperty.homMk (d.adj X.obj Y.obj f.hom)
    map_zero' := ObjectProperty.hom_ext _ (map_zero _)
    map_add' f g := ObjectProperty.hom_ext _ (map_add _ f.hom g.hom) }
  adj_id X := ObjectProperty.hom_ext _ (d.adj_id X.obj)
  adj_comp f g := ObjectProperty.hom_ext _ (d.adj_comp f.hom g.hom)
  adj_adj f := ObjectProperty.hom_ext _ (d.adj_adj f.hom)

def componentMatObject (c : I) (X : Mat_ C) : Mat_ (ComponentCategory κ c) :=
  ⟨{i : X.ι // κ (X.X i)=c},fun i => ⟨X.X i.val,i.property⟩⟩

def componentMatMap (c : I) {X Y : Mat_ C} (f : X ⟶ Y) : componentMatObject κ c X ⟶ componentMatObject κ c Y :=
  fun i j => ObjectProperty.homMk (f i.val j.val)

include hzero in
theorem componentMatMap_comp (c : I) {X Y Z : Mat_ C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    componentMatMap κ c (f≫g)=componentMatMap κ c f≫componentMatMap κ c g := by
  apply Mat_.hom_ext
  intro i j
  apply ObjectProperty.hom_ext
  change ∑ k : Y.ι, f i.val k≫g k j.val=_
  let m : ((componentMatObject κ c X).X i ⟶ (componentMatObject κ c Z).X j) →+
      (X.X i.val ⟶ Z.X j.val) := InducedCategory.homAddEquiv.toAddMonoidHom
  change ∑ k : Y.ι, f i.val k≫g k j.val = m (∑ k, componentMatMap κ c f i k≫componentMatMap κ c g k j)
  rw [map_sum]
  change ∑ k : Y.ι, f i.val k≫g k j.val=∑ k : {k : Y.ι // κ (Y.X k)=c}, f i.val k.val≫g k.val j.val
  rw [← Finset.sum_subtype (Finset.univ.filter (fun k => κ (Y.X k)=c)) (fun k => by simp) (fun k => f i.val k≫g k j.val)]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro k hk hkn
  have hne : κ (X.X i.val)≠κ (Y.X k) := by
    rw [i.property]
    exact fun h => hkn (Finset.mem_filter.mpr ⟨hk,h.symm⟩)
  rw [hzero hne (f i.val k),zero_comp]

def componentMatAdjointMap (d : AdditiveAdjoint C) (c : I) :
    ProjectiveLFunctor.AdjointMap d.matrixAdjointData (componentAdjoint κ d c).matrixAdjointData where
  obj := componentMatObject κ c
  map := {
    toFun := componentMatMap κ c
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  map_comp := componentMatMap_comp κ hzero c
  map_adj _ := rfl

end Novikov
