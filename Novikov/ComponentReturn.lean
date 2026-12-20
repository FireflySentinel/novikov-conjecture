module

public import Novikov.ComponentLMaps

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open Novikov.ProjectiveLFunctor Novikov.AdditiveAdjoint
open scoped Classical

namespace Novikov

variable {C : Type} [Category.{0} C] [Preadditive C] {I : Type} (κ : C → I)
    (hzero : ∀ {X Y : C}, κ X≠κ Y → ∀ f : X ⟶ Y, f=0) (d : AdditiveAdjoint C) (c : I)

set_option backward.isDefEq.respectTransparency false in
theorem componentRowProjection_complete (X : Mat_ C) (hX : ∀ i, κ (X.X i)=c) :
    d.matrixAdjoint (componentRowInclusion κ c X)≫componentRowInclusion κ c X=𝟙 X := by
  rw [componentRowInclusion_adjoint]
  apply Mat_.hom_ext
  intro i j
  let k : {i : X.ι // κ (X.X i)=c} := ⟨i,hX i⟩
  change ∑ l : {i : X.ι // κ (X.X i)=c},
    (if h : i=l.val then eqToHom (congrArg X.X h) else 0)≫componentRowInclusion κ c X l j=_
  rw [Finset.sum_eq_single k]
  · by_cases h : i=j
    · subst j
      rw [Mat_.id_apply_self]
      simp [componentRowInclusion,k]
    · rw [Mat_.id_apply_of_ne _ _ _ h]
      simp [componentRowInclusion,k,h]
  · intro l _ hl
    have hi : i≠l.val := fun he=>hl (Subtype.ext he.symm)
    simp [hi]
  · simp

abbrev componentReturnMap :=
  (componentInclusionAdjointMap κ d c).comp (componentMatAdjointMap κ hzero d c)

set_option backward.isDefEq.respectTransparency false in
def componentReturnInclusion (X : Mat_ (ComponentCategory κ c)) :
    X ⟶ (componentReturnMap κ hzero d c).obj X :=
  fun i j => if h : i=j.val then eqToHom (ObjectProperty.FullSubcategory.ext (congrArg (fun k => (X.X k).obj) h)) else 0

set_option backward.isDefEq.respectTransparency false in
theorem componentReturnInclusion_map (X : Mat_ (ComponentCategory κ c)) :
    (componentInclusionFunctor κ c).mapMat_.map (componentReturnInclusion κ hzero d c X)=
      d.matrixAdjoint (componentRowInclusion κ c ((componentInclusionFunctor κ c).mapMat_.obj X)) := by
  rw [componentRowInclusion_adjoint]
  apply Mat_.hom_ext
  intro i j
  change (componentReturnInclusion κ hzero d c X i j).hom=
    (if h : i=j.val then eqToHom (congrArg (fun k => (X.X k).obj) h) else 0)
  by_cases h : i=j.val
  · subst i
    simp [componentReturnInclusion]
  · simp [componentReturnInclusion,h]

theorem componentInclusionFunctor_mapAdjoint {X Y : Mat_ (ComponentCategory κ c)} (f : X ⟶ Y) :
    (componentInclusionFunctor κ c).mapMat_.map ((componentAdjoint κ d c).matrixAdjointData.adj X Y f)=
      d.matrixAdjoint ((componentInclusionFunctor κ c).mapMat_.map f) := rfl

set_option backward.isDefEq.respectTransparency false in
def componentReturnUnitaryInclusion : (componentReturnMap κ hzero d c).UnitaryInclusion where
  inclusion := componentReturnInclusion κ hzero d c
  isometric X := by
    let F := (componentInclusionFunctor κ c).mapMat_
    apply F.map_injective
    rw [F.map_comp,componentInclusionFunctor_mapAdjoint,componentReturnInclusion_map,matrixAdjoint_adj]
    rw [componentRowProjection_complete κ d c (F.obj X) (fun i=>(X.X i).property),F.map_id]
  compresses {X Y} f := by
    let F := (componentInclusionFunctor κ c).mapMat_
    apply F.map_injective
    rw [F.map_comp,F.map_comp,componentInclusionFunctor_mapAdjoint,componentReturnInclusion_map,
      componentReturnInclusion_map,matrixAdjoint_adj]
    change componentRowInclusion κ c (F.obj X)≫F.map f≫d.matrixAdjoint (componentRowInclusion κ c (F.obj Y))=
      (componentFullProjection κ hzero d c).map (F.map f)
    rw [← Category.assoc,← componentRowInclusion_natural κ hzero d c (F.map f),Category.assoc,
      componentRowInclusion_isometric κ d c]
    exact Category.comp_id ((componentFullProjection κ hzero d c).map (F.map f))

theorem componentProjectionLMap_same (n : ℤ) :
    (componentProjectionLMap κ hzero d c n).comp (componentInclusionLMap κ d c n)=AddMonoidHom.id _ :=
  (componentInclusionAdjointMap κ d c).projectiveSymmetricLMap_comp_eq_id
    (componentMatAdjointMap κ hzero d c) (componentReturnUnitaryInclusion κ hzero d c) n

end Novikov
