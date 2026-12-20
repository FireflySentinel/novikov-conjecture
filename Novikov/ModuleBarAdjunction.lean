module

public import Novikov.ModuleBarHomotopy

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open scoped Classical Simplicial DirectSum

namespace Novikov

universe u v

variable {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ ModuleCat.{max u v} ℚ)

theorem moduleBarTransform_id :
    moduleBarTransform F F (𝟭 C) (𝟙 F)=𝟙 (simplicialModuleBar F) := by
  ext1 Δ
  apply ModuleCat.hom_ext
  apply DirectSum.linearMap_ext
  intro x
  apply LinearMap.ext
  intro y
  change moduleBarTransformLinear F F (𝟭 C) (𝟙 F) Δ (DirectSum.lof ℚ _ _ x y)=_
  rw [moduleBarTransformLinear_lof]
  rfl

variable {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R)

def moduleBarRightAdjointComparison : simplicialModuleBar (R ⋙ F) ⟶ simplicialModuleBar F :=
  moduleBarTransform (R ⋙ F) F R (𝟙 _)

def moduleBarRightAdjointSection : simplicialModuleBar F ⟶ simplicialModuleBar (R ⋙ F) :=
  moduleBarTransform F (R ⋙ F) L (Functor.whiskerRight a.unit F)

theorem moduleBarRightAdjointSection_comp :
    moduleBarRightAdjointSection F a ≫ moduleBarRightAdjointComparison F (R:=R)=
      moduleBarTransform F F (L⋙R) (Functor.whiskerRight a.unit F) := by
  unfold moduleBarRightAdjointComparison moduleBarRightAdjointSection
  rw [moduleBarTransform_comp]
  rfl

theorem moduleBarRightAdjointComparison_comp :
    moduleBarRightAdjointComparison F (R:=R) ≫ moduleBarRightAdjointSection F a=
      moduleBarTransform (R⋙F) (R⋙F) (R⋙L)
        (Functor.whiskerLeft R (Functor.whiskerRight a.unit F)) := by
  unfold moduleBarRightAdjointComparison moduleBarRightAdjointSection
  rw [moduleBarTransform_comp]
  rfl

def moduleBarRightAdjointUnitHomotopy :
    SimplicialObject.Homotopy (𝟙 (simplicialModuleBar F))
      (moduleBarRightAdjointSection F a ≫ moduleBarRightAdjointComparison F (R:=R)) := by
  have H := moduleBarNaturalHomotopy F F a.unit (𝟙 F)
  rw [moduleBarTransform_id,Category.id_comp] at H
  rw [moduleBarRightAdjointSection_comp]
  exact H

def moduleBarRightAdjointCounitHomotopy :
    SimplicialObject.Homotopy
      (moduleBarRightAdjointComparison F (R:=R) ≫ moduleBarRightAdjointSection F a)
      (𝟙 (simplicialModuleBar (R⋙F))) := by
  let η := Functor.whiskerLeft R (Functor.whiskerRight a.unit F)
  have H := moduleBarNaturalHomotopy (R⋙F) (R⋙F) a.counit η
  have he : η ≫ Functor.whiskerRight a.counit (R⋙F)=𝟙 (R⋙F) := by
    ext1
    funext X
    change F.map (a.unit.app (R.obj X)) ≫ F.map (R.map (a.counit.app X)) = 𝟙 (F.obj (R.obj X))
    rw [←F.map_comp,a.right_triangle_components]
    exact F.map_id _
  rw [he,moduleBarTransform_id] at H
  rw [moduleBarRightAdjointComparison_comp]
  exact H

def moduleBarRightAdjointHomotopyEquiv : HomotopyEquiv (moduleBarComplex (R⋙F)) (moduleBarComplex F) where
  hom := (alternatingFaceMapComplex _).map (moduleBarRightAdjointComparison F (R:=R))
  inv := (alternatingFaceMapComplex _).map (moduleBarRightAdjointSection F a)
  homotopyHomInvId := by
    simpa only [moduleBarComplex,CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_id] using
      (moduleBarRightAdjointCounitHomotopy F a).toChainHomotopy
  homotopyInvHomId := by
    simpa only [moduleBarComplex,CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_id] using
      (moduleBarRightAdjointUnitHomotopy F a).toChainHomotopy.symm

end Novikov
