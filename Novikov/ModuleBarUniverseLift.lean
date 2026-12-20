module

public import Novikov.ModuleBarAugmentation
public import Mathlib.Algebra.Category.ModuleCat.Ulift

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open scoped Classical Simplicial DirectSum

namespace Novikov

variable {C : Type} [Category C] (F : C ⥤ ModuleCat.{0} ℚ)

abbrev rationalModuleUniverseLift := ModuleCat.uliftFunctor.{1,0} ℚ

def moduleBarLiftDegreeEquiv (Δ : SimplexCategoryᵒᵖ) :
    ULift.{1} (ModuleBarSpace.{0,0} F Δ) ≃ₗ[ℚ] ModuleBarSpace.{0,1} (F ⋙ rationalModuleUniverseLift) Δ :=
  ULift.moduleEquiv.trans (DirectSum.congrLinearEquiv (fun _ => ULift.moduleEquiv.symm))

theorem moduleBarLiftDegreeEquiv_lof (Δ : SimplexCategoryᵒᵖ)
    (x : ModuleBarIndex (C:=C) Δ) (y : ModuleBarSummand F Δ x) :
    moduleBarLiftDegreeEquiv F Δ (ULift.up (DirectSum.lof ℚ _ _ x y)) =
      DirectSum.lof ℚ _ _ x (ULift.up y) := by
  change DFinsupp.mapRange (fun _ y => ULift.up y) (fun _ => rfl) (DFinsupp.single x y) =
    DFinsupp.single x (ULift.up y)
  exact DFinsupp.mapRange_single

set_option backward.isDefEq.respectTransparency false in
def moduleBarLiftSimplicialIso :
    simplicialModuleBar.{0,0} F ⋙ rationalModuleUniverseLift ≅
      simplicialModuleBar.{0,1} (F ⋙ rationalModuleUniverseLift) :=
  NatIso.ofComponents (fun Δ => (moduleBarLiftDegreeEquiv F Δ).toModuleIso) (by
    intro Δ Γ f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨a⟩
    change moduleBarLiftDegreeEquiv F Γ (ULift.up (moduleBarMap F f a))=
      moduleBarMap (F⋙rationalModuleUniverseLift) f (moduleBarLiftDegreeEquiv F Δ (ULift.up a))
    induction a using DirectSum.induction_on with
    | zero =>
      rw [map_zero]
      change moduleBarLiftDegreeEquiv F Γ 0 =
        moduleBarMap (F⋙rationalModuleUniverseLift) f (moduleBarLiftDegreeEquiv F Δ 0)
      simp only [map_zero]
    | add a b ha hb =>
      rw [map_add]
      change moduleBarLiftDegreeEquiv F Γ (ULift.up (moduleBarMap F f a)+ULift.up (moduleBarMap F f b)) =
        moduleBarMap (F⋙rationalModuleUniverseLift) f (moduleBarLiftDegreeEquiv F Δ (ULift.up a+ULift.up b))
      rw [map_add,map_add,map_add,ha,hb]
    | of x y =>
      rw [←DirectSum.lof_eq_of ℚ _ _ x y,moduleBarMap_lof,moduleBarLiftDegreeEquiv_lof,
        moduleBarLiftDegreeEquiv_lof,moduleBarMap_lof]
      rfl)

def moduleBarLiftComplexIso :
    (rationalModuleUniverseLift.mapHomologicalComplex _).obj (moduleBarComplex F) ≅
      moduleBarComplex (F ⋙ rationalModuleUniverseLift) :=
  (alternatingFaceMapComplexCompMapHomologicalComplexIso rationalModuleUniverseLift).app (simplicialModuleBar F) ≪≫
    (alternatingFaceMapComplex _).mapIso (moduleBarLiftSimplicialIso F)

variable {X : ModuleCat.{0} ℚ} (c : F ⟶ (Functor.const C).obj X)

def moduleBarLiftCocone :
    (F ⋙ rationalModuleUniverseLift) ⟶ (Functor.const C).obj (rationalModuleUniverseLift.obj X) where
  app x := rationalModuleUniverseLift.map (c.app x)
  naturality x y f := by
    change rationalModuleUniverseLift.map (F.map f) ≫ rationalModuleUniverseLift.map (c.app y) =
      rationalModuleUniverseLift.map (c.app x) ≫ 𝟙 _
    exact (rationalModuleUniverseLift.map_comp (F.map f) (c.app y)).symm.trans
      ((congrArg rationalModuleUniverseLift.map (c.naturality f)).trans
        ((congrArg rationalModuleUniverseLift.map (Category.comp_id (c.app x))).trans
          (Category.comp_id _).symm))

theorem moduleBarLiftComplexIso_augmentation :
    (moduleBarLiftComplexIso F).hom ≫ moduleBarAugmentation (F ⋙ rationalModuleUniverseLift)
      (moduleBarLiftCocone F c) =
    (rationalModuleUniverseLift.mapHomologicalComplex _).map (moduleBarAugmentation F c) ≫
      (HomologicalComplex.singleMapHomologicalComplex rationalModuleUniverseLift (ComplexShape.down ℕ) 0).hom.app X := by
  apply HomologicalComplex.to_single_hom_ext
  have hh : ((HomologicalComplex.singleMapHomologicalComplex rationalModuleUniverseLift
      (ComplexShape.down ℕ) 0).hom.app X).f 0 = 𝟙 _ := by
    change eqToHom (rfl : rationalModuleUniverseLift.obj X = rationalModuleUniverseLift.obj X)=𝟙 _
    exact eqToHom_refl (rationalModuleUniverseLift.obj X) rfl
  simp only [HomologicalComplex.comp_f,hh,moduleBarAugmentation,moduleBarAugmented]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨x⟩
  change moduleBarAugmentLinear (F ⋙ rationalModuleUniverseLift) (moduleBarLiftCocone F c)
      (op ⦋0⦌) (moduleBarLiftDegreeEquiv F (op ⦋0⦌) (ULift.up x)) =
    ULift.up (moduleBarAugmentLinear F c (op ⦋0⦌) x)
  induction x using DirectSum.induction_on with
  | zero =>
    change moduleBarAugmentLinear (F ⋙ rationalModuleUniverseLift) (moduleBarLiftCocone F c)
      (op ⦋0⦌) (moduleBarLiftDegreeEquiv F (op ⦋0⦌) 0) =
        ULift.up (moduleBarAugmentLinear F c (op ⦋0⦌) 0)
    simp only [map_zero]
    rfl
  | add x y hx hy =>
    change moduleBarAugmentLinear (F ⋙ rationalModuleUniverseLift) (moduleBarLiftCocone F c)
      (op ⦋0⦌) (moduleBarLiftDegreeEquiv F (op ⦋0⦌) (ULift.up x+ULift.up y)) =
      ULift.up (moduleBarAugmentLinear F c (op ⦋0⦌) (x+y))
    rw [map_add,map_add,hx,hy,map_add]
    rfl
  | of x y =>
    rw [←DirectSum.lof_eq_of ℚ _ _ x y,moduleBarLiftDegreeEquiv_lof]
    have h₀ := moduleBarAugmentLinear_lof F c (op ⦋0⦌) x y
    have h₁ := moduleBarAugmentLinear_lof (F ⋙ rationalModuleUniverseLift) (moduleBarLiftCocone F c)
      (op ⦋0⦌) x (show ModuleBarSummand (F ⋙ rationalModuleUniverseLift) (op ⦋0⦌) x from ULift.up y)
    exact h₁.trans (congrArg ULift.up h₀).symm

theorem moduleBarLiftAugmentation_quasiIso (h : QuasiIso (moduleBarAugmentation F c)) :
    QuasiIso (moduleBarAugmentation (F ⋙ rationalModuleUniverseLift) (moduleBarLiftCocone F c)) := by
  have h' : QuasiIso ((moduleBarLiftComplexIso F).hom ≫
      moduleBarAugmentation (F ⋙ rationalModuleUniverseLift) (moduleBarLiftCocone F c)) := by
    rw [moduleBarLiftComplexIso_augmentation]
    let h₀ := h
    infer_instance
  let h₀ := h'
  exact quasiIso_of_comp_left (moduleBarLiftComplexIso F).hom
    (moduleBarAugmentation (F ⋙ rationalModuleUniverseLift) (moduleBarLiftCocone F c))

end Novikov
