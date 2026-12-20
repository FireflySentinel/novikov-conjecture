module

public import Novikov.RelativeAssemblyDirectSum
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct

@[expose] public section

noncomputable section

open CategoryTheory Opposite AlgebraicTopology HomologicalComplex
open scoped Classical Simplicial TensorProduct DirectSum

namespace Novikov

universe u v w

section TensorBar

variable {C : Type u} [Category.{u} C]
    (A : C ⥤ ModuleCat.{max u v} ℚ) (V : ModuleCat.{max (max u v) w} ℚ)

abbrev tensorCoefficient := A ⋙ relativeTensorFunctor.{max u v,w} V

def tensorBarLinearIso (Δ : SimplexCategoryᵒᵖ) :
    ModuleBarSpace.{u,v} A Δ ⊗[ℚ] V ≃ₗ[ℚ] ModuleBarSpace.{u,max v w} (tensorCoefficient A V) Δ :=
  TensorProduct.directSumLeft ℚ ℚ (ModuleBarSummand.{u,v} A Δ) V

theorem tensorBarLinearIso_lof (Δ : SimplexCategoryᵒᵖ) (x : ModuleBarIndex (C:=C) Δ)
    (a : ModuleBarSummand.{u,v} A Δ x) (z : V) :
    tensorBarLinearIso A V Δ (DirectSum.lof ℚ _ _ x a ⊗ₜ[ℚ] z) =
      DirectSum.lof ℚ _ _ x (a ⊗ₜ[ℚ] z) :=
  TensorProduct.directSumLeft_tmul_lof ℚ ℚ x a z

set_option backward.isDefEq.respectTransparency false in
theorem tensorBarLinearIso_natural {Δ Γ : SimplexCategoryᵒᵖ} (f : Δ ⟶ Γ) :
    (relativeTensorFunctor.{max u v,w} V).map ((simplicialModuleBar.{u,v} A).map f) ≫
      ModuleCat.ofHom (tensorBarLinearIso A V Γ).toLinearMap =
    ModuleCat.ofHom (tensorBarLinearIso A V Δ).toLinearMap ≫
      (simplicialModuleBar.{u,max v w} (tensorCoefficient A V)).map f := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro b z
  induction b using DirectSum.induction_on with
  | zero => simp only [TensorProduct.zero_tmul,map_zero]
  | add a b ha hb => simp only [TensorProduct.add_tmul,map_add] at ha hb ⊢; rw [ha,hb]
  | of x a =>
    change tensorBarLinearIso A V Γ
      (moduleBarMap.{u,v} A f (DirectSum.lof ℚ _ _ x a) ⊗ₜ[ℚ] z) =
      moduleBarMap.{u,max v w} (tensorCoefficient A V) f
        (tensorBarLinearIso A V Δ (DirectSum.lof ℚ _ _ x a ⊗ₜ[ℚ] z))
    rw [moduleBarMap_lof,tensorBarLinearIso_lof,tensorBarLinearIso_lof,moduleBarMap_lof]
    rfl

def tensorBarIso :
    simplicialModuleBar.{u,v} A ⋙ relativeTensorFunctor.{max u v,w} V ≅
      simplicialModuleBar.{u,max v w} (tensorCoefficient A V) :=
  NatIso.ofComponents (fun Δ => (tensorBarLinearIso A V Δ).toModuleIso)
    (tensorBarLinearIso_natural A V)

def tensorBarChainIso :
    ((relativeTensorFunctor.{max u v,w} V).mapHomologicalComplex _).obj (moduleBarComplex.{u,v} A) ≅
      moduleBarComplex.{u,max v w} (tensorCoefficient A V) :=
  eqToIso (Functor.congr_obj (map_alternatingFaceMapComplex (relativeTensorFunctor.{max u v,w} V))
    (simplicialModuleBar.{u,v} A)) ≪≫
      (alternatingFaceMapComplex _).mapIso (tensorBarIso A V)

variable {D : Type u} [Category.{u} D] (B : D ⥤ ModuleCat.{max u v} ℚ)
    (J : C ⥤ D) (η : A ⟶ J ⋙ B)

abbrev tensorCoefficientTransform :
    tensorCoefficient A V ⟶ J ⋙ tensorCoefficient B V :=
  Functor.whiskerRight η (relativeTensorFunctor.{max u v,w} V)

set_option backward.isDefEq.respectTransparency false in
theorem tensorBarTransform_compatible (Δ : SimplexCategoryᵒᵖ) :
    (relativeTensorFunctor.{max u v,w} V).map ((moduleBarTransform.{u,v} A B J η).app Δ) ≫
      ModuleCat.ofHom (tensorBarLinearIso B V Δ).toLinearMap =
    ModuleCat.ofHom (tensorBarLinearIso A V Δ).toLinearMap ≫
      (moduleBarTransform.{u,max v w} (tensorCoefficient A V) (tensorCoefficient B V) J
        (tensorCoefficientTransform A V B J η)).app Δ := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro b z
  induction b using DirectSum.induction_on with
  | zero => simp only [TensorProduct.zero_tmul,map_zero]
  | add a b ha hb => simp only [TensorProduct.add_tmul,map_add] at ha hb ⊢; rw [ha,hb]
  | of x a =>
    change tensorBarLinearIso B V Δ
      (moduleBarTransformLinear.{u,v} A B J η Δ (DirectSum.lof ℚ _ _ x a) ⊗ₜ[ℚ] z) =
      moduleBarTransformLinear.{u,max v w} (tensorCoefficient A V) (tensorCoefficient B V) J
        (tensorCoefficientTransform A V B J η) Δ
        (tensorBarLinearIso A V Δ (DirectSum.lof ℚ _ _ x a ⊗ₜ[ℚ] z))
    rw [moduleBarTransformLinear_lof,tensorBarLinearIso_lof,tensorBarLinearIso_lof,
      moduleBarTransformLinear_lof]
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem tensorBarChainIso_natural :
    ((relativeTensorFunctor.{max u v,w} V).mapHomologicalComplex _).map
      ((alternatingFaceMapComplex _).map (moduleBarTransform.{u,v} A B J η)) ≫
      (tensorBarChainIso B V).hom =
    (tensorBarChainIso A V).hom ≫
      (alternatingFaceMapComplex _).map (moduleBarTransform.{u,max v w}
        (tensorCoefficient A V) (tensorCoefficient B V) J
        (tensorCoefficientTransform A V B J η)) := by
  ext1 n
  simpa [tensorBarChainIso,tensorBarIso,HomologicalComplex.eqToHom_f] using
    tensorBarTransform_compatible A V B J η (op ⦋n⦌)

end TensorBar

end Novikov
