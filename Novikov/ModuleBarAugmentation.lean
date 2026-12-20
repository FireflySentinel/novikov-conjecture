module

public import Novikov.ModuleBarAdjunction

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open scoped Classical Simplicial DirectSum

namespace Novikov

universe u v

variable {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ ModuleCat.{max u v} ℚ)
    {X : ModuleCat.{max u v} ℚ} (c : F ⟶ (Functor.const C).obj X)

def moduleBarAugmentLinear (Δ : SimplexCategoryᵒᵖ) :
    ModuleBarSpace F Δ →ₗ[ℚ] X :=
  DirectSum.toModule ℚ _ _ fun x => (c.app (x.obj 0)).hom

theorem moduleBarAugmentLinear_lof (Δ : SimplexCategoryᵒᵖ)
    (x : ModuleBarIndex (C:=C) Δ) (y : ModuleBarSummand F Δ x) :
    moduleBarAugmentLinear F c Δ (DirectSum.lof ℚ _ _ x y)=c.app (x.obj 0) y := by
  exact DirectSum.toModule_lof ℚ x y

def moduleBarAugmentSimplicial :
    simplicialModuleBar F ⟶ (Functor.const SimplexCategoryᵒᵖ).obj X where
  app Δ := ModuleCat.ofHom (moduleBarAugmentLinear F c Δ)
  naturality Δ Γ f := by
    apply ModuleCat.hom_ext
    apply DirectSum.linearMap_ext
    intro x
    apply LinearMap.ext
    intro y
    let z : ModuleBarIndex (C:=C) Γ := x.whiskerLeft (SimplexCategory.toCat.map f.unop).toFunctor
    let a := x.map (barFirstArrow f)
    change moduleBarAugmentLinear F c Γ (moduleBarMap F f (DirectSum.lof ℚ _ _ x y))=
      moduleBarAugmentLinear F c Δ (DirectSum.lof ℚ _ _ x y)
    have h : c.app (z.obj 0) (F.map a y)=c.app (x.obj 0) y :=
      ConcreteCategory.congr_hom (c.naturality a) y
    exact (congrArg (moduleBarAugmentLinear F c Γ) (moduleBarMap_lof F f x y)).trans
      ((moduleBarAugmentLinear_lof F c Γ z (F.map a y)).trans
        (h.trans (moduleBarAugmentLinear_lof F c Δ x y).symm))

def moduleBarAugmented : SimplicialObject.Augmented (ModuleCat.{max u v} ℚ) where
  left := simplicialModuleBar F
  right := X
  hom := moduleBarAugmentSimplicial F c

def moduleBarAugmentation : moduleBarComplex F ⟶ (ChainComplex.single₀ _).obj X :=
  AlternatingFaceMapComplex.ε.app (moduleBarAugmented F c)

variable {T : C} (hT : IsTerminal T)

def terminalModuleBarCocone : F ⟶ (Functor.const C).obj (F.obj T) where
  app x := F.map (hT.from x)
  naturality x y f := by
    dsimp
    rw [←Functor.map_comp,Category.comp_id]
    exact congrArg F.map (hT.hom_ext _ _)

def terminalModuleBarSection :
    (Functor.const SimplexCategoryᵒᵖ).obj (F.obj T) ⟶ simplicialModuleBar F where
  app Δ := ModuleCat.ofHom (DirectSum.lof ℚ (ModuleBarIndex (C:=C) Δ) (ModuleBarSummand F Δ)
    ((Functor.const (Fin (Δ.unop.len+1))).obj T))
  naturality Δ Γ f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    let x : ModuleBarIndex (C:=C) Δ := (Functor.const (Fin (Δ.unop.len+1))).obj T
    let z : ModuleBarIndex (C:=C) Γ := (Functor.const (Fin (Γ.unop.len+1))).obj T
    change DirectSum.lof ℚ _ (ModuleBarSummand F Γ) z y=
      moduleBarMap F f (DirectSum.lof ℚ _ (ModuleBarSummand F Δ) x y)
    exact ((moduleBarMap_lof F f x y).trans
      (congrArg (DirectSum.lof ℚ _ (ModuleBarSummand F Γ) z)
        (ConcreteCategory.congr_hom (F.map_id T) y))).symm

theorem terminalModuleBarSection_comp :
    terminalModuleBarSection F (T:=T) ≫ moduleBarAugmentSimplicial F (terminalModuleBarCocone F hT)
      =𝟙 ((Functor.const SimplexCategoryᵒᵖ).obj (F.obj T)) := by
  ext1 Δ
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  change moduleBarAugmentLinear F (terminalModuleBarCocone F hT) Δ
    (DirectSum.lof ℚ _ _ ((Functor.const (Fin (Δ.unop.len+1))).obj T) y)=y
  rw [moduleBarAugmentLinear_lof]
  change F.map (hT.from T) y=y
  rw [hT.hom_ext (hT.from T) (𝟙 T),F.map_id]
  rfl

theorem terminalModuleBarComparison_comp :
    moduleBarAugmentSimplicial F (terminalModuleBarCocone F hT) ≫ terminalModuleBarSection F
      =moduleBarTransform F F ((Functor.const C).obj T)
        (Functor.whiskerRight (terminalNaturalTransformation hT) F) := by
  ext1 Δ
  apply ModuleCat.hom_ext
  apply DirectSum.linearMap_ext
  intro x
  apply LinearMap.ext
  intro y
  change DirectSum.lof ℚ _ _ ((Functor.const (Fin (Δ.unop.len+1))).obj T)
    (moduleBarAugmentLinear F (terminalModuleBarCocone F hT) Δ (DirectSum.lof ℚ _ _ x y))=
      moduleBarTransformLinear F F ((Functor.const C).obj T)
        (Functor.whiskerRight (terminalNaturalTransformation hT) F) Δ
        (DirectSum.lof ℚ _ _ x y)
  rw [moduleBarAugmentLinear_lof,moduleBarTransformLinear_lof]
  rfl

def terminalModuleBarHomotopy :
    SimplicialObject.Homotopy (𝟙 (simplicialModuleBar F))
      (moduleBarAugmentSimplicial F (terminalModuleBarCocone F hT) ≫ terminalModuleBarSection F) := by
  have H := moduleBarNaturalHomotopy F F (terminalNaturalTransformation hT) (𝟙 F)
  rw [moduleBarTransform_id,Category.id_comp] at H
  rw [terminalModuleBarComparison_comp]
  exact H

def terminalModuleBarChainEquiv :
    HomotopyEquiv (moduleBarComplex F)
      ((alternatingFaceMapComplex _).obj ((Functor.const SimplexCategoryᵒᵖ).obj (F.obj T))) where
  hom := (alternatingFaceMapComplex _).map (moduleBarAugmentSimplicial F (terminalModuleBarCocone F hT))
  inv := (alternatingFaceMapComplex _).map (terminalModuleBarSection F)
  homotopyHomInvId := by
    simpa only [moduleBarComplex,CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_id] using
      (terminalModuleBarHomotopy F hT).toChainHomotopy.symm
  homotopyInvHomId := Homotopy.ofEq (by
    let P := alternatingFaceMapComplex (ModuleCat.{max u v} ℚ)
    let s := terminalModuleBarSection F (T:=T)
    let e := moduleBarAugmentSimplicial F (terminalModuleBarCocone F hT)
    exact (P.map_comp s e).symm.trans
      ((congrArg P.map (terminalModuleBarSection_comp F hT)).trans (P.map_id _)))

theorem terminalModuleBarAugmentation_quasiIso :
    QuasiIso (moduleBarAugmentation F (terminalModuleBarCocone F hT)) := by
  let a := (SimplicialObject.Augmented.ExtraDegeneracy.const (F.obj T)).homotopyEquiv
  let e := (terminalModuleBarChainEquiv F hT).trans a
  have he : e.hom=moduleBarAugmentation F (terminalModuleBarCocone F hT) := by
    apply HomologicalComplex.to_single_hom_ext
    change (moduleBarAugmentSimplicial F (terminalModuleBarCocone F hT)).app (op ⦋0⦌) ≫
      (AlternatingFaceMapComplex.ε.app (SimplicialObject.Augmented.const.obj (F.obj T))).f 0 =
      (moduleBarAugmentation F (terminalModuleBarCocone F hT)).f 0
    rw [AlternatingFaceMapComplex.ε_app_f_zero]
    change _ ≫ 𝟙 _=_
    rw [Category.comp_id]
    rfl
  rw [←he]
  exact e.quasiIso_hom

section Comparison

variable (E : D ⥤ ModuleCat.{max u v} ℚ) (J : C ⥤ D)
    (η : F ⟶ J ⋙ E) {Y : ModuleCat.{max u v} ℚ}
    (d : E ⟶ (Functor.const D).obj Y) (k : X ⟶ Y)
    (h : ∀ x, c.app x ≫ k=η.app x ≫ d.app (J.obj x))

include h in
theorem moduleBarAugmentSimplicial_compare :
    moduleBarAugmentSimplicial F c ≫ (Functor.const SimplexCategoryᵒᵖ).map k =
      moduleBarTransform F E J η ≫ moduleBarAugmentSimplicial E d := by
  ext1 Δ
  apply ModuleCat.hom_ext
  apply DirectSum.linearMap_ext
  intro x
  apply LinearMap.ext
  intro y
  change k (moduleBarAugmentLinear F c Δ (DirectSum.lof ℚ _ _ x y)) =
    moduleBarAugmentLinear E d Δ (moduleBarTransformLinear F E J η Δ (DirectSum.lof ℚ _ _ x y))
  exact (congrArg (fun a : X => k a) (moduleBarAugmentLinear_lof F c Δ x y)).trans
    ((ConcreteCategory.congr_hom (h (x.obj 0)) y).trans
      (((congrArg (moduleBarAugmentLinear E d Δ) (moduleBarTransformLinear_lof F E J η Δ x y)).trans
        (moduleBarAugmentLinear_lof E d Δ (x ⋙ J) (η.app (x.obj 0) y))).symm))

include h in
theorem moduleBarAugmentation_compare :
    moduleBarAugmentation F c ≫ (ChainComplex.single₀ _).map k =
      (alternatingFaceMapComplex _).map (moduleBarTransform F E J η) ≫ moduleBarAugmentation E d := by
  apply HomologicalComplex.to_single_hom_ext
  change (moduleBarAugmentation F c).f 0 ≫
      ((ChainComplex.single₀ _).map k).f 0 =
    (moduleBarTransform F E J η).app (op ⦋0⦌) ≫ (moduleBarAugmentation E d).f 0
  rw [ChainComplex.single₀_map_f_zero]
  simp only [moduleBarAugmentation,AlternatingFaceMapComplex.ε_app_f_zero,moduleBarAugmented]
  exact NatTrans.congr_app (moduleBarAugmentSimplicial_compare F c E J η d k h) (op ⦋0⦌)

end Comparison

end Novikov
