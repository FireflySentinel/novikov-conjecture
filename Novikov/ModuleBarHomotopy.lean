module

public import Novikov.RelativeAssemblyBar
public import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplexOne
public import Mathlib.Algebra.Homology.AlternatingConst

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology MonoidalCategory
open scoped Simplicial Classical DirectSum CategoryTheory.Prod

namespace Novikov

universe u v

variable {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ ModuleCat.{max u v} ℚ) (E : D ⥤ ModuleCat.{max u v} ℚ)
    {J K : C ⥤ D} (τ : J ⟶ K) (η : F ⟶ J ⋙ E)

abbrev moduleBarIntervalIndex (Δ : SimplexCategoryᵒᵖ) (x : ModuleBarIndex (C:=C) Δ)
    (t : (Δ[1] : SSet.{u}).obj Δ) : ModuleBarIndex (C:=D) Δ :=
  (((SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv t)).toFunctor).prod' x) ⋙
    barIntervalFunctor τ

def moduleBarIntervalStep (Δ : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{u}).obj Δ) :
    ModuleBarSpace F Δ →ₗ[ℚ] ModuleBarSpace E Δ :=
  DirectSum.toModule ℚ _ _ fun x =>
    (DirectSum.lof ℚ _ _ (moduleBarIntervalIndex τ Δ x t)).comp
      ((η.app (x.obj 0) ≫ E.map (barIntervalFirstMap τ x t)).hom)

set_option backward.isDefEq.respectTransparency false in
theorem moduleBarIntervalStep_lof (Δ : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{u}).obj Δ)
    (x : ModuleBarIndex (C:=C) Δ) (y : ModuleBarSummand F Δ x) :
    moduleBarIntervalStep F E τ η Δ t (DirectSum.lof ℚ _ _ x y)=
      DirectSum.lof ℚ _ _ (moduleBarIntervalIndex τ Δ x t)
        (E.map (barIntervalFirstMap τ x t) (η.app (x.obj 0) y)) := by
  rw [moduleBarIntervalStep,DirectSum.toModule_lof]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem moduleBarIntervalStep_natural {Δ Γ : SimplexCategoryᵒᵖ} (f : Δ ⟶ Γ)
    (t : (Δ[1] : SSet.{u}).obj Δ) :
    (moduleBarIntervalStep F E τ η Γ ((Δ[1] : SSet.{u}).map f t)).comp (moduleBarMap F f) =
      (moduleBarMap E f).comp (moduleBarIntervalStep F E τ η Δ t) := by
  apply DirectSum.linearMap_ext
  intro x
  apply LinearMap.ext
  intro y
  simp only [LinearMap.comp_apply,moduleBarMap_lof,moduleBarIntervalStep_lof]
  let a := (SimplexCategory.toCat.map f.unop).toFunctor
  let b := (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv t)).toFunctor
  let z : ComposableArrows D Δ.unop.len := (b.prod' x) ⋙ barIntervalFunctor τ
  let r : (0 : Fin (Δ.unop.len+1)) ⟶ a.obj (0 : Fin (Γ.unop.len+1)) := barFirstArrow f
  let e₀ : (0 : Fin 2) ⟶ b.obj (0 : Fin (Δ.unop.len+1)) := homOfLE (Fin.zero_le _)
  let e₁ : (0 : Fin 2) ⟶ b.obj (a.obj (0 : Fin (Γ.unop.len+1))) := homOfLE (Fin.zero_le _)
  let u₀ : J.obj (x.obj 0) ⟶ z.obj 0 := (barIntervalFunctor τ).map (e₀ ×ₘ 𝟙 (x.obj 0))
  let u₁ : J.obj (x.obj (a.obj (0 : Fin (Γ.unop.len+1)))) ⟶ z.obj (a.obj (0 : Fin (Γ.unop.len+1))) :=
    (barIntervalFunctor τ).map (e₁ ×ₘ 𝟙 (x.obj (a.obj (0 : Fin (Γ.unop.len+1)))))
  let j : Fin (Δ.unop.len+1) := a.obj (0 : Fin (Γ.unop.len+1))
  change DirectSum.lof ℚ (ModuleBarIndex (C:=D) Γ) (ModuleBarSummand E Γ) (z.whiskerLeft a)
      (E.map u₁ (η.app (x.obj j) (F.map (x.map r) y))) =
    DirectSum.lof ℚ (ModuleBarIndex (C:=D) Γ) (ModuleBarSummand E Γ) (z.whiskerLeft a)
      (E.map (z.map r) (E.map u₀ (η.app (x.obj 0) y)))
  have hid : (barIntervalFunctor τ).map (𝟙 (0 : Fin 2) ×ₘ x.map r) = J.map (x.map r) := by
    change ((ComposableArrows.mk₁ τ).map (𝟙 (0 : Fin 2))).app
      (x.obj 0) ≫ J.map (x.map r) = J.map (x.map r)
    simp only [CategoryTheory.Functor.map_id,NatTrans.id_app,Category.id_comp]
  have hs : J.map (x.map r) ≫ u₁ = u₀ ≫ z.map r := by
    change J.map (x.map r) ≫ (barIntervalFunctor τ).map (e₁ ×ₘ 𝟙 _) =
      (barIntervalFunctor τ).map (e₀ ×ₘ 𝟙 _) ≫ (barIntervalFunctor τ).map (b.map r ×ₘ x.map r)
    rw [←hid,←Functor.map_comp,←Functor.map_comp]
    congr 1
    ext
    · exact Subsingleton.elim _ _
    · simp
  have hη := congrArg (fun k => k y) (η.naturality (x.map r))
  change η.app (x.obj j) (F.map (x.map r) y)=
    E.map (J.map (x.map r)) (η.app (x.obj 0) y) at hη
  rw [hη]
  have hmap := congrArg E.map hs
  rw [Functor.map_comp,Functor.map_comp] at hmap
  exact congrArg (DirectSum.lof ℚ _ _ (z.whiskerLeft a))
    (congrArg (fun k => k (η.app (x.obj 0) y)) hmap)

def moduleBarIntervalEndpoint (Δ : SimplexCategoryᵒᵖ) (e : Fin 2) :
    (Δ[1] : SSet.{u}).obj Δ :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const Δ.unop ⦋1⦌ e)

theorem moduleBar_lof_congr (Δ : SimplexCategoryᵒᵖ) {x z : ModuleBarIndex (C:=D) Δ}
    (h : x=z) {a : ModuleBarSummand E Δ x} {b : ModuleBarSummand E Δ z} (hab : HEq a b) :
    DirectSum.lof ℚ _ _ x a = DirectSum.lof ℚ _ _ z b := by
  subst z
  rw [eq_of_heq hab]

set_option backward.isDefEq.respectTransparency false in
theorem moduleBarIntervalStep_zero (Δ : SimplexCategoryᵒᵖ) :
    moduleBarIntervalStep F E τ η Δ (moduleBarIntervalEndpoint Δ 0) =
      moduleBarTransformLinear F E J η Δ := by
  apply DirectSum.linearMap_ext
  intro x
  apply LinearMap.ext
  intro y
  simp only [LinearMap.comp_apply,moduleBarIntervalStep_lof,moduleBarTransformLinear_lof]
  apply moduleBar_lof_congr E Δ
  · exact congrArg (fun k => k.app Δ x) (naturalIntervalMap_left τ)
  · apply heq_of_eq
    change E.map ((barIntervalFunctor τ).map (𝟙 (0 : Fin 2) ×ₘ 𝟙 (x.obj 0))) (η.app (x.obj 0) y)=_
    have h := (congrArg (barIntervalFunctor τ).map (CategoryTheory.prod_id (0 : Fin 2) (x.obj 0)).symm).trans
      ((barIntervalFunctor τ).map_id ((0 : Fin 2),x.obj 0))
    exact ConcreteCategory.congr_hom ((congrArg E.map h).trans (E.map_id _)) (η.app (x.obj 0) y)

set_option backward.isDefEq.respectTransparency false in
theorem moduleBarIntervalStep_one (Δ : SimplexCategoryᵒᵖ) :
    moduleBarIntervalStep F E τ η Δ (moduleBarIntervalEndpoint Δ 1) =
      moduleBarTransformLinear F E K (η ≫ Functor.whiskerRight τ E) Δ := by
  apply DirectSum.linearMap_ext
  intro x
  apply LinearMap.ext
  intro y
  simp only [LinearMap.comp_apply,moduleBarIntervalStep_lof,moduleBarTransformLinear_lof]
  apply moduleBar_lof_congr E Δ
  · exact congrArg (fun k => k.app Δ x) (naturalIntervalMap_right τ)
  · apply heq_of_eq
    change E.map ((barIntervalFunctor τ).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide) ×ₘ
      𝟙 (x.obj 0))) (η.app (x.obj 0) y)=E.map (τ.app (x.obj 0)) (η.app (x.obj 0) y)
    have hh : (barIntervalFunctor τ).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide) ×ₘ
        𝟙 (x.obj 0)) = τ.app (x.obj 0) := by
      change ((ComposableArrows.mk₁ τ).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).app
        (x.obj 0) ≫ K.map (𝟙 (x.obj 0)) = τ.app (x.obj 0)
      exact (congrArg (τ.app (x.obj 0) ≫ ·) (K.map_id _)).trans (Category.comp_id _)
    exact ConcreteCategory.congr_hom (congrArg E.map hh) (η.app (x.obj 0) y)

abbrev moduleBarIntervalHom (Δ : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{u}).obj Δ) :
    (simplicialModuleBar F).obj Δ ⟶ (simplicialModuleBar E).obj Δ :=
  ModuleCat.ofHom (moduleBarIntervalStep F E τ η Δ t)

theorem moduleBarIntervalHom_natural {Δ Γ : SimplexCategoryᵒᵖ} (f : Δ ⟶ Γ)
    (t : (Δ[1] : SSet.{u}).obj Δ) :
    moduleBarIntervalHom F E τ η Δ t ≫ (simplicialModuleBar E).map f =
      (simplicialModuleBar F).map f ≫ moduleBarIntervalHom F E τ η Γ ((Δ[1] : SSet.{u}).map f t) :=
  ModuleCat.hom_ext (moduleBarIntervalStep_natural F E τ η f t).symm

theorem moduleBarIntervalHom_δ {n : ℕ} (i : Fin (n+2)) (t : (Δ[1] : SSet.{u}) _⦋n+1⦌) :
    moduleBarIntervalHom F E τ η (op ⦋n+1⦌) t ≫ (simplicialModuleBar E).δ i =
      (simplicialModuleBar F).δ i ≫ moduleBarIntervalHom F E τ η (op ⦋n⦌) ((Δ[1] : SSet.{u}).δ i t) :=
  moduleBarIntervalHom_natural F E τ η (SimplexCategory.δ i).op t

theorem moduleBarIntervalHom_σ {n : ℕ} (i : Fin (n+1)) (t : (Δ[1] : SSet.{u}) _⦋n⦌) :
    moduleBarIntervalHom F E τ η (op ⦋n⦌) t ≫ (simplicialModuleBar E).σ i =
      (simplicialModuleBar F).σ i ≫ moduleBarIntervalHom F E τ η (op ⦋n+1⦌) ((Δ[1] : SSet.{u}).σ i t) :=
  moduleBarIntervalHom_natural F E τ η (SimplexCategory.σ i).op t

theorem moduleBarIntervalHom_zero (Δ : SimplexCategoryᵒᵖ) :
    moduleBarIntervalHom F E τ η Δ (moduleBarIntervalEndpoint Δ 0) =
      (moduleBarTransform F E J η).app Δ :=
  ModuleCat.hom_ext (moduleBarIntervalStep_zero F E τ η Δ)

theorem moduleBarIntervalHom_one (Δ : SimplexCategoryᵒᵖ) :
    moduleBarIntervalHom F E τ η Δ (moduleBarIntervalEndpoint Δ 1) =
      (moduleBarTransform F E K (η ≫ Functor.whiskerRight τ E)).app Δ :=
  ModuleCat.hom_ext (moduleBarIntervalStep_one F E τ η Δ)

theorem moduleBarIntervalEndpoint_one_eq (n : ℕ) :
    SSet.stdSimplex.objMk₁.{u} (n:=n) 0=moduleBarIntervalEndpoint (op ⦋n⦌) 1 := by
  ext k : 1
  change (if k.castSucc < (0 : Fin (n+2)) then (0 : Fin 2) else 1)=1
  simp

theorem moduleBarIntervalEndpoint_zero_eq (n : ℕ) :
    SSet.stdSimplex.objMk₁.{u} (n:=n) (Fin.last (n+1))=moduleBarIntervalEndpoint (op ⦋n⦌) 0 := by
  ext k : 1
  change (if k.castSucc < Fin.last (n+1) then (0 : Fin 2) else 1)=0
  simp

set_option backward.isDefEq.respectTransparency false in
def moduleBarNaturalHomotopy :
    SimplicialObject.Homotopy (moduleBarTransform F E J η)
      (moduleBarTransform F E K (η ≫ Functor.whiskerRight τ E)) where
  h i := (simplicialModuleBar F).σ i ≫
    moduleBarIntervalHom F E τ η _ (SSet.stdSimplex.objMk₁ i.succ.castSucc)
  h_zero_comp_δ_zero n := by
    rw [Category.assoc,moduleBarIntervalHom_δ,←Category.assoc,
      (simplicialModuleBar F).δ_comp_σ_self' (by rfl),Category.id_comp]
    rw [SSet.stdSimplex.δ_objMk₁_of_lt _ _ (by simp)]
    rw [show ((0 : Fin (n+1)).succ.castSucc.pred (by simp)) = 0 from Fin.ext rfl]
    rw [moduleBarIntervalEndpoint_one_eq,moduleBarIntervalHom_one]
  h_last_comp_δ_last n := by
    rw [Category.assoc,moduleBarIntervalHom_δ,←Category.assoc,
      (simplicialModuleBar F).δ_comp_σ_succ' (by rfl),Category.id_comp]
    rw [SSet.stdSimplex.δ_objMk₁_of_le _ _ (by simp)]
    rw [show ((Fin.last n).succ.castSucc.castPred (by apply Fin.ne_of_lt; simp))=Fin.last (n+1) from Fin.ext rfl]
    rw [moduleBarIntervalEndpoint_zero_eq,moduleBarIntervalHom_zero]
  h_succ_comp_δ_castSucc_of_lt i j hij := by
    rw [Category.assoc,moduleBarIntervalHom_δ,←Category.assoc,
      (simplicialModuleBar F).δ_comp_σ_of_le hij,Category.assoc]
    rw [SSet.stdSimplex.δ_objMk₁_of_lt _ _ (by
      change i.val < j.val+2
      change i.val ≤ j.val at hij
      omega)]
    congr 3
  h_succ_comp_δ_castSucc_succ j := by
    rw [Category.assoc,moduleBarIntervalHom_δ,←Category.assoc,
      (simplicialModuleBar F).δ_comp_σ_self' (by simp),Category.id_comp]
    rw [Category.assoc,moduleBarIntervalHom_δ,←Category.assoc,
      (simplicialModuleBar F).δ_comp_σ_succ,Category.id_comp]
    rw [SSet.stdSimplex.δ_objMk₁_of_lt _ _ (by simp),
      SSet.stdSimplex.δ_objMk₁_of_le _ _ (by simp)]
    rfl
  h_castSucc_comp_δ_succ_of_lt i j hij := by
    rw [Category.assoc,moduleBarIntervalHom_δ,←Category.assoc,
      (simplicialModuleBar F).δ_comp_σ_of_gt hij,Category.assoc]
    rw [SSet.stdSimplex.δ_objMk₁_of_le _ _ (by simpa using! Fin.le_of_lt hij)]
    rfl
  h_comp_σ_castSucc_of_le i j hij := by
    rw [Category.assoc,moduleBarIntervalHom_σ,←Category.assoc,
      (simplicialModuleBar F).σ_comp_σ hij,Category.assoc]
    rw [SSet.stdSimplex.σ_objMk₁_of_lt _ _ (by simpa)]
    congr 3
  h_comp_σ_succ_of_lt i j hji := by
    rw [Category.assoc,moduleBarIntervalHom_σ,←Category.assoc,
      ←(simplicialModuleBar F).σ_comp_σ hji,Category.assoc]
    rw [SSet.stdSimplex.σ_objMk₁_of_le _ _ (by simpa)]
    congr 3

end Novikov
