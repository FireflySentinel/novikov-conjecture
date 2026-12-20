module

public import Novikov.OrbitHomotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic

@[expose] public section

noncomputable section

open CategoryTheory Opposite MonoidalCategory
open scoped Simplicial Classical CategoryTheory.Prod

namespace Novikov

universe u

variable {C : Type u} [Category.{u} C] (F : C ⥤ SSet.{u})

abbrev BarSimplex (Δ : SimplexCategoryᵒᵖ) :=
  Σ x : ComposableArrows C Δ.unop.len, (F.obj (x.obj 0)).obj Δ

def barFirstArrow {Δ Γ : SimplexCategoryᵒᵖ} (f : Δ ⟶ Γ) :
    (0 : Fin (Δ.unop.len+1)) ⟶ (SimplexCategory.toCat.map f.unop).toFunctor.obj (0 : Fin (Γ.unop.len+1)) :=
  homOfLE (Fin.zero_le _)

def barMap {Δ Γ : SimplexCategoryᵒᵖ} (f : Δ ⟶ Γ) :
    BarSimplex F Δ → BarSimplex F Γ :=
  fun p =>
    ⟨p.1.whiskerLeft (SimplexCategory.toCat.map f.unop).toFunctor,
      (F.map (p.1.map (barFirstArrow f))).app Γ ((F.obj (p.1.obj 0)).map f p.2)⟩

set_option backward.isDefEq.respectTransparency false in
theorem barMap_id (Δ : SimplexCategoryᵒᵖ) (p : BarSimplex F Δ) :
    barMap F (𝟙 Δ) p = p := by
  obtain ⟨x,y⟩ := p
  apply Sigma.ext
  · rfl
  change HEq ((F.map (x.map (𝟙 (0 : Fin (Δ.unop.len+1))))).app Δ
    ((F.obj (x.obj 0)).map (𝟙 Δ) y)) y
  apply heq_of_eq
  rw [x.map_id, F.map_id, (F.obj (x.obj 0)).map_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem barMap_comp {Δ Γ Λ : SimplexCategoryᵒᵖ} (f : Δ ⟶ Γ) (g : Γ ⟶ Λ) (p : BarSimplex F Δ) :
    barMap F (f≫g) p = barMap F g (barMap F f p) := by
  obtain ⟨x,y⟩ := p
  apply Sigma.ext
  · rfl
  apply heq_of_eq
  let a := (SimplexCategory.toCat.map f.unop).toFunctor
  let b := (SimplexCategory.toCat.map g.unop).toFunctor
  let h₁ := barFirstArrow f
  let h₂ := a.map (barFirstArrow g)
  have hh : barFirstArrow (f≫g) = h₁ ≫ h₂ := Subsingleton.elim _ _
  change (F.map (x.map (barFirstArrow (f≫g)))).app Λ
      ((F.obj (x.obj 0)).map (f≫g) y) =
    (F.map (x.map h₂)).app Λ
      ((F.obj (x.obj (a.obj (0 : Fin (Γ.unop.len+1))))).map g
        ((F.map (x.map h₁)).app Γ ((F.obj (x.obj 0)).map f y)))
  rw [hh, x.map_comp, F.map_comp, (F.obj (x.obj 0)).map_comp]
  change (F.map (x.map h₂)).app Λ
      ((F.map (x.map h₁)).app Λ ((F.obj (x.obj 0)).map g ((F.obj (x.obj 0)).map f y))) = _
  have hnat := congrArg (fun k => k ((F.obj (x.obj 0)).map f y))
    ((F.map (x.map h₁)).naturality g)
  exact congrArg (fun z => (F.map (x.map h₂)).app Λ z) hnat

def simplicialBar : SSet.{u} where
  obj Δ := BarSimplex F Δ
  map f := TypeCat.ofHom (barMap F f)
  map_id Δ := by exact ConcreteCategory.hom_ext _ _ (fun p => barMap_id F Δ p)
  map_comp f g := by exact ConcreteCategory.hom_ext _ _ (fun p => barMap_comp F f g p)

section BarFunctoriality

variable {D E : Type u} [Category.{u} D] [Category.{u} E]
  (G : D ⥤ SSet.{u}) (J : C ⥤ D) (η : F ⟶ J ⋙ G)

def barTransform : simplicialBar F ⟶ simplicialBar G where
  app Δ := TypeCat.ofHom fun p => ⟨p.1 ⋙ J, (η.app (p.1.obj 0)).app Δ p.2⟩
  naturality Δ Γ f := by
    refine ConcreteCategory.hom_ext _ _ (fun p => ?_)
    obtain ⟨x,y⟩ := p
    apply Sigma.ext
    · rfl
    apply heq_of_eq
    let r := x.map (barFirstArrow f)
    let z := x.obj ((SimplexCategory.toCat.map f.unop).toFunctor.obj (0 : Fin (Γ.unop.len+1)))
    change (η.app z).app Γ ((F.map r).app Γ ((F.obj (x.obj 0)).map f y)) =
      (G.map (J.map r)).app Γ ((G.obj (J.obj (x.obj 0))).map f ((η.app (x.obj 0)).app Δ y))
    have h₀ := congrArg (fun k => k.app Γ ((F.obj (x.obj 0)).map f y)) (η.naturality r)
    have h₁ := congrArg (fun k => k y) ((η.app (x.obj 0)).naturality f)
    calc
      _ = (G.map (J.map r)).app Γ ((η.app (x.obj 0)).app Γ ((F.obj (x.obj 0)).map f y)) := h₀
      _ = _ := congrArg (fun z => (G.map (J.map r)).app Γ z) h₁

theorem barTransform_id :
    barTransform F F (𝟭 C) (𝟙 F) = 𝟙 (simplicialBar F) := by
  ext1 Δ
  refine ConcreteCategory.hom_ext _ _ (fun p => ?_)
  obtain ⟨x,y⟩ := p
  rfl

variable (B : E ⥤ SSet.{u}) (K : D ⥤ E) (θ : G ⟶ K ⋙ B)

theorem barTransform_comp :
    barTransform F G J η ≫ barTransform G B K θ =
      barTransform F B (J ⋙ K) (η ≫ CategoryTheory.Functor.whiskerLeft J θ) := by
  ext1 Δ
  refine ConcreteCategory.hom_ext _ _ (fun p => ?_)
  obtain ⟨x,y⟩ := p
  rfl

end BarFunctoriality

section BarNaturality

variable {D : Type u} [Category.{u} D] (G : D ⥤ SSet.{u}) {J K : C ⥤ D} (τ : J ⟶ K)
  (η : F ⟶ J ⋙ G)

def barIntervalFunctor : Fin 2 × C ⥤ D :=
  CategoryTheory.Functor.uncurry.obj (ComposableArrows.mk₁ τ)

def barIntervalFirstMap {Δ : SimplexCategoryᵒᵖ} (x : ComposableArrows C Δ.unop.len) (t : Δ[1].obj Δ) :
    J.obj (x.obj 0) ⟶ ((naturalIntervalMap τ).app Δ (x,t)).obj 0 :=
  (barIntervalFunctor τ).map
    (homOfLE (Fin.zero_le ((SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv t)).toFunctor.obj
      (0 : Fin (Δ.unop.len+1)))) ×ₘ 𝟙 (x.obj 0))

def barIntervalMap : simplicialBar F ⊗ Δ[1] ⟶ simplicialBar G where
  app Δ := TypeCat.ofHom fun p =>
    ⟨(naturalIntervalMap τ).app Δ (p.1.1,p.2),
      (G.map (barIntervalFirstMap τ p.1.1 p.2)).app Δ ((η.app (p.1.1.obj 0)).app Δ p.1.2)⟩
  naturality Δ Γ f := by
    refine ConcreteCategory.hom_ext _ _ (fun p => ?_)
    obtain ⟨⟨x,y⟩,t⟩ := p
    apply Sigma.ext
    · rfl
    apply heq_of_eq
    let a := (SimplexCategory.toCat.map f.unop).toFunctor
    let b := (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv t)).toFunctor
    let z : ComposableArrows D Δ.unop.len := (b.prod' x) ⋙ barIntervalFunctor τ
    let r : (0 : Fin (Δ.unop.len+1)) ⟶ a.obj (0 : Fin (Γ.unop.len+1)) := barFirstArrow f
    let e₀ : (0 : Fin 2) ⟶ b.obj (0 : Fin (Δ.unop.len+1)) := homOfLE (Fin.zero_le _)
    let e₁ : (0 : Fin 2) ⟶ b.obj (a.obj (0 : Fin (Γ.unop.len+1))) := homOfLE (Fin.zero_le _)
    let u₀ : J.obj (x.obj 0) ⟶ z.obj 0 := (barIntervalFunctor τ).map (e₀ ×ₘ 𝟙 (x.obj 0))
    let u₁ : J.obj (x.obj (a.obj (0 : Fin (Γ.unop.len+1)))) ⟶ z.obj (a.obj (0 : Fin (Γ.unop.len+1))) :=
      (barIntervalFunctor τ).map (e₁ ×ₘ 𝟙 (x.obj (a.obj (0 : Fin (Γ.unop.len+1)))))
    change (G.map u₁).app Γ ((η.app (x.obj (a.obj (0 : Fin (Γ.unop.len+1))))).app Γ
      ((F.map (x.map r)).app Γ ((F.obj (x.obj 0)).map f y))) =
      (G.map (z.map r)).app Γ ((G.obj (z.obj 0)).map f ((G.map u₀).app Δ ((η.app (x.obj 0)).app Δ y)))
    have hid : (barIntervalFunctor τ).map (𝟙 (0 : Fin 2) ×ₘ x.map r) = J.map (x.map r) := by
      change ((ComposableArrows.mk₁ τ).map (𝟙 (0 : Fin 2))).app
        (x.obj 0) ≫ J.map (x.map r) = J.map (x.map r)
      rw [CategoryTheory.Functor.map_id]
      exact Category.id_comp _
    have hs : J.map (x.map r) ≫ u₁ = u₀ ≫ z.map r := by
      change J.map (x.map r) ≫ (barIntervalFunctor τ).map (e₁ ×ₘ 𝟙 _) =
        (barIntervalFunctor τ).map (e₀ ×ₘ 𝟙 _) ≫ (barIntervalFunctor τ).map (b.map r ×ₘ x.map r)
      calc
        _ = (barIntervalFunctor τ).map (𝟙 (0 : Fin 2) ×ₘ x.map r) ≫
          (barIntervalFunctor τ).map (e₁ ×ₘ 𝟙 _) :=
            congrArg (fun k => k ≫ (barIntervalFunctor τ).map (e₁ ×ₘ 𝟙 _)) hid.symm
        _ = (barIntervalFunctor τ).map ((𝟙 (0 : Fin 2) ×ₘ x.map r) ≫ (e₁ ×ₘ 𝟙 _)) :=
          ((barIntervalFunctor τ).map_comp _ _).symm
        _ = (barIntervalFunctor τ).map ((e₀ ×ₘ 𝟙 _) ≫ (b.map r ×ₘ x.map r)) := by
          congr 1
          ext
          · exact Subsingleton.elim _ _
          · simp
        _ = _ := (barIntervalFunctor τ).map_comp _ _
    let q := (η.app (x.obj 0)).app Γ ((F.obj (x.obj 0)).map f y)
    have hη := congrArg (fun k => k.app Γ ((F.obj (x.obj 0)).map f y)) (η.naturality (x.map r))
    have h₀ := congrArg (fun k => k.app Γ q) (G.map_comp (J.map (x.map r)) u₁)
    have h₁ := congrArg (fun k => k.app Γ q) (G.map_comp u₀ (z.map r))
    have hn₀ := congrArg (fun k => k y) ((η.app (x.obj 0)).naturality f)
    have hn₁ := congrArg (fun k => k ((η.app (x.obj 0)).app Δ y)) ((G.map u₀).naturality f)
    calc
      _ = (G.map u₁).app Γ ((G.map (J.map (x.map r))).app Γ q) := congrArg (fun k => (G.map u₁).app Γ k) hη
      _ = (G.map (J.map (x.map r) ≫ u₁)).app Γ q := h₀.symm
      _ = (G.map (u₀ ≫ z.map r)).app Γ q := congrArg (fun k => (G.map k).app Γ q) hs
      _ = (G.map (z.map r)).app Γ ((G.map u₀).app Γ q) := h₁
      _ = (G.map (z.map r)).app Γ ((G.map u₀).app Γ
        ((G.obj (J.obj (x.obj 0))).map f ((η.app (x.obj 0)).app Δ y))) :=
          congrArg (fun k => (G.map (z.map r)).app Γ ((G.map u₀).app Γ k)) hn₀
      _ = _ := congrArg (fun k => (G.map (z.map r)).app Γ k) hn₁

theorem barIntervalMap_left :
    SSet.ι₀ ≫ barIntervalMap F G τ η = barTransform F G J η := by
  ext1 Δ
  refine ConcreteCategory.hom_ext _ _ (fun p => ?_)
  obtain ⟨x,y⟩ := p
  apply Sigma.ext
  · exact congrArg (fun k => k.app Δ x) (naturalIntervalMap_left τ)
  apply heq_of_eq
  change (G.map ((barIntervalFunctor τ).map (𝟙 (0 : Fin 2) ×ₘ 𝟙 (x.obj 0)))).app Δ
    ((η.app (x.obj 0)).app Δ y) = (η.app (x.obj 0)).app Δ y
  rw [← CategoryTheory.prod_id, (barIntervalFunctor τ).map_id, G.map_id]
  rfl

theorem barIntervalMap_right :
    SSet.ι₁ ≫ barIntervalMap F G τ η =
      barTransform F G K (η ≫ CategoryTheory.Functor.whiskerRight τ G) := by
  ext1 Δ
  refine ConcreteCategory.hom_ext _ _ (fun p => ?_)
  obtain ⟨x,y⟩ := p
  apply Sigma.ext
  · exact congrArg (fun k => k.app Δ x) (naturalIntervalMap_right τ)
  apply heq_of_eq
  change (G.map ((barIntervalFunctor τ).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide) ×ₘ
    𝟙 (x.obj 0)))).app Δ ((η.app (x.obj 0)).app Δ y) =
      (G.map (τ.app (x.obj 0))).app Δ ((η.app (x.obj 0)).app Δ y)
  have hh : (barIntervalFunctor τ).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide) ×ₘ 𝟙 (x.obj 0)) =
      τ.app (x.obj 0) := by
    change ((ComposableArrows.mk₁ τ).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).app (x.obj 0) ≫
      K.map (𝟙 (x.obj 0)) = τ.app (x.obj 0)
    rw [K.map_id]
    exact Category.comp_id _
  rw [hh]
  rfl

def barNaturalHomotopy :
    SSet.Homotopy (barTransform F G J η) (barTransform F G K (η ≫ CategoryTheory.Functor.whiskerRight τ G)) where
  h := barIntervalMap F G τ η
  h₀ := barIntervalMap_left F G τ η
  h₁ := barIntervalMap_right F G τ η
  rel := by
    ext Δ p
    exact False.elim p.1.property

end BarNaturality

section BarAdjunction

variable {D : Type u} [Category.{u} D] {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R)

def barRightAdjointComparison : simplicialBar (R ⋙ F) ⟶ simplicialBar F :=
  barTransform (R ⋙ F) F R (𝟙 _)

def barRightAdjointSection : simplicialBar F ⟶ simplicialBar (R ⋙ F) :=
  barTransform F (R ⋙ F) L (CategoryTheory.Functor.whiskerRight a.unit F)

theorem barRightAdjointSection_comp :
    barRightAdjointSection F a ≫ barRightAdjointComparison F (R := R) =
      barTransform F F (L ⋙ R) (CategoryTheory.Functor.whiskerRight a.unit F) := by
  unfold barRightAdjointComparison barRightAdjointSection
  rw [barTransform_comp]
  rfl

theorem barRightAdjointComparison_comp :
    barRightAdjointComparison F (R := R) ≫ barRightAdjointSection F a =
      barTransform (R ⋙ F) (R ⋙ F) (R ⋙ L)
        (CategoryTheory.Functor.whiskerLeft R (CategoryTheory.Functor.whiskerRight a.unit F)) := by
  unfold barRightAdjointComparison barRightAdjointSection
  rw [barTransform_comp]
  rfl

def barRightAdjointUnitHomotopy :
    SSet.Homotopy (𝟙 (simplicialBar F)) (barRightAdjointSection F a ≫ barRightAdjointComparison F (R := R)) := by
  have H := barNaturalHomotopy F F a.unit (𝟙 F)
  rw [barTransform_id, Category.id_comp] at H
  rw [barRightAdjointSection_comp]
  exact H

def barRightAdjointCounitHomotopy :
    SSet.Homotopy (barRightAdjointComparison F (R := R) ≫ barRightAdjointSection F a)
      (𝟙 (simplicialBar (R ⋙ F))) := by
  let η := CategoryTheory.Functor.whiskerLeft R (CategoryTheory.Functor.whiskerRight a.unit F)
  have H := barNaturalHomotopy (R ⋙ F) (R ⋙ F) a.counit η
  have he : η ≫ CategoryTheory.Functor.whiskerRight a.counit (R ⋙ F) = 𝟙 (R ⋙ F) := by
    ext1
    funext X
    change F.map (a.unit.app (R.obj X)) ≫ F.map (R.map (a.counit.app X)) = 𝟙 (F.obj (R.obj X))
    rw [← F.map_comp, a.right_triangle_components]
    exact F.map_id _
  rw [he, barTransform_id] at H
  rw [barRightAdjointComparison_comp]
  exact H

end BarAdjunction

section Terminal

variable {T : C} (hT : Limits.IsTerminal T)

def terminalBarComparison : simplicialBar F ⟶ F.obj T where
  app Δ := TypeCat.ofHom fun p => (F.map (hT.from (p.1.obj 0))).app Δ p.2
  naturality Δ Γ f := by
    refine ConcreteCategory.hom_ext _ _ (fun p => ?_)
    obtain ⟨x,y⟩ := p
    change (F.map (hT.from (x.obj ((SimplexCategory.toCat.map f.unop).toFunctor.obj
      (0 : Fin (Γ.unop.len+1)))))).app Γ
        ((F.map (x.map (barFirstArrow f))).app Γ ((F.obj (x.obj 0)).map f y)) =
      (F.obj T).map f ((F.map (hT.from (x.obj 0))).app Δ y)
    have hh : x.map (barFirstArrow f) ≫
      hT.from (x.obj ((SimplexCategory.toCat.map f.unop).toFunctor.obj (0 : Fin (Γ.unop.len+1)))) =
      hT.from (x.obj 0) := hT.hom_ext _ _
    have hm := congrArg (fun k => k.app Γ ((F.obj (x.obj 0)).map f y)) (F.map_comp (x.map (barFirstArrow f))
      (hT.from (x.obj ((SimplexCategory.toCat.map f.unop).toFunctor.obj (0 : Fin (Γ.unop.len+1))))))
    have hn := congrArg (fun k => k y) ((F.map (hT.from (x.obj 0))).naturality f)
    calc
      _ = (F.map (x.map (barFirstArrow f) ≫
        hT.from (x.obj ((SimplexCategory.toCat.map f.unop).toFunctor.obj
          (0 : Fin (Γ.unop.len+1)))))).app Γ ((F.obj (x.obj 0)).map f y) := hm.symm
      _ = _ := by rw [hh]; exact hn

def terminalBarSection : F.obj T ⟶ simplicialBar F where
  app Δ := TypeCat.ofHom fun y => ⟨(CategoryTheory.Functor.const (Fin (Δ.unop.len+1))).obj T, y⟩
  naturality Δ Γ f := by
    refine ConcreteCategory.hom_ext _ _ (fun y => ?_)
    apply Sigma.ext
    · rfl
    apply heq_of_eq
    change (F.obj T).map f y =
      (F.map (𝟙 T)).app Γ ((F.obj T).map f y)
    rw [F.map_id]
    rfl

theorem terminalBarSection_comp :
    terminalBarSection F (T := T) ≫ terminalBarComparison F hT = 𝟙 (F.obj T) := by
  ext Δ y
  change (F.map (hT.from T)).app Δ y = y
  rw [hT.hom_ext (hT.from T) (𝟙 T), F.map_id]
  rfl

def terminalNaturalTransformation : 𝟭 C ⟶ (CategoryTheory.Functor.const C).obj T where
  app := hT.from
  naturality _ _ _ := hT.hom_ext _ _

def terminalIntervalFunctor : Fin 2 × C ⥤ C :=
  CategoryTheory.Functor.uncurry.obj (ComposableArrows.mk₁ (terminalNaturalTransformation hT))

def terminalIntervalFirstMap {Δ : SimplexCategoryᵒᵖ} (x : ComposableArrows C Δ.unop.len) (t : Δ[1].obj Δ) :
    x.obj 0 ⟶ ((naturalIntervalMap (terminalNaturalTransformation hT)).app Δ (x,t)).obj 0 :=
  (terminalIntervalFunctor hT).map
    (homOfLE (Fin.zero_le ((SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv t)).toFunctor.obj
      (0 : Fin (Δ.unop.len+1)))) ×ₘ 𝟙 (x.obj 0))

def terminalIntervalBarMap : simplicialBar F ⊗ Δ[1] ⟶ simplicialBar F where
  app Δ := TypeCat.ofHom fun p =>
    ⟨(naturalIntervalMap (terminalNaturalTransformation hT)).app Δ (p.1.1,p.2),
      (F.map (terminalIntervalFirstMap hT p.1.1 p.2)).app Δ p.1.2⟩
  naturality Δ Γ f := by
    refine ConcreteCategory.hom_ext _ _ (fun p => ?_)
    obtain ⟨⟨x,y⟩,t⟩ := p
    apply Sigma.ext
    · rfl
    apply heq_of_eq
    let a := (SimplexCategory.toCat.map f.unop).toFunctor
    let b := (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv t)).toFunctor
    let z : ComposableArrows C Δ.unop.len := (b.prod' x) ⋙ terminalIntervalFunctor hT
    let r : (0 : Fin (Δ.unop.len+1)) ⟶ a.obj (0 : Fin (Γ.unop.len+1)) := barFirstArrow f
    let e₀ : (0 : Fin 2) ⟶ b.obj (0 : Fin (Δ.unop.len+1)) := homOfLE (Fin.zero_le _)
    let e₁ : (0 : Fin 2) ⟶ b.obj (a.obj (0 : Fin (Γ.unop.len+1))) := homOfLE (Fin.zero_le _)
    let u₀ : x.obj 0 ⟶ z.obj 0 :=
      (terminalIntervalFunctor hT).map (e₀ ×ₘ 𝟙 (x.obj 0))
    let u₁ : x.obj (a.obj (0 : Fin (Γ.unop.len+1))) ⟶ z.obj (a.obj (0 : Fin (Γ.unop.len+1))) :=
      (terminalIntervalFunctor hT).map (e₁ ×ₘ 𝟙 (x.obj (a.obj (0 : Fin (Γ.unop.len+1)))))
    change (F.map u₁).app Γ ((F.map (x.map r)).app Γ ((F.obj (x.obj 0)).map f y)) =
      (F.map (z.map r)).app Γ ((F.obj (z.obj 0)).map f ((F.map u₀).app Δ y))
    have hid : (terminalIntervalFunctor hT).map (𝟙 (0 : Fin 2) ×ₘ x.map r) = x.map r := by
      change ((ComposableArrows.mk₁ (terminalNaturalTransformation hT)).map (𝟙 (0 : Fin 2))).app
        (x.obj 0) ≫ x.map r = x.map r
      rw [CategoryTheory.Functor.map_id]
      exact Category.id_comp _
    have hs : x.map r ≫ u₁ = u₀ ≫ z.map r := by
      change x.map r ≫ (terminalIntervalFunctor hT).map (e₁ ×ₘ 𝟙 _) =
        (terminalIntervalFunctor hT).map (e₀ ×ₘ 𝟙 _) ≫ (terminalIntervalFunctor hT).map (b.map r ×ₘ x.map r)
      calc
        _ = (terminalIntervalFunctor hT).map (𝟙 (0 : Fin 2) ×ₘ x.map r) ≫
          (terminalIntervalFunctor hT).map (e₁ ×ₘ 𝟙 _) :=
            congrArg (fun k => k ≫ (terminalIntervalFunctor hT).map (e₁ ×ₘ 𝟙 _)) hid.symm
        _ = (terminalIntervalFunctor hT).map ((𝟙 (0 : Fin 2) ×ₘ x.map r) ≫ (e₁ ×ₘ 𝟙 _)) :=
          ((terminalIntervalFunctor hT).map_comp _ _).symm
        _ = (terminalIntervalFunctor hT).map ((e₀ ×ₘ 𝟙 _) ≫ (b.map r ×ₘ x.map r)) := by
          congr 1
          ext
          · exact Subsingleton.elim _ _
          · simp
        _ = _ := (terminalIntervalFunctor hT).map_comp _ _
    have h₀ := congrArg (fun k => k.app Γ ((F.obj (x.obj 0)).map f y)) (F.map_comp (x.map r) u₁)
    have h₁ := congrArg (fun k => k.app Γ ((F.obj (x.obj 0)).map f y)) (F.map_comp u₀ (z.map r))
    have hn := congrArg (fun k => k y) ((F.map u₀).naturality f)
    calc
      _ = (F.map (x.map r ≫ u₁)).app Γ ((F.obj (x.obj 0)).map f y) := h₀.symm
      _ = (F.map (u₀ ≫ z.map r)).app Γ ((F.obj (x.obj 0)).map f y) := congrArg
        (fun k => (F.map k).app Γ ((F.obj (x.obj 0)).map f y)) hs
      _ = (F.map (z.map r)).app Γ ((F.map u₀).app Γ ((F.obj (x.obj 0)).map f y)) := h₁
      _ = _ := congrArg (fun b => (F.map (z.map r)).app Γ b) hn

theorem terminalIntervalBarMap_left :
    SSet.ι₀ ≫ terminalIntervalBarMap F hT = 𝟙 (simplicialBar F) := by
  ext1 Δ
  refine ConcreteCategory.hom_ext _ _ (fun p => ?_)
  obtain ⟨x,y⟩ := p
  apply Sigma.ext
  · exact congrArg (fun k => k.app Δ x) (naturalIntervalMap_left (terminalNaturalTransformation hT))
  apply heq_of_eq
  change (F.map ((terminalIntervalFunctor hT).map (𝟙 (0 : Fin 2) ×ₘ 𝟙 (x.obj 0)))).app Δ y = y
  rw [← CategoryTheory.prod_id, (terminalIntervalFunctor hT).map_id, F.map_id]
  rfl

theorem terminalIntervalBarMap_right :
    SSet.ι₁ ≫ terminalIntervalBarMap F hT = terminalBarComparison F hT ≫ terminalBarSection F := by
  ext1 Δ
  refine ConcreteCategory.hom_ext _ _ (fun p => ?_)
  obtain ⟨x,y⟩ := p
  apply Sigma.ext
  · exact congrArg (fun k => k.app Δ x) (naturalIntervalMap_right (terminalNaturalTransformation hT))
  apply heq_of_eq
  change (F.map ((terminalIntervalFunctor hT).map
    (homOfLE (show (0 : Fin 2) ≤ 1 by decide) ×ₘ 𝟙 (x.obj 0)))).app Δ y =
    (F.map (hT.from (x.obj 0))).app Δ y
  have hh : (terminalIntervalFunctor hT).map
      (homOfLE (show (0 : Fin 2) ≤ 1 by decide) ×ₘ 𝟙 (x.obj 0)) = hT.from (x.obj 0) :=
    hT.hom_ext _ _
  rw [hh]
  rfl

def terminalBarHomotopy :
    SSet.Homotopy (𝟙 (simplicialBar F)) (terminalBarComparison F hT ≫ terminalBarSection F) where
  h := terminalIntervalBarMap F hT
  h₀ := terminalIntervalBarMap_left F hT
  h₁ := terminalIntervalBarMap_right F hT
  rel := by
    ext Δ p
    exact False.elim p.1.property

end Terminal

section DiscreteBar

variable {I : Type u} (G : Discrete I ⥤ SSet.{u})

def discreteCoefficientCoproduct : SSet.{u} where
  obj Δ := Σ i : I, (G.obj ⟨i⟩).obj Δ
  map f := TypeCat.ofHom fun p => ⟨p.1,(G.obj ⟨p.1⟩).map f p.2⟩
  map_id Δ := by
    refine ConcreteCategory.hom_ext _ _ (fun p => ?_)
    obtain ⟨i,x⟩ := p
    change (⟨i,(G.obj ⟨i⟩).map (𝟙 Δ) x⟩ : Σ j : I, (G.obj ⟨j⟩).obj Δ) = ⟨i,x⟩
    rw [(G.obj ⟨i⟩).map_id]
    rfl
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ (fun p => ?_)
    obtain ⟨i,x⟩ := p
    apply Sigma.ext
    · rfl
    apply heq_of_eq
    exact congrArg (fun k => k x) ((G.obj ⟨i⟩).map_comp f g)

def discreteCoproductToBar : discreteCoefficientCoproduct G ⟶ simplicialBar G where
  app Δ := TypeCat.ofHom fun p => ⟨(CategoryTheory.Functor.const (Fin (Δ.unop.len+1))).obj ⟨p.1⟩, p.2⟩
  naturality Δ Γ f := by
    refine ConcreteCategory.hom_ext _ _ (fun p => ?_)
    obtain ⟨i,y⟩ := p
    apply Sigma.ext
    · rfl
    apply heq_of_eq
    change (G.obj ⟨i⟩).map f y = (G.map (𝟙 (Discrete.mk i))).app Γ ((G.obj ⟨i⟩).map f y)
    rw [G.map_id]
    rfl

theorem discreteCoproductToBar_bijective (Δ : SimplexCategoryᵒᵖ) :
    Function.Bijective ((discreteCoproductToBar G).app Δ) := by
  let inv : BarSimplex G Δ → (discreteCoefficientCoproduct G).obj Δ := fun p => ⟨(p.1.obj 0).as,p.2⟩
  have hl : Function.LeftInverse inv ((discreteCoproductToBar G).app Δ) := fun p => by cases p; rfl
  have hr : Function.RightInverse inv ((discreteCoproductToBar G).app Δ) := by
    intro p
    obtain ⟨x,y⟩ := p
    apply Sigma.ext
    · change (CategoryTheory.Functor.const (Fin (Δ.unop.len+1))).obj (x.obj 0) = x
      fapply CategoryTheory.Functor.ext
      · intro i
        exact congrArg Discrete.mk (x.map (homOfLE (Fin.zero_le i))).eq
      · intro i j f
        exact Subsingleton.elim _ _
    · rfl
  exact ⟨hl.injective, hr.surjective⟩

noncomputable def discreteBarIso : discreteCoefficientCoproduct G ≅ simplicialBar G :=
  NatIso.ofComponents (fun Δ => Equiv.toIso (Equiv.ofBijective ((discreteCoproductToBar G).app Δ)
    (discreteCoproductToBar_bijective G Δ))) (fun {_ _} f => (discreteCoproductToBar G).naturality f)

end DiscreteBar

section GlobalComma

variable {D : Type u} [Category.{u} D] (J : C ⥤ D)

def globalCommaSection : C ⥤ Comma J (𝟭 D) where
  obj x := ⟨x, J.obj x, 𝟙 (J.obj x)⟩
  map f := ⟨f,J.map f, by simp⟩
  map_id x := Comma.hom_ext _ _ rfl (J.map_id x)
  map_comp f g := Comma.hom_ext _ _ rfl (J.map_comp f g)

def globalCommaHomEquiv (x : C) (z : Comma J (𝟭 D)) :
    ((globalCommaSection J).obj x ⟶ z) ≃ (x ⟶ (Comma.fst J (𝟭 D)).obj z) where
  toFun f := f.left
  invFun f := ⟨f,J.map f ≫ z.hom, by
    change J.map f ≫ z.hom = 𝟙 (J.obj x) ≫ J.map f ≫ z.hom
    rw [Category.id_comp]⟩
  left_inv f := by
    apply Comma.hom_ext
    · rfl
    · change J.map f.left ≫ z.hom = f.right
      exact f.w.trans (Category.id_comp _)
  right_inv _ := rfl

def globalCommaAdjunction : globalCommaSection J ⊣ Comma.fst J (𝟭 D) :=
  Adjunction.mkOfHomEquiv {
    homEquiv := globalCommaHomEquiv J
    homEquiv_naturality_left_symm := by
      intro X Y Z f g
      apply Comma.hom_ext
      · rfl
      · change J.map (f ≫ g) ≫ Z.hom = J.map f ≫ J.map g ≫ Z.hom
        rw [J.map_comp, Category.assoc]
    homEquiv_naturality_right := fun _ _ => rfl }

def globalCommaBarComparison :
    simplicialBar (Comma.fst J (𝟭 D) ⋙ F) ⟶ simplicialBar F :=
  barRightAdjointComparison F

def globalCommaBarSection :
    simplicialBar F ⟶ simplicialBar (Comma.fst J (𝟭 D) ⋙ F) :=
  barRightAdjointSection F (globalCommaAdjunction J)

def globalCommaBarUnit :
    SSet.Homotopy (𝟙 (simplicialBar F)) (globalCommaBarSection F J ≫ globalCommaBarComparison F J) :=
  barRightAdjointUnitHomotopy F (globalCommaAdjunction J)

def globalCommaBarCounit :
    SSet.Homotopy (globalCommaBarComparison F J ≫ globalCommaBarSection F J)
      (𝟙 (simplicialBar (Comma.fst J (𝟭 D) ⋙ F))) :=
  barRightAdjointCounitHomotopy F (globalCommaAdjunction J)

end GlobalComma

section InductionBar

variable {G : Type u} [Group G] (H : Subgroup G) [Finite H]
  (T : (Orbit.FiniteOrbits G).FullSubcategory) (E : Orbit H ⥤ SSet.{u})

abbrev inducedKanBar :=
  simplicialBar (OrbitOver.commaRestriction H T ⋙ OrbitOver.orbitOverProjection H T ⋙ E)

abbrev orbitComponentBar := simplicialBar (OrbitOver.orbitOverProjection H T ⋙ E)

abbrev discreteOrbitBar := simplicialBar
  (OrbitOver.orbitTerminalSection (G := H) (S := G ⧸ T.obj.subgroup) ⋙ OrbitOver.orbitOverProjection H T ⋙ E)

def inducedKanBar_commaComparison :
    inducedKanBar H T E ⟶ orbitComponentBar H T E :=
  barRightAdjointComparison (OrbitOver.orbitOverProjection H T ⋙ E)

def inducedKanBar_commaSection :
    orbitComponentBar H T E ⟶ inducedKanBar H T E :=
  barRightAdjointSection _ (OrbitOver.inductionCommaEquivalence H T).symm.toAdjunction

def inducedKanBar_commaUnit :
    SSet.Homotopy (𝟙 (orbitComponentBar H T E))
      (inducedKanBar_commaSection H T E ≫ inducedKanBar_commaComparison H T E) :=
  barRightAdjointUnitHomotopy _ (OrbitOver.inductionCommaEquivalence H T).symm.toAdjunction

def inducedKanBar_commaCounit :
    SSet.Homotopy (inducedKanBar_commaComparison H T E ≫ inducedKanBar_commaSection H T E)
      (𝟙 (inducedKanBar H T E)) :=
  barRightAdjointCounitHomotopy _ (OrbitOver.inductionCommaEquivalence H T).symm.toAdjunction

def orbitComponentBar_terminalComparison :
    discreteOrbitBar H T E ⟶ orbitComponentBar H T E :=
  barRightAdjointComparison (OrbitOver.orbitOverProjection H T ⋙ E)

def orbitComponentBar_terminalSection :
    orbitComponentBar H T E ⟶ discreteOrbitBar H T E :=
  barRightAdjointSection _ (OrbitOver.orbitProjectionAdjunction (G := H) (S := G ⧸ T.obj.subgroup))

def orbitComponentBar_terminalUnit :
    SSet.Homotopy (𝟙 (orbitComponentBar H T E))
      (orbitComponentBar_terminalSection H T E ≫ orbitComponentBar_terminalComparison H T E) :=
  barRightAdjointUnitHomotopy _ (OrbitOver.orbitProjectionAdjunction (G := H) (S := G ⧸ T.obj.subgroup))

def orbitComponentBar_terminalCounit :
    SSet.Homotopy (orbitComponentBar_terminalComparison H T E ≫ orbitComponentBar_terminalSection H T E)
      (𝟙 (discreteOrbitBar H T E)) :=
  barRightAdjointCounitHomotopy _ (OrbitOver.orbitProjectionAdjunction (G := H) (S := G ⧸ T.obj.subgroup))

def inductionBarDiscreteIso :
    discreteCoefficientCoproduct
      (OrbitOver.orbitTerminalSection (G := H) (S := G ⧸ T.obj.subgroup) ⋙ OrbitOver.orbitOverProjection H T ⋙ E) ≅
      discreteOrbitBar H T E :=
  discreteBarIso _

end InductionBar

end Novikov
