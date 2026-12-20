module

public import Novikov.ModuleBarAugmentation

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open scoped Classical Simplicial DirectSum

namespace Novikov

universe u v

variable {C : Type u} [Category.{u} C] (Q : C ⥤ Type u)
    (E : Q.Elements ⥤ ModuleCat.{max u v} ℚ)

abbrev elementsCoefficientSum (c : C) := ⨁ q : Q.obj c, E.obj (Q.elementsMk c q)

def elementsCoefficientMap {c d : C} (f : c ⟶ d) :
    elementsCoefficientSum Q E c →ₗ[ℚ] elementsCoefficientSum Q E d :=
  DirectSum.toModule ℚ _ _ fun q => (DirectSum.lof ℚ _ _ (Q.map f q)).comp
    (E.map (show Q.elementsMk c q ⟶ Q.elementsMk d (Q.map f q) from ⟨f,rfl⟩)).hom

theorem elementsCoefficientMap_lof {c d : C} (f : c ⟶ d) (q : Q.obj c)
    (a : E.obj (Q.elementsMk c q)) :
    elementsCoefficientMap Q E f (DirectSum.lof ℚ _ _ q a)=
      DirectSum.lof ℚ _ _ (Q.map f q)
        (E.map (show Q.elementsMk c q ⟶ Q.elementsMk d (Q.map f q) from ⟨f,rfl⟩) a) := by
  rw [elementsCoefficientMap,DirectSum.toModule_lof]
  rfl

theorem elementsCoefficientMap_natural {c d : C} (f : c ⟶ d)
    (q : Q.obj c) (r : Q.obj d) (h : Q.map f q=r) (a : E.obj (Q.elementsMk c q)) :
    elementsCoefficientMap Q E f (DirectSum.lof ℚ _ _ q a)=
      DirectSum.lof ℚ _ _ r (E.map (show Q.elementsMk c q ⟶ Q.elementsMk d r from ⟨f,h⟩) a) := by
  subst r
  exact elementsCoefficientMap_lof Q E f q a

def elementsCoefficientFunctor : C ⥤ ModuleCat.{max u v} ℚ where
  obj c := ModuleCat.of ℚ (elementsCoefficientSum Q E c)
  map f := ModuleCat.ofHom (elementsCoefficientMap Q E f)
  map_id c := by
    apply ModuleCat.hom_ext
    apply DirectSum.linearMap_ext
    intro q
    apply LinearMap.ext
    intro a
    change elementsCoefficientMap Q E (𝟙 c) (DirectSum.lof ℚ _ _ q a)=_
    rw [elementsCoefficientMap_natural Q E (𝟙 c) q q (by simp)]
    change DirectSum.lof ℚ (Q.obj c) (fun r => ↑(E.obj (Q.elementsMk c r))) q
      (E.map (𝟙 (Q.elementsMk c q)) a)=_
    rw [E.map_id]
    rfl
  map_comp {c d e} f g := by
    apply ModuleCat.hom_ext
    apply DirectSum.linearMap_ext
    intro q
    apply LinearMap.ext
    intro a
    change elementsCoefficientMap Q E (f≫g) (DirectSum.lof ℚ _ _ q a)=
      elementsCoefficientMap Q E g (elementsCoefficientMap Q E f (DirectSum.lof ℚ _ _ q a))
    rw [elementsCoefficientMap_lof Q E f,elementsCoefficientMap_lof Q E g,
      elementsCoefficientMap_natural Q E (f≫g) q (Q.map g (Q.map f q)) (by simp)]
    let f' : Q.elementsMk c q ⟶ Q.elementsMk d (Q.map f q) := ⟨f,rfl⟩
    let g' : Q.elementsMk d (Q.map f q) ⟶ Q.elementsMk e (Q.map g (Q.map f q)) := ⟨g,rfl⟩
    exact congrArg (DirectSum.lof ℚ (Q.obj e) (fun r => ↑(E.obj (Q.elementsMk e r)))
      (Q.map g (Q.map f q))) (ConcreteCategory.congr_hom (E.map_comp f' g') a)

def elementsCoefficientInclusion : E ⟶ (Functor.Elements.π Q) ⋙ elementsCoefficientFunctor Q E where
  app x := ModuleCat.ofHom (DirectSum.lof ℚ (Q.obj x.obj) (fun r => ↑(E.obj (Q.elementsMk x.obj r))) x.val)
  naturality x y f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change DirectSum.lof ℚ (Q.obj y.obj) (fun r => ↑(E.obj (Q.elementsMk y.obj r))) y.val (E.map f a)=
      elementsCoefficientMap Q E f.hom (DirectSum.lof ℚ _ _ x.val a)
    rw [elementsCoefficientMap_natural Q E f.hom x.val y.val f.map_val]
    rfl

def elementsIndexEquiv (Δ : SimplexCategoryᵒᵖ) :
    ModuleBarIndex (C:=Q.Elements) Δ ≃ Σ x : ModuleBarIndex (C:=C) Δ, Q.obj (x.obj 0) where
  toFun := elementsSimplexPair Q Δ
  invFun z := elementsLift Q z.1 z.2
  left_inv := elementsLift_unique Q
  right_inv z := by
    obtain ⟨x,q⟩ := z
    apply Sigma.ext
    · exact elementsLift_projection Q x q
    · apply heq_of_eq
      change Q.map (x.map (𝟙 0)) q=q
      rw [x.map_id,Q.map_id]
      rfl

theorem elementsIndexEquiv_obj_zero (Δ : SimplexCategoryᵒᵖ)
    (z : Σ x : ModuleBarIndex (C:=C) Δ, Q.obj (x.obj 0)) :
    ((elementsIndexEquiv Q Δ).symm z).obj 0=Q.elementsMk (z.1.obj 0) z.2 := by
  refine Functor.Elements.ext (((elementsIndexEquiv Q Δ).symm z).obj 0) (Q.elementsMk (z.1.obj 0) z.2) rfl ?_
  change Q.map (𝟙 _) (Q.map (z.1.map (𝟙 0)) z.2)=z.2
  rw [z.1.map_id,Q.map_id]
  rfl

abbrev elementsBarCurry (Δ : SimplexCategoryᵒᵖ) :
    (⨁ z : (Σ x : ModuleBarIndex (C:=C) Δ, Q.obj (x.obj 0)), ↑(E.obj (Q.elementsMk (z.1.obj 0) z.2)))
      ≃ₗ[ℚ] ModuleBarSpace (elementsCoefficientFunctor Q E) Δ :=
  DirectSum.sigmaLcurryEquiv ℚ
    (α:=fun x : ModuleBarIndex (C:=C) Δ => Q.obj (x.obj 0))
    (δ:=fun (x : ModuleBarIndex (C:=C) Δ) q => ↑(E.obj (Q.elementsMk (x.obj 0) q)))

def elementsBarLinearEquiv (Δ : SimplexCategoryᵒᵖ) :
    ModuleBarSpace E Δ ≃ₗ[ℚ] ModuleBarSpace (elementsCoefficientFunctor Q E) Δ :=
  (DirectSum.lequivCongrLeft ℚ (elementsIndexEquiv Q Δ)).trans
    ((DirectSum.congrLinearEquiv (fun z =>
      (E.mapIso (eqToIso (elementsIndexEquiv_obj_zero Q Δ z))).toLinearEquiv)).trans
      (elementsBarCurry Q E Δ))

theorem elementsBarLinearEquiv_lof (Δ : SimplexCategoryᵒᵖ)
    (x : ModuleBarIndex (C:=Q.Elements) Δ) (a : E.obj (x.obj 0)) :
    elementsBarLinearEquiv Q E Δ (DirectSum.lof ℚ _ _ x a)=
      DirectSum.lof ℚ _ (ModuleBarSummand (elementsCoefficientFunctor Q E) Δ) (x⋙Functor.Elements.π Q)
        ((elementsCoefficientInclusion Q E).app (x.obj 0) a) := by
  let e := elementsIndexEquiv Q Δ
  let z := e x
  have hx : x=e.symm z := (e.symm_apply_apply x).symm
  let Fd : ModuleBarIndex (C:=Q.Elements) Δ → Type (max u v) := fun x => E.obj (x.obj 0)
  let a' : Fd (e.symm z) := cast (congrArg Fd hx) a
  change elementsBarCurry Q E Δ
    (DirectSum.congrLinearEquiv (fun z => (E.mapIso (eqToIso (elementsIndexEquiv_obj_zero Q Δ z))).toLinearEquiv)
      (DirectSum.lequivCongrLeft ℚ e (DirectSum.lof ℚ _ Fd x a)))=_
  rw [DirectSum.lequivCongrLeft_lof ℚ hx a a' rfl]
  change elementsBarCurry Q E Δ (DirectSum.lmap
    (fun z => ((E.mapIso (eqToIso (elementsIndexEquiv_obj_zero Q Δ z))).toLinearEquiv).toLinearMap)
      (DirectSum.lof ℚ _ (fun z => Fd (e.symm z)) z a'))=_
  rw [DirectSum.lmap_lof]
  have cast_map {b c : ModuleBarIndex (C:=Q.Elements) Δ} (h : b=c) (y : Fd b) :
      cast (congrArg Fd h) y=E.map (eqToHom (congrArg (fun t => t.obj 0) h)) y := by
    subst c
    rw [eqToHom_refl,E.map_id]
    rfl
  have ha' : a'=E.map (eqToHom (congrArg (fun x => x.obj 0) hx)) a := cast_map hx a
  rw [ha']
  have hh : E.map (eqToHom (elementsIndexEquiv_obj_zero Q Δ z))
      (E.map (eqToHom (congrArg (fun x => x.obj 0) hx)) a)=a := by
    rw [←ConcreteCategory.comp_apply,←E.map_comp,eqToHom_trans]
    change E.map (eqToHom (show x.obj 0=x.obj 0 from rfl)) a=a
    rw [eqToHom_refl,E.map_id]
    rfl
  change elementsBarCurry Q E Δ (DirectSum.lof ℚ _ _ z
    (E.map (eqToHom (elementsIndexEquiv_obj_zero Q Δ z))
      (E.map (eqToHom (congrArg (fun x => x.obj 0) hx)) a)))=_
  rw [hh]
  exact DirectSum.sigmaCurry_of
    (δ:=fun (s : ModuleBarIndex (C:=C) Δ) q => ↑(E.obj (Q.elementsMk (s.obj 0) q))) z a

theorem elementsBarTransform_eq (Δ : SimplexCategoryᵒᵖ) :
    (elementsBarLinearEquiv Q E Δ).toLinearMap =
      moduleBarTransformLinear E (elementsCoefficientFunctor Q E) (Functor.Elements.π Q)
        (elementsCoefficientInclusion Q E) Δ := by
  apply DirectSum.linearMap_ext
  intro x
  apply LinearMap.ext
  intro a
  change elementsBarLinearEquiv Q E Δ (DirectSum.lof ℚ _ _ x a)=
    moduleBarTransformLinear E (elementsCoefficientFunctor Q E) (Functor.Elements.π Q)
      (elementsCoefficientInclusion Q E) Δ (DirectSum.lof ℚ _ _ x a)
  rw [moduleBarTransformLinear_lof]
  exact elementsBarLinearEquiv_lof Q E Δ x a

def elementsBarIso :
    simplicialModuleBar E ≅ simplicialModuleBar (elementsCoefficientFunctor Q E) :=
  NatIso.ofComponents (fun Δ => (elementsBarLinearEquiv Q E Δ).toModuleIso) (by
    intro Δ Γ f
    change _ ≫ ModuleCat.ofHom (elementsBarLinearEquiv Q E Γ).toLinearMap =
      ModuleCat.ofHom (elementsBarLinearEquiv Q E Δ).toLinearMap ≫ _
    rw [elementsBarTransform_eq,elementsBarTransform_eq]
    exact (moduleBarTransform E (elementsCoefficientFunctor Q E) (Functor.Elements.π Q)
      (elementsCoefficientInclusion Q E)).naturality f)

end Novikov
