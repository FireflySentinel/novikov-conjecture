module

public import Novikov.TransverseAd
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Linear.Basic

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
  Opposite OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains OAI.Analysis
open scoped Simplicial

namespace Novikov

variable {Y : Type} [TopologicalSpace Y]

section KaroubiComplexLinear

variable {C : Type*} [Category C] [Preadditive C] [CategoryTheory.Linear ℂ C]

instance karoubiComplexSMul (P Q : Karoubi C) : SMul ℂ (P ⟶ Q) where
  smul r g := ⟨r • g.f, by
    rw [CategoryTheory.Linear.smul_comp, CategoryTheory.Linear.comp_smul, g.comm]⟩

instance karoubiComplexModule (P Q : Karoubi C) : Module ℂ (P ⟶ Q) :=
  Function.Injective.module ℂ
    ({ toFun := fun g => g.f, map_zero' := rfl, map_add' := fun _ _ => rfl } :
      (P ⟶ Q) →+ (P.X ⟶ Q.X))
    (fun _ _ h => Karoubi.hom_ext _ _ h) (fun _ _ => rfl)

instance karoubiComplexLinear : CategoryTheory.Linear ℂ (Karoubi C) where
  smul_comp _ _ _ _ _ _ := Karoubi.hom_ext _ _ (CategoryTheory.Linear.smul_comp _ _ _ _ _ _)
  comp_smul _ _ _ _ _ _ := Karoubi.hom_ext _ _ (CategoryTheory.Linear.comp_smul _ _ _ _ _ _)

end KaroubiComplexLinear

abbrev PathModule (Y : Type) [TopologicalSpace Y] :=
  (FundamentalGroupoid Y)ᵒᵖ ⥤ ModuleCat.{0} ℂ

theorem pathHom_refl (y : Y) : pathHom (Path.Homotopic.Quotient.refl y) = 𝟙 (pathObj y) := by
  change (toKaroubi _).map ((Mat_.embedding _).map
    ((CategoryTheory.Free.embedding ℂ (FundamentalGroupoid Y)).map
      (𝟙 (FundamentalGroupoid.mk y)))) = _
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id]
  rfl

theorem pathHom_trans {a b c : Y} (γ : Path.Homotopic.Quotient a b)
    (δ : Path.Homotopic.Quotient b c) : pathHom (γ.trans δ) = pathHom γ ≫ pathHom δ := by
  change (toKaroubi _).map ((Mat_.embedding _).map
    ((CategoryTheory.Free.embedding ℂ (FundamentalGroupoid Y)).map
      (CategoryStruct.comp (obj := FundamentalGroupoid Y) (X := ⟨a⟩) (Y := ⟨b⟩) (Z := ⟨c⟩)
        γ δ))) = _
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp]
  rfl

instance (r : ℕ) : ContractibleSpace (Simplex r) :=
  (FunctionSimplex.convex_stdSimplex ℝ (Fin (r+1))).contractibleSpace
    ⟨_, (FunctionSimplex.stdSimplex.vertex (S := ℝ) (0 : Fin (r+1))).2⟩

def pathEntry (y x : Y) : (pathObj y ⟶ pathObj x) →ₗ[ℂ] (Path.Homotopic.Quotient y x →₀ ℂ) where
  toFun g := g.f PUnit.unit PUnit.unit
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pathEntry_pathHom {y x : Y} (γ : Path.Homotopic.Quotient y x) :
    pathEntry y x (pathHom γ) = Finsupp.single γ 1 :=
  rfl

theorem pathEntry_linearCombination {y x : Y} (z : Path.Homotopic.Quotient y x →₀ ℂ) :
    pathEntry y x (Finsupp.linearCombination ℂ (fun γ => pathHom γ) z) = z := by
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single γ c =>
    rw [Finsupp.linearCombination_single, map_smul, pathEntry_pathHom, Finsupp.smul_single_one]

theorem pathEntry_injective (y x : Y) : Function.Injective (pathEntry y x) := fun _ _ h =>
  Karoubi.hom_ext _ _ (Mat_.hom_ext _ _ fun _ _ => h)

def pathCombination (y x : Y) :
    (Path.Homotopic.Quotient y x →₀ ℂ) ≃ₗ[ℂ] (pathObj y ⟶ pathObj x) :=
  LinearEquiv.ofLinearMap (Finsupp.linearCombination ℂ fun γ => pathHom γ) (pathEntry y x)
    (LinearMap.ext fun _ => pathEntry_injective y x (pathEntry_linearCombination _))
    (LinearMap.ext pathEntry_linearCombination)

theorem pathCombination_single {y x : Y} (γ : Path.Homotopic.Quotient y x) (c : ℂ) :
    pathCombination y x (Finsupp.single γ c) = c • pathHom γ :=
  Finsupp.linearCombination_single ℂ c γ

theorem pathObj_hom_induction {y x : Y} {motive : (pathObj y ⟶ pathObj x) → Prop}
    (g : pathObj y ⟶ pathObj x) (zero : motive 0)
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (single : ∀ (c : ℂ) (γ : Path.Homotopic.Quotient y x), motive (c • pathHom γ)) : motive g := by
  have h : ∀ z, motive (pathCombination y x z) := fun z => by
    induction z using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact zero
    | add a b ha hb => rw [map_add]; exact add _ _ ha hb
    | single γ c => rw [pathCombination_single]; exact single c γ
  have h' := h ((pathCombination y x).symm g)
  rwa [LinearEquiv.apply_symm_apply] at h'

def pathYonedaObj (X : Karoubi (PathMatrix Y)) : PathModule Y where
  obj y := ModuleCat.of ℂ (pathObj y.unop.as ⟶ X)
  map {a b} γ := ModuleCat.ofHom (X := pathObj a.unop.as ⟶ X) (Y := pathObj b.unop.as ⟶ X)
    (CategoryTheory.Linear.leftComp ℂ X (pathHom γ.unop))
  map_id y := by
    refine ModuleCat.hom_ext (LinearMap.ext fun g : pathObj y.unop.as ⟶ X => ?_)
    change CategoryStruct.comp (pathHom (Path.Homotopic.Quotient.refl y.unop.as)) g = g
    rw [pathHom_refl, Category.id_comp]
  map_comp {a b c} γ δ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun g : pathObj a.unop.as ⟶ X => ?_)
    change CategoryStruct.comp (pathHom (Path.Homotopic.Quotient.trans δ.unop γ.unop)) g =
      CategoryStruct.comp (pathHom δ.unop) (CategoryStruct.comp (pathHom γ.unop) g)
    rw [pathHom_trans, Category.assoc]

def pathYonedaMap {X X' : Karoubi (PathMatrix Y)} (h : X ⟶ X') :
    pathYonedaObj X ⟶ pathYonedaObj X' where
  app y := ModuleCat.ofHom (X := pathObj y.unop.as ⟶ X) (Y := pathObj y.unop.as ⟶ X')
    (CategoryTheory.Linear.rightComp ℂ (pathObj y.unop.as) h)
  naturality a b γ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun g : pathObj a.unop.as ⟶ X => ?_)
    exact Category.assoc (pathHom γ.unop) g h

def pathYoneda (Y : Type) [TopologicalSpace Y] : Karoubi (PathMatrix Y) ⥤ PathModule Y where
  obj X := pathYonedaObj X
  map h := pathYonedaMap h
  map_id X := by
    refine NatTrans.ext (funext fun y => ModuleCat.hom_ext
      (LinearMap.ext fun g : pathObj y.unop.as ⟶ X => ?_))
    exact Category.comp_id g
  map_comp {X _ _} h h' := by
    refine NatTrans.ext (funext fun y => ModuleCat.hom_ext
      (LinearMap.ext fun g : pathObj y.unop.as ⟶ X => ?_))
    exact (Category.assoc g h h').symm

instance : (pathYoneda Y).Additive where
  map_add {X X' h h'} := by
    refine NatTrans.ext (funext fun y => ModuleCat.hom_ext
      (LinearMap.ext fun g : pathObj y.unop.as ⟶ X => ?_))
    exact Preadditive.comp_add (pathObj y.unop.as) X X' g h h'

theorem pathYonedaObj_map_apply (X : Karoubi (PathMatrix Y)) {y y' : Y}
    (γ : Path.Homotopic.Quotient y y') (g : pathObj y' ⟶ X) :
    (((pathYoneda Y).obj X).map
      (Quiver.Hom.op (V := FundamentalGroupoid Y) (X := ⟨y⟩) (Y := ⟨y'⟩) γ)).hom g =
        CategoryStruct.comp (pathHom γ) g :=
  rfl

def repComponent {X : Karoubi (PathMatrix Y)} {E : PathModule Y} (α : (pathYoneda Y).obj X ⟶ E)
    (y : Y) : (pathObj y ⟶ X) →ₗ[ℂ] E.obj (op ⟨y⟩) :=
  (α.app (op ⟨y⟩)).hom

theorem repComponent_natural {X : Karoubi (PathMatrix Y)} {E : PathModule Y}
    (α : (pathYoneda Y).obj X ⟶ E) {y y' : Y} (γ : Path.Homotopic.Quotient y y')
    (g : pathObj y' ⟶ X) :
    repComponent α y (CategoryStruct.comp (pathHom γ) g) =
      (E.map (Quiver.Hom.op (V := FundamentalGroupoid Y) (X := ⟨y⟩) (Y := ⟨y'⟩) γ)).hom
        (repComponent α y' g) := by
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (α.naturality
    (Quiver.Hom.op (V := FundamentalGroupoid Y) (X := ⟨y⟩) (Y := ⟨y'⟩) γ))) g
  have h' : repComponent α y ((((pathYoneda Y).obj X).map
        (Quiver.Hom.op (V := FundamentalGroupoid Y) (X := ⟨y⟩) (Y := ⟨y'⟩) γ)).hom g) =
      (E.map (Quiver.Hom.op (V := FundamentalGroupoid Y) (X := ⟨y⟩) (Y := ⟨y'⟩) γ)).hom
        (repComponent α y' g) := h
  rw [pathYonedaObj_map_apply] at h'
  exact h'

theorem repComponent_hom_ext {X : Karoubi (PathMatrix Y)} {E : PathModule Y}
    {α β : (pathYoneda Y).obj X ⟶ E}
    (h : ∀ (y : Y) (g : pathObj y ⟶ X), repComponent α y g = repComponent β y g) : α = β :=
  NatTrans.ext (funext fun y => ModuleCat.hom_ext (LinearMap.ext (h y.unop.as)))

theorem repComponent_ext_id {x : Y} {E : PathModule Y} {α β : (pathYoneda Y).obj (pathObj x) ⟶ E}
    (h : repComponent α x (𝟙 _) = repComponent β x (𝟙 _)) : α = β := by
  refine repComponent_hom_ext fun y g => ?_
  induction g using pathObj_hom_induction with
  | zero => rw [map_zero, map_zero]
  | add k k' hk hk' => rw [map_add, map_add, hk, hk']
  | single c γ =>
    have e : pathHom γ = CategoryStruct.comp (pathHom γ) (𝟙 (pathObj x)) := (Category.comp_id _).symm
    rw [map_smul, map_smul, e, repComponent_natural, repComponent_natural, h]

section Element

variable {x : Y} (E : PathModule Y) (u : E.obj (op ⟨x⟩))

def elementComponent (y : Y) : (pathObj y ⟶ pathObj x) →ₗ[ℂ] E.obj (op ⟨y⟩) :=
  (Finsupp.linearCombination ℂ fun γ : Path.Homotopic.Quotient y x =>
    (E.map (Quiver.Hom.op (V := FundamentalGroupoid Y) (X := ⟨y⟩) (Y := ⟨x⟩) γ)).hom u).comp
      (pathCombination y x).symm.toLinearMap

theorem elementComponent_single (y : Y) (c : ℂ) (γ : Path.Homotopic.Quotient y x) :
    elementComponent E u y (c • pathHom γ) =
      c • (E.map (Quiver.Hom.op (V := FundamentalGroupoid Y) (X := ⟨y⟩) (Y := ⟨x⟩) γ)).hom u := by
  rw [← pathCombination_single, elementComponent, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, Finsupp.linearCombination_single]

theorem elementComponent_natural {y y' : Y} (δ : Path.Homotopic.Quotient y y')
    (k : pathObj y' ⟶ pathObj x) :
    elementComponent E u y (CategoryStruct.comp (pathHom δ) k) =
      (E.map (Quiver.Hom.op (V := FundamentalGroupoid Y) (X := ⟨y⟩) (Y := ⟨y'⟩) δ)).hom
        (elementComponent E u y' k) := by
  induction k using pathObj_hom_induction with
  | zero => rw [Limits.comp_zero, map_zero, map_zero, map_zero]
  | add k k' hk hk' => rw [Preadditive.comp_add, map_add, map_add, map_add, hk, hk']
  | single c γ =>
    rw [CategoryTheory.Linear.comp_smul, ← pathHom_trans, elementComponent_single,
      elementComponent_single, map_smul]
    congr 1
    exact ConcreteCategory.congr_hom (E.map_comp
      (Quiver.Hom.op (V := FundamentalGroupoid Y) (X := ⟨y'⟩) (Y := ⟨x⟩) γ)
      (Quiver.Hom.op (V := FundamentalGroupoid Y) (X := ⟨y⟩) (Y := ⟨y'⟩) δ)) u

def yonedaElement : (pathYoneda Y).obj (pathObj x) ⟶ E where
  app y := ModuleCat.ofHom (X := pathObj y.unop.as ⟶ pathObj x) (Y := E.obj y)
    (elementComponent E u y.unop.as)
  naturality a b δ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun k : pathObj a.unop.as ⟶ pathObj x => ?_)
    exact elementComponent_natural E u δ.unop k

theorem repComponent_yonedaElement_id : repComponent (yonedaElement E u) x (𝟙 _) = u := by
  have e : (𝟙 (pathObj x)) = (1 : ℂ) • pathHom (Path.Homotopic.Quotient.refl x) := by
    rw [one_smul, pathHom_refl]
  change elementComponent E u x (𝟙 (pathObj x)) = u
  rw [e, elementComponent_single, one_smul]
  exact ConcreteCategory.congr_hom (E.map_id (op ⟨x⟩)) u

end Element

instance (x : Y) : Projective ((pathYoneda Y).obj (pathObj x)) where
  factors {E F} g e _ := by
    have h : Epi (e.app (op ⟨x⟩)) := inferInstance
    obtain ⟨u, hu⟩ := (ModuleCat.epi_iff_surjective _).mp h (repComponent g x (𝟙 _))
    refine ⟨yonedaElement E u, repComponent_ext_id ?_⟩
    change (e.app (op ⟨x⟩)).hom (repComponent (yonedaElement E u) x (𝟙 _)) = _
    rw [repComponent_yonedaElement_id]
    exact hu

theorem exists_pathObj_decomposition (X : Karoubi (PathMatrix Y)) :
    ∃ (J : Type) (_ : Fintype J) (x : J → Y) (i : ∀ j, pathObj (x j) ⟶ X)
      (r : ∀ j, X ⟶ pathObj (x j)), ∑ j, r j ≫ i j = 𝟙 X := by
  let F : X.X.ι → PathMatrix Y := fun j => (Mat_.embedding _).obj (X.X.X j)
  let e : X.X ≅ ⨁ F := Mat_.isoBiproductEmbedding X.X
  let a : ∀ j, F j ⟶ X.X := fun j => biproduct.ι F j ≫ e.inv
  let b : ∀ j, X.X ⟶ F j := fun j => e.hom ≫ biproduct.π F j
  have h : ∑ j, b j ≫ a j = 𝟙 X.X := by
    have h₁ : ∑ j, b j ≫ a j = e.hom ≫ (∑ j, biproduct.π F j ≫ biproduct.ι F j) ≫ e.inv := by
      rw [Preadditive.sum_comp, Preadditive.comp_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [a, b, Category.assoc]
    have h₂ : ∑ j, biproduct.π F j ≫ biproduct.ι F j = 𝟙 (⨁ F) := biproduct.total
    rw [h₁, h₂, Category.id_comp, e.hom_inv_id]
  refine ⟨X.X.ι, inferInstance, fun j => (show FundamentalGroupoid Y from X.X.X j).as,
    fun j => ⟨a j ≫ X.p, ?_⟩, fun j => ⟨X.p ≫ b j, ?_⟩, ?_⟩
  · change 𝟙 _ ≫ (a j ≫ X.p) ≫ X.p = a j ≫ X.p
    rw [Category.id_comp, Category.assoc, X.idem]
  · change X.p ≫ (X.p ≫ b j) ≫ 𝟙 _ = X.p ≫ b j
    rw [Category.comp_id, ← Category.assoc, X.idem]
  · refine Karoubi.hom_ext _ _ ?_
    rw [Karoubi.sum_hom]
    change ∑ j, (X.p ≫ b j) ≫ (a j ≫ X.p) = X.p
    calc ∑ j, (X.p ≫ b j) ≫ (a j ≫ X.p) = X.p ≫ (∑ j, b j ≫ a j) ≫ X.p := by
          rw [Preadditive.sum_comp, Preadditive.comp_sum]
          exact Finset.sum_congr rfl fun j _ => by simp only [Category.assoc]
      _ = X.p := by rw [h, Category.id_comp, X.idem]

def yonedaComponent {X X' : Karoubi (PathMatrix Y)}
    (α : (pathYoneda Y).obj X ⟶ (pathYoneda Y).obj X') (y : Y) :
    (pathObj y ⟶ X) →ₗ[ℂ] (pathObj y ⟶ X') :=
  (α.app (op ⟨y⟩)).hom

theorem yonedaComponent_map {X X' : Karoubi (PathMatrix Y)} (h : X ⟶ X') (y : Y)
    (g : pathObj y ⟶ X) : yonedaComponent ((pathYoneda Y).map h) y g = g ≫ h :=
  rfl

theorem yonedaComponent_natural {X X' : Karoubi (PathMatrix Y)}
    (α : (pathYoneda Y).obj X ⟶ (pathYoneda Y).obj X') {y y' : Y}
    (γ : Path.Homotopic.Quotient y y') (g : pathObj y' ⟶ X) :
    yonedaComponent α y (CategoryStruct.comp (pathHom γ) g) =
      CategoryStruct.comp (pathHom γ) (yonedaComponent α y' g) :=
  (repComponent_natural α γ g).trans (pathYonedaObj_map_apply X' γ (yonedaComponent α y' g))

theorem pathYoneda_hom_ext {X X' : Karoubi (PathMatrix Y)}
    {α β : (pathYoneda Y).obj X ⟶ (pathYoneda Y).obj X'}
    (h : ∀ (y : Y) (g : pathObj y ⟶ X), yonedaComponent α y g = yonedaComponent β y g) :
    α = β :=
  NatTrans.ext (funext fun y => ModuleCat.hom_ext (LinearMap.ext (h y.unop.as)))

instance : (pathYoneda Y).Faithful where
  map_injective {X X' h h'} e := by
    obtain ⟨J, _, x, i, r, hr⟩ := exists_pathObj_decomposition X
    have hi : ∀ j, i j ≫ h = i j ≫ h' := fun j => by
      rw [← yonedaComponent_map, ← yonedaComponent_map, e]
    rw [← Category.id_comp h, ← Category.id_comp h', ← hr, Preadditive.sum_comp,
      Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun j _ => by rw [Category.assoc, Category.assoc, hi]

instance : (pathYoneda Y).Full where
  map_surjective {X X'} α := by
    obtain ⟨J, _, x, i, r, hr⟩ := exists_pathObj_decomposition X
    let val : ∀ j, pathObj (x j) ⟶ X' := fun j => yonedaComponent α (x j) (i j)
    refine ⟨∑ j, r j ≫ val j, pathYoneda_hom_ext fun y g => ?_⟩
    have key : ∀ (j : J) (k : pathObj y ⟶ pathObj (x j)),
        yonedaComponent α y (k ≫ i j) = k ≫ val j := fun j k => by
      induction k using pathObj_hom_induction with
      | zero => rw [Limits.zero_comp, Limits.zero_comp, map_zero]
      | add k k' hk hk' => rw [Preadditive.add_comp, Preadditive.add_comp, map_add, hk, hk']
      | single c γ =>
        rw [CategoryTheory.Linear.smul_comp, CategoryTheory.Linear.smul_comp, map_smul,
          yonedaComponent_natural]
    have hg : g = ∑ j, (g ≫ r j) ≫ i j := by
      conv_lhs => rw [← Category.comp_id g, ← hr, Preadditive.comp_sum]
      exact Finset.sum_congr rfl fun j _ => (Category.assoc _ _ _).symm
    rw [yonedaComponent_map]
    conv_rhs => rw [hg, map_sum]
    rw [Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun j _ =>
      (Category.assoc _ _ _).symm.trans (key j (g ≫ r j)).symm

variable {Z : Type} [TopologicalSpace Z] (f : C(Z, Y))

theorem singularEdge_eq_path {r : ℕ} (σ : C(Simplex r, Z)) {a b : Simplex r} (γ : Path a b) :
    singularEdge f σ a b = Path.Homotopic.Quotient.mk (γ.map (f.comp σ).continuous) :=
  Path.Homotopic.Quotient.eq.mpr
    ((SimplyConnectedSpace.paths_homotopic (simplexSegment a b) γ).map (f.comp σ))

theorem singularEdge_trans {r : ℕ} (σ : C(Simplex r, Z)) (a b c : Simplex r) :
    (singularEdge f σ a b).trans (singularEdge f σ b c) = singularEdge f σ a c := by
  rw [singularEdge_eq_path f σ ((simplexSegment a b).trans (simplexSegment b c)), Path.map_trans,
    Path.Homotopic.Quotient.mk_trans]
  rfl

theorem singularEdge_self {r : ℕ} (σ : C(Simplex r, Z)) (a : Simplex r) :
    singularEdge f σ a a = Path.Homotopic.Quotient.refl (f (σ a)) := by
  rw [singularEdge_eq_path f σ (Path.refl a), ← Path.Homotopic.Quotient.mk_refl]
  rfl

def simplexMap {p r : ℕ} (θ : Fin (p+1) → Fin (r+1)) : C(Simplex p, Simplex r) :=
  ⟨FunctionSimplex.stdSimplex.map θ, FunctionSimplex.stdSimplex.continuous_map _⟩

theorem simplexMap_id (r : ℕ) : simplexMap (id : Fin (r+1) → Fin (r+1)) = ContinuousMap.id _ :=
  ContinuousMap.ext fun x => FunctionSimplex.stdSimplex.map_id_apply x

theorem simplexMap_comp {p r s : ℕ} (θ : Fin (p+1) → Fin (r+1)) (η : Fin (r+1) → Fin (s+1)) :
    simplexMap (η ∘ θ) = (simplexMap η).comp (simplexMap θ) :=
  ContinuousMap.ext fun x => (FunctionSimplex.stdSimplex.map_comp_apply θ η x).symm

abbrev coverComponent {p : ℕ} (σ : C(Simplex p, Z)) : PathModule Y :=
  (pathYoneda Y).obj (pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))))

abbrev coverObj (p : ℕ) : PathModule Y := ∐ fun σ : C(Simplex p, Z) => coverComponent f σ

abbrev coverInclusion {p : ℕ} (σ : C(Simplex p, Z)) : coverComponent f σ ⟶ coverObj f p :=
  Sigma.ι (fun σ : C(Simplex p, Z) => coverComponent f σ) σ

def coverEdge {p r : ℕ} (σ : C(Simplex r, Z)) (θ : Fin (p+1) → Fin (r+1)) :
    pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶
      pathObj (f ((σ.comp (simplexMap θ)) (FunctionSimplex.stdSimplex.vertex 0))) :=
  pathHom (singularEdge f σ (FunctionSimplex.stdSimplex.vertex 0)
    (simplexMap θ (FunctionSimplex.stdSimplex.vertex 0)))

def coverMap {p r : ℕ} (θ : Fin (p+1) → Fin (r+1)) : coverObj f r ⟶ coverObj f p :=
  Sigma.desc fun σ => (pathYoneda Y).map (coverEdge f σ θ) ≫
    coverInclusion f (σ.comp (simplexMap θ))

theorem coverInclusion_map {p r : ℕ} (θ : Fin (p+1) → Fin (r+1)) (σ : C(Simplex r, Z)) :
    coverInclusion f σ ≫ coverMap f θ =
      (pathYoneda Y).map (coverEdge f σ θ) ≫ coverInclusion f (σ.comp (simplexMap θ)) :=
  Sigma.ι_comp_desc _ _

theorem coverInclusion_congr {p : ℕ} {σ σ' : C(Simplex p, Z)} (h : σ = σ') {y : Y}
    (g : pathObj y ⟶ pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))))
    (g' : pathObj y ⟶ pathObj (f (σ' (FunctionSimplex.stdSimplex.vertex 0))))
    (hg : HEq g g') :
    (pathYoneda Y).map g ≫ coverInclusion f σ =
      (pathYoneda Y).map g' ≫ coverInclusion f σ' := by
  subst h
  rw [eq_of_heq hg]

theorem pathHom_singularEdge_heq {r : ℕ} (σ : C(Simplex r, Z)) (a : Simplex r) {b b' : Simplex r}
    (h : b = b') : HEq (pathHom (singularEdge f σ a b)) (pathHom (singularEdge f σ a b')) := by
  subst h
  rfl

theorem coverEdge_id {r : ℕ} (σ : C(Simplex r, Z)) :
    HEq (coverEdge f σ (id : Fin (r+1) → Fin (r+1)))
      (𝟙 (pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))))) := by
  have h : simplexMap (id : Fin (r+1) → Fin (r+1)) (FunctionSimplex.stdSimplex.vertex 0) =
      FunctionSimplex.stdSimplex.vertex 0 := by rw [simplexMap_id]; rfl
  refine (pathHom_singularEdge_heq f σ _ h).trans (heq_of_eq ?_)
  rw [singularEdge_self, pathHom_refl]

theorem coverEdge_comp {p r s : ℕ} (σ : C(Simplex s, Z)) (θ : Fin (p+1) → Fin (r+1))
    (η : Fin (r+1) → Fin (s+1)) :
    HEq (coverEdge f σ (η ∘ θ)) (coverEdge f σ η ≫ coverEdge f (σ.comp (simplexMap η)) θ) := by
  have e : coverEdge f σ η ≫ coverEdge f (σ.comp (simplexMap η)) θ =
      pathHom (singularEdge f σ (FunctionSimplex.stdSimplex.vertex 0)
        (simplexMap η (simplexMap θ (FunctionSimplex.stdSimplex.vertex 0)))) := by
    have h₁ : singularEdge f (σ.comp (simplexMap η)) (FunctionSimplex.stdSimplex.vertex 0)
        (simplexMap θ (FunctionSimplex.stdSimplex.vertex 0)) =
          singularEdge f σ (simplexMap η (FunctionSimplex.stdSimplex.vertex 0))
            (simplexMap η (simplexMap θ (FunctionSimplex.stdSimplex.vertex 0))) :=
      (singularEdge_eq_path f σ ((simplexSegment _ _).map (simplexMap η).continuous)).symm
    exact (congrArg (fun γ => coverEdge f σ η ≫ pathHom γ) h₁).trans
      ((pathHom_trans _ _).symm.trans (congrArg pathHom (singularEdge_trans f σ _ _ _)))
  have h : simplexMap (η ∘ θ) (FunctionSimplex.stdSimplex.vertex 0) =
      simplexMap η (simplexMap θ (FunctionSimplex.stdSimplex.vertex 0)) := by
    rw [simplexMap_comp]
    rfl
  rw [e]
  exact pathHom_singularEdge_heq f σ _ h

theorem coverMap_id (r : ℕ) : coverMap f (id : Fin (r+1) → Fin (r+1)) = 𝟙 _ := by
  refine Sigma.hom_ext _ _ fun σ => ?_
  rw [coverInclusion_map, Category.comp_id]
  have h : σ.comp (simplexMap id) = σ := by rw [simplexMap_id, ContinuousMap.comp_id]
  refine (coverInclusion_congr f h _ (𝟙 _) (coverEdge_id f σ)).trans ?_
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

theorem coverMap_comp {p r s : ℕ} (θ : Fin (p+1) → Fin (r+1)) (η : Fin (r+1) → Fin (s+1)) :
    coverMap f (η ∘ θ) = coverMap f η ≫ coverMap f θ := by
  refine Sigma.hom_ext _ _ fun σ => ?_
  rw [coverInclusion_map, reassoc_of% (coverInclusion_map f η σ), coverInclusion_map,
    ← Category.assoc, ← CategoryTheory.Functor.map_comp]
  have h : σ.comp (simplexMap (η ∘ θ)) = (σ.comp (simplexMap η)).comp (simplexMap θ) := by
    rw [simplexMap_comp, ContinuousMap.comp_assoc]
  exact coverInclusion_congr f h _ _ (coverEdge_comp f σ θ η)

def coverSimplicial : SimplicialObject (PathModule Y) where
  obj n := coverObj f n.unop.len
  map θ := coverMap f θ.unop.toOrderHom
  map_id _ := coverMap_id f _
  map_comp θ η := coverMap_comp f η.unop.toOrderHom θ.unop.toOrderHom

def coverChains : ChainComplex (PathModule Y) ℕ :=
  (AlgebraicTopology.alternatingFaceMapComplex (PathModule Y)).obj (coverSimplicial f)

theorem coverChains_d (p : ℕ) :
    (coverChains f).d (p+1) p =
      ∑ i : Fin (p+2), (-1 : ℤ)^i.val • coverMap f i.succAbove :=
  AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq (coverSimplicial f) p

variable (K : ChainComplex (Karoubi (PathMatrix Y)) ℤ)

def naturalModule : ChainComplex (PathModule Y) ℕ :=
  ChainComplex.of (fun n => (pathYoneda Y).obj (K.X n))
    (fun n => (pathYoneda Y).map (K.d ((n+1 : ℕ) : ℤ) n))
    (fun _ => by rw [← CategoryTheory.Functor.map_comp, K.d_comp_d, Functor.map_zero])

variable (v : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
    pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X p)
  (hv : ∀ (p : ℕ) (σ : C(Simplex (p+1), Z)),
    v (p+1) σ ≫ K.d (p+1 : ℕ) p =
      ∑ i : Fin (p+2), (-1 : ℤ)^i.val •
        (pathHom (singularEdge f σ (FunctionSimplex.stdSimplex.vertex 0)
          (facet i (FunctionSimplex.stdSimplex.vertex 0))) ≫ v p (σ.comp (facet i))))

def coverChainComponent (p : ℕ) : coverObj f p ⟶ (pathYoneda Y).obj (K.X p) :=
  Sigma.desc fun σ => (pathYoneda Y).map (v p σ)

def coverChainMap : coverChains f ⟶ naturalModule K where
  f p := coverChainComponent f K v p
  comm' i j hij := by
    obtain rfl : j+1 = i := hij
    have hd : (naturalModule K).d (j+1) j = (pathYoneda Y).map (K.d ((j+1 : ℕ) : ℤ) j) :=
      ChainComplex.of_d (fun n : ℕ => (pathYoneda Y).obj (K.X n))
        (fun n : ℕ => (pathYoneda Y).map (K.d ((n+1 : ℕ) : ℤ) n)) j
    rw [hd, coverChains_d]
    refine Sigma.hom_ext _ _ fun σ => ?_
    have h₁ : coverInclusion f σ ≫ coverChainComponent f K v (j+1) =
        (pathYoneda Y).map (v (j+1) σ) := Sigma.ι_comp_desc _ _
    change coverInclusion f σ ≫ coverChainComponent f K v (j+1) ≫ _ =
      coverInclusion f σ ≫ (∑ i : Fin (j+2), (-1 : ℤ)^i.val • coverMap f i.succAbove) ≫
        coverChainComponent f K v j
    rw [reassoc_of% h₁, ← CategoryTheory.Functor.map_comp, hv, Preadditive.sum_comp,
      Preadditive.comp_sum]
    refine ((pathYoneda Y).map_sum _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Functor.map_zsmul,
      CategoryTheory.Functor.map_comp, reassoc_of% (coverInclusion_map f i.succAbove σ)]
    congr 1
    exact congrArg ((pathYoneda Y).map (coverEdge f σ i.succAbove) ≫ ·)
      (Sigma.ι_comp_desc (fun τ => (pathYoneda Y).map (v j τ)) (σ.comp (facet i))).symm

end Novikov
