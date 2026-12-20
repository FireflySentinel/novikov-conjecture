module

public import Novikov.TransverseAdQuasiIso
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Adjunction.Additive
public import NovikovDefinitions.SymmetricExtension

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
  Opposite HomologicalComplex OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.Analysis
open scoped Simplicial

namespace Novikov

variable {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] (g : C(Y, Y'))

def pathLinearMap : PathLinear Y ⥤ PathLinear Y' :=
  CategoryTheory.Free.lift ℂ
    (FundamentalGroupoid.map g ⋙ CategoryTheory.Free.embedding ℂ (FundamentalGroupoid Y'))

instance pathLinearMap_additive : (pathLinearMap g).Additive := by
  unfold pathLinearMap
  infer_instance

instance pathLinearMap_linear : (pathLinearMap g).Linear ℂ := by
  unfold pathLinearMap
  infer_instance

theorem pathLinearMap_single {x x' : FundamentalGroupoid Y} (a : x ⟶ x') (c : ℂ) :
    (pathLinearMap g).map (X := CategoryTheory.Free.of ℂ x) (Y := CategoryTheory.Free.of ℂ x')
      (Finsupp.single a c) = Finsupp.single ((FundamentalGroupoid.map g).map a) c := by
  refine (CategoryTheory.Free.lift_map_single ℂ _ a c).trans ?_
  change c • (Finsupp.single ((FundamentalGroupoid.map g).map a) (1 : ℂ)) = _
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

theorem pathLinearMap_adj {X Y₁ : PathLinear Y} (f : X ⟶ Y₁) :
    (pathLinearMap g).map ((pathLinearAdjoint Y).adj X Y₁ f) =
      (pathLinearAdjoint Y').adj _ _ ((pathLinearMap g).map f) := by
  let x : FundamentalGroupoid Y := X
  let x' : FundamentalGroupoid Y := Y₁
  change (x ⟶ x') →₀ ℂ at f
  change (pathLinearMap g).map (X := CategoryTheory.Free.of ℂ x') (Y := CategoryTheory.Free.of ℂ x)
      (pathAdjointHom x x' f) =
    pathAdjointHom ((FundamentalGroupoid.map g).obj x) ((FundamentalGroupoid.map g).obj x')
      ((pathLinearMap g).map (X := CategoryTheory.Free.of ℂ x) (Y := CategoryTheory.Free.of ℂ x') f)
  induction f using Finsupp.induction_linear with
  | zero =>
    refine (congrArg _ (map_zero (pathAdjointHom x x'))).trans
      ((Functor.map_zero (pathLinearMap g) _ _).trans (Eq.symm ?_))
    refine (congrArg _ (Functor.map_zero (pathLinearMap g) _ _)).trans (map_zero _)
  | add a b ha hb =>
    refine (congrArg _ (map_add (pathAdjointHom x x') a b)).trans
      (((pathLinearMap g).map_add).trans (Eq.symm ?_))
    refine (congrArg _ ((pathLinearMap g).map_add)).trans ((map_add _ _ _).trans ?_)
    exact congrArg₂ (· + ·) ha.symm hb.symm
  | single a c =>
    have e : (FundamentalGroupoid.map g).map (Groupoid.inv a) =
        Groupoid.inv ((FundamentalGroupoid.map g).map a) := by
      rw [Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, Functor.map_inv]
    refine (congrArg _ (pathAdjointHom_single a c)).trans
      ((pathLinearMap_single g _ _).trans (Eq.symm ?_))
    refine (congrArg _ (pathLinearMap_single g a c)).trans
      ((pathAdjointHom_single _ c).trans ?_)
    rw [e]

theorem pathLinearMap_id : pathLinearMap (ContinuousMap.id Y) = 𝟭 (PathLinear Y) := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun X X' f => heq_of_eq ?_
  let x : FundamentalGroupoid Y := X
  let x' : FundamentalGroupoid Y := X'
  change (x ⟶ x') →₀ ℂ at f
  change (pathLinearMap (ContinuousMap.id Y)).map (X := CategoryTheory.Free.of ℂ x)
    (Y := CategoryTheory.Free.of ℂ x') f = f
  induction f using Finsupp.induction_linear with
  | zero => exact Functor.map_zero _ _ _
  | add a b ha hb =>
    exact ((pathLinearMap (ContinuousMap.id Y)).map_add).trans (congrArg₂ (· + ·) ha hb)
  | single a c =>
    refine (pathLinearMap_single _ a c).trans ?_
    have e : (FundamentalGroupoid.map (ContinuousMap.id Y)).map a = a := by
      induction a using Quotient.inductionOn
      rfl
    exact congrArg (fun b => Finsupp.single b c) e

theorem pathLinearMap_comp {Y'' : Type} [TopologicalSpace Y''] (g' : C(Y', Y'')) :
    pathLinearMap (g'.comp g) = pathLinearMap g ⋙ pathLinearMap g' := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun X X' f => heq_of_eq ?_
  let x : FundamentalGroupoid Y := X
  let x' : FundamentalGroupoid Y := X'
  change (x ⟶ x') →₀ ℂ at f
  change (pathLinearMap (g'.comp g)).map (X := CategoryTheory.Free.of ℂ x)
      (Y := CategoryTheory.Free.of ℂ x') f =
    (pathLinearMap g').map ((pathLinearMap g).map (X := CategoryTheory.Free.of ℂ x)
      (Y := CategoryTheory.Free.of ℂ x') f)
  induction f using Finsupp.induction_linear with
  | zero =>
    refine (Functor.map_zero (pathLinearMap (g'.comp g)) _ _).trans (Eq.symm ?_)
    exact (congrArg _ (Functor.map_zero (pathLinearMap g) _ _)).trans (Functor.map_zero _ _ _)
  | add a b ha hb =>
    refine ((pathLinearMap (g'.comp g)).map_add).trans (Eq.symm ?_)
    refine (congrArg _ ((pathLinearMap g).map_add)).trans (((pathLinearMap g').map_add).trans ?_)
    exact congrArg₂ (· + ·) ha.symm hb.symm
  | single a c =>
    have e : (FundamentalGroupoid.map (g'.comp g)).map a =
        (FundamentalGroupoid.map g').map ((FundamentalGroupoid.map g).map a) := by
      induction a using Quotient.inductionOn
      rfl
    refine (pathLinearMap_single _ a c).trans (Eq.symm ?_)
    refine (congrArg _ (pathLinearMap_single g a c)).trans ((pathLinearMap_single g' _ c).trans ?_)
    exact congrArg (fun b => Finsupp.single b c) e.symm

abbrev pathProjectiveMap : Karoubi (PathMatrix Y) ⥤ Karoubi (PathMatrix Y') :=
  completedProjectiveFunctor (pathLinearMap g)

def pathIn (y : Y) : pathObj (g y) ⟶ (pathProjectiveMap g).obj (pathObj y) where
  f := 𝟙 ((Mat_.embedding _).obj (CategoryTheory.Free.of ℂ (FundamentalGroupoid.mk (g y))))
  comm := by
    have h : ((pathProjectiveMap g).obj (pathObj y)).p = 𝟙 _ :=
      (pathLinearMap g).mapMat_.map_id _
    erw [h, Category.id_comp, Category.id_comp]
    rfl

def pathOut (y : Y) : (pathProjectiveMap g).obj (pathObj y) ⟶ pathObj (g y) where
  f := 𝟙 ((Mat_.embedding _).obj (CategoryTheory.Free.of ℂ (FundamentalGroupoid.mk (g y))))
  comm := by
    have h : ((pathProjectiveMap g).obj (pathObj y)).p = 𝟙 _ :=
      (pathLinearMap g).mapMat_.map_id _
    erw [h, Category.id_comp, Category.id_comp]
    rfl

theorem pathIn_out (y : Y) : pathIn g y ≫ pathOut g y = 𝟙 _ := by
  refine Karoubi.hom_ext _ _ ?_
  exact Category.id_comp _

theorem pathOut_in (y : Y) : pathOut g y ≫ pathIn g y = 𝟙 _ := by
  refine Karoubi.hom_ext _ _ ?_
  refine (Category.id_comp _).trans ?_
  change _ = (pathLinearMap g).mapMat_.map (𝟙 ((Mat_.embedding _).obj
    (CategoryTheory.Free.of ℂ (FundamentalGroupoid.mk y))))
  rw [CategoryTheory.Functor.map_id]
  rfl

def pathMatrixEntry (y y' : Y) (γ : Path.Homotopic.Quotient y y') :
    (Mat_.embedding (PathLinear Y)).obj (CategoryTheory.Free.of ℂ (FundamentalGroupoid.mk y)) ⟶
      (Mat_.embedding (PathLinear Y)).obj (CategoryTheory.Free.of ℂ (FundamentalGroupoid.mk y')) :=
  (Mat_.embedding _).map ((CategoryTheory.Free.embedding ℂ (FundamentalGroupoid Y)).map
    (X := ⟨y⟩) (Y := ⟨y'⟩) γ)

theorem mapMat_pathHom {y y' : Y} (γ : Path.Homotopic.Quotient y y') :
    ((pathProjectiveMap g).map (pathHom γ)).f = (pathHom (γ.map g)).f := by
  funext i j
  change (pathLinearMap g).map (X := CategoryTheory.Free.of ℂ (FundamentalGroupoid.mk y))
    (Y := CategoryTheory.Free.of ℂ (FundamentalGroupoid.mk y')) (Finsupp.single γ 1) = _
  exact pathLinearMap_single g _ _

theorem pathIn_natural {y y' : Y} (γ : Path.Homotopic.Quotient y y') :
    pathIn g y ≫ (pathProjectiveMap g).map (pathHom γ) = pathHom (γ.map g) ≫ pathIn g y' := by
  refine Karoubi.hom_ext _ _ ?_
  refine (Category.id_comp _).trans ?_
  refine (mapMat_pathHom g γ).trans ?_
  exact (Category.comp_id _).symm

def pathInduce : PathModule Y ⥤ PathModule Y' :=
  (FundamentalGroupoid.map g).op.lan

def pathInduceAdjunction : pathInduce g ⊣
    (Functor.whiskeringLeft _ _ (ModuleCat.{0} ℂ)).obj (FundamentalGroupoid.map g).op :=
  (FundamentalGroupoid.map g).op.lanAdjunction (ModuleCat.{0} ℂ)

instance pathInduce_additive : (pathInduce g).Additive :=
  have : ((Functor.whiskeringLeft _ _ (ModuleCat.{0} ℂ)).obj
      (FundamentalGroupoid.map g).op).Additive := { }
  (pathInduceAdjunction g).left_adjoint_additive

def pathYonedaRestrict (P : Karoubi (PathMatrix Y)) :
    (pathYoneda Y).obj P ⟶
      (FundamentalGroupoid.map g).op ⋙ (pathYoneda Y').obj ((pathProjectiveMap g).obj P) where
  app x := ModuleCat.ofHom (X := pathObj x.unop.as ⟶ P)
    (Y := pathObj (g x.unop.as) ⟶ (pathProjectiveMap g).obj P)
    { toFun := fun α => pathIn g x.unop.as ≫ (pathProjectiveMap g).map α
      map_add' := fun α β => by rw [Functor.map_add, comp_add]
      map_smul' := fun c α => by
        have h : (pathProjectiveMap g).map (c • α) = c • (pathProjectiveMap g).map α := by
          refine Karoubi.hom_ext _ _ ?_
          funext i j
          exact (pathLinearMap g).map_smul c _
        change pathIn g x.unop.as ≫ (pathProjectiveMap g).map (c • α) =
          c • (pathIn g x.unop.as ≫ (pathProjectiveMap g).map α)
        rw [h, CategoryTheory.Linear.comp_smul] }
  naturality x x' a := by
    refine ModuleCat.hom_ext (LinearMap.ext fun α => ?_)
    let γ : Path.Homotopic.Quotient x'.unop.as x.unop.as := a.unop
    change pathIn g x'.unop.as ≫ (pathProjectiveMap g).map (pathHom γ ≫ α) =
      pathHom (γ.map g) ≫ pathIn g x.unop.as ≫ (pathProjectiveMap g).map α
    exact (congrArg (CategoryStruct.comp _) ((pathProjectiveMap g).map_comp _ _)).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (pathProjectiveMap g).map α) (pathIn_natural g γ)).trans
          (Category.assoc _ _ _)))

def pathInduceHom (P : Karoubi (PathMatrix Y)) :
    (pathInduce g).obj ((pathYoneda Y).obj P) ⟶
      (pathYoneda Y').obj ((pathProjectiveMap g).obj P) :=
  ((pathInduceAdjunction g).homEquiv _ _).symm (pathYonedaRestrict g P)

theorem pathInduceHom_natural {P Q : Karoubi (PathMatrix Y)} (β : P ⟶ Q) :
    (pathInduce g).map ((pathYoneda Y).map β) ≫ pathInduceHom g Q =
      pathInduceHom g P ≫ (pathYoneda Y').map ((pathProjectiveMap g).map β) := by
  unfold pathInduceHom
  rw [← Adjunction.homEquiv_naturality_left_symm, ← Adjunction.homEquiv_naturality_right_symm]
  refine congrArg _ (NatTrans.ext (funext fun x => ModuleCat.hom_ext (LinearMap.ext fun α => ?_)))
  change pathIn g x.unop.as ≫ (pathProjectiveMap g).map (α ≫ β) =
    (pathIn g x.unop.as ≫ (pathProjectiveMap g).map α) ≫ (pathProjectiveMap g).map β
  exact (congrArg (CategoryStruct.comp _) ((pathProjectiveMap g).map_comp _ _)).trans
    (Category.assoc _ _ _).symm

theorem isIso_pathInduceHom_pathObj (x : Y) : IsIso (pathInduceHom g (pathObj x)) := by
  let E := (pathInduce g).obj ((pathYoneda Y).obj (pathObj x))
  let u : E.obj (op ⟨g x⟩) :=
    (((pathInduceAdjunction g).unit.app ((pathYoneda Y).obj (pathObj x))).app (op ⟨x⟩)).hom
      (𝟙 (pathObj x))
  let ρ : (pathYoneda Y').obj ((pathProjectiveMap g).obj (pathObj x)) ⟶ E :=
    (pathYoneda Y').map (pathOut g x) ≫ yonedaElement E u
  have key : ∀ (M : PathModule Y') (a b : E ⟶ M),
      (a.app (op ⟨g x⟩)).hom u = (b.app (op ⟨g x⟩)).hom u → a = b := by
    intro M a b h
    refine ((pathInduceAdjunction g).homEquiv _ _).injective ?_
    exact repComponent_ext_id h
  have hu : ((pathInduceHom g (pathObj x)).app (op ⟨g x⟩)).hom u = pathIn g x := by
    have h : (pathInduceAdjunction g).unit.app ((pathYoneda Y).obj (pathObj x)) ≫
        Functor.whiskerLeft (FundamentalGroupoid.map g).op (pathInduceHom g (pathObj x)) =
          pathYonedaRestrict g (pathObj x) := by
      change (pathInduceAdjunction g).homEquiv _ _ (pathInduceHom g (pathObj x)) = _
      exact Equiv.apply_symm_apply _ _
    have h' := congrArg (fun t : (pathYoneda Y).obj (pathObj x) ⟶ _ =>
      (t.app (op ⟨x⟩)).hom (𝟙 (pathObj x))) h
    refine h'.trans ?_
    change pathIn g x ≫ (pathProjectiveMap g).map (𝟙 (pathObj x)) = pathIn g x
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
  have he : ((yonedaElement E u).app (op ⟨g x⟩)).hom (𝟙 (pathObj (g x))) = u :=
    repComponent_yonedaElement_id E u
  refine ⟨ρ, key _ _ _ ?_, ?_⟩
  · change (ρ.app (op ⟨g x⟩)).hom (((pathInduceHom g (pathObj x)).app (op ⟨g x⟩)).hom u) = u
    rw [hu]
    change ((yonedaElement E u).app (op ⟨g x⟩)).hom (pathIn g x ≫ pathOut g x) = u
    rw [pathIn_out]
    exact he
  · have e : ρ ≫ pathInduceHom g (pathObj x) =
        (pathYoneda Y').map (pathOut g x) ≫
          (yonedaElement E u ≫ pathInduceHom g (pathObj x)) := Category.assoc _ _ _
    have f : yonedaElement E u ≫ pathInduceHom g (pathObj x) =
        (pathYoneda Y').map (pathIn g x) := by
      refine repComponent_ext_id ?_
      change ((pathInduceHom g (pathObj x)).app (op ⟨g x⟩)).hom
        (((yonedaElement E u).app (op ⟨g x⟩)).hom (𝟙 (pathObj (g x)))) =
          𝟙 (pathObj (g x)) ≫ pathIn g x
      rw [he, hu, Category.id_comp]
    rw [e, f, ← CategoryTheory.Functor.map_comp, pathOut_in, CategoryTheory.Functor.map_id]

theorem isIso_pathInduceHom (P : Karoubi (PathMatrix Y)) : IsIso (pathInduceHom g P) := by
  obtain ⟨J, _, x, i, r, h⟩ := exists_pathObj_decomposition P
  have _ : ∀ j, IsIso (pathInduceHom g (pathObj (x j))) := fun j =>
    isIso_pathInduceHom_pathObj g (x j)
  let ψ : (pathYoneda Y').obj ((pathProjectiveMap g).obj P) ⟶
      (pathInduce g).obj ((pathYoneda Y).obj P) :=
    ∑ j, (pathYoneda Y').map ((pathProjectiveMap g).map (r j)) ≫
      inv (pathInduceHom g (pathObj (x j))) ≫ (pathInduce g).map ((pathYoneda Y).map (i j))
  refine ⟨ψ, ?_, ?_⟩
  · have e : ∀ j, pathInduceHom g P ≫ (pathYoneda Y').map ((pathProjectiveMap g).map (r j)) ≫
          inv (pathInduceHom g (pathObj (x j))) ≫
          (pathInduce g).map ((pathYoneda Y).map (i j)) =
        (pathInduce g).map ((pathYoneda Y).map (r j ≫ i j)) := fun j => by
      rw [← reassoc_of% (pathInduceHom_natural g (r j)), IsIso.hom_inv_id_assoc,
        ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    simp only [ψ, Preadditive.comp_sum, e]
    rw [← Functor.map_sum, ← Functor.map_sum, h, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
  · have e : ∀ j, ((pathYoneda Y').map ((pathProjectiveMap g).map (r j)) ≫
          inv (pathInduceHom g (pathObj (x j))) ≫
          (pathInduce g).map ((pathYoneda Y).map (i j))) ≫ pathInduceHom g P =
        (pathYoneda Y').map ((pathProjectiveMap g).map (r j ≫ i j)) := fun j => by
      rw [Category.assoc, Category.assoc, pathInduceHom_natural, IsIso.inv_hom_id_assoc,
        ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    simp only [ψ, Preadditive.sum_comp, e]
    rw [← Functor.map_sum, ← Functor.map_sum, h, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]

section Cover

variable {Z : Type} [TopologicalSpace Z] (f : C(Z, Y))
  (K : ChainComplex (Karoubi (PathMatrix Y)) ℤ)
  (v : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
    pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X p)
  (hv : ∀ (p : ℕ) (σ : C(Simplex (p+1), Z)), v (p+1) σ ≫ K.d (p+1 : ℕ) p =
      ∑ i : Fin (p+2), (-1 : ℤ)^i.val •
        (pathHom (singularEdge f σ (FunctionSimplex.stdSimplex.vertex 0)
          (facet i (FunctionSimplex.stdSimplex.vertex 0))) ≫ v p (σ.comp (facet i))))

instance naturalChainEmbedding_isRelIff : naturalChainEmbedding.IsRelIff where
  rel' i j h := by
    rw [naturalChainEmbedding_apply, naturalChainEmbedding_apply] at h
    change (j : ℤ) + 1 = i at h
    change j + 1 = i
    omega

include hv in
theorem exists_coverChainMap_homotopyEquiv (hK : ∀ j : ℤ, j < 0 → IsZero (K.X j))
    (model : IsCoverModel f K v) :
    ∃ e : HomotopyEquiv (coverChains f) (naturalModule K), e.hom = coverChainMap f K v hv := by
  obtain ⟨E, hE⟩ := exists_coverModel_homotopyEquiv f K v hv hK model
  have _ := isIso_naturalModuleExtend K hK
  obtain ⟨ψ, hψ⟩ := (naturalChainEmbedding.extendFunctor (PathModule Y)).map_surjective
    (naturalModuleExtend K hK ≫ E.inv)
  change extendMap ψ naturalChainEmbedding = naturalModuleExtend K hK ≫ E.inv at hψ
  have h₁ : extendMap (coverChainMap f K v hv ≫ ψ) naturalChainEmbedding = E.hom ≫ E.inv := by
    rw [extendMap_comp, hψ, hE, Category.assoc]
  have h₂ : extendMap (ψ ≫ coverChainMap f K v hv) naturalChainEmbedding =
      naturalModuleExtend K hK ≫ (E.inv ≫ E.hom) ≫ inv (naturalModuleExtend K hK) := by
    rw [extendMap_comp, hψ, hE]
    simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have H₁ : Homotopy (extendMap (coverChainMap f K v hv ≫ ψ) naturalChainEmbedding)
      (extendMap (𝟙 (coverChains f)) naturalChainEmbedding) := by
    rw [h₁, extendMap_id]
    exact E.homotopyHomInvId
  have H₂ : Homotopy (extendMap (ψ ≫ coverChainMap f K v hv) naturalChainEmbedding)
      (extendMap (𝟙 (naturalModule K)) naturalChainEmbedding) := by
    rw [h₂, extendMap_id]
    have t := (E.homotopyInvHomId.compLeft (naturalModuleExtend K hK)).compRight
      (inv (naturalModuleExtend K hK))
    rwa [Category.comp_id, IsIso.hom_inv_id, Category.assoc] at t
  exact ⟨{ hom := coverChainMap f K v hv
           inv := ψ
           homotopyHomInvId := Homotopy.ofExtend H₁
           homotopyInvHomId := Homotopy.ofExtend H₂ }, rfl⟩

variable (f' : C(Z, Y')) (hf : f' = g.comp f)

def coverInduceComponent (p : ℕ) (σ : C(Simplex p, Z)) :
    coverComponent f' σ ⟶ (pathInduce g).obj (coverComponent f σ) :=
  have := isIso_pathInduceHom g (pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))))
  (pathYoneda Y').map (eqToHom (by rw [hf]; rfl) ≫
    pathIn g (f (σ (FunctionSimplex.stdSimplex.vertex 0)))) ≫
    inv (pathInduceHom g (pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0)))))

theorem pathInduce_preservesColimits : PreservesColimitsOfSize.{0, 0} (pathInduce g) :=
  (pathInduceAdjunction g).leftAdjoint_preservesColimits

def coverInduceHom (p : ℕ) : coverObj f' p ⟶ (pathInduce g).obj (coverObj f p) :=
  Sigma.desc fun σ => coverInduceComponent g f f' hf p σ ≫
    (pathInduce g).map (coverInclusion f σ)

theorem isIso_coverInduceHom (p : ℕ) : IsIso (coverInduceHom g f f' hf p) := by
  have := pathInduce_preservesColimits g
  have hc : ∀ σ : C(Simplex p, Z), IsIso (coverInduceComponent g f f' hf p σ) := fun σ => by
    have := isIso_pathInduceHom g (pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))))
    have h : IsIso (eqToHom (show pathObj (f' (σ (FunctionSimplex.stdSimplex.vertex 0))) =
        pathObj (g (f (σ (FunctionSimplex.stdSimplex.vertex 0)))) by rw [hf]; rfl) ≫
          pathIn g (f (σ (FunctionSimplex.stdSimplex.vertex 0)))) := by
      have : IsIso (pathIn g (f (σ (FunctionSimplex.stdSimplex.vertex 0)))) :=
        ⟨pathOut g _, pathIn_out g _, pathOut_in g _⟩
      infer_instance
    unfold coverInduceComponent
    infer_instance
  have e : coverInduceHom g f f' hf p =
      Limits.Sigma.map (fun σ => coverInduceComponent g f f' hf p σ) ≫
        (PreservesCoproduct.iso (pathInduce g) (fun σ => coverComponent f σ)).inv := by
    refine Sigma.hom_ext _ _ fun σ => ?_
    refine (Sigma.ι_comp_desc _ _).trans (Eq.symm ?_)
    rw [Limits.Sigma.ι_map_assoc]
    refine congrArg (coverInduceComponent g f f' hf p σ ≫ ·) ?_
    rw [PreservesCoproduct.inv_hom]
    exact ι_comp_sigmaComparison _ _ _
  rw [e]
  infer_instance

theorem coverInduceHom_natural {p r : ℕ} (θ : Fin (p+1) → Fin (r+1)) :
    coverMap f' θ ≫ coverInduceHom g f f' hf p =
      coverInduceHom g f f' hf r ≫ (pathInduce g).map (coverMap f θ) := by
  subst hf
  refine Sigma.hom_ext _ _ fun σ => ?_
  have h₁ : ∀ (q : ℕ) (τ : C(Simplex q, Z)),
      coverInclusion (g.comp f) τ ≫ coverInduceHom g f (g.comp f) rfl q =
        coverInduceComponent g f (g.comp f) rfl q τ ≫
          (pathInduce g).map (coverInclusion f τ) := fun q τ => Sigma.ι_comp_desc _ _
  rw [reassoc_of% (coverInclusion_map (g.comp f) θ σ), h₁, reassoc_of% (h₁ r σ),
    ← CategoryTheory.Functor.map_comp, coverInclusion_map, CategoryTheory.Functor.map_comp,
    ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ (pathInduce g).map (coverInclusion f (σ.comp (simplexMap θ)))) ?_
  unfold coverInduceComponent
  have := isIso_pathInduceHom g (pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))))
  have := isIso_pathInduceHom g (pathObj (f (σ (simplexMap θ
    (FunctionSimplex.stdSimplex.vertex 0)))))
  have := isIso_pathInduceHom g (pathObj (f ((σ.comp (simplexMap θ))
    (FunctionSimplex.stdSimplex.vertex 0))))
  have n : (pathInduce g).map ((pathYoneda Y).map (coverEdge f σ θ)) ≫
      pathInduceHom g (pathObj (f ((σ.comp (simplexMap θ))
        (FunctionSimplex.stdSimplex.vertex 0)))) =
      pathInduceHom g (pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0)))) ≫
        (pathYoneda Y').map ((pathProjectiveMap g).map (coverEdge f σ θ)) :=
    pathInduceHom_natural g _
  have m : coverEdge (g.comp f) σ θ ≫ (pathIn g _) =
      pathIn g (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ≫
        (pathProjectiveMap g).map (coverEdge f σ θ) :=
    (pathIn_natural g (singularEdge f σ (FunctionSimplex.stdSimplex.vertex 0)
      (simplexMap θ (FunctionSimplex.stdSimplex.vertex 0)))).symm
  simp only [eqToHom_refl, Category.id_comp]
  have e : inv (pathInduceHom g (pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))))) ≫
        (pathInduce g).map ((pathYoneda Y).map (coverEdge f σ θ)) =
      (pathYoneda Y').map ((pathProjectiveMap g).map (coverEdge f σ θ)) ≫
        inv (pathInduceHom g (pathObj (f ((σ.comp (simplexMap θ))
          (FunctionSimplex.stdSimplex.vertex 0))))) := by
    rw [IsIso.eq_comp_inv, Category.assoc, n, IsIso.inv_hom_id_assoc]
  refine Eq.trans ?_ ((congrArg (CategoryStruct.comp _) e.symm).trans (Category.assoc _ _ _).symm)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans
    (congrArg (· ≫ inv (pathInduceHom g (pathObj (f ((σ.comp (simplexMap θ))
      (FunctionSimplex.stdSimplex.vertex 0)))))) ?_) (Category.assoc _ _ _))
  exact ((pathYoneda Y').map_comp _ _).symm.trans
    ((congrArg (pathYoneda Y').map m).trans ((pathYoneda Y').map_comp _ _))

include hv in
theorem pushedVertex_boundary (p : ℕ) (σ : C(Simplex (p+1), Z)) :
    (pathIn g (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ≫
        (pathProjectiveMap g).map (v (p+1) σ)) ≫
      (((pathProjectiveMap g).mapHomologicalComplex (ComplexShape.down ℤ)).obj K).d (p+1 : ℕ) p =
      ∑ i : Fin (p+2), (-1 : ℤ)^i.val •
        (pathHom (singularEdge (g.comp f) σ (FunctionSimplex.stdSimplex.vertex 0)
          (facet i (FunctionSimplex.stdSimplex.vertex 0))) ≫
            (pathIn g (f (σ (facet i (FunctionSimplex.stdSimplex.vertex 0)))) ≫
              (pathProjectiveMap g).map (v p (σ.comp (facet i))))) := by
  change (pathIn g _ ≫ (pathProjectiveMap g).map (v (p+1) σ)) ≫
    (pathProjectiveMap g).map (K.d (p+1 : ℕ) p) = _
  rw [Category.assoc, ← Functor.map_comp, hv, Functor.map_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Functor.map_zsmul, Preadditive.comp_zsmul, Functor.map_comp]
  refine congrArg (fun t => (-1 : ℤ)^i.val • t) ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (fun t => CategoryStruct.comp t
      ((pathProjectiveMap g).map (v p (σ.comp (facet i)))))
    (pathIn_natural g (singularEdge f σ (FunctionSimplex.stdSimplex.vertex 0)
      (facet i (FunctionSimplex.stdSimplex.vertex 0))))).trans ((Category.assoc _ _ _).trans ?_))
  rfl

include hf in
theorem isCoverModel_map (hv : ∀ (p : ℕ) (σ : C(Simplex (p+1), Z)), v (p+1) σ ≫ K.d (p+1 : ℕ) p =
      ∑ i : Fin (p+2), (-1 : ℤ)^i.val •
        (pathHom (singularEdge f σ (FunctionSimplex.stdSimplex.vertex 0)
          (facet i (FunctionSimplex.stdSimplex.vertex 0))) ≫ v p (σ.comp (facet i))))
    (hK : ∀ j : ℤ, j < 0 → IsZero (K.X j)) (model : IsCoverModel f K v)
    (L : ChainComplex (Karoubi (PathMatrix Y')) ℤ)
    (hL : L = ((pathProjectiveMap g).mapHomologicalComplex (ComplexShape.down ℤ)).obj K)
    (v' : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
      pathObj (f' (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ L.X p)
    (hv' : ∀ p σ, v' p σ = eqToHom (by rw [hf]; rfl) ≫
      pathIn g (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ≫
      (pathProjectiveMap g).map (v p σ) ≫ eqToHom (by rw [hL]; rfl)) :
    IsCoverModel f' L v' := by
  subst hL
  subst hf
  have hv'' : ∀ p σ, v' p σ = pathIn g (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ≫
      (pathProjectiveMap g).map (v p σ) := fun p σ => by
    rw [hv' p σ]
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  obtain ⟨e, he⟩ := exists_coverChainMap_homotopyEquiv f K v hv hK model
  let K' := ((pathProjectiveMap g).mapHomologicalComplex (ComplexShape.down ℤ)).obj K
  have iα : ∀ p, IsIso (coverInduceHom g f (g.comp f) rfl p) := fun p =>
    isIso_coverInduceHom g f _ rfl p
  have iβ : ∀ P : Karoubi (PathMatrix Y), IsIso (pathInduceHom g P) := isIso_pathInduceHom g
  let J := (pathInduce g).mapHomologicalComplex (ComplexShape.down ℕ)
  let α : coverChains (g.comp f) ⟶ J.obj (coverChains f) :=
    { f := fun p => coverInduceHom g f (g.comp f) rfl p
      comm' := fun i j hij => by
        obtain rfl : j+1 = i := hij
        have hd : ∀ {W : Type} [TopologicalSpace W] (h : C(Z, W)),
            (coverChains h).d (j+1) j =
              ∑ i : Fin (j+2), (-1 : ℤ)^i.val • coverMap h i.succAbove := fun h =>
          coverChains_d h j
        change coverInduceHom g f (g.comp f) rfl (j+1) ≫
            (pathInduce g).map ((coverChains f).d (j+1) j) =
          (coverChains (g.comp f)).d (j+1) j ≫ coverInduceHom g f (g.comp f) rfl j
        rw [hd, hd]
        erw [Functor.map_sum, Preadditive.comp_sum, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        erw [Functor.map_zsmul, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
          coverInduceHom_natural]
        rfl }
  let β : J.obj (naturalModule K) ⟶ naturalModule K' :=
    { f := fun p => pathInduceHom g (K.X p)
      comm' := fun i j hij => by
        obtain rfl : j+1 = i := hij
        have hd : ∀ {W : Type} [TopologicalSpace W]
            (M : ChainComplex (Karoubi (PathMatrix W)) ℤ),
            (naturalModule M).d (j+1) j = (pathYoneda W).map (M.d ((j+1 : ℕ) : ℤ) j) :=
          fun M => ChainComplex.of_d (fun n : ℕ => (pathYoneda _).obj (M.X n))
            (fun n : ℕ => (pathYoneda _).map (M.d ((n+1 : ℕ) : ℤ) n)) j
        change pathInduceHom g (K.X (j+1 : ℕ)) ≫ (naturalModule K').d (j+1) j =
          (pathInduce g).map ((naturalModule K).d (j+1) j) ≫ pathInduceHom g (K.X j)
        rw [hd, hd]
        exact (pathInduceHom_natural g _).symm }
  have hα : IsIso α := by
    have : ∀ p, IsIso (α.f p) := iα
    exact HomologicalComplex.Hom.isIso_of_components α
  have hβ : IsIso β := by
    have : ∀ p, IsIso (β.f p) := fun p => iβ _
    exact HomologicalComplex.Hom.isIso_of_components β
  have hw : ∀ (p : ℕ) (σ : C(Simplex (p+1), Z)), v' (p+1) σ ≫ K'.d (p+1 : ℕ) p =
      ∑ i : Fin (p+2), (-1 : ℤ)^i.val •
        (pathHom (singularEdge (g.comp f) σ (FunctionSimplex.stdSimplex.vertex 0)
          (facet i (FunctionSimplex.stdSimplex.vertex 0))) ≫ v' p (σ.comp (facet i))) := by
    intro p σ
    rw [hv'']
    refine (pushedVertex_boundary g f K v hv p σ).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [hv'']
    rfl
  have hfac : coverChainMap (g.comp f) K' v' hw = α ≫ J.map (coverChainMap f K v hv) ≫ β := by
    refine HomologicalComplex.hom_ext _ _ fun p => Sigma.hom_ext _ _ fun σ => ?_
    have h₁ : coverInclusion (g.comp f) σ ≫ (coverChainMap (g.comp f) K' v' hw).f p =
        (pathYoneda Y').map (v' p σ) := Sigma.ι_comp_desc _ _
    have h₂ : coverInclusion (g.comp f) σ ≫ coverInduceHom g f (g.comp f) rfl p =
        coverInduceComponent g f (g.comp f) rfl p σ ≫
          (pathInduce g).map (coverInclusion f σ) := Sigma.ι_comp_desc _ _
    have h₃ : coverInclusion f σ ≫ (coverChainMap f K v hv).f p = (pathYoneda Y).map (v p σ) :=
      Sigma.ι_comp_desc _ _
    change coverInclusion (g.comp f) σ ≫ (coverChainMap (g.comp f) K' v' hw).f p =
      coverInclusion (g.comp f) σ ≫ coverInduceHom g f (g.comp f) rfl p ≫
        (pathInduce g).map ((coverChainMap f K v hv).f p) ≫ pathInduceHom g (K.X p)
    refine h₁.trans (Eq.symm ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun t => CategoryStruct.comp t ((pathInduce g).map ((coverChainMap f K v hv).f p) ≫
        pathInduceHom g (K.X p))) h₂).trans ((Category.assoc _ _ _).trans ?_))))
    have h₄ : (pathInduce g).map (coverInclusion f σ) ≫
        (pathInduce g).map ((coverChainMap f K v hv).f p) ≫ pathInduceHom g (K.X p) =
          pathInduceHom g (pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0)))) ≫
            (pathYoneda Y').map ((pathProjectiveMap g).map (v p σ)) :=
      (Category.assoc _ _ _).symm.trans ((congrArg (fun t => CategoryStruct.comp t
        (pathInduceHom g (K.X p))) (((pathInduce g).map_comp _ _).symm.trans
          (congrArg (pathInduce g).map h₃))).trans (pathInduceHom_natural g (v p σ)))
    refine (congrArg (CategoryStruct.comp _) h₄).trans ?_
    unfold coverInduceComponent
    have := isIso_pathInduceHom g (pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))))
    simp only [eqToHom_refl, Category.id_comp, Category.assoc, IsIso.inv_hom_id_assoc]
    exact ((pathYoneda Y').map_comp _ _).symm.trans (congrArg (pathYoneda Y').map (hv'' p σ).symm)
  have q : QuasiIso (coverChainMap (g.comp f) K' v' hw) := by
    rw [hfac]
    have : QuasiIso (J.map (coverChainMap f K v hv)) := by
      rw [← he]
      exact ((pathInduce g).mapHomotopyEquiv e).quasiIso_hom
    infer_instance
  have hK' : IsZero (K'.X (-1)) := (pathProjectiveMap g).map_isZero (hK (-1) (by omega))
  have model' := isCoverModel_chainMapVertex (g.comp f) K' (coverChainMap (g.comp f) K' v' hw) hK'
  have hvv : chainMapVertex (g.comp f) K' (coverChainMap (g.comp f) K' v' hw) = v' := by
    funext p σ
    refine (pathYoneda Y').map_injective ?_
    rw [map_chainMapVertex]
    exact Sigma.ι_comp_desc _ _
  rwa [hvv] at model'

end Cover

end Novikov
