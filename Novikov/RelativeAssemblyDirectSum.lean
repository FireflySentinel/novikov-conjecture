module

public import Novikov.RelativeAssemblyConstant
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct

@[expose] public section

noncomputable section

open CategoryTheory Opposite AlgebraicTopology HomologicalComplex
open scoped Classical Simplicial TensorProduct DirectSum

namespace Novikov

universe u v

section DirectSumChains

variable {I : Type u}

abbrev sumModules (X : I → ModuleCat.{v} ℚ) : ModuleCat.{max u v} ℚ :=
  ModuleCat.of ℚ (⨁ i, X i)

def sumModuleMap {X Y : I → ModuleCat.{v} ℚ} (f : ∀ i, X i ⟶ Y i) :
    sumModules X ⟶ sumModules Y :=
  ModuleCat.ofHom (DirectSum.lmap fun i => (f i).hom)

@[simp] theorem sumModuleMap_component {X Y : I → ModuleCat.{v} ℚ} (f : ∀ i, X i ⟶ Y i)
    (a : sumModules X) (i : I) :
    (sumModuleMap f a) i = f i (a i) := rfl

@[simp] theorem sumModuleMap_id (X : I → ModuleCat.{v} ℚ) :
    sumModuleMap (fun i => 𝟙 (X i)) = 𝟙 _ := by
  apply ModuleCat.hom_ext
  exact DirectSum.lmap_id

@[simp] theorem sumModuleMap_zero (X Y : I → ModuleCat.{v} ℚ) :
    sumModuleMap (fun i => (0 : X i ⟶ Y i)) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  ext i
  simp [sumModuleMap]

@[simp] theorem sumModuleMap_comp {X Y Z : I → ModuleCat.{v} ℚ}
    (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i) :
    sumModuleMap (fun i => f i ≫ g i) = sumModuleMap f ≫ sumModuleMap g := by
  apply ModuleCat.hom_ext
  exact DirectSum.lmap_comp _ _

@[simp] theorem sumModuleMap_add {X Y : I → ModuleCat.{v} ℚ}
    (f g : ∀ i, X i ⟶ Y i) :
    sumModuleMap (fun i => f i + g i) = sumModuleMap f + sumModuleMap g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  ext i
  rfl

@[reducible] def sumChainComplex (C : I → ChainComplex (ModuleCat.{v} ℚ) ℕ) :
    ChainComplex (ModuleCat.{max u v} ℚ) ℕ where
  X n := sumModules (fun i => (C i).X n)
  d n m := sumModuleMap fun i => (C i).d n m
  shape n m h := by
    rw [show (fun i => (C i).d n m) = (fun _ => 0) from funext fun i => (C i).shape n m h]
    exact sumModuleMap_zero _ _
  d_comp_d' n m k _ _ := by
    rw [←sumModuleMap_comp]
    rw [show (fun i => (C i).d n m ≫ (C i).d m k) = (fun _ => 0) from funext fun i => (C i).d_comp_d n m k]
    exact sumModuleMap_zero _ _

def sumChainMap {C D : I → ChainComplex (ModuleCat.{v} ℚ) ℕ} (f : ∀ i, C i ⟶ D i) :
    sumChainComplex C ⟶ sumChainComplex D where
  f n := sumModuleMap fun i => (f i).f n
  comm' n m _ := by
    change sumModuleMap _ ≫ sumModuleMap _ = sumModuleMap _ ≫ sumModuleMap _
    rw [←sumModuleMap_comp,←sumModuleMap_comp]
    congr 1
    funext i
    exact (f i).comm n m

@[simp] theorem sumChainMap_id (C : I → ChainComplex (ModuleCat.{v} ℚ) ℕ) :
    sumChainMap (fun i => 𝟙 (C i)) = 𝟙 _ := by
  ext1 n
  exact sumModuleMap_id _

@[simp] theorem sumChainMap_comp {C D E : I → ChainComplex (ModuleCat.{v} ℚ) ℕ}
    (f : ∀ i, C i ⟶ D i) (g : ∀ i, D i ⟶ E i) :
    sumChainMap (fun i => f i ≫ g i) = sumChainMap f ≫ sumChainMap g := by
  ext1 n
  exact sumModuleMap_comp _ _

def sumChainHomotopy {C D : I → ChainComplex (ModuleCat.{v} ℚ) ℕ}
    {f g : ∀ i, C i ⟶ D i} (h : ∀ i, Homotopy (f i) (g i)) :
    Homotopy (sumChainMap f) (sumChainMap g) where
  hom n m := sumModuleMap fun i => (h i).hom n m
  zero n m hn := by
    rw [show (fun i => (h i).hom n m) = (fun _ => 0) from funext fun i => (h i).zero n m hn]
    exact sumModuleMap_zero _ _
  comm n := by
    change sumModuleMap (fun i => (f i).f n) =
      sumModuleMap _ ≫ sumModuleMap _ + sumModuleMap _ ≫ sumModuleMap _ +
      sumModuleMap (fun i => (g i).f n)
    rw [←sumModuleMap_comp,←sumModuleMap_comp,←sumModuleMap_add,←sumModuleMap_add]
    congr 1
    funext i
    exact (h i).comm n

def sumChainHomotopyEquiv {C D : I → ChainComplex (ModuleCat.{v} ℚ) ℕ}
    (e : ∀ i, HomotopyEquiv (C i) (D i)) : HomotopyEquiv (sumChainComplex C) (sumChainComplex D) where
  hom := sumChainMap fun i => (e i).hom
  inv := sumChainMap fun i => (e i).inv
  homotopyHomInvId := by
    rw [←sumChainMap_comp,←sumChainMap_id]
    exact sumChainHomotopy fun i => (e i).homotopyHomInvId
  homotopyInvHomId := by
    rw [←sumChainMap_comp,←sumChainMap_id]
    exact sumChainHomotopy fun i => (e i).homotopyInvHomId

end DirectSumChains

section DirectSumSimplicial

variable {I : Type u} (X : I → SimplicialObject (ModuleCat.{u} ℚ))

@[reducible] def sumSimplicialModule : SimplicialObject (ModuleCat.{u} ℚ) where
  obj Δ := sumModules (fun i => (X i).obj Δ)
  map f := sumModuleMap fun i => (X i).map f
  map_id Δ := by
    rw [show (fun i => (X i).map (𝟙 Δ)) = (fun i => 𝟙 ((X i).obj Δ)) from
      funext fun i => (X i).map_id _]
    exact sumModuleMap_id _
  map_comp f g := by
    rw [show (fun i => (X i).map (f ≫ g)) = (fun i => (X i).map f ≫ (X i).map g) from
      funext fun i => (X i).map_comp _ _]
    exact sumModuleMap_comp _ _

theorem sumModuleMap_sum {J : Type*} {A B : I → ModuleCat.{u} ℚ}
    (s : Finset J) (f : J → ∀ i, A i ⟶ B i) :
    sumModuleMap (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, sumModuleMap (f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => simp only [Finset.sum_insert hj,sumModuleMap_add,ih]

@[simp] theorem sumModuleMap_zsmul {A B : I → ModuleCat.{u} ℚ}
    (n : ℤ) (f : ∀ i, A i ⟶ B i) :
    sumModuleMap (fun i => n • f i) = n • sumModuleMap f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  ext i
  rfl

set_option backward.isDefEq.respectTransparency false in
def sumSimplicialChainIso :
    sumChainComplex (fun i => (alternatingFaceMapComplex _).obj (X i)) ≅
      (alternatingFaceMapComplex _).obj (sumSimplicialModule X) :=
  Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro n m hn
    have hm : m+1 = n := hn
    subst n
    change 𝟙 (sumModules fun i => (X i).obj (op ⦋m+1⦌)) ≫
      ((alternatingFaceMapComplex _).obj (sumSimplicialModule X)).d (m+1) m =
      sumModuleMap (fun i => ((alternatingFaceMapComplex _).obj (X i)).d (m+1) m) ≫
        𝟙 (sumModules fun i => (X i).obj (op ⦋m⦌))
    rw [Category.id_comp]
    change _ = sumModuleMap (fun i => ((alternatingFaceMapComplex _).obj (X i)).d (m+1) m) ≫
      𝟙 (sumModules fun i => ((alternatingFaceMapComplex _).obj (X i)).X m)
    rw [Category.comp_id]
    simp only [alternatingFaceMapComplex_obj_d,AlternatingFaceMapComplex.objD]
    rw [sumModuleMap_sum]
    simp only [sumModuleMap_zsmul]
    rfl)

variable {X} {Y : I → SimplicialObject (ModuleCat.{u} ℚ)} (f : ∀ i, X i ⟶ Y i)

def sumSimplicialMap : sumSimplicialModule X ⟶ sumSimplicialModule Y where
  app Δ := sumModuleMap fun i => (f i).app Δ
  naturality Δ Γ k := by
    change sumModuleMap _ ≫ sumModuleMap _ = sumModuleMap _ ≫ sumModuleMap _
    rw [←sumModuleMap_comp,←sumModuleMap_comp]
    congr 1
    funext i
    exact (f i).naturality k

set_option backward.isDefEq.respectTransparency false in
theorem sumSimplicialChainIso_natural :
    sumChainMap (fun i => (alternatingFaceMapComplex _).map (f i)) ≫ (sumSimplicialChainIso Y).hom =
      (sumSimplicialChainIso X).hom ≫ (alternatingFaceMapComplex _).map (sumSimplicialMap f) := by
  ext1 n
  change sumModuleMap (fun i => (f i).app (op ⦋n⦌)) ≫ 𝟙 _ =
    𝟙 _ ≫ sumModuleMap (fun i => (f i).app (op ⦋n⦌))
  simp

end DirectSumSimplicial

section SwapDirectSum

variable {I J : Type u} (A : I → J → Type u)
    [∀ i j, AddCommGroup (A i j)] [∀ i j, Module ℚ (A i j)]

def swapDirectSumMap : (⨁ i, ⨁ j, A i j) →ₗ[ℚ] ⨁ j, ⨁ i, A i j :=
  DirectSum.toModule ℚ _ _ fun i =>
    DirectSum.toModule ℚ _ _ fun j =>
      (DirectSum.lof ℚ J (fun j => ⨁ i, A i j) j).comp
        (DirectSum.lof ℚ I (fun i => A i j) i)

@[simp] theorem swapDirectSumMap_lof (i : I) (j : J) (x : A i j) :
    swapDirectSumMap A (DirectSum.lof ℚ I (fun i => ⨁ j, A i j) i
      (DirectSum.lof ℚ J (A i) j x)) =
      DirectSum.lof ℚ J (fun j => ⨁ i, A i j) j
        (DirectSum.lof ℚ I (fun i => A i j) i x) := by
  rw [swapDirectSumMap,DirectSum.toModule_lof,DirectSum.toModule_lof]
  rfl

def swapDirectSumEquiv : (⨁ i, ⨁ j, A i j) ≃ₗ[ℚ] ⨁ j, ⨁ i, A i j :=
  LinearEquiv.ofLinearMap (swapDirectSumMap A) (swapDirectSumMap fun j i => A i j)
    (by
      apply DirectSum.linearMap_ext
      intro j
      apply DirectSum.linearMap_ext
      intro i
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply,swapDirectSumMap_lof,LinearMap.id_apply])
    (by
      apply DirectSum.linearMap_ext
      intro i
      apply DirectSum.linearMap_ext
      intro j
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply,swapDirectSumMap_lof,LinearMap.id_apply])

end SwapDirectSum

section SumCoefficient

variable {I C : Type u} [Category.{u} C] (A : I → C ⥤ ModuleCat.{u} ℚ)

@[reducible] def sumCoefficientFunctor : C ⥤ ModuleCat.{u} ℚ where
  obj c := sumModules (fun i => (A i).obj c)
  map f := sumModuleMap fun i => (A i).map f
  map_id c := by
    rw [show (fun i => (A i).map (𝟙 c)) = (fun i => 𝟙 ((A i).obj c)) from
      funext fun i => (A i).map_id _]
    exact sumModuleMap_id _
  map_comp f g := by
    rw [show (fun i => (A i).map (f ≫ g)) = (fun i => (A i).map f ≫ (A i).map g) from
      funext fun i => (A i).map_comp _ _]
    exact sumModuleMap_comp _ _

def sumCoefficientBarLinearIso (Δ : SimplexCategoryᵒᵖ) :
    (⨁ i, ModuleBarSpace.{u,u} (A i) Δ) ≃ₗ[ℚ]
      ModuleBarSpace.{u,u} (sumCoefficientFunctor A) Δ :=
  swapDirectSumEquiv (fun i x => ModuleBarSummand.{u,u} (A i) Δ x)

set_option backward.isDefEq.respectTransparency false in
theorem sumCoefficientBarLinearIso_natural {Δ Γ : SimplexCategoryᵒᵖ} (f : Δ ⟶ Γ) :
    (sumSimplicialModule (fun i => simplicialModuleBar.{u,u} (A i))).map f ≫
      ModuleCat.ofHom (sumCoefficientBarLinearIso A Γ).toLinearMap =
    ModuleCat.ofHom (sumCoefficientBarLinearIso A Δ).toLinearMap ≫
      (simplicialModuleBar.{u,u} (sumCoefficientFunctor A)).map f := by
  apply ModuleCat.hom_ext
  apply DirectSum.linearMap_ext
  intro i
  apply DirectSum.linearMap_ext
  intro x
  apply LinearMap.ext
  intro y
  change swapDirectSumMap (fun i x => ModuleBarSummand.{u,u} (A i) Γ x)
      (DirectSum.lmap (fun i => moduleBarMap.{u,u} (A i) f)
        (DirectSum.lof ℚ _ _ i (DirectSum.lof ℚ _ _ x y))) =
    moduleBarMap.{u,u} (sumCoefficientFunctor A) f
      (swapDirectSumMap (fun i x => ModuleBarSummand.{u,u} (A i) Δ x)
        (DirectSum.lof ℚ _ _ i (DirectSum.lof ℚ _ _ x y)))
  rw [DirectSum.lmap_lof,moduleBarMap_lof,swapDirectSumMap_lof,
    swapDirectSumMap_lof,moduleBarMap_lof]
  let z := x.whiskerLeft (SimplexCategory.toCat.map f.unop).toFunctor
  change _ = DirectSum.lof ℚ (ModuleBarIndex (C:=C) Γ)
    (ModuleBarSummand.{u,u} (sumCoefficientFunctor A) Γ) z
    (DirectSum.lmap (fun i => ((A i).map (x.map (barFirstArrow f))).hom)
      (DirectSum.lof ℚ I (fun i => ModuleBarSummand.{u,u} (A i) Δ x) i y))
  rw [DirectSum.lmap_lof]
  rfl

def sumCoefficientBarIso :
    sumSimplicialModule (fun i => simplicialModuleBar.{u,u} (A i)) ≅
      simplicialModuleBar.{u,u} (sumCoefficientFunctor A) :=
  NatIso.ofComponents (fun Δ => (sumCoefficientBarLinearIso A Δ).toModuleIso)
    (sumCoefficientBarLinearIso_natural A)

def sumCoefficientChainIso :
    sumChainComplex (fun i => moduleBarComplex.{u,u} (A i)) ≅
      moduleBarComplex.{u,u} (sumCoefficientFunctor A) :=
  sumSimplicialChainIso _ ≪≫ (alternatingFaceMapComplex _).mapIso (sumCoefficientBarIso A)

end SumCoefficient

section SumCoefficientTransform

variable {I C D : Type u} [Category.{u} C] [Category.{u} D]
    (A : I → C ⥤ ModuleCat.{u} ℚ) (B : I → D ⥤ ModuleCat.{u} ℚ)
    (J : C ⥤ D) (η : ∀ i, A i ⟶ J ⋙ B i)

def sumCoefficientTransform : sumCoefficientFunctor A ⟶ J ⋙ sumCoefficientFunctor B where
  app c := sumModuleMap fun i => (η i).app c
  naturality c d f := by
    change sumModuleMap _ ≫ sumModuleMap _ = sumModuleMap _ ≫ sumModuleMap _
    rw [←sumModuleMap_comp,←sumModuleMap_comp]
    congr 1
    funext i
    exact (η i).naturality f

set_option backward.isDefEq.respectTransparency false in
theorem sumCoefficientBarIso_natural :
    sumSimplicialMap (fun i => moduleBarTransform.{u,u} (A i) (B i) J (η i)) ≫
      (sumCoefficientBarIso B).hom = (sumCoefficientBarIso A).hom ≫
      moduleBarTransform.{u,u} (sumCoefficientFunctor A) (sumCoefficientFunctor B) J
        (sumCoefficientTransform A B J η) := by
  ext1 Δ
  apply ModuleCat.hom_ext
  apply DirectSum.linearMap_ext
  intro i
  apply DirectSum.linearMap_ext
  intro x
  apply LinearMap.ext
  intro y
  change swapDirectSumMap (fun i x => ModuleBarSummand.{u,u} (B i) Δ x)
      (DirectSum.lmap (fun i => moduleBarTransformLinear.{u,u} (A i) (B i) J (η i) Δ)
        (DirectSum.lof ℚ _ _ i (DirectSum.lof ℚ _ _ x y))) =
    moduleBarTransformLinear.{u,u} (sumCoefficientFunctor A) (sumCoefficientFunctor B) J
      (sumCoefficientTransform A B J η) Δ
      (swapDirectSumMap (fun i x => ModuleBarSummand.{u,u} (A i) Δ x)
        (DirectSum.lof ℚ _ _ i (DirectSum.lof ℚ _ _ x y)))
  rw [DirectSum.lmap_lof,moduleBarTransformLinear_lof,swapDirectSumMap_lof,
    swapDirectSumMap_lof,moduleBarTransformLinear_lof]
  change _ = DirectSum.lof ℚ (ModuleBarIndex (C:=D) Δ)
    (ModuleBarSummand.{u,u} (sumCoefficientFunctor B) Δ) (x ⋙ J)
    (DirectSum.lmap (fun i => ((η i).app (x.obj 0)).hom)
      (DirectSum.lof ℚ I (fun i => ModuleBarSummand.{u,u} (A i) Δ x) i y))
  rw [DirectSum.lmap_lof]
  rfl

theorem sumCoefficientChainIso_natural :
    sumChainMap (fun i => (alternatingFaceMapComplex _).map
      (moduleBarTransform.{u,u} (A i) (B i) J (η i))) ≫ (sumCoefficientChainIso B).hom =
    (sumCoefficientChainIso A).hom ≫ (alternatingFaceMapComplex _).map
      (moduleBarTransform.{u,u} (sumCoefficientFunctor A) (sumCoefficientFunctor B) J
        (sumCoefficientTransform A B J η)) := by
  change sumChainMap (fun i => (alternatingFaceMapComplex _).map
    (moduleBarTransform.{u,u} (A i) (B i) J (η i))) ≫
    ((sumSimplicialChainIso (fun i => simplicialModuleBar.{u,u} (B i))).hom ≫
      (alternatingFaceMapComplex _).map (sumCoefficientBarIso B).hom) =
    ((sumSimplicialChainIso (fun i => simplicialModuleBar.{u,u} (A i))).hom ≫
      (alternatingFaceMapComplex _).map (sumCoefficientBarIso A).hom) ≫
      (alternatingFaceMapComplex _).map (moduleBarTransform.{u,u}
        (sumCoefficientFunctor A) (sumCoefficientFunctor B) J (sumCoefficientTransform A B J η))
  rw [←Category.assoc,sumSimplicialChainIso_natural,Category.assoc,←Functor.map_comp,
    sumCoefficientBarIso_natural,Functor.map_comp,←Category.assoc]

end SumCoefficientTransform

end Novikov
