module

public import Novikov.RelativeAssembly
public import Mathlib.LinearAlgebra.TensorProduct.Basis

@[expose] public section

noncomputable section

open CategoryTheory Opposite AlgebraicTopology HomologicalComplex
open scoped Classical Simplicial TensorProduct DirectSum

namespace Novikov

universe u v

section OrbitClassHomotopy

variable {C D : Type u} [Category.{u} C] [Category.{u} D] {G : Type u} [Group G]
    (F : C ⥤ Type u) [∀ c, MulAction G (F.obj c)] [EquivariantPointFunctor (G:=G) F]
    (F' : D ⥤ Type u) [∀ d, MulAction G (F'.obj d)] [EquivariantPointFunctor (G:=G) F']
    (J : C ⥤ D) (η : F ⟶ J ⋙ F')
    (hη : ∀ c (g : G) (x : F.obj c), η.app c (g • x)=g • η.app c x)

def orbitClassBarHomotopyEquiv
    (hf : ∀ c (x : F.obj c), Finite (MulAction.stabilizer G x))
    (hf' : ∀ d (x : F'.obj d), Finite (MulAction.stabilizer G x))
    (T : F.Elements) (hT : Limits.IsInitial T)
    (T' : F'.Elements) (hT' : Limits.IsInitial T') :
    HomotopyEquiv (moduleBarComplex.{u,u} (orbitClassModule (G:=G) F))
      (moduleBarComplex.{u,u} (orbitClassModule (G:=G) F')) :=
  (HomotopyEquiv.ofIso (elementsChainBarIso (G:=G) F).symm).trans
    ((elementsCoinvariantHomotopyEquiv F F' J η hη hf hf' T hT T' hT').trans
      (HomotopyEquiv.ofIso (elementsChainBarIso (G:=G) F')))

theorem orbitClassBarHomotopyEquiv_hom
    (hf : ∀ c (x : F.obj c), Finite (MulAction.stabilizer G x))
    (hf' : ∀ d (x : F'.obj d), Finite (MulAction.stabilizer G x))
    (T : F.Elements) (hT : Limits.IsInitial T)
    (T' : F'.Elements) (hT' : Limits.IsInitial T') :
    (orbitClassBarHomotopyEquiv F F' J η hη hf hf' T hT T' hT').hom =
      orbitClassBarMap F F' J η hη := by
  change (elementsChainBarIso (G:=G) F).inv ≫
    (elementsCoinvariantMap F F' J η hη ≫ (elementsChainBarIso (G:=G) F').hom) = _
  rw [orbitClassBarMap_compatible,←Category.assoc,Iso.inv_hom_id,Category.id_comp]

end OrbitClassHomotopy

section ConstantOrbitCoefficient

variable {G : Type u} [Group G] (P : ObjectProperty (Orbit G))

instance familyOrbitClass_unique (K : P.FullSubcategory) :
    Unique (actionOrbit (G:=G) (X:=(familyOrbitPoints P).obj K)) where
  default := ⟦((1:G) : G ⧸ K.obj.subgroup)⟧
  uniq q := by
    refine Quotient.inductionOn q ?_
    intro x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    exact Quotient.sound ⟨g,by
      change g • ((1:G) : G ⧸ K.obj.subgroup) = (g : G ⧸ K.obj.subgroup)
      rw [MulAction.Quotient.smul_coe,smul_eq_mul,mul_one]⟩

def familyOrbitClassIso :
    orbitClassModule (G:=G) (familyOrbitPoints P) ≅
      (Functor.const _).obj (ModuleCat.of ℚ (ULift.{u} ℚ)) :=
  NatIso.ofComponents (fun K =>
    ((Finsupp.uniqueLinearEquiv ℚ ℚ (default :
      actionOrbit (G:=G) (X:=(familyOrbitPoints P).obj K))).trans ULift.moduleEquiv.symm).toModuleIso)
    (fun {K L} f => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply ULift.ext
      let z : actionOrbit (G:=G) (X:=(familyOrbitPoints P).obj K) →₀ ℚ := x
      change (Finsupp.mapDomain (EquivariantPointFunctor.orbitMap (familyOrbitPoints P) f) z)
        (default : actionOrbit (G:=G) (X:=(familyOrbitPoints P).obj L)) =
        z (default : actionOrbit (G:=G) (X:=(familyOrbitPoints P).obj K))
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [Finsupp.mapDomain_add,Finsupp.add_apply,ha,hb]
      | single x r =>
        rw [Finsupp.mapDomain_single]
        rw [Subsingleton.elim x default,
          Subsingleton.elim (EquivariantPointFunctor.orbitMap (familyOrbitPoints P) f default) default]
        simp)

variable {P} {Q : ObjectProperty (Orbit G)}

def familyOrbitPointsInclusion (h : P ≤ Q) :
    familyOrbitPoints P ⟶ ObjectProperty.ιOfLE h ⋙ familyOrbitPoints Q where
  app _ := 𝟙 _
  naturality _ _ _ := rfl

theorem familyOrbitPointsInclusion_equivariant (h : P ≤ Q) (c : P.FullSubcategory)
    (g : G) (x : (familyOrbitPoints P).obj c) :
    (familyOrbitPointsInclusion h).app c (g • x) = g • (show (familyOrbitPoints Q).obj ((ObjectProperty.ιOfLE h).obj c) from
      (familyOrbitPointsInclusion h).app c x) := rfl

def familyConstantBarMap (V : ModuleCat.{max u v} ℚ) (h : P ≤ Q) :
    moduleBarComplex.{u,v} ((Functor.const P.FullSubcategory).obj V) ⟶
      moduleBarComplex.{u,v} ((Functor.const Q.FullSubcategory).obj V) :=
  (alternatingFaceMapComplex _).map
    (moduleBarTransform ((Functor.const _).obj V) ((Functor.const _).obj V)
      (ObjectProperty.ιOfLE h) (𝟙 _))

end ConstantOrbitCoefficient

section CoefficientBarIso

variable {C : Type u} [Category.{u} C] {A B : C ⥤ ModuleCat.{max u v} ℚ}
    (e : A ≅ B)

def moduleBarCoefficientIso : simplicialModuleBar A ≅ simplicialModuleBar B where
  hom := moduleBarTransform A B (𝟭 C) e.hom
  inv := moduleBarTransform B A (𝟭 C) e.inv
  hom_inv_id := by
    ext1 Δ
    apply ModuleCat.hom_ext
    apply DirectSum.linearMap_ext
    intro x
    apply LinearMap.ext
    intro y
    change moduleBarTransformLinear B A (𝟭 C) e.inv Δ
      (moduleBarTransformLinear A B (𝟭 C) e.hom Δ (DirectSum.lof ℚ _ _ x y)) =
      DirectSum.lof ℚ _ _ x y
    rw [moduleBarTransformLinear_lof,moduleBarTransformLinear_lof]
    exact congrArg (DirectSum.lof ℚ _ _ x) (ConcreteCategory.congr_hom (e.hom_inv_id_app (x.obj 0)) y)
  inv_hom_id := by
    ext1 Δ
    apply ModuleCat.hom_ext
    apply DirectSum.linearMap_ext
    intro x
    apply LinearMap.ext
    intro y
    change moduleBarTransformLinear A B (𝟭 C) e.hom Δ
      (moduleBarTransformLinear B A (𝟭 C) e.inv Δ (DirectSum.lof ℚ _ _ x y)) =
      DirectSum.lof ℚ _ _ x y
    rw [moduleBarTransformLinear_lof,moduleBarTransformLinear_lof]
    exact congrArg (DirectSum.lof ℚ _ _ x) (ConcreteCategory.congr_hom (e.inv_hom_id_app (x.obj 0)) y)

def moduleBarComplexCoefficientIso :
    moduleBarComplex A ≅ moduleBarComplex B :=
  (alternatingFaceMapComplex _).mapIso (moduleBarCoefficientIso e)

end CoefficientBarIso

section FamilyConstantHomotopy

variable {G : Type u} [Group G] {P Q : ObjectProperty (Orbit G)} (h : P ≤ Q)

abbrev smallRationalModule : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)

def familyOrbitBarMap :
    moduleBarComplex.{u,u} (orbitClassModule (G:=G) (familyOrbitPoints P)) ⟶
    moduleBarComplex.{u,u} (orbitClassModule (G:=G) (familyOrbitPoints Q)) :=
  orbitClassBarMap _ _ (ObjectProperty.ιOfLE h) (familyOrbitPointsInclusion h)
    (familyOrbitPointsInclusion_equivariant h)

set_option backward.isDefEq.respectTransparency false in
theorem familyOrbitClassIso_compatible (c : P.FullSubcategory) :
    (orbitClassTransform (G:=G) (familyOrbitPoints P) (familyOrbitPoints Q)
      (ObjectProperty.ιOfLE h) (familyOrbitPointsInclusion h)
      (familyOrbitPointsInclusion_equivariant h)).app c ≫
    (familyOrbitClassIso Q).hom.app ((ObjectProperty.ιOfLE h).obj c) =
    (familyOrbitClassIso P).hom.app c := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply ULift.ext
  let z : actionOrbit (G:=G) (X:=(familyOrbitPoints P).obj c) →₀ ℚ := x
  change (Finsupp.mapDomain (orbitPointTransform (G:=G) (familyOrbitPoints P)
    (familyOrbitPoints Q) (ObjectProperty.ιOfLE h) (familyOrbitPointsInclusion h)
    (familyOrbitPointsInclusion_equivariant h) c) z) default = z default
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [Finsupp.mapDomain_add,Finsupp.add_apply,ha,hb]
  | single x r =>
    rw [Finsupp.mapDomain_single]
    rw [Subsingleton.elim x default,
      Subsingleton.elim (orbitPointTransform (G:=G) (familyOrbitPoints P)
        (familyOrbitPoints Q) (ObjectProperty.ιOfLE h) (familyOrbitPointsInclusion h)
        (familyOrbitPointsInclusion_equivariant h) c default) default]
    simp

set_option backward.isDefEq.respectTransparency false in
theorem familyConstantBarMap_compatible_simplicial :
    moduleBarTransform.{u,u} (orbitClassModule (G:=G) (familyOrbitPoints P))
      (orbitClassModule (G:=G) (familyOrbitPoints Q)) (ObjectProperty.ιOfLE h)
      (orbitClassTransform (G:=G) (familyOrbitPoints P) (familyOrbitPoints Q) (ObjectProperty.ιOfLE h)
        (familyOrbitPointsInclusion h) (familyOrbitPointsInclusion_equivariant h)) ≫
      (moduleBarCoefficientIso (familyOrbitClassIso Q)).hom =
    (moduleBarCoefficientIso (familyOrbitClassIso P)).hom ≫
      moduleBarTransform.{u,u} ((Functor.const P.FullSubcategory).obj smallRationalModule.{u})
        ((Functor.const Q.FullSubcategory).obj smallRationalModule.{u})
        (ObjectProperty.ιOfLE h) (𝟙 _) := by
  change _ ≫ moduleBarTransform.{u,u} (orbitClassModule (G:=G) (familyOrbitPoints Q))
    ((Functor.const Q.FullSubcategory).obj smallRationalModule.{u}) (𝟭 Q.FullSubcategory) (familyOrbitClassIso Q).hom =
    moduleBarTransform.{u,u} (orbitClassModule (G:=G) (familyOrbitPoints P))
      ((Functor.const P.FullSubcategory).obj smallRationalModule.{u}) (𝟭 P.FullSubcategory) (familyOrbitClassIso P).hom ≫ _
  rw [moduleBarTransform_comp,moduleBarTransform_comp]
  congr 1
  apply NatTrans.ext
  funext c
  exact familyOrbitClassIso_compatible h c

theorem familyConstantBarMap_compatible :
    familyOrbitBarMap h ≫ (moduleBarComplexCoefficientIso (familyOrbitClassIso Q)).hom =
    (moduleBarComplexCoefficientIso (familyOrbitClassIso P)).hom ≫
      familyConstantBarMap.{u,u} (smallRationalModule.{u}) h := by
  exact (Functor.map_comp _ _ _).symm.trans
    ((congrArg ((alternatingFaceMapComplex (ModuleCat.{u} ℚ)).map)
      (familyConstantBarMap_compatible_simplicial h)).trans (Functor.map_comp _ _ _))

def familyConstantSmallHomotopyEquiv
    (hf : ∀ K, P K → Finite K.subgroup)
    (hf' : ∀ K, Q K → Finite K.subgroup)
    (hP : Orbit.TrivialOrbits G ≤ P) (hQ : Orbit.TrivialOrbits G ≤ Q) :
    HomotopyEquiv (moduleBarComplex.{u,u} ((Functor.const P.FullSubcategory).obj smallRationalModule.{u}))
      (moduleBarComplex.{u,u} ((Functor.const Q.FullSubcategory).obj smallRationalModule.{u})) :=
  (HomotopyEquiv.ofIso (moduleBarComplexCoefficientIso (familyOrbitClassIso P)).symm).trans
    ((orbitClassBarHomotopyEquiv (G:=G) _ _ (ObjectProperty.ιOfLE h)
      (familyOrbitPointsInclusion h) (familyOrbitPointsInclusion_equivariant h)
      (familyOrbitPoints_finiteStabilizer P hf) (familyOrbitPoints_finiteStabilizer Q hf')
      _ (pointedTrivialOrbitIsInitial P hP) _ (pointedTrivialOrbitIsInitial Q hQ)).trans
      (HomotopyEquiv.ofIso (moduleBarComplexCoefficientIso (familyOrbitClassIso Q))))

theorem familyConstantSmallHomotopyEquiv_hom
    (hf : ∀ K, P K → Finite K.subgroup)
    (hf' : ∀ K, Q K → Finite K.subgroup)
    (hP : Orbit.TrivialOrbits G ≤ P) (hQ : Orbit.TrivialOrbits G ≤ Q) :
    (familyConstantSmallHomotopyEquiv h hf hf' hP hQ).hom =
      familyConstantBarMap.{u,u} smallRationalModule.{u} h := by
  change (moduleBarComplexCoefficientIso (familyOrbitClassIso P)).inv ≫
    ((orbitClassBarHomotopyEquiv _ _ (ObjectProperty.ιOfLE h)
      (familyOrbitPointsInclusion h) (familyOrbitPointsInclusion_equivariant h) _ _
      _ _ _ _).hom ≫ (moduleBarComplexCoefficientIso (familyOrbitClassIso Q)).hom) = _
  rw [orbitClassBarHomotopyEquiv_hom,←familyOrbitBarMap, familyConstantBarMap_compatible,
    ←Category.assoc,Iso.inv_hom_id,Category.id_comp]

end FamilyConstantHomotopy

section TensorConstantBar

variable (V : ModuleCat.{max u v} ℚ)

def relativeTensorFunctor : ModuleCat.{u} ℚ ⥤ ModuleCat.{max u v} ℚ where
  obj X := ModuleCat.of ℚ (X ⊗[ℚ] V)
  map f := ModuleCat.ofHom (TensorProduct.map f.hom LinearMap.id)
  map_id X := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    rfl

instance : (relativeTensorFunctor.{u,v} V).Additive where
  map_add := by
    intro X Y f g
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    change (f.hom + g.hom) x ⊗ₜ[ℚ] y = f.hom x ⊗ₜ[ℚ] y + g.hom x ⊗ₜ[ℚ] y
    rw [LinearMap.add_apply,TensorProduct.add_tmul]

variable {C : Type u} [Category.{u} C]

def smallConstantBarFinsuppEquiv (Δ : SimplexCategoryᵒᵖ) :
    ModuleBarSpace.{u,u} ((Functor.const C).obj smallRationalModule.{u}) Δ ≃ₗ[ℚ]
      (ModuleBarIndex (C:=C) Δ →₀ ℚ) :=
  (finsuppLequivDFinsupp ℚ).symm.trans (Finsupp.mapRange.linearEquiv ULift.moduleEquiv)

def constantBarTensorEquiv (Δ : SimplexCategoryᵒᵖ) :
    (ModuleBarSpace.{u,u} ((Functor.const C).obj smallRationalModule.{u}) Δ ⊗[ℚ] V) ≃ₗ[ℚ]
      ModuleBarSpace.{u,v} ((Functor.const C).obj V) Δ :=
  (TensorProduct.congr (smallConstantBarFinsuppEquiv (C:=C) Δ) (LinearEquiv.refl ℚ V)).trans
    ((TensorProduct.equivFinsuppOfBasisLeft (Finsupp.basisSingleOne : Module.Basis
      (ModuleBarIndex (C:=C) Δ) ℚ (ModuleBarIndex (C:=C) Δ →₀ ℚ))).trans
      (finsuppLequivDFinsupp ℚ))

set_option backward.isDefEq.respectTransparency false in
theorem constantBarTensorEquiv_lof (Δ : SimplexCategoryᵒᵖ)
    (x : ModuleBarIndex (C:=C) Δ) (r : ULift.{u} ℚ) (y : V) :
    constantBarTensorEquiv.{u,v} (C:=C) V Δ
      (DirectSum.lof ℚ (ModuleBarIndex (C:=C) Δ)
        (ModuleBarSummand.{u,u} ((Functor.const C).obj smallRationalModule.{u}) Δ) x r ⊗ₜ[ℚ] y) =
        DirectSum.lof ℚ (ModuleBarIndex (C:=C) Δ)
          (ModuleBarSummand.{u,v} ((Functor.const C).obj V) Δ) x (r.down • y) := by
  simp [constantBarTensorEquiv,smallConstantBarFinsuppEquiv,DirectSum.lof]
  ext j
  change (Finsupp.mapRange (fun q : ULift.{u} ℚ => q.down • y) (by exact zero_smul ℚ y)
    (DFinsupp.toFinsupp (DFinsupp.single x r))) j =
      r.down • (DFinsupp.single x y : Π₀ _ : ModuleBarIndex (C:=C) Δ, (V : Type (max u v))) j
  rw [DFinsupp.toFinsupp_single,Finsupp.mapRange_single]
  by_cases hj : x = j
  · subst j
    simp
  · simp [DFinsupp.single_apply,hj,Ne.symm hj]


set_option backward.isDefEq.respectTransparency false in
theorem constantBarTensorEquiv_natural {Δ Γ : SimplexCategoryᵒᵖ} (f : Δ ⟶ Γ) :
    (relativeTensorFunctor.{u,v} V).map
      ((simplicialModuleBar.{u,u} ((Functor.const C).obj smallRationalModule.{u})).map f) ≫
      ModuleCat.ofHom (constantBarTensorEquiv.{u,v} (C:=C) V Γ).toLinearMap =
    ModuleCat.ofHom (constantBarTensorEquiv.{u,v} (C:=C) V Δ).toLinearMap ≫
      (simplicialModuleBar.{u,v} ((Functor.const C).obj V)).map f := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a y
  induction a using DirectSum.induction_on with
  | zero => simp only [TensorProduct.zero_tmul,map_zero]
  | add a b ha hb => simp only [TensorProduct.add_tmul,map_add] at ha hb ⊢; rw [ha,hb]
  | of x r =>
    change constantBarTensorEquiv.{u,v} V Γ (moduleBarMap.{u,u} ((Functor.const C).obj smallRationalModule.{u}) f
      (DirectSum.lof ℚ _ _ x r) ⊗ₜ[ℚ] y) =
      moduleBarMap.{u,v} ((Functor.const C).obj V) f
        (constantBarTensorEquiv.{u,v} V Δ (DirectSum.lof ℚ _ _ x r ⊗ₜ[ℚ] y))
    rw [moduleBarMap_lof,constantBarTensorEquiv_lof,constantBarTensorEquiv_lof,moduleBarMap_lof]
    rfl

def constantBarTensorIso :
    simplicialModuleBar.{u,u} ((Functor.const C).obj smallRationalModule.{u}) ⋙ relativeTensorFunctor.{u,v} V ≅
      simplicialModuleBar.{u,v} ((Functor.const C).obj V) :=
  NatIso.ofComponents (fun Δ => (constantBarTensorEquiv.{u,v} (C:=C) V Δ).toModuleIso)
    (constantBarTensorEquiv_natural.{u,v} V)

def constantBarTensorComplexIso :
    ((relativeTensorFunctor.{u,v} V).mapHomologicalComplex _).obj
      (moduleBarComplex.{u,u} ((Functor.const C).obj smallRationalModule.{u})) ≅
    moduleBarComplex.{u,v} ((Functor.const C).obj V) :=
  eqToIso (Functor.congr_obj (map_alternatingFaceMapComplex (relativeTensorFunctor.{u,v} V))
      (simplicialModuleBar.{u,u} ((Functor.const C).obj smallRationalModule.{u}))) ≪≫
    (alternatingFaceMapComplex _).mapIso (constantBarTensorIso.{u,v} (C:=C) V)

end TensorConstantBar

section FamilyConstantTensor

variable {G : Type u} [Group G] {P Q : ObjectProperty (Orbit G)} (h : P ≤ Q)
    (V : ModuleCat.{max u v} ℚ)

set_option backward.isDefEq.respectTransparency false in
theorem constantBarTensorTransform (Δ : SimplexCategoryᵒᵖ) :
    (relativeTensorFunctor.{u,v} V).map
      ((moduleBarTransform.{u,u} ((Functor.const P.FullSubcategory).obj smallRationalModule.{u})
        ((Functor.const Q.FullSubcategory).obj smallRationalModule.{u}) (ObjectProperty.ιOfLE h) (𝟙 _)).app Δ) ≫
      ModuleCat.ofHom (constantBarTensorEquiv.{u,v} (C:=Q.FullSubcategory) V Δ).toLinearMap =
    ModuleCat.ofHom (constantBarTensorEquiv.{u,v} (C:=P.FullSubcategory) V Δ).toLinearMap ≫
      (moduleBarTransform.{u,v} ((Functor.const P.FullSubcategory).obj V)
        ((Functor.const Q.FullSubcategory).obj V) (ObjectProperty.ιOfLE h) (𝟙 _)).app Δ := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a y
  induction a using DirectSum.induction_on with
  | zero => simp only [TensorProduct.zero_tmul,map_zero]
  | add a b ha hb => simp only [TensorProduct.add_tmul,map_add] at ha hb ⊢; rw [ha,hb]
  | of x r =>
    change constantBarTensorEquiv.{u,v} V Δ
      (moduleBarTransformLinear.{u,u} ((Functor.const P.FullSubcategory).obj smallRationalModule.{u})
        ((Functor.const Q.FullSubcategory).obj smallRationalModule.{u})
        (ObjectProperty.ιOfLE h) (𝟙 _) Δ (DirectSum.lof ℚ _ _ x r) ⊗ₜ[ℚ] y) =
      moduleBarTransformLinear.{u,v} ((Functor.const P.FullSubcategory).obj V)
        ((Functor.const Q.FullSubcategory).obj V) (ObjectProperty.ιOfLE h) (𝟙 _) Δ
        (constantBarTensorEquiv.{u,v} V Δ (DirectSum.lof ℚ _ _ x r ⊗ₜ[ℚ] y))
    rw [moduleBarTransformLinear_lof,constantBarTensorEquiv_lof,
      constantBarTensorEquiv_lof,moduleBarTransformLinear_lof]
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem familyConstantBarMap_tensorCompatible :
    ((relativeTensorFunctor.{u,v} V).mapHomologicalComplex _).map
      (familyConstantBarMap.{u,u} smallRationalModule.{u} h) ≫
      (constantBarTensorComplexIso.{u,v} (C:=Q.FullSubcategory) V).hom =
    (constantBarTensorComplexIso.{u,v} (C:=P.FullSubcategory) V).hom ≫ familyConstantBarMap.{u,v} V h := by
  ext1 n
  simpa [constantBarTensorComplexIso,constantBarTensorIso,familyConstantBarMap,
    HomologicalComplex.eqToHom_f] using constantBarTensorTransform.{u,v} h V (op ⦋n⦌)

def familyConstantBarHomotopyEquiv
    (hf : ∀ K, P K → Finite K.subgroup)
    (hf' : ∀ K, Q K → Finite K.subgroup)
    (hP : Orbit.TrivialOrbits G ≤ P) (hQ : Orbit.TrivialOrbits G ≤ Q) :
    HomotopyEquiv (moduleBarComplex.{u,v} ((Functor.const P.FullSubcategory).obj V))
      (moduleBarComplex.{u,v} ((Functor.const Q.FullSubcategory).obj V)) :=
  (HomotopyEquiv.ofIso (constantBarTensorComplexIso.{u,v} (C:=P.FullSubcategory) V).symm).trans
    (((relativeTensorFunctor.{u,v} V).mapHomotopyEquiv (familyConstantSmallHomotopyEquiv h hf hf' hP hQ)).trans
      (HomotopyEquiv.ofIso (constantBarTensorComplexIso.{u,v} (C:=Q.FullSubcategory) V)))

theorem familyConstantBarHomotopyEquiv_hom
    (hf : ∀ K, P K → Finite K.subgroup)
    (hf' : ∀ K, Q K → Finite K.subgroup)
    (hP : Orbit.TrivialOrbits G ≤ P) (hQ : Orbit.TrivialOrbits G ≤ Q) :
    (familyConstantBarHomotopyEquiv.{u,v} h V hf hf' hP hQ).hom = familyConstantBarMap.{u,v} V h := by
  change (constantBarTensorComplexIso.{u,v} (C:=P.FullSubcategory) V).inv ≫
    (((relativeTensorFunctor.{u,v} V).mapHomologicalComplex _).map
      (familyConstantSmallHomotopyEquiv h hf hf' hP hQ).hom ≫
      (constantBarTensorComplexIso.{u,v} (C:=Q.FullSubcategory) V).hom) = _
  rw [familyConstantSmallHomotopyEquiv_hom, familyConstantBarMap_tensorCompatible.{u,v},
    ←Category.assoc,Iso.inv_hom_id,Category.id_comp]

theorem familyConstantBarMap_quasiIso
    (hf : ∀ K, P K → Finite K.subgroup)
    (hf' : ∀ K, Q K → Finite K.subgroup)
    (hP : Orbit.TrivialOrbits G ≤ P) (hQ : Orbit.TrivialOrbits G ≤ Q) :
    QuasiIso (familyConstantBarMap.{u,v} V h) := by
  rw [←familyConstantBarHomotopyEquiv_hom.{u,v} h V hf hf' hP hQ]
  infer_instance

end FamilyConstantTensor

section ActualTrivialAssembly

variable (G : Type u) [Group G] (q : ℤ)

def augmentationModule : ModuleCat.{max u 1} ℚ :=
  rationalizeAddCommGroup.obj (AddCommGrpCat.of (AlgebraicTransportProjectiveL G G q))

def rationalAugmentationNatural :
    rationalProjectiveLDiagram G q ⟶ (Functor.const (Orbit G)).obj (augmentationModule G q) :=
  Functor.whiskerRight (algebraicAugmentationNatural G q) rationalizeAddCommGroup ≫
    (Functor.constComp _ _ _).hom

def trivialRationalAugmentationComponent (K : (Orbit.TrivialOrbits G).FullSubcategory) :
    (rationalProjectiveLDiagram G q).obj K.obj ≅ augmentationModule G q :=
  rationalizeAddCommGroup.mapIso (trivialOrbitAugmentationEquiv G K q).toAddCommGrpIso

theorem trivialRationalAugmentationComponent_hom (K : (Orbit.TrivialOrbits G).FullSubcategory) :
    (trivialRationalAugmentationComponent G q K).hom =
      (rationalAugmentationNatural G q).app K.obj := rfl

def trivialRationalAugmentationIso :
    (Orbit.TrivialOrbits G).ι ⋙ rationalProjectiveLDiagram G q ≅
      (Functor.const (Orbit.TrivialOrbits G).FullSubcategory).obj (augmentationModule G q) :=
  NatIso.ofComponents (trivialRationalAugmentationComponent G q) (fun {_ _} f => by
    rw [trivialRationalAugmentationComponent_hom,trivialRationalAugmentationComponent_hom]
    exact (rationalAugmentationNatural G q).naturality f.hom)

variable {G} (P : ObjectProperty (Orbit G))

def familyAugmentationBar :
    familyBarComplex P q ⟶
      moduleBarComplex.{u,1} ((Functor.const P.FullSubcategory).obj (augmentationModule G q)) :=
  (alternatingFaceMapComplex _).map
    (moduleBarTransform.{u,1} (P.ι ⋙ rationalProjectiveLDiagram G q)
      ((Functor.const P.FullSubcategory).obj (augmentationModule G q)) (𝟭 _)
      (Functor.whiskerLeft P.ι (rationalAugmentationNatural G q)))

theorem trivialFamilyAugmentationBar_iso :
    IsIso (familyAugmentationBar q (Orbit.TrivialOrbits G)) :=
  by
    have h : familyAugmentationBar q (Orbit.TrivialOrbits G) =
      (moduleBarComplexCoefficientIso.{u,1} (trivialRationalAugmentationIso G q)).hom := by
      unfold familyAugmentationBar moduleBarComplexCoefficientIso
      congr 1
    rw [h]
    exact Iso.isIso_hom _

variable {P} {Q : ObjectProperty (Orbit G)} (h : P ≤ Q)

set_option backward.isDefEq.respectTransparency false in
theorem familyAugmentationBar_compatible :
    familyBarComparison P Q h q ≫ familyAugmentationBar q Q =
      familyAugmentationBar q P ≫ familyConstantBarMap.{u,1} (augmentationModule G q) h := by
  unfold familyBarComparison familyAugmentationBar familyConstantBarMap
  rw [← CategoryTheory.Functor.map_comp,←CategoryTheory.Functor.map_comp,
    moduleBarTransform_comp,moduleBarTransform_comp]
  congr 1

theorem relativeTrivialMap_mono
    (h : Orbit.TrivialOrbits G ≤ Q) (hf : ∀ K, Q K → Finite K.subgroup) (p : ℕ) :
    Mono (relativeAssemblyMap (Orbit.TrivialOrbits G) Q h q p) := by
  have hi := trivialFamilyAugmentationBar_iso (G:=G) q
  have hq := familyConstantBarMap_quasiIso.{u,1} h (augmentationModule G q)
    (fun K hK => by change K.subgroup = ⊥ at hK; rw [hK]; infer_instance)
    hf le_rfl h
  have hh := congrArg (fun f => homologyMap f p) (familyAugmentationBar_compatible q h)
  rw [homologyMap_comp,homologyMap_comp] at hh
  have hm : IsIso (homologyMap (familyAugmentationBar q (Orbit.TrivialOrbits G)) p ≫
      homologyMap (familyConstantBarMap.{u,1} (augmentationModule G q) h) p) := inferInstance
  rw [←hh] at hm
  constructor
  intro Z a b hab
  apply (cancel_mono (homologyMap (familyBarComparison (Orbit.TrivialOrbits G) Q h q) p ≫
    homologyMap (familyAugmentationBar q Q) p)).mp
  simpa only [←Category.assoc,relativeAssemblyMap] using congrArg
    (fun k => k ≫ homologyMap (familyAugmentationBar q Q) p) hab

theorem relativeTrivialCyclic_injective (p : ℕ) :
    Function.Injective (relativeTrivialCyclicMap G q p) :=
  (ModuleCat.mono_iff_injective _).mp
    (relativeTrivialMap_mono q (Orbit.trivial_le_finiteCyclic G) (fun _ h => h.1) p)

theorem relativeTrivialFinite_injective (p : ℕ) :
    Function.Injective (relativeTrivialFiniteMap G q p) :=
  (ModuleCat.mono_iff_injective _).mp
    (relativeTrivialMap_mono q ((Orbit.trivial_le_finiteCyclic G).trans
      (Orbit.finiteCyclic_le_finite G)) (fun _ h => h) p)

end ActualTrivialAssembly

end Novikov
