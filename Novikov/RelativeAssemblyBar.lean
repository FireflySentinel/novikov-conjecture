module

public import Novikov.Assembly
public import Novikov.ScalarProjectiveLCoefficients
public import Novikov.RelativeAssemblyPermutation
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.CategoryTheory.Elements
public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import Mathlib.RepresentationTheory.Homological.Resolution
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Data.Finsupp.ToDFinsupp
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

@[expose] public section

noncomputable section

open CategoryTheory Opposite AlgebraicTopology HomologicalComplex
open scoped Classical Simplicial TensorProduct DirectSum

namespace Novikov

universe u v

section ModuleBar

variable {C : Type u} [Category.{u} C] (F : C ⥤ ModuleCat.{max u v} ℚ)

abbrev ModuleBarIndex (Δ : SimplexCategoryᵒᵖ) := ComposableArrows C Δ.unop.len

abbrev ModuleBarSummand (Δ : SimplexCategoryᵒᵖ) (x : ModuleBarIndex (C:=C) Δ) : Type (max u v) :=
  F.obj (x.obj 0)

abbrev ModuleBarSpace (Δ : SimplexCategoryᵒᵖ) :=
  ⨁ x : ModuleBarIndex (C:=C) Δ, ModuleBarSummand F Δ x

def moduleBarMap {Δ Γ : SimplexCategoryᵒᵖ} (f : Δ ⟶ Γ) :
    ModuleBarSpace F Δ →ₗ[ℚ] ModuleBarSpace F Γ :=
  DirectSum.toModule ℚ _ _ fun x =>
    (DirectSum.lof ℚ _ _ (x.whiskerLeft (SimplexCategory.toCat.map f.unop).toFunctor)).comp
      (F.map (x.map (barFirstArrow f))).hom

set_option backward.isDefEq.respectTransparency false in
theorem moduleBarMap_lof {Δ Γ : SimplexCategoryᵒᵖ} (f : Δ ⟶ Γ)
    (x : ModuleBarIndex (C:=C) Δ) (y : ModuleBarSummand F Δ x) :
    moduleBarMap F f (DirectSum.lof ℚ _ _ x y) =
      DirectSum.lof ℚ _ _ (x.whiskerLeft (SimplexCategory.toCat.map f.unop).toFunctor)
        (F.map (x.map (barFirstArrow f)) y) := by
  rw [moduleBarMap, DirectSum.toModule_lof]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem moduleBarMap_id (Δ : SimplexCategoryᵒᵖ) :
    moduleBarMap F (𝟙 Δ) = LinearMap.id := by
  apply DirectSum.linearMap_ext
  intro x
  apply LinearMap.ext
  intro y
  change moduleBarMap F (𝟙 Δ) (DirectSum.lof ℚ _ _ x y) = DirectSum.lof ℚ _ _ x y
  rw [moduleBarMap_lof]
  change DirectSum.lof ℚ (ModuleBarIndex (C:=C) Δ) (ModuleBarSummand F Δ) x
    (F.map (x.map (𝟙 (0 : Fin (Δ.unop.len+1)))) y) = _
  rw [x.map_id, F.map_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem moduleBarMap_comp {Δ Γ Λ : SimplexCategoryᵒᵖ} (f : Δ ⟶ Γ) (g : Γ ⟶ Λ) :
    moduleBarMap F (f≫g) = (moduleBarMap F g).comp (moduleBarMap F f) := by
  apply DirectSum.linearMap_ext
  intro x
  apply LinearMap.ext
  intro y
  change moduleBarMap F (f≫g) (DirectSum.lof ℚ _ _ x y) =
    moduleBarMap F g (moduleBarMap F f (DirectSum.lof ℚ _ _ x y))
  rw [moduleBarMap_lof,moduleBarMap_lof,moduleBarMap_lof]
  let a := (SimplexCategory.toCat.map f.unop).toFunctor
  let h₁ := barFirstArrow f
  let h₂ := a.map (barFirstArrow g)
  have hh : barFirstArrow (f≫g) = h₁ ≫ h₂ := Subsingleton.elim _ _
  change DirectSum.lof ℚ (ModuleBarIndex (C:=C) Λ) (ModuleBarSummand F Λ) (x.whiskerLeft (SimplexCategory.toCat.map (f≫g).unop).toFunctor)
      (F.map (x.map (barFirstArrow (f≫g))) y) =
    DirectSum.lof ℚ (ModuleBarIndex (C:=C) Λ) (ModuleBarSummand F Λ) ((x.whiskerLeft a).whiskerLeft (SimplexCategory.toCat.map g.unop).toFunctor)
      (F.map (x.map h₂) ((F.map (x.map h₁)) y))
  rw [hh, x.map_comp, F.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
def simplicialModuleBar : SimplicialObject (ModuleCat.{max u v} ℚ) where
  obj Δ := ModuleCat.of ℚ (ModuleBarSpace F Δ)
  map f := ModuleCat.ofHom (moduleBarMap F f)
  map_id Δ := by
    apply ModuleCat.hom_ext
    exact moduleBarMap_id F Δ
  map_comp f g := by
    apply ModuleCat.hom_ext
    exact moduleBarMap_comp F f g

def moduleBarComplex : ChainComplex (ModuleCat.{max u v} ℚ) ℕ :=
  (alternatingFaceMapComplex _).obj (simplicialModuleBar F)

variable {D E : Type u} [Category.{u} D] [Category.{u} E]
    (G : D ⥤ ModuleCat.{max u v} ℚ) (J : C ⥤ D) (η : F ⟶ J ⋙ G)

def moduleBarTransformLinear (Δ : SimplexCategoryᵒᵖ) :
    ModuleBarSpace F Δ →ₗ[ℚ] ModuleBarSpace G Δ :=
  DirectSum.toModule ℚ _ _ fun x =>
    (DirectSum.lof ℚ _ _ (x ⋙ J)).comp (η.app (x.obj 0)).hom

set_option backward.isDefEq.respectTransparency false in
theorem moduleBarTransformLinear_lof (Δ : SimplexCategoryᵒᵖ) (x : ModuleBarIndex (C:=C) Δ)
    (y : ModuleBarSummand F Δ x) :
    moduleBarTransformLinear F G J η Δ (DirectSum.lof ℚ _ _ x y) =
      DirectSum.lof ℚ _ _ (x ⋙ J) (η.app (x.obj 0) y) := by
  rw [moduleBarTransformLinear, DirectSum.toModule_lof]
  rfl

set_option backward.isDefEq.respectTransparency false in
def moduleBarTransform : simplicialModuleBar F ⟶ simplicialModuleBar G where
  app Δ := ModuleCat.ofHom (moduleBarTransformLinear F G J η Δ)
  naturality Δ Γ f := by
    apply ModuleCat.hom_ext
    apply DirectSum.linearMap_ext
    intro x
    apply LinearMap.ext
    intro y
    change moduleBarTransformLinear F G J η Γ (moduleBarMap F f (DirectSum.lof ℚ _ _ x y)) =
      moduleBarMap G f (moduleBarTransformLinear F G J η Δ (DirectSum.lof ℚ _ _ x y))
    rw [moduleBarMap_lof, moduleBarTransformLinear_lof, moduleBarTransformLinear_lof, moduleBarMap_lof]
    let r := x.map (barFirstArrow f)
    have h := congrArg (fun k => k y) (η.naturality r)
    exact congrArg (DirectSum.lof ℚ _ _ _) h

variable (B : E ⥤ ModuleCat.{max u v} ℚ) (K : D ⥤ E) (θ : G ⟶ K ⋙ B)

set_option backward.isDefEq.respectTransparency false in
theorem moduleBarTransform_comp :
    moduleBarTransform F G J η ≫ moduleBarTransform G B K θ =
      moduleBarTransform F B (J ⋙ K) (η ≫ Functor.whiskerLeft J θ) := by
  ext1 Δ
  apply ModuleCat.hom_ext
  apply DirectSum.linearMap_ext
  intro x
  apply LinearMap.ext
  intro y
  change moduleBarTransformLinear G B K θ Δ
      (moduleBarTransformLinear F G J η Δ (DirectSum.lof ℚ _ _ x y)) =
    moduleBarTransformLinear F B (J ⋙ K) (η ≫ Functor.whiskerLeft J θ) Δ (DirectSum.lof ℚ _ _ x y)
  rw [moduleBarTransformLinear_lof, moduleBarTransformLinear_lof, moduleBarTransformLinear_lof]
  rfl

end ModuleBar

section RelativeAssembly

variable (G : Type u) [Group G]

def Orbit.TrivialOrbits : ObjectProperty (Orbit G) := fun K => K.subgroup = ⊥

def Orbit.FiniteCyclicOrbits : ObjectProperty (Orbit G) :=
  fun K => Finite K.subgroup ∧ IsCyclic K.subgroup

theorem Orbit.trivial_le_finiteCyclic : Orbit.TrivialOrbits G ≤ Orbit.FiniteCyclicOrbits G := by
  intro K hK
  change K.subgroup = ⊥ at hK
  change Finite K.subgroup ∧ IsCyclic K.subgroup
  rw [hK]
  exact ⟨inferInstance,inferInstance⟩

theorem Orbit.finiteCyclic_le_finite : Orbit.FiniteCyclicOrbits G ≤ Orbit.FiniteOrbits G :=
  fun _ h => h.1

def addCommGroupIntModule : AddCommGrpCat.{v} ⥤ ModuleCat.{v} ℤ where
  obj X := ModuleCat.of ℤ X
  map f := ModuleCat.ofHom f.hom.toIntLinearMap
  map_id _ := rfl
  map_comp _ _ := rfl

def rationalizeAddCommGroup : AddCommGrpCat.{v} ⥤ ModuleCat.{v} ℚ :=
  addCommGroupIntModule ⋙ ModuleCat.extendScalars (Int.castRingHom ℚ)

def rationalProjectiveLDiagram (q : ℤ) : Orbit G ⥤ ModuleCat.{max 1 u} ℚ :=
  algebraicProjectiveLDiagram G q ⋙ rationalizeAddCommGroup

variable {G}
variable (P Q R : ObjectProperty (Orbit G))

def familyBarComplex (q : ℤ) : ChainComplex (ModuleCat.{max 1 u} ℚ) ℕ :=
  moduleBarComplex (P.ι ⋙ rationalProjectiveLDiagram G q)

def familyBarComparison (h : P ≤ Q) (q : ℤ) :
    familyBarComplex P q ⟶ familyBarComplex Q q :=
  (alternatingFaceMapComplex _).map
    (moduleBarTransform (P.ι ⋙ rationalProjectiveLDiagram G q)
      (Q.ι ⋙ rationalProjectiveLDiagram G q) (ObjectProperty.ιOfLE h) (𝟙 _))

set_option backward.isDefEq.respectTransparency false in
theorem familyBarComparison_comp (h : P ≤ Q) (k : Q ≤ R) (q : ℤ) :
    familyBarComparison P Q h q ≫ familyBarComparison Q R k q =
      familyBarComparison P R (h.trans k) q := by
  unfold familyBarComparison
  rw [←Functor.map_comp,moduleBarTransform_comp]
  rfl

abbrev rationalFamilyLHomology (q : ℤ) (p : ℕ) :=
  (familyBarComplex P q).homology p

def relativeAssemblyMap (h : P ≤ Q) (q : ℤ) (p : ℕ) :
    rationalFamilyLHomology P q p ⟶ rationalFamilyLHomology Q q p :=
  homologyMap (familyBarComparison P Q h q) p

set_option backward.isDefEq.respectTransparency false in
theorem relativeAssemblyMap_comp (h : P ≤ Q) (k : Q ≤ R) (q : ℤ) (p : ℕ) :
    relativeAssemblyMap P Q h q p ≫ relativeAssemblyMap Q R k q p =
      relativeAssemblyMap P R (h.trans k) q p := by
  unfold relativeAssemblyMap
  rw [←homologyMap_comp, familyBarComparison_comp]

variable (G)

def relativeTrivialCyclicMap (q : ℤ) (p : ℕ) :=
  relativeAssemblyMap (Orbit.TrivialOrbits G) (Orbit.FiniteCyclicOrbits G)
    (Orbit.trivial_le_finiteCyclic G) q p

def relativeCyclicFiniteMap (q : ℤ) (p : ℕ) :=
  relativeAssemblyMap (Orbit.FiniteCyclicOrbits G) (Orbit.FiniteOrbits G)
    (Orbit.finiteCyclic_le_finite G) q p

def relativeTrivialFiniteMap (q : ℤ) (p : ℕ) :=
  relativeAssemblyMap (Orbit.TrivialOrbits G) (Orbit.FiniteOrbits G)
    ((Orbit.trivial_le_finiteCyclic G).trans (Orbit.finiteCyclic_le_finite G)) q p

theorem relativeTrivialFinite_factorization (q : ℤ) (p : ℕ) :
    relativeTrivialCyclicMap G q p ≫ relativeCyclicFiniteMap G q p =
      relativeTrivialFiniteMap G q p :=
  relativeAssemblyMap_comp _ _ _ _ _ q p

end RelativeAssembly


section AlgebraicAugmentation

variable {G : Type u} [Group G]

def groupRingAugmentation : MonoidAlgebra ℂ G →ₐ[ℂ] ℂ :=
  MonoidAlgebra.lift ℂ ℂ G (1 : G →* ℂ)

@[simp] theorem groupRingAugmentation_single (g : G) (a : ℂ) :
    groupRingAugmentation (MonoidAlgebra.single g a) = a := by
  simp [groupRingAugmentation, MonoidAlgebra.lift_single, smul_eq_mul]

@[simp] theorem groupRingStar_single (g : G) (a : ℂ) :
    star (MonoidAlgebra.single g a) = MonoidAlgebra.single g⁻¹ (star a) := by
  ext h
  change (groupRingInvolution G (MonoidAlgebra.single g a)).coeff h = _
  rw [groupRingInvolution_apply, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
  by_cases e : g = h⁻¹
  · simp [e]
  · have e' : g⁻¹ ≠ h := fun h => e (by rw [← h,inv_inv])
    simp [e,e']

theorem groupRingAugmentation_star (a : MonoidAlgebra ℂ G) :
    groupRingAugmentation (star a) = star (groupRingAugmentation a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [star_add,map_add,ha,hb]
  | single g a => simp

variable {S : Type u} [MulAction G S]

def algebraicArrow {s t : AlgebraicTransport.Obj G S} (g : G) (e : g • s.point = t.point) (a : ℂ) :
    s ⟶ t :=
  ⟨MonoidAlgebra.single g a, by
    intro h hh
    by_cases he : g=h
    · subst h
      exact (hh e).elim
    · simp [MonoidAlgebra.coeff_single,he]⟩

theorem algebraicArrow_adjoint {s t : AlgebraicTransport.Obj G S}
    (g : G) (e : g • s.point = t.point) (a : ℂ) :
    AlgebraicTransport.adjoint (algebraicArrow g e a) =
      algebraicArrow g⁻¹ ((congrArg (fun x => g⁻¹ • x) e.symm).trans (inv_smul_smul g _)) (star a) :=
  Subtype.ext (groupRingStar_single g a)

def algebraicArrowIso {s t : AlgebraicTransport.Obj G S}
    (g : G) (e : g • s.point = t.point) : s ≅ t where
  hom := algebraicArrow g e 1
  inv := AlgebraicTransport.adjoint (algebraicArrow g e 1)
  hom_inv_id := by
    apply Subtype.ext
    change star (MonoidAlgebra.single g (1:ℂ)) * MonoidAlgebra.single g 1 = 1
    simp [MonoidAlgebra.single_mul_single, ← MonoidAlgebra.one_def]
  inv_hom_id := by
    apply Subtype.ext
    change MonoidAlgebra.single g (1:ℂ) * star (MonoidAlgebra.single g 1) = 1
    simp [MonoidAlgebra.single_mul_single, ← MonoidAlgebra.one_def]

def algebraicAugmentFree : AlgebraicTransport.Obj G S ⥤ AlgebraicTransport.Obj G G where
  obj _ := ⟨1⟩
  map f := algebraicArrow 1 (one_smul G _) (groupRingAugmentation f.val)
  map_id _ := Subtype.ext (by change MonoidAlgebra.single 1 (groupRingAugmentation 1) = 1; simp [← MonoidAlgebra.one_def])
  map_comp f g := Subtype.ext (by
    change MonoidAlgebra.single 1 (groupRingAugmentation (g.val * f.val)) =
      MonoidAlgebra.single 1 (groupRingAugmentation g.val) * MonoidAlgebra.single 1 (groupRingAugmentation f.val)
    simp [MonoidAlgebra.single_mul_single])

instance algebraicAugmentFree_additive :
    (algebraicAugmentFree (G:=G) (S:=S)).Additive where
  map_add {_ _} f g := Subtype.ext (by
    change MonoidAlgebra.single 1 (groupRingAugmentation (f.val+g.val)) =
      MonoidAlgebra.single 1 (groupRingAugmentation f.val) + MonoidAlgebra.single 1 (groupRingAugmentation g.val)
    simp [MonoidAlgebra.single_add])

theorem algebraicAugmentFree_adjoint {s t : AlgebraicTransport.Obj G S} (f : s ⟶ t) :
    algebraicAugmentFree.map (AlgebraicTransport.adjoint f) =
      AlgebraicTransport.adjoint (algebraicAugmentFree.map f) := by
  apply Subtype.ext
  change MonoidAlgebra.single 1 (groupRingAugmentation (star f.val)) =
    star (MonoidAlgebra.single 1 (groupRingAugmentation f.val))
  rw [groupRingAugmentation_star, groupRingStar_single, inv_one]

def algebraicAugmentationLMap (q : ℤ) :
    AlgebraicTransportProjectiveL G S q →+ AlgebraicTransportProjectiveL G G q :=
  projectiveSymmetricLMap algebraicAugmentFree (algebraicAdjointData G S) (algebraicAdjointData G G)
    algebraicAugmentFree_adjoint q

variable {T : Type u} [MulAction G T]

theorem algebraicAugmentFree_natural (f : S →[G] T) :
    AlgebraicTransport.mapObjects f ⋙ algebraicAugmentFree (G:=G) (S:=T) =
      algebraicAugmentFree (G:=G) (S:=S) := rfl

theorem algebraicAugmentationLMap_natural (f : S →[G] T) (q : ℤ) :
    (algebraicAugmentationLMap (G:=G) (S:=T) q).comp (algebraicTransportLMap G S f q) =
      algebraicAugmentationLMap (G:=G) (S:=S) q := by
  let d := algebraicAdjointData G S
  let d' := algebraicAdjointData G T
  let d'' := algebraicAdjointData G G
  let F := AlgebraicTransport.mapObjects f
  let K := algebraicAugmentFree (G:=G) (S:=T)
  let hF : ∀ {X Y : AlgebraicTransport.Obj G S} (a : X ⟶ Y),
    F.map (d.adj X Y a) = d'.adj (F.obj X) (F.obj Y) (F.map a) :=
    fun _ => Subtype.ext rfl
  let hK : ∀ {X Y : AlgebraicTransport.Obj G T} (a : X ⟶ Y),
    K.map (d'.adj X Y a) = d''.adj (K.obj X) (K.obj Y) (K.map a) :=
    algebraicAugmentFree_adjoint
  change (projectiveSymmetricLMap K d' d'' hK q).comp (projectiveSymmetricLMap F d d' hF q) = _
  rw [← projectiveSymmetricLMap_comp d F K d' d'' hF hK q]
  exact projectiveSymmetricLMap_congr d (algebraicAugmentFree_natural f) d''
    (compAdjointCompatible d F K d' d'' hF hK) algebraicAugmentFree_adjoint q


def regularOrbitMap (s : S) : G →[G] S where
  toFun g := g • s
  map_smul' g k := mul_smul g k s

theorem freeTransport_single
    (hfree : ∀ (a b : G) (x : S), a • x = b • x → a=b)
    {s t : AlgebraicTransport.Obj G S} (a : s ⟶ t)
    (g : G) (e : g • s.point = t.point) :
    a.val = MonoidAlgebra.single g (groupRingAugmentation a.val) := by
  have ha : a.val = MonoidAlgebra.single g (a.val.coeff g) := by
    ext h
    by_cases he : h=g
    · subst h
      simp
    · have hn : h • s.point ≠ t.point := fun hh => he (hfree h g _ (hh.trans e.symm))
      rw [a.property h hn]
      simp [MonoidAlgebra.coeff_single, Ne.symm he]
  have haug := congrArg groupRingAugmentation ha
  rw [groupRingAugmentation_single] at haug
  exact ha.trans (congrArg (MonoidAlgebra.single g) haug.symm)

variable [MulAction.IsPretransitive G S]

def chosenOrbitLabel (s x : S) : G :=
  Classical.choose (MulAction.exists_smul_eq G s x)

theorem chosenOrbitLabel_smul (s x : S) : chosenOrbitLabel (G:=G) s x • s = x :=
  Classical.choose_spec (MulAction.exists_smul_eq G s x)

set_option backward.isDefEq.respectTransparency false in
def freeAugmentationIso (s : S)
    (hfree : ∀ (a b : G) (x : S), a • x = b • x → a=b) :
    algebraicAugmentFree (G:=G) (S:=S) ⋙ AlgebraicTransport.mapObjects (regularOrbitMap (G:=G) s) ≅
      𝟭 (AlgebraicTransport.Obj G S) :=
  NatIso.ofComponents
    (fun x => algebraicArrowIso (chosenOrbitLabel (G:=G) s x.point) (by
      change chosenOrbitLabel (G:=G) s x.point • ((1:G) • s) = x.point
      rw [one_smul, chosenOrbitLabel_smul]))
    (by
      intro x y f
      let a := chosenOrbitLabel (G:=G) s x.point
      let b := chosenOrbitLabel (G:=G) s y.point
      have ha : a • s = x.point := chosenOrbitLabel_smul (G:=G) s x.point
      have hb : b • s = y.point := chosenOrbitLabel_smul (G:=G) s y.point
      have hba : (b*a⁻¹) • x.point = y.point := by
        rw [←ha,mul_smul,inv_smul_smul,hb]
      apply Subtype.ext
      change MonoidAlgebra.single b (1:ℂ) * MonoidAlgebra.single 1 (groupRingAugmentation f.val) =
        f.val * MonoidAlgebra.single a (1:ℂ)
      rw [freeTransport_single hfree f (b*a⁻¹) hba, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single]
      simp)

theorem freeAugmentationIso_unitary (s : S)
    (hfree : ∀ (a b : G) (x : S), a • x = b • x → a=b)
    (x : AlgebraicTransport.Obj G S) :
    AlgebraicTransport.adjoint ((freeAugmentationIso s hfree).hom.app x) =
      (freeAugmentationIso s hfree).inv.app x := rfl

set_option backward.isDefEq.respectTransparency false in
theorem freeAugmentationL_leftInv (s : S)
    (hfree : ∀ (a b : G) (x : S), a • x = b • x → a=b) (q : ℤ) :
    (algebraicTransportLMap G G (regularOrbitMap (G:=G) s) q).comp (algebraicAugmentationLMap (G:=G) (S:=S) q) =
      AddMonoidHom.id (AlgebraicTransportProjectiveL G S q) := by
  let F := algebraicAugmentFree (G:=G) (S:=S)
  let K := AlgebraicTransport.mapObjects (regularOrbitMap (G:=G) s)
  let d := algebraicAdjointData G S
  let d' := algebraicAdjointData G G
  let hF : ∀ {X Y : AlgebraicTransport.Obj G S} (a : X ⟶ Y),
    F.map (d.adj X Y a) = d'.adj (F.obj X) (F.obj Y) (F.map a) :=
    algebraicAugmentFree_adjoint
  let hK : ∀ {X Y : AlgebraicTransport.Obj G G} (a : X ⟶ Y),
    K.map (d'.adj X Y a) = d.adj (K.obj X) (K.obj Y) (K.map a) :=
    fun _ => Subtype.ext rfl
  change (projectiveSymmetricLMap K d' d hK q).comp (projectiveSymmetricLMap F d d' hF q) = _
  rw [← projectiveSymmetricLMap_comp d F K d' d hF hK q]
  rw [projectiveSymmetricLMap_unitaryNatIso (F⋙K) (𝟭 (AlgebraicTransport.Obj G S))
    (freeAugmentationIso s hfree) d d (compAdjointCompatible d F K d' d hF hK)
    (idAdjointCompatible d) (freeAugmentationIso_unitary s hfree)]
  exact projectiveSymmetricLMap_id d q

theorem regularOrbitMap_one : regularOrbitMap (G:=G) (1:G) = MulActionHom.id G := by
  ext g
  exact mul_one g

theorem regularAlgebraicAugmentationLMap_id (q : ℤ) :
    algebraicAugmentationLMap (G:=G) (S:=G) q =
      AddMonoidHom.id (AlgebraicTransportProjectiveL G G q) := by
  have h := freeAugmentationL_leftInv (G:=G) (1:G) (fun a b x he => mul_right_cancel he) q
  rw [regularOrbitMap_one, algebraicTransportLMap_id, AddMonoidHom.id_comp] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
omit [MulAction.IsPretransitive G S] in
theorem freeAugmentationL_rightInv (s : S) (q : ℤ) :
    (algebraicAugmentationLMap (G:=G) (S:=S) q).comp (algebraicTransportLMap G G (regularOrbitMap (G:=G) s) q) =
      AddMonoidHom.id (AlgebraicTransportProjectiveL G G q) := by
  rw [algebraicAugmentationLMap_natural (regularOrbitMap (G:=G) s) q]
  exact regularAlgebraicAugmentationLMap_id q

end AlgebraicAugmentation

section TrivialFamilyCoefficients

variable (G : Type u) [Group G]

theorem trivialOrbit_free (K : Subgroup G) (hK : K=⊥) :
    ∀ (a b : G) (x : G ⧸ K), a • x=b • x → a=b := by
  intro a b x he
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  rw [MulAction.Quotient.smul_coe, MulAction.Quotient.smul_coe] at he
  have h := QuotientGroup.eq.mp he
  rw [hK, Subgroup.mem_bot] at h
  exact mul_right_cancel (show a*g=b*g from inv_mul_eq_one.mp h)

def algebraicAugmentationNatural (q : ℤ) :
    algebraicProjectiveLDiagram G q ⟶
      (Functor.const (Orbit G)).obj (AddCommGrpCat.of (AlgebraicTransportProjectiveL G G q)) where
  app K := AddCommGrpCat.ofHom (algebraicAugmentationLMap (G:=G) (S:=G ⧸ K.subgroup) q)
  naturality {K L} f := by
    apply AddCommGrpCat.hom_ext
    exact (algebraicAugmentationLMap_natural f q).trans (AddMonoidHom.id_comp _).symm

def trivialOrbitAugmentationEquiv (K : (Orbit.TrivialOrbits G).FullSubcategory) (q : ℤ) :
    AlgebraicTransportProjectiveL G (G ⧸ K.obj.subgroup) q ≃+ AlgebraicTransportProjectiveL G G q where
  toFun := algebraicAugmentationLMap q
  invFun := algebraicTransportLMap G G (regularOrbitMap ((1:G) : G ⧸ K.obj.subgroup)) q
  map_add' := map_add _
  left_inv x := DFunLike.congr_fun (freeAugmentationL_leftInv ((1:G) : G ⧸ K.obj.subgroup)
    (trivialOrbit_free G _ K.property) q) x
  right_inv x := DFunLike.congr_fun (freeAugmentationL_rightInv ((1:G) : G ⧸ K.obj.subgroup) q) x

end TrivialFamilyCoefficients


section ElementsAction

variable {C : Type u} [Category.{u} C] {G : Type u} [Group G]
    (F : C ⥤ Type u) [∀ c, MulAction G (F.obj c)]

class EquivariantPointFunctor : Prop where
  map_smul : ∀ {c d : C} (f : c ⟶ d) (g : G) (x : F.obj c),
    F.map f (g • x)=g • F.map f x

variable [EquivariantPointFunctor (G:=G) F]

def elementsPointTranslate (g : G) : F ⟶ F where
  app _ := TypeCat.ofHom fun x => g • x
  naturality {c d} f := by
    apply ConcreteCategory.hom_ext
    intro x
    exact (EquivariantPointFunctor.map_smul f g x).symm

theorem elementsPointTranslate_one : elementsPointTranslate F (1:G) = 𝟙 _ := by
  apply NatTrans.ext
  funext c
  apply ConcreteCategory.hom_ext
  intro x
  exact one_smul G x

theorem elementsPointTranslate_comp (g h : G) :
    elementsPointTranslate F h ≫ elementsPointTranslate F g = elementsPointTranslate F (g*h) := by
  apply NatTrans.ext
  funext c
  apply ConcreteCategory.hom_ext
  intro x
  exact (mul_smul g h x).symm

def elementsTranslate (g : G) : F.Elements ⥤ F.Elements :=
  (elementsPointTranslate F g).mapElements

theorem elementsTranslate_one : elementsTranslate F (1:G) = 𝟭 _ := by
  unfold elementsTranslate
  rw [elementsPointTranslate_one]
  rfl

theorem elementsTranslate_comp (g h : G) :
    elementsTranslate F h ⋙ elementsTranslate F g = elementsTranslate F (g*h) := by
  have he := (Functor.elementsFunctor (C:=C) : (C ⥤ Type u) ⥤ Cat).map_comp
    (elementsPointTranslate F h) (elementsPointTranslate F g)
  rw [elementsPointTranslate_comp] at he
  exact (congrArg Cat.Hom.toFunctor he).symm

instance elementsSimplexAction (Δ : SimplexCategoryᵒᵖ) :
    MulAction G ((nerve F.Elements).obj Δ) where
  smul g x := x ⋙ elementsTranslate F g
  one_smul x := by
    change x ⋙ elementsTranslate F (1:G) = x
    rw [elementsTranslate_one]
    rfl
  mul_smul g h x := by
    change x ⋙ elementsTranslate F (g*h) = (x ⋙ elementsTranslate F h) ⋙ elementsTranslate F g
    rw [←elementsTranslate_comp]
    rfl

def elementsSimplicialAction : SimplicialObject (Action (Type u) G) where
  obj Δ := Action.ofMulAction G ((nerve F.Elements).obj Δ)
  map f := ⟨(nerve F.Elements).map f, fun _ => rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def elementsComplex : ChainComplex (Rep.{u} ℚ G) ℕ :=
  (alternatingFaceMapComplex _).obj (elementsSimplicialAction F ⋙ Rep.linearization ℚ G)

omit [∀ c, MulAction G (F.obj c)] [EquivariantPointFunctor (G:=G) F] in
def elementsProjection (Δ : SimplexCategoryᵒᵖ) :
    (nerve F.Elements).obj Δ → (nerve C).obj Δ :=
  fun x => x ⋙ (Functor.Elements.π F)

omit [∀ c, MulAction G (F.obj c)] [EquivariantPointFunctor (G:=G) F] in
def elementsLift {Δ : SimplexCategoryᵒᵖ} (x : (nerve C).obj Δ)
    (p : F.obj (x.obj 0)) : (nerve F.Elements).obj Δ where
  obj i := F.elementsMk (x.obj i) (F.map (x.map (homOfLE (Fin.zero_le i))) p)
  map {i j} f := {
    hom := x.map f
    map_val := by
      change F.map (x.map f) (F.map (x.map (homOfLE (Fin.zero_le i))) p) =
        F.map (x.map (homOfLE (Fin.zero_le j))) p
      rw [← ConcreteCategory.comp_apply,←CategoryTheory.Functor.map_comp,←x.map_comp]
      congr 2 }
  map_id _ := Functor.Elements.hom_ext (x.map_id _)
  map_comp f g := Functor.Elements.hom_ext (x.map_comp f g)

omit [∀ c, MulAction G (F.obj c)] [EquivariantPointFunctor (G:=G) F] in
theorem elementsLift_projection {Δ : SimplexCategoryᵒᵖ} (x : (nerve C).obj Δ)
    (p : F.obj (x.obj 0)) : elementsProjection F Δ (elementsLift F x p) = x := by
  fapply CategoryTheory.Functor.ext
  · intro _; rfl
  · intro _ _ _
    change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
    simp [elementsProjection,elementsLift]

omit [∀ c, MulAction G (F.obj c)] [EquivariantPointFunctor (G:=G) F] in
theorem elements_eqToHom_hom {x y : F.Elements} (h : x=y) :
    (eqToHom h).hom = eqToHom (congrArg Functor.Elements.obj h) := by
  cases h
  rfl

set_option backward.isDefEq.respectTransparency false in
omit [∀ c, MulAction G (F.obj c)] [EquivariantPointFunctor (G:=G) F] in
theorem elementsLift_unique {Δ : SimplexCategoryᵒᵖ} (y : (nerve F.Elements).obj Δ) :
    elementsLift F (elementsProjection F Δ y) (y.obj 0).val = y := by
  fapply CategoryTheory.Functor.ext
  · intro i
    exact Functor.Elements.ext _ _ rfl (by
      simp [elementsLift,elementsProjection])
  · intro i j f
    apply Functor.Elements.hom_ext
    simp [elementsLift,elementsProjection,elements_eqToHom_hom]

omit [∀ c, MulAction G (F.obj c)] [EquivariantPointFunctor (G:=G) F] in
def elementsSimplexPair (Δ : SimplexCategoryᵒᵖ) (x : (nerve F.Elements).obj Δ) :
    Σ a : (nerve C).obj Δ, F.obj (a.obj 0) :=
  ⟨elementsProjection F Δ x, (x.obj 0).val⟩

omit [∀ c, MulAction G (F.obj c)] [EquivariantPointFunctor (G:=G) F] in
theorem elementsSimplexPair_injective (Δ : SimplexCategoryᵒᵖ) :
    Function.Injective (elementsSimplexPair F Δ) := by
  intro x y h
  have he := congrArg (fun z => elementsLift F z.1 z.2) h
  exact (elementsLift_unique F x).symm.trans (he.trans (elementsLift_unique F y))

theorem elementsSimplex_finiteStabilizer
    (hf : ∀ c (x : F.obj c), Finite (MulAction.stabilizer G x)) (Δ : SimplexCategoryᵒᵖ)
    (x : (nerve F.Elements).obj Δ) :
    Finite (MulAction.stabilizer G x) := by
  let := hf (x.obj 0).obj (x.obj 0).val
  let f : MulAction.stabilizer G x → MulAction.stabilizer G (x.obj 0).val :=
    fun g => ⟨g.val,by
      have h : g.val • x=x := g.property
      have h0 := CategoryTheory.Functor.congr_obj h 0
      change g.val • (x.obj 0).val = (x.obj 0).val
      have hh := (Functor.Elements.mk.inj h0).2
      exact eq_of_heq (show g.val • (x.obj 0).val ≍ (x.obj 0).val from hh)⟩
  exact Finite.of_injective f (fun a b h => Subtype.ext
    (congrArg (fun z : MulAction.stabilizer G (x.obj 0).val => z.val) h))

end ElementsAction

section PointedOrbitNerve

variable {G : Type u} [Group G] (P : ObjectProperty (Orbit G))

@[reducible] def familyOrbitPoints : P.FullSubcategory ⥤ Type u where
  obj K := G ⧸ K.obj.subgroup
  map {K L} f := TypeCat.ofHom ((show (G ⧸ K.obj.subgroup) →[G] (G ⧸ L.obj.subgroup) from f.hom).toFun)
  map_id _ := rfl
  map_comp _ _ := rfl

instance familyOrbitPoints_mulAction (K : P.FullSubcategory) :
    MulAction G ((familyOrbitPoints P).obj K) := inferInstanceAs (MulAction G (G ⧸ K.obj.subgroup))

instance familyOrbitPoints_equivariant : EquivariantPointFunctor (G:=G) (familyOrbitPoints P) where
  map_smul {c d} f g x :=
    map_smul (show (G ⧸ c.obj.subgroup) →[G] (G ⧸ d.obj.subgroup) from f.hom) g x

abbrev PointedFamilyOrbit := (familyOrbitPoints P).Elements

def pointedTrivialOrbit (hP : Orbit.TrivialOrbits G ≤ P) : PointedFamilyOrbit P :=
  (familyOrbitPoints P).elementsMk ⟨⟨⊥⟩, hP _ rfl⟩ ((1:G) : G ⧸ (⊥ : Subgroup G))

def pointedTrivialOrbitTo (hP : Orbit.TrivialOrbits G ≤ P) (x : PointedFamilyOrbit P) :
    pointedTrivialOrbit P hP ⟶ x where
  hom := ObjectProperty.homMk (mapFromFixedPoint ⊥ x.val (by
    intro g hg
    rw [Subgroup.mem_bot.mp hg,one_smul]))
  map_val := by
    exact one_smul G x.val

def pointedTrivialOrbitIsInitial (hP : Orbit.TrivialOrbits G ≤ P) :
    Limits.IsInitial (pointedTrivialOrbit P hP) :=
  Limits.IsInitial.ofUniqueHom (pointedTrivialOrbitTo P hP) fun x f => by
    apply Functor.Elements.hom_ext
    apply ObjectProperty.hom_ext
    apply orbitMap_base_ext
    exact f.map_val.trans (pointedTrivialOrbitTo P hP x).map_val.symm

theorem familyOrbitPoints_finiteStabilizer (hf : ∀ K, P K → Finite K.subgroup)
    (K : P.FullSubcategory) (x : (familyOrbitPoints P).obj K) :
    Finite (MulAction.stabilizer G x) := by
  let : Finite K.obj.subgroup := hf K.obj K.property
  exact finiteOrbitStabilizer G K.obj.subgroup x

end PointedOrbitNerve


section InitialNerve

variable {C : Type u} [Category.{u} C] (T : C) (hT : Limits.IsInitial T)

def initialNerveCone (n : ℕ) (x : (nerve C) _⦋n⦌) : (nerve C) _⦋n+1⦌ :=
  x.precomp (hT.to x.left)

@[simp] theorem initialNerveCone_δ₀ (n : ℕ) (x : (nerve C) _⦋n⦌) :
    (nerve C).δ 0 (initialNerveCone T hT n x) = x := rfl

set_option backward.isDefEq.respectTransparency false in
theorem initialNerveCone_δ_succ (n : ℕ) (i : Fin (n+2)) (x : (nerve C) _⦋n+1⦌) :
    (nerve C).δ i.succ (initialNerveCone T hT (n+1) x) =
      initialNerveCone T hT n ((nerve C).δ i x) := by
  have htail : ((nerve C).δ i.succ (initialNerveCone T hT (n + 1) x)).δ₀ =
      (initialNerveCone T hT n ((nerve C).δ i x)).δ₀ := by
    change (nerve C).δ 0 ((nerve C).δ i.succ (initialNerveCone T hT (n+1) x)) =
      (nerve C).δ 0 (initialNerveCone T hT n ((nerve C).δ i x))
    simpa using SSet.δ_comp_δ_apply (S:=nerve C) (Fin.zero_le i) (initialNerveCone T hT (n+1) x)
  exact ComposableArrows.ext_succ rfl htail (hT.hom_ext _ _)

set_option backward.isDefEq.respectTransparency false in
theorem initialNerveCone_σ_succ (n : ℕ) (i : Fin (n+1)) (x : (nerve C) _⦋n⦌) :
    (nerve C).σ i.succ (initialNerveCone T hT n x) =
      initialNerveCone T hT (n+1) ((nerve C).σ i x) := by
  have htail : ((nerve C).σ i.succ (initialNerveCone T hT n x)).δ₀ =
      (initialNerveCone T hT (n+1) ((nerve C).σ i x)).δ₀ := by
    change (nerve C).δ 0 ((nerve C).σ i.succ (initialNerveCone T hT n x)) =
      (nerve C).δ 0 (initialNerveCone T hT (n+1) ((nerve C).σ i x))
    simpa using SSet.δ_comp_σ_of_le_apply (S:=nerve C) (Fin.zero_le i.castSucc)
      (initialNerveCone T hT n x)
  exact ComposableArrows.ext_succ rfl htail (hT.hom_ext _ _)

def initialNerveAugmented : SimplicialObject.Augmented (Type u) :=
  SimplicialObject.augment (nerve C) (Limits.terminal _) (Limits.terminal.from _)
    fun _ _ _ => Subsingleton.elim _ _

set_option backward.isDefEq.respectTransparency false in
def initialNerveExtraDegeneracy : SimplicialObject.Augmented.ExtraDegeneracy (initialNerveAugmented (C:=C)) where
  s' := TypeCat.ofHom fun _ => ComposableArrows.mk₀ T
  s n := TypeCat.ofHom (initialNerveCone T hT n)
  s'_comp_ε := Limits.terminalIsTerminal.hom_ext _ _
  s₀_comp_δ₁ := by
    apply ConcreteCategory.hom_ext
    intro x
    exact ComposableArrows.ext₀ rfl
  s_comp_δ₀ n := by
    apply ConcreteCategory.hom_ext
    exact initialNerveCone_δ₀ T hT n
  s_comp_δ n i := by
    apply ConcreteCategory.hom_ext
    exact initialNerveCone_δ_succ T hT n i
  s_comp_σ n i := by
    apply ConcreteCategory.hom_ext
    exact initialNerveCone_σ_succ T hT n i

end InitialNerve

end Novikov
