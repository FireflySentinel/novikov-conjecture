module

public import Novikov.ProperClassifyingSpace
public import Mathlib.CategoryTheory.Grothendieck
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Mathlib.CategoryTheory.FiberedCategory.Fiber

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial Classical

namespace Novikov

universe u

variable {G : Type u} [Group G]

def fixedProperVertexMaps (K : Orbit G) :
    fixedProperVertices K.subgroup ≃ ((G ⧸ K.subgroup) →[G] ProperOrbitVertex G) :=
  (show fixedProperVertices K.subgroup ≃
      {v : ProperOrbitVertex G // ∀ g ∈ K.subgroup, g • v = v} from
    { toFun := fun v => ⟨v.val,fun g hg => v.property ⟨g,hg⟩⟩
      invFun := fun v => ⟨v.val,fun g => v.property g g.property⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }).trans (orbitMapsFixedPointEquiv K.subgroup).symm

def fixedProperVertexPullback {K L : Orbit G} (f : K ⟶ L) :
    fixedProperVertices L.subgroup → fixedProperVertices K.subgroup :=
  fun v => (fixedProperVertexMaps K).symm ((fixedProperVertexMaps L v).comp f)

theorem fixedProperVertexPullback_id (K : Orbit G) (v : fixedProperVertices K.subgroup) :
    fixedProperVertexPullback (𝟙 K) v = v := by
  apply (fixedProperVertexMaps K).injective
  rw [fixedProperVertexPullback,Equiv.apply_symm_apply]
  rfl

theorem fixedProperVertexPullback_comp {K L M : Orbit G} (f : K ⟶ L) (g : L ⟶ M)
    (v : fixedProperVertices M.subgroup) :
    fixedProperVertexPullback (f ≫ g) v =
      fixedProperVertexPullback f (fixedProperVertexPullback g v) := by
  apply (fixedProperVertexMaps K).injective
  simp only [fixedProperVertexPullback,Equiv.apply_symm_apply]
  rfl

def fixedProperVertexDiagram (G : Type u) [Group G] : (Orbit G)ᵒᵖ ⥤ Type u where
  obj K := fixedProperVertices K.unop.subgroup
  map f := TypeCat.ofHom (fixedProperVertexPullback f.unop)
  map_id K := ConcreteCategory.hom_ext _ _ (fixedProperVertexPullback_id K.unop)
  map_comp f g := ConcreteCategory.hom_ext _ _ (fixedProperVertexPullback_comp g.unop f.unop)

def fixedProperCategoryDiagram (G : Type u) [Group G] : (Orbit G)ᵒᵖ ⥤ Cat.{0,u} :=
  fixedProperVertexDiagram G ⋙ Codiscrete.functorToCat

def fixedProperDiagram (G : Type u) [Group G] : (Orbit G)ᵒᵖ ⥤ SSet.{u} :=
  fixedProperCategoryDiagram G ⋙ nerveFunctor

theorem fixedProperDiagram_obj (K : Orbit G) :
    (fixedProperDiagram G).obj (op K) = fixedProperNerve K.subgroup := rfl

theorem fixedProperDiagram_map (K L : Orbit G) (f : K ⟶ L) :
    (fixedProperDiagram G).map f.op =
      nerveMap (Codiscrete.functorOfFun (fixedProperVertexPullback f)) := rfl

abbrev ProperFixedGrothendieck (G : Type u) [Group G] :=
  (Grothendieck (fixedProperCategoryDiagram G))ᵒᵖ

def properGrothendieckProjection (G : Type u) [Group G] : ProperFixedGrothendieck G ⥤ Orbit G :=
  (Grothendieck.forget (fixedProperCategoryDiagram G)).leftOp

def properGrothendieckLift {X Y : ProperFixedGrothendieck G}
    (f : (properGrothendieckProjection G).obj X ⟶ (properGrothendieckProjection G).obj Y) : X ⟶ Y :=
  (show Y.unop ⟶ X.unop from ⟨f.op,()⟩).op

theorem properGrothendieckLift_map {X Y : ProperFixedGrothendieck G}
    (f : (properGrothendieckProjection G).obj X ⟶ (properGrothendieckProjection G).obj Y) :
    (properGrothendieckProjection G).map (properGrothendieckLift f) = f := rfl

theorem properGrothendieckProjection_injective {X Y : ProperFixedGrothendieck G} {f g : X ⟶ Y}
    (h : (properGrothendieckProjection G).map f = (properGrothendieckProjection G).map g) : f = g := by
  apply Quiver.Hom.unop_inj
  refine Grothendieck.ext _ _ ?_ ?_
  · exact congrArg Quiver.Hom.op h
  · change (_ : Unit) = _
    exact Subsingleton.elim _ _

def properGrothendieckPullbackObj (Y : ProperFixedGrothendieck G) {K : Orbit G}
    (f : K ⟶ (properGrothendieckProjection G).obj Y) : ProperFixedGrothendieck G :=
  op (Y.unop.transport f.op)

def properGrothendieckPullbackMap (Y : ProperFixedGrothendieck G) {K : Orbit G}
    (f : K ⟶ (properGrothendieckProjection G).obj Y) : properGrothendieckPullbackObj Y f ⟶ Y :=
  (Y.unop.toTransport f.op).op

theorem properGrothendieckPullbackVertex (Y : ProperFixedGrothendieck G) {K : Orbit G}
    (f : K ⟶ (properGrothendieckProjection G).obj Y) :
    (properGrothendieckPullbackObj Y f).unop.fiber.as =
      fixedProperVertexPullback f Y.unop.fiber.as := rfl

theorem properGrothendieckStrongCartesian {X Y : ProperFixedGrothendieck G} (f : X ⟶ Y) :
    (properGrothendieckProjection G).IsStronglyCartesian ((properGrothendieckProjection G).map f) f := by
  constructor
  intro Z g h hLift
  refine ⟨properGrothendieckLift g,⟨?_,?_⟩,?_⟩
  · exact (properGrothendieckLift_map g) ▸ IsHomLift.map (properGrothendieckProjection G) (properGrothendieckLift g)
  · apply properGrothendieckProjection_injective
    rw [Functor.map_comp,properGrothendieckLift_map]
    exact IsHomLift.eq_of_isHomLift (properGrothendieckProjection G) _ h
  · rintro k ⟨hk,_⟩
    apply properGrothendieckProjection_injective
    rw [properGrothendieckLift_map]
    exact (IsHomLift.eq_of_isHomLift (properGrothendieckProjection G) g k).symm

theorem properGrothendieckProjection_isFibered (G : Type u) [Group G] :
    (properGrothendieckProjection G).IsFibered := by
  apply Functor.IsFibered.of_exists_isStronglyCartesian
  intro Y K f
  exact ⟨properGrothendieckPullbackObj Y f,properGrothendieckPullbackMap Y f,
    properGrothendieckStrongCartesian (properGrothendieckPullbackMap Y f)⟩


def properGrothendieckFiberVertices (K : Orbit G) :
    Functor.Fiber (properGrothendieckProjection G) K ≃ fixedProperVertices K.subgroup where
  toFun a := cast (congrArg (fun L : Orbit G => fixedProperVertices L.subgroup) a.property) a.val.unop.fiber.as
  invFun v := ⟨op ⟨op K,Codiscrete.mk v⟩,rfl⟩
  left_inv a := by
    rcases a with ⟨⟨⟨⟨L⟩,⟨v⟩⟩⟩,h⟩
    change L = K at h
    subst L
    rfl
  right_inv v := rfl

def properGrothendieckFiberHom {K : Orbit G} (a b : Functor.Fiber (properGrothendieckProjection G) K) : a ⟶ b := by
  refine ⟨properGrothendieckLift (eqToHom (a.property.trans b.property.symm)),?_⟩
  apply IsHomLift.of_fac _ _ _ a.property b.property
  rw [properGrothendieckLift_map]
  simp

theorem properGrothendieckFiberHom_unique {K : Orbit G}
    {a b : Functor.Fiber (properGrothendieckProjection G) K} (f g : a ⟶ b) : f = g := by
  apply Functor.Fiber.hom_ext
  apply properGrothendieckProjection_injective
  have hf := IsHomLift.fac' (properGrothendieckProjection G) (𝟙 K) (Functor.Fiber.fiberInclusion.map f)
  have hg := IsHomLift.fac' (properGrothendieckProjection G) (𝟙 K) (Functor.Fiber.fiberInclusion.map g)
  exact hf.trans hg.symm

def properGrothendieckFiberEquivalence (K : Orbit G) :
    Functor.Fiber (properGrothendieckProjection G) K ≌ Codiscrete (fixedProperVertices K.subgroup) where
  functor := Codiscrete.functor (properGrothendieckFiberVertices K)
  inverse := {
    obj := fun v => (properGrothendieckFiberVertices K).symm v.as
    map := fun _ => properGrothendieckFiberHom _ _
    map_id := fun _ => properGrothendieckFiberHom_unique _ _
    map_comp := fun _ _ => properGrothendieckFiberHom_unique _ _ }
  unitIso := NatIso.ofComponents
    (fun a => eqToIso ((properGrothendieckFiberVertices K).left_inv a).symm)
    (fun _ => properGrothendieckFiberHom_unique _ _)
  counitIso := Codiscrete.natIso
  functor_unitIso_comp := fun _ => Subsingleton.elim _ _


theorem properGrothendieckFiber_isIso {K : Orbit G}
    {a b : Functor.Fiber (properGrothendieckProjection G) K} (f : a ⟶ b) : IsIso f :=
  ⟨⟨properGrothendieckFiberHom b a,properGrothendieckFiberHom_unique _ _,
    properGrothendieckFiberHom_unique _ _⟩⟩

def properGrothendieckFiberNerveIso (K : Orbit G) :
    nerve (Functor.Fiber (properGrothendieckProjection G) K) ≅ fixedProperNerve K.subgroup :=
  NatIso.ofComponents (fun Δ => Equiv.toIso {
    toFun p := p ⋙ (properGrothendieckFiberEquivalence K).functor
    invFun p := p ⋙ (properGrothendieckFiberEquivalence K).inverse
    left_inv p := by
      fapply CategoryTheory.Functor.ext
      · intro i
        exact (properGrothendieckFiberVertices K).left_inv (p.obj i)
      · intro i j f
        exact properGrothendieckFiberHom_unique _ _
    right_inv p := by
      fapply CategoryTheory.Functor.ext
      · intro i
        exact (congrArg Codiscrete.mk ((properGrothendieckFiberVertices K).right_inv (p.obj i).as)).trans
          (Codiscrete.mk_as _)
      · intro i j f
        exact Subsingleton.elim _ _ }) (fun {_ _} f => rfl)


def properGrothendieckFiniteProjection (G : Type u) [Group G] :
    ProperFixedGrothendieck G ⥤ (Orbit.FiniteOrbits G).FullSubcategory :=
  ObjectProperty.lift _ (properGrothendieckProjection G) (fun X =>
    fixedProperVertices_finite_of_nonempty X.unop.base.unop.subgroup X.unop.fiber.as)

def properGrothendieckSectionObj (K : (Orbit.FiniteOrbits G).FullSubcategory) :
    ProperFixedGrothendieck G := by
  letI : Finite K.obj.subgroup := K.property
  exact op ⟨op K.obj, Codiscrete.mk (properFixedVertex K.obj.subgroup)⟩

def properGrothendieckSection (G : Type u) [Group G] :
    (Orbit.FiniteOrbits G).FullSubcategory ⥤ ProperFixedGrothendieck G where
  obj K := properGrothendieckSectionObj K
  map f := properGrothendieckLift f.hom
  map_id K := by
    apply properGrothendieckProjection_injective
    rfl
  map_comp f g := by
    apply properGrothendieckProjection_injective
    rfl

def properGrothendieckFiniteEquivalence (G : Type u) [Group G] :
    ProperFixedGrothendieck G ≌ (Orbit.FiniteOrbits G).FullSubcategory :=
  CategoryTheory.Equivalence.mk (properGrothendieckFiniteProjection G) (properGrothendieckSection G)
    (NatIso.ofComponents (fun X => {
      hom := properGrothendieckLift (𝟙 ((properGrothendieckProjection G).obj X))
      inv := properGrothendieckLift (𝟙 ((properGrothendieckProjection G).obj X))
      hom_inv_id := by
        apply properGrothendieckProjection_injective
        change (𝟙 ((properGrothendieckProjection G).obj X)) ≫ 𝟙 _ = 𝟙 _
        simp
      inv_hom_id := by
        apply properGrothendieckProjection_injective
        change (𝟙 ((properGrothendieckProjection G).obj X)) ≫ 𝟙 _ = 𝟙 _
        simp }) (fun f => by
          apply properGrothendieckProjection_injective
          change (properGrothendieckProjection G).map f ≫ 𝟙 _ =
            𝟙 _ ≫ (properGrothendieckProjection G).map f
          simp))
    (NatIso.ofComponents (fun K => Iso.refl K) (fun f => by
      change f ≫ 𝟙 _ = 𝟙 _ ≫ f
      simp))

def properGrothendieckAdjunction (G : Type u) [Group G] :
    properGrothendieckSection G ⊣ properGrothendieckFiniteProjection G :=
  (properGrothendieckFiniteEquivalence G).symm.toAdjunction

variable (F : Orbit G ⥤ SSet.{u})

abbrev finiteOrbitCoefficient := (Orbit.FiniteOrbits G).ι ⋙ F

def orbitDerivedTensor : SSet.{u} := simplicialBar (properGrothendieckProjection G ⋙ F)

def finiteOrbitHomotopyColimit : SSet.{u} := simplicialBar (finiteOrbitCoefficient F)

def orbitDerivedTensorComparison : orbitDerivedTensor F ⟶ finiteOrbitHomotopyColimit F :=
  barRightAdjointComparison (finiteOrbitCoefficient F) (R := properGrothendieckFiniteProjection G)

def orbitDerivedTensorSection : finiteOrbitHomotopyColimit F ⟶ orbitDerivedTensor F :=
  barRightAdjointSection (finiteOrbitCoefficient F) (properGrothendieckAdjunction G)

def orbitDerivedTensorSectionHomotopy :
    SSet.Homotopy (𝟙 (finiteOrbitHomotopyColimit F))
      (orbitDerivedTensorSection F ≫ orbitDerivedTensorComparison F) :=
  barRightAdjointUnitHomotopy (finiteOrbitCoefficient F) (properGrothendieckAdjunction G)

def orbitDerivedTensorComparisonHomotopy :
    SSet.Homotopy (orbitDerivedTensorComparison F ≫ orbitDerivedTensorSection F)
      (𝟙 (orbitDerivedTensor F)) :=
  barRightAdjointCounitHomotopy (finiteOrbitCoefficient F) (properGrothendieckAdjunction G)

def finiteOrbitAssemblyMap : finiteOrbitHomotopyColimit F ⟶ F.obj (Orbit.terminal G) :=
  barTransform (finiteOrbitCoefficient F) F (Orbit.FiniteOrbits G).ι (𝟙 _) ≫
    terminalBarComparison F (Orbit.terminalIsTerminal (G := G))

def orbitDerivedTensorAssemblyMap : orbitDerivedTensor F ⟶ F.obj (Orbit.terminal G) :=
  barTransform (properGrothendieckProjection G ⋙ F) F (properGrothendieckProjection G) (𝟙 _) ≫
    terminalBarComparison F (Orbit.terminalIsTerminal (G := G))

theorem orbitDerivedTensor_assemblyComparison :
    orbitDerivedTensorComparison F ≫ finiteOrbitAssemblyMap F = orbitDerivedTensorAssemblyMap F := by
  ext1 Δ
  refine ConcreteCategory.hom_ext _ _ (fun p => ?_)
  rfl

section CoefficientNaturality

variable {F E : Orbit G ⥤ SSet.{u}} (η : F ⟶ E)

def orbitDerivedTensorMap : orbitDerivedTensor F ⟶ orbitDerivedTensor E :=
  barTransform (properGrothendieckProjection G ⋙ F) (properGrothendieckProjection G ⋙ E)
    (𝟭 _) (Functor.whiskerLeft (properGrothendieckProjection G) η)

def finiteOrbitHomotopyColimitMap : finiteOrbitHomotopyColimit F ⟶ finiteOrbitHomotopyColimit E :=
  barTransform (finiteOrbitCoefficient F) (finiteOrbitCoefficient E) (𝟭 _)
    (Functor.whiskerLeft (Orbit.FiniteOrbits G).ι η)

theorem orbitDerivedTensorComparison_natural :
    orbitDerivedTensorMap η ≫ orbitDerivedTensorComparison E =
      orbitDerivedTensorComparison F ≫ finiteOrbitHomotopyColimitMap η := by
  ext1 Δ
  refine ConcreteCategory.hom_ext _ _ (fun p => ?_)
  rfl

theorem finiteOrbitAssemblyMap_natural :
    finiteOrbitHomotopyColimitMap η ≫ finiteOrbitAssemblyMap E =
      finiteOrbitAssemblyMap F ≫ η.app (Orbit.terminal G) := by
  ext1 Δ
  refine ConcreteCategory.hom_ext _ _ (fun p => ?_)
  obtain ⟨x,y⟩ := p
  let f := Orbit.terminalIsTerminal.from (x.obj 0).obj
  change (E.map f).app Δ ((η.app (x.obj 0).obj).app Δ y) =
    (η.app (Orbit.terminal G)).app Δ ((F.map f).app Δ y)
  exact (congrArg (fun k => k.app Δ y) (η.naturality f)).symm

theorem orbitDerivedTensorAssemblyMap_natural :
    orbitDerivedTensorMap η ≫ orbitDerivedTensorAssemblyMap E =
      orbitDerivedTensorAssemblyMap F ≫ η.app (Orbit.terminal G) := by
  ext1 Δ
  refine ConcreteCategory.hom_ext _ _ (fun p => ?_)
  obtain ⟨x,y⟩ := p
  let K := (properGrothendieckProjection G).obj (x.obj 0)
  let f := Orbit.terminalIsTerminal.from K
  change (E.map f).app Δ ((η.app K).app Δ y) =
    (η.app (Orbit.terminal G)).app Δ ((F.map f).app Δ y)
  exact (congrArg (fun k => k.app Δ y) (η.naturality f)).symm

end CoefficientNaturality


end Novikov
