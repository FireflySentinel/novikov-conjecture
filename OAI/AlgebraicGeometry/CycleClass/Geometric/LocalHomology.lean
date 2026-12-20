module

public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Topology.Category.TopCat.EpiMono

@[expose] public section

namespace OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles

noncomputable section

section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicTopology

abbrev integralSingularChainFunctor : TopCat.{0} ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)

abbrev integralSingularChains (X : TopCat.{0}) : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  integralSingularChainFunctor.obj X

def subspaceInclusion (X : TopCat.{0}) (A : Set X) : TopCat.of A ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

instance subspaceInclusion_mono (X : TopCat.{0}) (A : Set X) :
    Mono (subspaceInclusion X A) :=
  (TopCat.mono_iff_injective _).mpr Subtype.val_injective

abbrev subspaceChainInclusion (X : TopCat.{0}) (A : Set X) :
    integralSingularChains (TopCat.of A) ⟶ integralSingularChains X :=
  integralSingularChainFunctor.map (subspaceInclusion X A)

instance subspaceChainInclusion_mono (X : TopCat.{0}) (A : Set X) :
    Mono (subspaceChainInclusion X A) := by
  dsimp [subspaceChainInclusion]
  infer_instance

abbrev relativeSingularChains (X : TopCat.{0}) (A : Set X) :
    ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  cokernel (subspaceChainInclusion X A)

abbrev relativeChainProjection (X : TopCat.{0}) (A : Set X) :
    integralSingularChains X ⟶ relativeSingularChains X A :=
  cokernel.π (subspaceChainInclusion X A)

@[reassoc (attr := simp)]
theorem subspaceChainInclusion_projection (X : TopCat.{0}) (A : Set X) :
    subspaceChainInclusion X A ≫ relativeChainProjection X A = 0 :=
  cokernel.condition _

def relativeChainSequence (X : TopCat.{0}) (A : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ) :=
  ShortComplex.mk (subspaceChainInclusion X A) (relativeChainProjection X A)
    (subspaceChainInclusion_projection X A)

theorem relativeChainSequence_shortExact (X : TopCat.{0}) (A : Set X) :
    (relativeChainSequence X A).ShortExact := by
  change (ShortComplex.mk (subspaceChainInclusion X A)
    (cokernel.π (subspaceChainInclusion X A)) _).ShortExact
  exact { exact := ShortComplex.cokernelSequence_exact (subspaceChainInclusion X A) }

theorem relativeChainSequence_degreewiseShortExact (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    ((relativeChainSequence X A).map
      (HomologicalComplex.eval (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n)).ShortExact :=
  (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp
    (relativeChainSequence_shortExact X A) n

abbrev relativeSingularHomology (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    ModuleCat.{0} ℤ :=
  (relativeSingularChains X A).homology n

abbrev localSingularHomology (X : TopCat.{0}) (x : X) (n : ℕ) : ModuleCat.{0} ℤ :=
  relativeSingularHomology X ({x}ᶜ : Set X) n

def subspaceMap {X Y : TopCat.{0}} (f : X ⟶ Y) {A : Set X} {B : Set Y}
    (h : Set.MapsTo f A B) : TopCat.of A ⟶ TopCat.of B :=
  TopCat.ofHom ⟨fun a ↦ ⟨f a, h a.property⟩,
    (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

@[reassoc]
theorem subspaceMap_inclusion {X Y : TopCat.{0}} (f : X ⟶ Y)
    {A : Set X} {B : Set Y} (h : Set.MapsTo f A B) :
    subspaceMap f h ≫ subspaceInclusion Y B = subspaceInclusion X A ≫ f := by
  rfl

def relativeSingularChainsMap {X Y : TopCat.{0}} (f : X ⟶ Y)
    {A : Set X} {B : Set Y} (h : Set.MapsTo f A B) :
    relativeSingularChains X A ⟶ relativeSingularChains Y B :=
  cokernel.map (subspaceChainInclusion X A) (subspaceChainInclusion Y B)
    (integralSingularChainFunctor.map (subspaceMap f h))
    (integralSingularChainFunctor.map f) (by
      rw [← Functor.map_comp, ← Functor.map_comp, subspaceMap_inclusion])

@[reassoc (attr := simp)]
theorem relativeChainProjection_naturality {X Y : TopCat.{0}} (f : X ⟶ Y)
    {A : Set X} {B : Set Y} (h : Set.MapsTo f A B) :
    relativeChainProjection X A ≫ relativeSingularChainsMap f h =
      integralSingularChainFunctor.map f ≫ relativeChainProjection Y B := by
  exact cokernel.π_desc _ _ _

abbrev relativeSingularHomologyMap {X Y : TopCat.{0}} (f : X ⟶ Y)
    {A : Set X} {B : Set Y} (h : Set.MapsTo f A B) (n : ℕ) :
    relativeSingularHomology X A n ⟶ relativeSingularHomology Y B n :=
  HomologicalComplex.homologyMap (relativeSingularChainsMap f h) n

def relativeSingularChainsIso {X Y : TopCat.{0}} (e : X ≃ₜ Y)
    {A : Set X} {B : Set Y} (h : ∀ x, x ∈ A ↔ e x ∈ B) :
    relativeSingularChains X A ≅ relativeSingularChains Y B := by
  let f := (TopCat.isoOfHomeo e).hom
  have hm : Set.MapsTo f A B := fun x hx ↦ (h x).mp hx
  have hs : subspaceMap f hm = (TopCat.isoOfHomeo (e.subtype h)).hom := by
    ext a
    rfl
  letI : IsIso (subspaceMap f hm) := by
    rw [hs]
    infer_instance
  letI : IsIso (relativeSingularChainsMap f hm) := by
    dsimp [relativeSingularChainsMap]
    infer_instance
  exact asIso (relativeSingularChainsMap f hm)

def relativeSingularHomologyIso {X Y : TopCat.{0}} (e : X ≃ₜ Y)
    {A : Set X} {B : Set Y} (h : ∀ x, x ∈ A ↔ e x ∈ B) (n : ℕ) :
    relativeSingularHomology X A n ≅ relativeSingularHomology Y B n :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n).mapIso
    (relativeSingularChainsIso e h)

def localSingularHomologyIso {X Y : TopCat.{0}} (e : X ≃ₜ Y) (x : X) (n : ℕ) :
    localSingularHomology X x n ≅ localSingularHomology Y (e x) n :=
  relativeSingularHomologyIso e (by
    intro y
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, e.injective.eq_iff]) n

end

open _root_.CategoryTheory _root_.CategoryTheory.Limits

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

@[simp]
theorem relativeSingularChainsMap_id (X : TopCat.{0}) (A : Set X) :
    relativeSingularChainsMap (𝟙 X) (A := A) (B := A) (fun _ hx => hx) =
      𝟙 (relativeSingularChains X A) := by
  apply (cancel_epi (relativeChainProjection X A)).mp
  rw [relativeChainProjection_naturality, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.comp_id]

@[reassoc]
theorem relativeSingularChainsMap_comp {X Y Z : TopCat.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Z) {A : Set X} {B : Set Y} {C : Set Z}
    (hf : Set.MapsTo f A B) (hg : Set.MapsTo g B C) :
    relativeSingularChainsMap f hf ≫ relativeSingularChainsMap g hg =
      relativeSingularChainsMap (f ≫ g) (fun _ hx => hg (hf hx)) := by
  apply (cancel_epi (relativeChainProjection X A)).mp
  rw [← Category.assoc, relativeChainProjection_naturality, Category.assoc,
    relativeChainProjection_naturality, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
    relativeChainProjection_naturality]

@[simp]
theorem relativeSingularHomologyMap_id (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    relativeSingularHomologyMap (𝟙 X) (A := A) (B := A) (fun _ hx => hx) n =
      𝟙 (relativeSingularHomology X A n) := by
  change HomologicalComplex.homologyMap _ n = _
  rw [relativeSingularChainsMap_id, HomologicalComplex.homologyMap_id]

@[reassoc]
theorem relativeSingularHomologyMap_comp {X Y Z : TopCat.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Z) {A : Set X} {B : Set Y} {C : Set Z}
    (hf : Set.MapsTo f A B) (hg : Set.MapsTo g B C) (n : ℕ) :
    relativeSingularHomologyMap f hf n ≫ relativeSingularHomologyMap g hg n =
      relativeSingularHomologyMap (f ≫ g) (fun _ hx => hg (hf hx)) n := by
  change HomologicalComplex.homologyMap _ n ≫ HomologicalComplex.homologyMap _ n = _
  rw [← HomologicalComplex.homologyMap_comp, relativeSingularChainsMap_comp]

@[simp]
theorem relativeSingularChainsIso_hom {X Y : TopCat.{0}} (e : X ≃ₜ Y)
    {A : Set X} {B : Set Y} (h : ∀ x, x ∈ A ↔ e x ∈ B) :
    (relativeSingularChainsIso e h).hom =
      relativeSingularChainsMap (TopCat.isoOfHomeo e).hom (fun x hx => (h x).mp hx) := rfl

@[simp]
theorem relativeSingularHomologyIso_hom {X Y : TopCat.{0}} (e : X ≃ₜ Y)
    {A : Set X} {B : Set Y} (h : ∀ x, x ∈ A ↔ e x ∈ B) (n : ℕ) :
    (relativeSingularHomologyIso e h n).hom =
      relativeSingularHomologyMap (TopCat.isoOfHomeo e).hom (fun x hx => (h x).mp hx) n := rfl

end

end OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
