module

public import OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology
public import Mathlib.Topology.Sheaves.Stalks

@[expose] public section

namespace OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomologyPresheaf.Cycles

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace Opposite

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (X : TopCat.{0})

def relativeComplementChainRestriction {U V : Set X} (hUV : U ⊆ V) :
    LocalHomology.Cycles.relativeSingularChains X Vᶜ ⟶ LocalHomology.Cycles.relativeSingularChains X Uᶜ :=
  LocalHomology.Cycles.relativeSingularChainsMap (𝟙 X) (fun _ hy hU => hy (hUV hU))

@[simp]
theorem relativeComplementChainRestriction_refl (U : Set X) :
    relativeComplementChainRestriction X (Set.Subset.refl U) =
      𝟙 (LocalHomology.Cycles.relativeSingularChains X Uᶜ) :=
  LocalHomology.Cycles.relativeSingularChainsMap_id X Uᶜ

theorem relativeComplementChainRestriction_trans {U V W : Set X}
    (hUV : U ⊆ V) (hVW : V ⊆ W) :
    relativeComplementChainRestriction X hVW ≫ relativeComplementChainRestriction X hUV =
      relativeComplementChainRestriction X (hUV.trans hVW) := by
  unfold relativeComplementChainRestriction
  rw [LocalHomology.Cycles.relativeSingularChainsMap_comp]
  simp only [Category.id_comp]

@[reassoc]
theorem relativeComplementChainRestriction_projection {U V : Set X} (hUV : U ⊆ V) :
    LocalHomology.Cycles.relativeChainProjection X Vᶜ ≫ relativeComplementChainRestriction X hUV =
      LocalHomology.Cycles.relativeChainProjection X Uᶜ := by
  unfold relativeComplementChainRestriction
  rw [LocalHomology.Cycles.relativeChainProjection_naturality, CategoryTheory.Functor.map_id, Category.id_comp]

def localHomologyChainPresheaf :
    X.Presheaf (ChainComplex (ModuleCat.{0} ℤ) ℕ) where
  obj U := LocalHomology.Cycles.relativeSingularChains X (U.unop : Set X)ᶜ
  map f := relativeComplementChainRestriction X f.unop.le
  map_id U := relativeComplementChainRestriction_refl X (U.unop : Set X)
  map_comp f g := (relativeComplementChainRestriction_trans X g.unop.le f.unop.le).symm

def localHomologyPresheaf (n : ℕ) : X.Presheaf (ModuleCat.{0} ℤ) :=
  localHomologyChainPresheaf X ⋙
    HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n

@[simp]
theorem localHomologyPresheaf_obj (n : ℕ) (U : Opens X) :
    (localHomologyPresheaf X n).obj (op U) =
      LocalHomology.Cycles.relativeSingularHomology X (U : Set X)ᶜ n := rfl

def relativeComplementChainToPoint (U : Set X) (x : X) (hx : x ∈ U) :
    LocalHomology.Cycles.relativeSingularChains X Uᶜ ⟶ LocalHomology.Cycles.relativeSingularChains X ({x}ᶜ : Set X) :=
  LocalHomology.Cycles.relativeSingularChainsMap (𝟙 X) (by
    intro y hy
    change y ≠ x
    intro hyx
    exact hy (hyx.symm ▸ hx))

@[reassoc]
theorem relativeComplementChainToPoint_projection (U : Set X) (x : X) (hx : x ∈ U) :
    LocalHomology.Cycles.relativeChainProjection X Uᶜ ≫ relativeComplementChainToPoint X U x hx =
      LocalHomology.Cycles.relativeChainProjection X ({x}ᶜ : Set X) := by
  unfold relativeComplementChainToPoint
  rw [LocalHomology.Cycles.relativeChainProjection_naturality, CategoryTheory.Functor.map_id, Category.id_comp]

theorem relativeComplementChainRestriction_toPoint {U V : Set X} (hUV : U ⊆ V)
    (x : X) (hx : x ∈ U) :
    relativeComplementChainRestriction X hUV ≫ relativeComplementChainToPoint X U x hx =
      relativeComplementChainToPoint X V x (hUV hx) := by
  unfold relativeComplementChainRestriction relativeComplementChainToPoint
  rw [LocalHomology.Cycles.relativeSingularChainsMap_comp]
  simp only [Category.id_comp]

def localHomologyToPoint (U : Set X) (x : X) (hx : x ∈ U) (n : ℕ) :
    LocalHomology.Cycles.relativeSingularHomology X Uᶜ n ⟶ LocalHomology.Cycles.localSingularHomology X x n :=
  HomologicalComplex.homologyMap (relativeComplementChainToPoint X U x hx) n

def localHomologyStalkCocone (x : X) (n : ℕ) :
    Cocone ((OpenNhds.inclusion x).op ⋙ localHomologyPresheaf X n) where
  pt := LocalHomology.Cycles.localSingularHomology X x n
  ι.app U := localHomologyToPoint X (U.unop.val : Set X) x U.unop.property n
  ι.naturality U V f := by
    change HomologicalComplex.homologyMap (relativeComplementChainRestriction X f.unop.le) n ≫
        HomologicalComplex.homologyMap
          (relativeComplementChainToPoint X (V.unop.val : Set X) x V.unop.property) n =
      HomologicalComplex.homologyMap
          (relativeComplementChainToPoint X (U.unop.val : Set X) x U.unop.property) n ≫ 𝟙 _
    rw [Category.comp_id, ← HomologicalComplex.homologyMap_comp,
      relativeComplementChainRestriction_toPoint]

def localHomologyStalkToPoint (x : X) (n : ℕ) :
    (localHomologyPresheaf X n).stalk x ⟶ LocalHomology.Cycles.localSingularHomology X x n :=
  colimit.desc _ (localHomologyStalkCocone X x n)

@[reassoc]
theorem localHomologyStalkToPoint_germ (x : X) (n : ℕ) (U : Opens X) (hx : x ∈ U) :
    (localHomologyPresheaf X n).germ U x hx ≫ localHomologyStalkToPoint X x n =
      localHomologyToPoint X (U : Set X) x hx n :=
  colimit.ι_desc (localHomologyStalkCocone X x n) (op (⟨U, hx⟩ : OpenNhds x))

end

end OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomologyPresheaf.Cycles
