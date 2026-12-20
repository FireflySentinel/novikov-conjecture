module

public import Novikov.OrbitCategory
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.CategoryTheory.Functor.Currying

@[expose] public section

noncomputable section

open CategoryTheory Opposite MonoidalCategory
open scoped Simplicial Classical

namespace Novikov

universe u v

variable {C D : Type u} [Category.{v} C] [Category.{v} D] {F K : C ⥤ D}

def naturalIntervalMap (a : F ⟶ K) : nerve C ⊗ Δ[1] ⟶ nerve D where
  app Δ := TypeCat.ofHom fun p =>
    (((SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv p.2)).toFunctor).prod' p.1) ⋙
      CategoryTheory.Functor.uncurry.obj (ComposableArrows.mk₁ a)
  naturality _ _ f := by
    ext p
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem naturalIntervalMap_left (a : F ⟶ K) : SSet.ι₀ ≫ naturalIntervalMap a = nerveMap F := by
  ext Δ p
  change (((SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv ((SSet.ι₀.app Δ p).2))).toFunctor).prod'
    ((SSet.ι₀.app Δ p).1)) ⋙ CategoryTheory.Functor.uncurry.obj (ComposableArrows.mk₁ a) = p ⋙ F
  fapply CategoryTheory.Functor.ext
  · intro i
    rfl
  · intro i j f
    change ((ComposableArrows.mk₁ a).map (𝟙 (0 : Fin 2))).app (p.obj i) ≫ F.map (p.map f) =
      eqToHom (rfl : F.obj (p.obj i) = F.obj (p.obj i)) ≫ F.map (p.map f) ≫
        eqToHom (rfl : F.obj (p.obj j) = F.obj (p.obj j))
    simp

set_option backward.isDefEq.respectTransparency false in
theorem naturalIntervalMap_right (a : F ⟶ K) : SSet.ι₁ ≫ naturalIntervalMap a = nerveMap K := by
  ext Δ p
  change (((SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv ((SSet.ι₁.app Δ p).2))).toFunctor).prod'
    ((SSet.ι₁.app Δ p).1)) ⋙ CategoryTheory.Functor.uncurry.obj (ComposableArrows.mk₁ a) = p ⋙ K
  fapply CategoryTheory.Functor.ext
  · intro i
    rfl
  · intro i j f
    change ((ComposableArrows.mk₁ a).map (𝟙 (1 : Fin 2))).app (p.obj i) ≫ K.map (p.map f) =
      eqToHom (rfl : K.obj (p.obj i) = K.obj (p.obj i)) ≫ K.map (p.map f) ≫
        eqToHom (rfl : K.obj (p.obj j) = K.obj (p.obj j))
    simp

def nerveNaturalHomotopy (a : F ⟶ K) : SSet.Homotopy (nerveMap F) (nerveMap K) where
  h := naturalIntervalMap a
  h₀ := naturalIntervalMap_left a
  h₁ := naturalIntervalMap_right a
  rel := by
    ext Δ p
    exact False.elim p.1.property

def terminalNerveHomotopy (T : C) (hT : Limits.IsTerminal T) :
    SSet.Homotopy (nerveMap (𝟭 C)) (nerveMap ((Functor.const C).obj T)) :=
  nerveNaturalHomotopy {
    app := hT.from
    naturality _ _ _ := hT.hom_ext _ _ }

section InductionComma

variable {G : Type u} [Group G] (H : Subgroup G) [Finite H]
  (T : (Orbit.FiniteOrbits G).FullSubcategory)

def inductionCommaOrbitProjection : OrbitOver.InductionComma H T ⥤
    Discrete (MulAction.orbitRel.Quotient H (G ⧸ T.obj.subgroup)) :=
  OrbitOver.commaRestriction H T ⋙ OrbitOver.orbitProjection

def inductionCommaOrbitSection : Discrete (MulAction.orbitRel.Quotient H (G ⧸ T.obj.subgroup)) ⥤
    OrbitOver.InductionComma H T :=
  OrbitOver.orbitTerminalSection ⋙ (OrbitOver.inductionCommaEquivalence H T).inverse

def inductionCommaOrbitUnit :
    𝟭 (OrbitOver.InductionComma H T) ⟶ inductionCommaOrbitProjection H T ⋙ inductionCommaOrbitSection H T :=
  (OrbitOver.inductionCommaEquivalence H T).unitIso.hom ≫
    Functor.whiskerRight
      (Functor.whiskerLeft (OrbitOver.commaRestriction H T)
        (OrbitOver.orbitProjectionAdjunction (G := H) (S := G ⧸ T.obj.subgroup)).unit)
      (OrbitOver.inductionCommaEquivalence H T).inverse

def inductionCommaOrbitCounit :
    inductionCommaOrbitSection H T ⋙ inductionCommaOrbitProjection H T ⟶
      𝟭 (Discrete (MulAction.orbitRel.Quotient H (G ⧸ T.obj.subgroup))) :=
  Functor.whiskerRight
    (Functor.whiskerLeft (OrbitOver.orbitTerminalSection (G := H) (S := G ⧸ T.obj.subgroup))
      (OrbitOver.inductionCommaEquivalence H T).counitIso.hom)
    (OrbitOver.orbitProjection (G := H) (S := G ⧸ T.obj.subgroup)) ≫
      (OrbitOver.orbitProjectionAdjunction (G := H) (S := G ⧸ T.obj.subgroup)).counit

def inductionCommaNerveUnitHomotopy :
    SSet.Homotopy (nerveMap (𝟭 (OrbitOver.InductionComma H T)))
      (nerveMap (inductionCommaOrbitProjection H T ⋙ inductionCommaOrbitSection H T)) :=
  nerveNaturalHomotopy (inductionCommaOrbitUnit H T)

def inductionCommaNerveCounitHomotopy :
    SSet.Homotopy (nerveMap (inductionCommaOrbitSection H T ⋙ inductionCommaOrbitProjection H T))
      (nerveMap (𝟭 (Discrete (MulAction.orbitRel.Quotient H (G ⧸ T.obj.subgroup))))) :=
  nerveNaturalHomotopy (inductionCommaOrbitCounit H T)

end InductionComma

end Novikov
