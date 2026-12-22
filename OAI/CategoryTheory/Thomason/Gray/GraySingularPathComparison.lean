module

public import OAI.CategoryTheory.Thomason.Gray.GrayMappingInterchangeEvaluation
public import OAI.CategoryTheory.Thomason.Gray.SingularCylinderEquivalence
public import OAI.CategoryTheory.Thomason.Simplicial.FinitePosetCoordinates
public import OAI.CategoryTheory.Thomason.Simplicial.SingularCounitSurjectivity
public import OAI.CategoryTheory.Thomason.Simplicial.SingularPathSpaceAdjunction
public import OAI.CategoryTheory.Thomason.Simplicial.TopologicalDeformationTransport
public import OAI.CategoryTheory.Thomason.Strict.StreetSingularWeakReflection

@[expose] public section

namespace OAI

section

namespace Thomason.Construction

open CategoryTheory

noncomputable section

theorem weak_and_singular_weak_of_singular_boundary_rlp {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hf : SSet.modelCategoryQuillen.I.rlp (TopCat.toSSet.map f)) :
    topologicalWeakEquivalences f ∧ realizationWeakEquivalences (TopCat.toSSet.map f) := by
  have h := (RealizationPrism.singular_boundary_rlp_iff f).mp hf
  exact ⟨CubicalLifting.weak_of_barycentric f h,
    RealizationPrism.singular_weak_of_boundary_lifting f h⟩

namespace RightGrayInput

variable {h : NormalizedSimplexIdentities} (G : RightGrayInput h)
  (aw : SimplexComplex.AlexanderWhitneyInput h)

theorem nerveCylinder_weak_of_boundary_lifting (X : StrictOmegaCategory.{0})
    (hp : ∀ n, HasLiftingProperty (RealizationPrism.boundaryInclusion n)
      (SSet.toTop.map (h.streetNerve.map (G.projection.app X)))) :
    realizationWeakEquivalences (G.nerveCylinder aw X) :=
  (G.nerveCylinder_weak_iff_projection aw X).mpr
    (CubicalLifting.weak_of_barycentric _ hp)

theorem realizedCylinderComparison_weak_of_boundary_lifting (X : StrictOmegaCategory.{0})
    (hp : ∀ n, HasLiftingProperty (RealizationPrism.boundaryInclusion n)
      (SSet.toTop.map (h.streetNerve.map (G.projection.app X)))) :
    topologicalWeakEquivalences (G.realizedCylinderComparison aw X) :=
  (G.nerveCylinder_weak_iff aw X).mp (G.nerveCylinder_weak_of_boundary_lifting aw X hp)

end RightGrayInput

namespace NormalizedSimplexIdentities

theorem fullInclusion_weak_of_boundary_lifting (h : NormalizedSimplexIdentities)
    (C : StrictOmegaCategory.{0}) (S : Set C)
    (hp : ∀ n, HasLiftingProperty (RealizationPrism.boundaryInclusion n)
      (SSet.toTop.map (h.streetNerve.map (C.fullInclusion S)))) :
    h.streetWeakEquivalences (C.fullInclusion S) :=
  CubicalLifting.weak_of_barycentric _ hp

end NormalizedSimplexIdentities

end

end Thomason.Construction

end

section

namespace Thomason.Construction

open CategoryTheory MonoidalCategory
open scoped Simplicial

noncomputable section

namespace RightGrayInput

variable {h : NormalizedSimplexIdentities} (G : RightGrayInput h)
  (aw : SimplexComplex.AlexanderWhitneyInput h)

def singularPathTranspose {X Y : StrictOmegaCategory.{0}} (P : G.cylinder.obj X ⟶ Y) :
    h.streetNerve.obj X ⟶ TopCat.toSSet.obj
      (continuousPathSpace (SSet.toTop.obj (h.streetNerve.obj Y))) :=
  sSetTopAdj.homEquiv _ _ (TopCat.ofHom
    (((G.realizedHomotopy aw P).toContinuousMap.comp ContinuousMap.prodSwap).curry))

theorem singularPathTranspose_cylinder {X Y : StrictOmegaCategory.{0}}
    (P : G.cylinder.obj X ⟶ Y) :
    singularPathCylinderEquiv _ _ (G.singularPathTranspose aw P) =
      (G.nerveHomotopy aw P).h ≫ sSetTopAdj.unit.app (h.streetNerve.obj Y) := by
  let F : SSet.toTop.obj (h.streetNerve.obj X) ⟶
      continuousPathSpace (SSet.toTop.obj (h.streetNerve.obj Y)) :=
    TopCat.ofHom (((G.realizedHomotopy aw P).toContinuousMap.comp
      ContinuousMap.prodSwap).curry)
  change singularCylinderMap
      (continuousPathFamilyEquiv _ _ ((sSetTopAdj.homEquiv _ _).symm
        (sSetTopAdj.homEquiv _ _ F))) = _
  rw [(sSetTopAdj.homEquiv _ _).symm_apply_apply F]
  change singularCylinderMap (G.realizedHomotopy aw P).toContinuousMap = _
  exact singularCylinderMap_realizedHomotopy (G.nerveHomotopy aw P)

theorem singularPathTranspose_zero {X Y : StrictOmegaCategory.{0}}
    (P : G.cylinder.obj X ⟶ Y) :
    SSet.ι₀ ≫ singularPathCylinderEquiv _ _ (G.singularPathTranspose aw P) =
      h.streetNerve.map ((G.endpoint false).app X ≫ P) ≫
        sSetTopAdj.unit.app (h.streetNerve.obj Y) := by
  rw [G.singularPathTranspose_cylinder aw, ← Category.assoc, (G.nerveHomotopy aw P).h₀]

theorem singularPathTranspose_one {X Y : StrictOmegaCategory.{0}}
    (P : G.cylinder.obj X ⟶ Y) :
    SSet.ι₁ ≫ singularPathCylinderEquiv _ _ (G.singularPathTranspose aw P) =
      h.streetNerve.map ((G.endpoint true).app X ≫ P) ≫
        sSetTopAdj.unit.app (h.streetNerve.obj Y) := by
  rw [G.singularPathTranspose_cylinder aw, ← Category.assoc, (G.nerveHomotopy aw P).h₁]

end RightGrayInput

theorem weak_of_singular_path_internalHom {X Y : TopCat.{0}} (p : X ⟶ Y)
    (hp : realizationWeakEquivalences
      ((ihom (Δ[1] : SSet.{0})).map (TopCat.toSSet.map p))) :
    IsWeakHomotopyEquivalence p.hom := by
  have hpath : realizationWeakEquivalences (TopCat.toSSet.map (continuousPathMap p)) :=
    (realizationWeakEquivalences.arrow_mk_iso_iff (singularPathMapArrowIso p)).mpr hp
  exact (continuousPathMap_weak_iff p).mp
    (singular_realization_reflects_weak (continuousPathMap p) hpath)

namespace NormalizedSimplexIdentities

theorem streetWeak_of_singular_path_internalHom (h : NormalizedSimplexIdentities)
    {X Y : StrictOmegaCategory.{0}} (f : X ⟶ Y)
    (hf : realizationWeakEquivalences ((ihom (Δ[1] : SSet.{0})).map
      (TopCat.toSSet.map (SSet.toTop.map (h.streetNerve.map f))))) :
    h.streetWeakEquivalences f :=
  weak_of_singular_path_internalHom _ hf

end NormalizedSimplexIdentities

end

end Thomason.Construction

end

end OAI
