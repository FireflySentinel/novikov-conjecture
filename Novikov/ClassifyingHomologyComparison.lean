module

public import Novikov.TupleContractibility
public import Novikov.UniversalSimplicialAction
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Novikov.GroupNerveHomology

@[expose] public section

noncomputable section

open CategoryTheory Opposite Convexity HomologicalComplex
open scoped Classical Simplicial

namespace Novikov

universe u

variable {G : Type u} [Group G]

lemma tupleRealizationCompare_equivariant (n : ℕ) (g : G) (x : (tupleSimplicial G) _⦋n⦌) :
    (tupleRealizationCompare (A := G)).app _ (@SMul.smul G _ ((tupleGroupAction G).action n).toSMul g x) =
      @SMul.smul G _ ((universalSingularAction G).action n).toSMul g ((tupleRealizationCompare (A := G)).app _ x) := by
  apply ((TopCat.of (UniversalGroupSpace G)).toSSetObjEquiv (op ⦋n⦌)).injective
  rw [universalSingularAction_continuous]
  ext t
  rfl

lemma tupleRealizationCompare_projection (G : Type u) [Group G] :
    (tupleRealizationCompare (A := G)) ≫ universalSingularProjection G =
      tupleToGroupNerve G ≫ realizationModelNat (groupNerve G) := by
  ext n x
  apply ((TopCat.of (RealizationModel (groupNerve G))).toSSetObjEquiv n).injective
  ext t
  rfl

def equivariantRealizationComparison (G : Type u) [Group G] :
    equivariantSimplicialComplex (tupleGroupAction G) ⟶ equivariantSimplicialComplex (universalSingularAction G) :=
  equivariantSimplicialMap (tupleGroupAction G) (universalSingularAction G) tupleRealizationCompare tupleRealizationCompare_equivariant

theorem equivariantRealizationComparison_quasiIso (G : Type u) [Group G] :
    QuasiIso (equivariantRealizationComparison G) :=
  equivariantSimplicialMap_quasiIso _ _ _ _ (tupleRealizationCompare_quasiIso (1:G))

theorem equivariantRealizationComparison_homotopyEquiv (G : Type u) [Group G] :
    homotopyEquivalences (Rep.{u} ℚ G) (.down ℕ) (equivariantRealizationComparison G) := by
  let : ∀ n, Projective ((equivariantSimplicialComplex (tupleGroupAction G)).X n) :=
    fun n => orbitChain_projective (tupleGroupFreeOrbit G) n
  let : ∀ n, Projective ((equivariantSimplicialComplex (universalSingularAction G)).X n) :=
    fun n => orbitChain_projective (universalSingularFreeOrbit G) n
  exact (ChainComplex.quasiIso_iff_of_projective _).mp (equivariantRealizationComparison_quasiIso G)

theorem classifyingModelRealizationComparison_quasiIso (G : Type u) [Group G] :
    QuasiIso (SSet.chainComplexMap (realizationModelNat (groupNerve G)) rationalCoefficient.{u}) := by
  obtain ⟨e,he⟩ := equivariantRealizationComparison_homotopyEquiv G
  have h : QuasiIso (((Rep.coinvariantsFunctor ℚ G).mapHomologicalComplex (.down ℕ)).map
      (equivariantRealizationComparison G)) := by
    rw [←he]
    exact ((Rep.coinvariantsFunctor ℚ G).mapHomotopyEquiv e).quasiIso_hom
  have h' : QuasiIso (freeSimplicialComplexMap (realizationModelNat (groupNerve G))) := by
    rw [←quasiIso_iff_comp_left (orbitComplexIso (tupleGroupFreeOrbit G)).hom,
      ←orbitComplexIso_natural (tupleGroupFreeOrbit G) (universalSingularFreeOrbit G) tupleRealizationCompare
        (realizationModelNat (groupNerve G)) tupleRealizationCompare_equivariant (tupleRealizationCompare_projection G)]
    have h' : QuasiIso (((Rep.coinvariantsFunctor ℚ G).mapHomologicalComplex (.down ℕ)).map
      (equivariantSimplicialMap (tupleGroupAction G) (universalSingularAction G) tupleRealizationCompare
        tupleRealizationCompare_equivariant)) := h
    infer_instance
  rw [←quasiIso_iff_comp_right _ (simpChainFreeComplexIso (classifyingModelSingularSet G)).hom,
    simpChainFreeComplexIso_natural]
  infer_instance

theorem classifyingSpaceRealizationComparison_quasiIso (G : Type u) [Group G] :
    QuasiIso (SSet.chainComplexMap (sSetTopAdj.unit.app (groupNerve G)) rationalCoefficient.{u}) := by
  have h := classifyingModelRealizationComparison_quasiIso G
  have hEq : sSetTopAdj.unit.app (groupNerve G) ≫ TopCat.toSSet.map (realizationToModel (groupNerve G)) =
      realizationModelNat (groupNerve G) := by
    ext n x
    apply ((TopCat.of (RealizationModel (groupNerve G))).toSSetObjEquiv n).injective
    ext t
    exact realizationToModel_apply _ _ _ _
  let q := TopCat.toSSet.map (realizationToModel (groupNerve G))
  have hq : IsIso q := by
    change IsIso (TopCat.toSSet.map (realizationModelIso (groupNerve G)).hom)
    infer_instance
  rw [←quasiIso_iff_comp_right _ (SSet.chainComplexMap q rationalCoefficient.{u})]
  change QuasiIso (((SSet.chainComplexFunctor (ModuleCat.{u} ℚ)).obj rationalCoefficient.{u}).map
    (sSetTopAdj.unit.app (groupNerve G)) ≫ ((SSet.chainComplexFunctor (ModuleCat.{u} ℚ)).obj rationalCoefficient.{u}).map q)
  rw [←Functor.map_comp,hEq]
  exact h

def classifyingSpaceHomologyComparison (G : Type u) [Group G] (n : ℕ) :
    ((groupNerve G).chainComplex rationalCoefficient.{u}).homology n ≅ rationalHomology (classifyingSpace G) n := by
  have h := classifyingSpaceRealizationComparison_quasiIso G
  have hi : IsIso (SSet.homologyMap (sSetTopAdj.unit.app (groupNerve G)) rationalCoefficient.{u} n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp ((quasiIso_iff _).mp h n)
  exact @asIso (ModuleCat.{u} ℚ) _ _ _ (SSet.homologyMap (sSetTopAdj.unit.app (groupNerve G)) rationalCoefficient.{u} n) hi

@[reassoc] theorem classifyingSpaceHomologyComparison_natural {H : Type u} [Group H] (f : G →* H) (n : ℕ) :
    SSet.homologyMap (nerveMap ((SingleObj.mapHom G H) f)) rationalCoefficient.{u} n ≫
      (classifyingSpaceHomologyComparison H n).hom =
    (classifyingSpaceHomologyComparison G n).hom ≫
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℚ) n).obj rationalCoefficient.{u}).map
        (classifyingSpaceMap f) := by
  simp only [classifyingSpaceHomologyComparison]
  change SSet.homologyMap (nerveMap ((SingleObj.mapHom G H) f)) rationalCoefficient.{u} n ≫
      SSet.homologyMap (sSetTopAdj.unit.app (groupNerve H)) rationalCoefficient.{u} n =
    SSet.homologyMap (sSetTopAdj.unit.app (groupNerve G)) rationalCoefficient.{u} n ≫
      SSet.homologyMap (TopCat.toSSet.map (SSet.toTop.map (nerveMap ((SingleObj.mapHom G H) f)))) rationalCoefficient.{u} n
  rw [←SSet.homologyMap_comp,←SSet.homologyMap_comp]
  congr 1
  exact sSetTopAdj.unit.naturality _

end Novikov
