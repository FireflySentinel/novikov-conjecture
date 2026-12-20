module

public import Novikov.EuclideanCompactLocal
public import Novikov.RelativeSubspaceTransition
public import Novikov.CompactSupportExcision

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open scoped Classical Simplicial BigOperators Topology

namespace Novikov

universe u

variable {X Y : TopCat.{u}}

lemma freeSingularChainMap_homotopyEquiv_quasiIso (f : ContinuousMap.HomotopyEquiv X Y) :
    QuasiIso (freeSimplicialComplexMap (TopCat.toSSet.map (TopCat.ofHom f.toFun))) := by
  rw [_root_.quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hn := freeSingularHomologyIso_natural (TopCat.ofHom f.toFun) n
  have : IsIso (ModuleCat.ofHom (rationalHomologyMap (TopCat.ofHom f.toFun) n)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (rationalHomologyEquivOfHomotopy f n).bijective
  have he : IsIso (homologyMap (freeSimplicialComplexMap (TopCat.toSSet.map (TopCat.ofHom f.toFun))) n ≫ (freeSingularHomologyIso Y n).hom) := by
    rw [hn]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (freeSingularHomologyIso Y n).hom

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev radialOutsideBall (R : ℝ) : Set (TopCat.of E) := {x | R < ‖x‖}

abbrev radialPuncture : Set (TopCat.of E) := {x | x ≠ 0}

omit [NormedSpace ℝ E] in
lemma radialOutsideBall_subset (R : ℝ) (hR : 0≤R) : radialOutsideBall E R ⊆ radialPuncture E :=
  fun _ hx => norm_pos_iff.mp (hR.trans_lt hx)

theorem relativeOutsideClosedBall_quasiIso (R : ℝ) (hR : 0≤R) :
    QuasiIso (relativePairComplexMap (𝟙 (TopCat.of E)) (radialOutsideBall E R) (radialPuncture E) (radialOutsideBall_subset E R hR)) := by
  apply relativeSubsetComplexMap_quasiIso _ _ (radialOutsideBall_subset E R hR)
  exact freeSingularChainMap_homotopyEquiv_quasiIso (X := TopCat.of (radialOutsideBall E R)) (Y := TopCat.of (radialPuncture E)) (outsideClosedBallHomotopyEquiv E R hR)

def cohomologyOutsideClosedBallIso (R : ℝ) (hR : 0≤R) (n : ℕ) :
    relativeCohomology (radialPuncture E) n ≅ relativeCohomology (radialOutsideBall E R) n := by
  have : QuasiIso (dualRationalChainMap (relativePairComplexMap (𝟙 (TopCat.of E)) (radialOutsideBall E R) (radialPuncture E) (radialOutsideBall_subset E R hR))) :=
    dualRationalChainMap_quasiIso _ (relativeOutsideClosedBall_quasiIso E R hR)
  exact asIso (homologyMap (dualRationalChainMap (relativePairComplexMap (𝟙 (TopCat.of E)) (radialOutsideBall E R) (radialPuncture E) (radialOutsideBall_subset E R hR))) n)

end Novikov
