module

public import Novikov.MayerVietorisHomology
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex Convexity
open scoped Classical Simplicial BigOperators Topology

namespace Novikov

universe u

abbrev homologyPoint : TopCat.{u} := TopCat.of (PUnit.{u+1})

instance pointSingularUnique (n : ℕ) : Unique ((TopCat.toSSet.obj homologyPoint.{u}) _⦋n⦌) where
  default := (homologyPoint.{u}.toSSetObjEquiv (op ⦋n⦌)).symm (ContinuousMap.const _ PUnit.unit)
  uniq s := by
    apply (homologyPoint.{u}.toSSetObjEquiv (op ⦋n⦌)).injective
    apply ContinuousMap.ext
    intro _
    exact Subsingleton.elim _ _

instance pointSingularDimension : (TopCat.toSSet.obj homologyPoint.{u}).HasDimensionLT 1 where
  degenerate_eq_top n hn := by
    cases n with
    | zero => omega
    | succ n =>
      ext s
      constructor
      · intro _
        exact Set.mem_univ _
      · intro _
        rw [show s = (TopCat.toSSet.obj homologyPoint.{u}).σ (0 : Fin (n+1)) (default : (TopCat.toSSet.obj homologyPoint.{u}) _⦋n⦌) from Subsingleton.elim _ _]
        exact SSet.σ_mem_degenerate _ _ _

instance pointSingularConnected : (TopCat.toSSet.obj homologyPoint.{u}).IsConnected := by
  rw [SSet.isConnected_iff_nonempty_unique]
  have h : Function.Surjective (SSet.π₀.mk : (TopCat.toSSet.obj homologyPoint.{u}) _⦋0⦌ → SSet.π₀ (TopCat.toSSet.obj homologyPoint.{u})) := SSet.π₀.mk_surjective
  refine ⟨{ default := SSet.π₀.mk default, uniq := ?_ }⟩
  intro x
  obtain ⟨s,rfl⟩ := h x
  exact congrArg SSet.π₀.mk (Subsingleton.elim _ _)

def pointHomologyZeroEquiv : rationalHomology homologyPoint.{u} 0 ≃ₗ[ℚ] ℚ :=
  (asIso ((TopCat.toSSet.obj homologyPoint.{u}).homology₀ε rationalCoefficient.{u})).toLinearEquiv.trans ULift.moduleEquiv

theorem pointHomologySuccIsZero (n : ℕ) : IsZero (rationalHomology homologyPoint.{u} (n+1)) :=
  (TopCat.toSSet.obj homologyPoint.{u}).isZero_homology_of_hasDimensionLT rationalCoefficient.{u} (n+1) 1 (by omega)

def contractibleHomologyEquivPoint (X : TopCat.{u}) [ContractibleSpace X] (n : ℕ) :
    rationalHomology X n ≃ₗ[ℚ] rationalHomology homologyPoint.{u} n :=
  rationalHomologyEquivOfHomotopy (Classical.choice (ContractibleSpace.hequiv X homologyPoint.{u})) n

def contractibleHomologyZeroEquiv (X : TopCat.{u}) [ContractibleSpace X] : rationalHomology X 0 ≃ₗ[ℚ] ℚ :=
  (contractibleHomologyEquivPoint X 0).trans pointHomologyZeroEquiv

theorem contractibleHomologySuccIsZero (X : TopCat.{u}) [ContractibleSpace X] (n : ℕ) : IsZero (rationalHomology X (n+1)) :=
  IsZero.of_iso (pointHomologySuccIsZero n) (contractibleHomologyEquivPoint X (n+1)).toModuleIso

end Novikov
