module

public import Novikov.ReducedFormationLift
public import Novikov.BanachSuspendedWittStages
public import Novikov.LFormationSuspensionUnitization

@[expose] public section

noncomputable section

open scoped ZeroAtInfty

namespace Novikov

open ProjectiveLFunctor

variable {A : Type} [NonUnitalNormedRing A] [NormedSpace ℂ A] [completeA : CompleteSpace A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] [StarModule ℂ A] [starA : ContinuousStar A]
  {I : Type*} [Nonempty I] (S : I → NonUnitalStarSubalgebra ℂ A)
  (hD : Directed (· ≤ ·) S) (hDense : Dense (⋃ i, (S i : Set A)))
  (hClosed : ∀ i, IsClosed (S i : Set A))

open Banach

local instance formationStageContinuousStar (T : NonUnitalStarSubalgebra ℂ A) : ContinuousStar T :=
  ⟨(continuous_star.comp continuous_subtype_val).subtype_mk _⟩

include hD hDense hClosed in
private theorem suspendedStage_zero_of_directed (i : I) (x : ReducedRationalWitt C₀(ℝ,S i))
    (hx : reducedRationalWittMap (suspendedStageInclusion S i) x=0) :
    ∃ (j : I) (hij : S i≤S j), reducedRationalWittMap (suspendedStageTransition S hij) x=0 := by
  let : Preorder I := Preorder.lift S
  let : IsDirectedOrder I := ⟨hD⟩
  have hM : Monotone S := fun _ _ h => h
  exact suspendedWitt_exists_stage_zero S hM hDense hClosed i x hx

include hD hDense hClosed in
theorem ReducedProjectiveRationalL.exists_stage_zero_of_map_zero_one (i : I)
    (x : ReducedProjectiveRationalL (S i) 1)
    (hx : reducedProjectiveRationalLMap (nonUnitalStageInclusion S i) 1 x=0) :
    ∃ (j : I) (hij : S i≤S j), reducedProjectiveRationalLMap (nonUnitalStageTransition S hij) 1 x=0 := by
  let : CompleteSpace (S i) := (hClosed i).completeSpace_coe
  let u := reducedOddSuspensionEquiv (S i) x
  have hu : reducedRationalWittMap (suspendedStageInclusion S i) u=0 :=
    (reducedOddSuspensionEquiv_map_eq_zero (nonUnitalStageInclusion S i) continuous_subtype_val x).mpr hx
  obtain ⟨j,hij,hj⟩ := suspendedStage_zero_of_directed S hD hDense hClosed i u hu
  let : CompleteSpace (S j) := (hClosed j).completeSpace_coe
  exact ⟨j,hij,(reducedOddSuspensionEquiv_map_eq_zero (nonUnitalStageTransition S hij)
    (nonUnitalStageTransition_continuous S hij) x).mp hj⟩

include hD hDense hClosed in
theorem ReducedProjectiveRationalL.exists_stage_zero_of_map_zero_odd (k : ℤ) (i : I)
    (x : ReducedProjectiveRationalL (S i) (1+2*k))
    (hx : reducedProjectiveRationalLMap (nonUnitalStageInclusion S i) (1+2*k) x=0) :
    ∃ (j : I) (hij : S i≤S j),
      reducedProjectiveRationalLMap (nonUnitalStageTransition S hij) (1+2*k) x=0 := by
  obtain ⟨a,rfl⟩ := (reducedComplexProjectiveLOddEquiv (S i) k).surjective x
  rw [reducedComplexProjectiveLOddEquiv_natural,← (reducedComplexProjectiveLOddEquiv A k).map_zero] at hx
  obtain ⟨j,hij,hj⟩ := ReducedProjectiveRationalL.exists_stage_zero_of_map_zero_one S hD hDense hClosed i a
    ((reducedComplexProjectiveLOddEquiv A k).injective hx)
  let e := reducedComplexProjectiveLOddEquiv (S j) k
  exact ⟨j,hij,(reducedComplexProjectiveLOddEquiv_natural (nonUnitalStageTransition S hij) k a).trans
    ((congrArg e hj).trans e.map_zero)⟩

include hD hDense hClosed in
theorem ReducedProjectiveRationalL.exists_stage_zero_of_map_zero (n : ℤ) (i : I)
    (x : ReducedProjectiveRationalL (S i) n)
    (hx : reducedProjectiveRationalLMap (nonUnitalStageInclusion S i) n x=0) :
    ∃ (j : I) (hij : S i≤S j), reducedProjectiveRationalLMap (nonUnitalStageTransition S hij) n x=0 := by
  by_cases h : n%2=0
  · obtain ⟨k,rfl⟩ : ∃ k : ℤ, n=2*k := ⟨n/2,by omega⟩
    obtain ⟨a,rfl⟩ := (reducedWittEvenEquiv (S i) k).surjective x
    rw [reducedWittEvenEquiv_natural,← (reducedWittEvenEquiv A k).map_zero] at hx
    obtain ⟨j,hij,hj⟩ := ReducedRationalWitt.exists_stage_zero_of_map_zero S hD hDense hClosed i a
      ((reducedWittEvenEquiv A k).injective hx)
    let e := reducedWittEvenEquiv (S j) k
    exact ⟨j,hij,(reducedWittEvenEquiv_natural (nonUnitalStageTransition S hij) k a).trans
      ((congrArg e hj).trans e.map_zero)⟩
  · obtain ⟨k,rfl⟩ : ∃ k : ℤ, n=1+2*k := ⟨n/2,by omega⟩
    exact ReducedProjectiveRationalL.exists_stage_zero_of_map_zero_odd S hD hDense hClosed k i x hx

end Novikov
