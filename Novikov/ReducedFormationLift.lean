module

public import Novikov.LFormationStageSurjectivity
public import Novikov.ReducedWittContinuity
public import Novikov.ComplexRingLPeriodicity
public import Novikov.ProjectiveProductCompatibility
public import Novikov.BanachPeriodicityAll

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace Novikov

open ProjectiveLFunctor

variable {A : Type} [NonUnitalNormedRing A] [NormedSpace ℂ A] [completeA : CompleteSpace A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] [StarModule ℂ A] [starA : ContinuousStar A]
  {I : Type*} [Nonempty I] (S : I → NonUnitalStarSubalgebra ℂ A)
  (hD : Directed (· ≤ ·) S) (hDense : Dense (⋃ i, (S i : Set A)))
  (hClosed : ∀ i, IsClosed (S i : Set A))

include hD hDense hClosed in
set_option backward.isDefEq.respectTransparency false in
theorem ReducedProjectiveRationalL.exists_stage_lift_one (x : ReducedProjectiveRationalL A 1) :
    ∃ (i : I) (y : ReducedProjectiveRationalL (S i) 1),
      reducedProjectiveRationalLMap (nonUnitalStageInclusion S i) 1 y=x := by
  let T := fun i => unitizedStage (S i)
  let e : Unitization ℂ A ≃⋆+* BanachUnitization A := (banachUnitizationEquiv (A:=A)).symm
  obtain ⟨i,z,hz⟩ := rationalRingL_one_exists_stage_lift T (directed_unitizedStage S hD)
    (dense_unitizedStage S hDense) (fun i => unitizedStage_closed (S i) (hClosed i))
    (rationalRingLEquiv e 1 x.val)
  let E := rationalRingLEquiv (unitizedStageEquiv (S i)) 1
  let y : rationalProjectiveRingL (Unitization ℂ (S i)) 1 := E.symm z
  have hh : rationalRingLMap (stageInclusion T i) 1 (rationalRingLMap (unitizedStageEquiv (S i)).toNonUnitalStarRingHom 1 y)=
      rationalRingLMap e.toNonUnitalStarRingHom 1 x.val := by
    change rationalRingLMap (stageInclusion T i) 1 (E y)=_
    rw [E.apply_symm_apply]
    exact hz
  rw [← LinearMap.comp_apply,← rationalRingLMap_comp,unitizedStage_inclusion_comp,
    rationalRingLMap_comp,LinearMap.comp_apply] at hh
  have hmap : rationalRingLMap (unitizationStarMap (nonUnitalStageInclusion S i)) 1 y=x.val :=
    (rationalRingLEquiv e 1).injective hh
  have hmap' : rationalProjectiveRingLMap (Unitization.starMap (nonUnitalStageInclusion S i)).toRingHom
      (map_star (Unitization.starMap (nonUnitalStageInclusion S i))) 1 y=x.val := by
    rw [← rationalRingLMap_of_unital]
    exact hmap
  have hy : y ∈ LinearMap.ker (projectiveAugmentationMap (S i) 1) := by
    apply LinearMap.mem_ker.mpr
    have h := DFunLike.congr_fun (projectiveUnitization_square (nonUnitalStageInclusion S i) 1) y
    exact h.symm.trans ((congrArg (projectiveAugmentationMap A 1) hmap').trans x.property)
  exact ⟨i,⟨y,hy⟩,Subtype.ext hmap'⟩

include hD hDense hClosed in
theorem ReducedProjectiveRationalL.exists_stage_lift_odd (k : ℤ) (x : ReducedProjectiveRationalL A (1+2*k)) :
    ∃ (i : I) (y : ReducedProjectiveRationalL (S i) (1+2*k)),
      reducedProjectiveRationalLMap (nonUnitalStageInclusion S i) (1+2*k) y=x := by
  obtain ⟨a,rfl⟩ := (Banach.reducedComplexProjectiveLOddEquiv A k).surjective x
  obtain ⟨i,b,hb⟩ := ReducedProjectiveRationalL.exists_stage_lift_one S hD hDense hClosed a
  exact ⟨i,Banach.reducedComplexProjectiveLOddEquiv (S i) k b,by
    rw [Banach.reducedComplexProjectiveLOddEquiv_natural,hb]⟩

include hD hDense hClosed in
theorem ReducedProjectiveRationalL.exists_stage_lift (n : ℤ) (x : ReducedProjectiveRationalL A n) :
    ∃ (i : I) (y : ReducedProjectiveRationalL (S i) n),
      reducedProjectiveRationalLMap (nonUnitalStageInclusion S i) n y=x := by
  by_cases h : n%2=0
  · obtain ⟨k,rfl⟩ : ∃ k : ℤ, n=2*k := ⟨n/2,by omega⟩
    obtain ⟨a,rfl⟩ := (Banach.reducedWittEvenEquiv A k).surjective x
    obtain ⟨i,b,hb⟩ := ReducedRationalWitt.exists_stage_lift S hD hDense hClosed a
    exact ⟨i,Banach.reducedWittEvenEquiv (S i) k b,by rw [Banach.reducedWittEvenEquiv_natural,hb]⟩
  · obtain ⟨k,rfl⟩ : ∃ k : ℤ, n=1+2*k := ⟨n/2,by omega⟩
    exact ReducedProjectiveRationalL.exists_stage_lift_odd S hD hDense hClosed k x

end Novikov
