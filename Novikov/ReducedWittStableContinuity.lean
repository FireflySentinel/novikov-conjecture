module

public import NovikovDefinitions.Banach

public import Novikov.WittStableContinuity
public import Novikov.ReducedWittContinuity

@[expose] public section

noncomputable section

namespace Novikov

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] [StarModule ℂ A] [ContinuousStar A]
  [CompleteSpace A]
variable {I : Type*} [Nonempty I] (S : I → NonUnitalStarSubalgebra ℂ A)

omit [ContinuousStar A] [CompleteSpace A] [Nonempty I] in
theorem unitizedStage_transition_comp {i j : I} (h : S i ≤ S j) :
    (stageTransition (fun k => unitizedStage (S k)) (unitizedStage_mono h)).comp
      (unitizedStageEquiv (S i)).toNonUnitalStarRingHom =
    (unitizedStageEquiv (S j)).toNonUnitalStarRingHom.comp
      (unitizationStarMap (nonUnitalStageTransition S h)) := by
  apply NonUnitalStarRingHom.ext
  intro x
  induction x using Unitization.ind with
  | inl_add_inr r a =>
    change (stageTransition (fun k => unitizedStage (S k)) (unitizedStage_mono h))
      (unitizedStageEquiv (S i) (Unitization.inl r + Unitization.inr a)) =
      unitizedStageEquiv (S j) (Unitization.starMap (nonUnitalStageTransition S h)
        (Unitization.inl r + Unitization.inr a))
    rw [map_add (Unitization.starMap (nonUnitalStageTransition S h)), Unitization.starMap_inl,
      Unitization.starMap_inr, Unitization.algebraMap_eq_inl]
    rfl

omit [Nonempty I] [ContinuousStar A] [CompleteSpace A] in
theorem unitizedStage_le_iff {i j : I} :
    unitizedStage (S i) ≤ unitizedStage (S j) ↔ S i ≤ S j := by
  constructor
  · intro h a ha
    let x : BanachUnitization A := WithLp.toLp 1 (Unitization.mk (0, a))
    exact h (show x ∈ unitizedStage (S i) from ha)
  · exact unitizedStage_mono

theorem ReducedRationalWitt.exists_stage_zero_of_map_zero
    (hD : Directed (· ≤ ·) S) (hDense : Dense (⋃ i, (S i : Set A)))
    (hClosed : ∀ i, IsClosed (S i : Set A)) (i : I) (x : ReducedRationalWitt (S i))
    (hx : reducedRationalWittMap (nonUnitalStageInclusion S i) x = 0) :
    ∃ (j : I) (hij : S i ≤ S j), reducedRationalWittMap (nonUnitalStageTransition S hij) x = 0 := by
  let T := fun i => unitizedStage (S i)
  let y := RationalWitt.map (unitizedStageEquiv (S i)).toNonUnitalStarRingHom x.val
  have hy : RationalWitt.map (stageInclusion T i) y = 0 := by
    change RationalWitt.map (stageInclusion T i)
      (RationalWitt.map (unitizedStageEquiv (S i)).toNonUnitalStarRingHom x.val) = 0
    rw [← LinearMap.comp_apply, ← RationalWitt.map_comp, unitizedStage_inclusion_comp,
      RationalWitt.map_comp, LinearMap.comp_apply]
    have hx' : RationalWitt.map (unitizationStarMap (nonUnitalStageInclusion S i)) x.val = 0 :=
      congrArg Subtype.val hx
    rw [hx', map_zero]
  obtain ⟨j, hij, hz⟩ := RationalWitt.exists_stage_zero_of_map_zero T
    (directed_unitizedStage S hD) (dense_unitizedStage S hDense)
    (fun i => unitizedStage_closed (S i) (hClosed i)) i y hy
  let hij' : S i ≤ S j := (unitizedStage_le_iff S).mp hij
  refine ⟨j, hij', ?_⟩
  apply Subtype.ext
  change RationalWitt.map (unitizationStarMap (nonUnitalStageTransition S hij')) x.val = 0
  change RationalWitt.map (stageTransition T (unitizedStage_mono hij'))
    (RationalWitt.map (unitizedStageEquiv (S i)).toNonUnitalStarRingHom x.val) = 0 at hz
  rw [← LinearMap.comp_apply, ← RationalWitt.map_comp, unitizedStage_transition_comp,
    RationalWitt.map_comp, LinearMap.comp_apply] at hz
  have hz' := congrArg (RationalWitt.map (unitizedStageEquiv (S j)).symm.toNonUnitalStarRingHom) hz
  rwa [RationalWitt.map_inverse, map_zero] at hz'

end Novikov
