module

public import Novikov.ReducedWittStableContinuity
public import Mathlib.Algebra.Colimit.Module

@[expose] public section

noncomputable section

namespace Novikov

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] [StarModule ℂ A] [ContinuousStar A]
  [CompleteSpace A]
variable {I : Type*} [Preorder I] [DecidableEq I] [Nonempty I] [IsDirectedOrder I]
variable (S : I → NonUnitalStarSubalgebra ℂ A) (hM : Monotone S)

def monotoneReducedWittTransition (i j : I) (hij : i ≤ j) : ReducedRationalWitt (S i) →+ ReducedRationalWitt (S j) :=
  reducedRationalWittMap (nonUnitalStageTransition S (hM hij))

abbrev MonotoneReducedWittLimit := AddCommGroup.DirectLimit (fun i => ReducedRationalWitt (S i))
  (monotoneReducedWittTransition S hM)

omit [ContinuousStar A] [CompleteSpace A] [DecidableEq I] [Nonempty I] [IsDirectedOrder I] in
theorem monotoneReducedWitt_commute (i j : I) (hij : i ≤ j) (x : ReducedRationalWitt (S i)) :
    reducedRationalWittMap (nonUnitalStageInclusion S j) (monotoneReducedWittTransition S hM i j hij x) =
      reducedRationalWittMap (nonUnitalStageInclusion S i) x := by
  unfold monotoneReducedWittTransition
  rw [← AddMonoidHom.comp_apply, ← reducedRationalWittMap_comp]
  rfl

def monotoneReducedWittLimitMap : MonotoneReducedWittLimit S hM →+ ReducedRationalWitt A :=
  AddCommGroup.DirectLimit.lift _ (monotoneReducedWittTransition S hM) _
    (fun i => reducedRationalWittMap (nonUnitalStageInclusion S i)) (monotoneReducedWitt_commute S hM)

omit [ContinuousStar A] [CompleteSpace A] [Nonempty I] [IsDirectedOrder I] in
theorem monotoneReducedWittLimitMap_of (i : I) (x : ReducedRationalWitt (S i)) :
    monotoneReducedWittLimitMap S hM (AddCommGroup.DirectLimit.of _ (monotoneReducedWittTransition S hM) i x) =
      reducedRationalWittMap (nonUnitalStageInclusion S i) x :=
  AddCommGroup.DirectLimit.lift_of _ _ (monotoneReducedWitt_commute S hM) i x

def monotoneReducedWittLimitEquiv (hDense : Dense (⋃ i, (S i : Set A)))
    (hClosed : ∀ i, IsClosed (S i : Set A)) : MonotoneReducedWittLimit S hM ≃+ ReducedRationalWitt A := by
  have hD : Directed (· ≤ ·) S := by
    intro i j
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    exact ⟨k, hM hik, hM hjk⟩
  apply AddEquiv.ofBijective (monotoneReducedWittLimitMap S hM)
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    induction x using AddCommGroup.DirectLimit.induction_on with
    | ih i a =>
      rw [monotoneReducedWittLimitMap_of] at hx
      obtain ⟨j, hij, hj⟩ := ReducedRationalWitt.exists_stage_zero_of_map_zero S hD hDense hClosed i a hx
      obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
      have hz : monotoneReducedWittTransition S hM i k hik a = 0 := by
        change reducedRationalWittMap (nonUnitalStageTransition S (hM hik)) a = 0
        have h : nonUnitalStageTransition S (hM hik) =
            (nonUnitalStageTransition S (hM hjk)).comp (nonUnitalStageTransition S hij) := rfl
        rw [h, reducedRationalWittMap_comp, AddMonoidHom.comp_apply, hj, map_zero]
      rw [← AddCommGroup.DirectLimit.of_f (G := fun i => ReducedRationalWitt (S i))
        (f := monotoneReducedWittTransition S hM) hik a, hz, map_zero]
  · intro x
    obtain ⟨i, a, ha⟩ := ReducedRationalWitt.exists_stage_lift S hD hDense hClosed x
    exact ⟨AddCommGroup.DirectLimit.of _ (monotoneReducedWittTransition S hM) i a,
      (monotoneReducedWittLimitMap_of S hM i a).trans ha⟩

theorem monotoneReducedWittLimitEquiv_of (hDense : Dense (⋃ i, (S i : Set A)))
    (hClosed : ∀ i, IsClosed (S i : Set A)) (i : I) (x : ReducedRationalWitt (S i)) :
    monotoneReducedWittLimitEquiv S hM hDense hClosed
      (AddCommGroup.DirectLimit.of _ (monotoneReducedWittTransition S hM) i x) =
        reducedRationalWittMap (nonUnitalStageInclusion S i) x :=
  monotoneReducedWittLimitMap_of S hM i x

end Novikov
