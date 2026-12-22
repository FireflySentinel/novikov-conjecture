module

public import Novikov.WallSurgery.Normal.LiftTangent

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module Bundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Normal

universe u v

open SmoothCobordism (closedModel cobordismModel CompactManifold RelativeCobordism SurgeryTube
  Surgery HandleSphere openUnitBall handlePoint norm_le_of_mem_openUnitBall
  contMDiffAt_of_comp_isLocalDiffeomorphAt)

section BallCoords

variable (q m : ℕ)

local notation "𝔸" => EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))

def ballCoords (d : openUnitBall q × openUnitBall (m + 1)) : 𝔸 := (d.1.1, d.2.1)

def ballHalfPoint (y : closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) :
    openUnitBall q × openUnitBall (m + 1) :=
  (⟨(1 / 2 : ℝ) • y.1, by
    refine mem_ball_zero_iff.2 ?_
    have hy : ‖y.1‖ ≤ 1 := mem_closedBall_zero_iff.1 y.2
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith⟩, ⟨0, mem_ball_self one_pos⟩)

theorem continuous_ballHalfPoint : Continuous (ballHalfPoint q m) :=
  ((continuous_subtype_val.const_smul (1 / 2 : ℝ)).subtype_mk _).prodMk continuous_const

theorem coe_ballHalfPoint_sphere (z : HandleSphere q) :
    ((ballHalfPoint q m (sphereToBall z)).1 : EuclideanSpace ℝ (Fin q)) =
      (1 / 2 : ℝ) • (z : EuclideanSpace ℝ (Fin q)) := rfl

theorem contMDiff_ballCoords :
    ContMDiff ((𝓡 q).prod (𝓡 (m + 1))) 𝓘(ℝ, 𝔸) ∞ (ballCoords q m) :=
  (contMDiff_subtype_val.comp contMDiff_fst).prodMk_space
    (contMDiff_subtype_val.comp contMDiff_snd)

def dBallCoords (d : openUnitBall q × openUnitBall (m + 1)) : 𝔸 →L[ℝ] 𝔸 :=
  mfderiv ((𝓡 q).prod (𝓡 (m + 1))) 𝓘(ℝ, 𝔸) (ballCoords q m) d

theorem bijective_dBallCoords (d : openUnitBall q × openUnitBall (m + 1)) :
    Bijective (dBallCoords q m d) := by
  classical
  have hρs := contMDiff_ballCoords q m
  have hi : ContMDiffAt 𝓘(ℝ, 𝔸) ((𝓡 q).prod (𝓡 (m + 1))) ∞
      (fun p : 𝔸 => (liftTo (openUnitBall q) d.1 Prod.fst p,
        liftTo (openUnitBall (m + 1)) d.2 Prod.snd p)) (ballCoords q m d) :=
    (contMDiffAt_liftTo _ _ contDiff_fst.contMDiff.contMDiffAt d.1.2).prodMk
      (contMDiffAt_liftTo _ _ contDiff_snd.contMDiff.contMDiffAt d.2.2)
  have hinj := injective_mfderiv_of_eventually (I := (𝓡 q).prod (𝓡 (m + 1)))
    (J := 𝓘(ℝ, 𝔸)) (f := ballCoords q m)
    (g := fun p : 𝔸 => (liftTo (openUnitBall q) d.1 Prod.fst p,
      liftTo (openUnitBall (m + 1)) d.2 Prod.snd p)) (y := d) (Eventually.of_forall fun z => by
      refine Prod.ext ?_ ?_
      · change (if h : z.1.1 ∈ openUnitBall q then (⟨z.1.1, h⟩ : openUnitBall q) else d.1) = z.1
        rw [dite_eq_left z.1.2]
      · change (if h : z.2.1 ∈ openUnitBall (m + 1) then (⟨z.2.1, h⟩ : openUnitBall (m + 1))
          else d.2) = z.2
        rw [dite_eq_left z.2.2])
    (hi.mdifferentiableAt (by simp)) (hρs.contMDiffAt.mdifferentiableAt (by simp))
  have h : Injective (dBallCoords q m d) := hinj
  exact ⟨h, (LinearMap.injective_iff_surjective (f := (dBallCoords q m d).toLinearMap)).1 h⟩

theorem exists_ballLift {Z : Type*} [TopologicalSpace Z]
    {b : Z → openUnitBall q × openUnitBall (m + 1)} (hb : Continuous b) (A : Z → 𝔸 →L[ℝ] 𝔸)
    (hA : Continuous A) (hAb : ∀ z, Bijective (A z)) :
    ∃ E : Z → 𝔸 →L[ℝ] 𝔸, (∀ z, Bijective (E z)) ∧
      (∀ z x, A z (dBallCoords q m (b z) (E z x)) = x) ∧
      ∀ x, Continuous fun z => (⟨b z, E z x⟩ : TangentBundle ((𝓡 q).prod (𝓡 (m + 1)))
        (openUnitBall q × openUnitBall (m + 1))) := by
  have hMb : ∀ z, Bijective ((A z).comp (dBallCoords q m (b z))) := fun z =>
    (hAb z).comp (bijective_dBallCoords q m (b z))
  exact exists_tangentLift (I := (𝓡 q).prod (𝓡 (m + 1))) (contMDiff_ballCoords q m) hb A hA
    (fun z => (A z).comp (dBallCoords q m (b z))) (fun _ _ => rfl) hMb

theorem continuous_twist :
    Continuous fun d : openUnitBall q × openUnitBall (m + 1) =>
      handleTwist (ballCoords q m d).1 (ballCoords q m d).2 :=
  ContinuousOn.comp_continuous continuousOn_handleTwist (contMDiff_ballCoords q m).continuous
    fun d => norm_le_of_mem_openUnitBall d.2

theorem bijective_twist (d : openUnitBall q × openUnitBall (m + 1)) :
    Bijective (handleTwist (ballCoords q m d).1 (ballCoords q m d).2) := by
  have hz : ‖(ballCoords q m d).2‖ ≤ 1 := norm_le_of_mem_openUnitBall d.2
  have hi := injective_handleTwist (ballCoords q m d).1 hz
  exact ⟨hi, (LinearMap.injective_iff_surjective
    (f := (handleTwist (ballCoords q m d).1 (ballCoords q m d).2).toLinearMap)).1 hi⟩

theorem exists_twistLift {Z : Type*} [TopologicalSpace Z]
    {b : Z → openUnitBall q × openUnitBall (m + 1)} (hb : Continuous b) :
    ∃ E : Z → 𝔸 →L[ℝ] 𝔸, (∀ z, Bijective (E z)) ∧
      (∀ z x, handleTwist (ballCoords q m (b z)).1 (ballCoords q m (b z)).2
        (dBallCoords q m (b z) (E z x)) = x) ∧
      ∀ x, Continuous fun z => (⟨b z, E z x⟩ : TangentBundle ((𝓡 q).prod (𝓡 (m + 1)))
        (openUnitBall q × openUnitBall (m + 1))) := by
  obtain ⟨A, hA⟩ : ∃ A : Z → 𝔸 →L[ℝ] 𝔸,
      A = fun z => handleTwist (ballCoords q m (b z)).1 (ballCoords q m (b z)).2 := ⟨_, rfl⟩
  have hAc : Continuous A := by
    rw [hA]
    exact (continuous_twist q m).comp hb
  have hAb : ∀ z, Bijective (A z) := fun z => by
    rw [hA]
    exact bijective_twist q m (b z)
  obtain ⟨E, h₁, h₂, h₃⟩ := exists_ballLift q m hb A hAc hAb
  refine ⟨E, h₁, fun z x => ?_, h₃⟩
  have h := h₂ z x
  rw [hA] at h
  exact h

end BallCoords

end Novikov.WallSurgery.Normal
