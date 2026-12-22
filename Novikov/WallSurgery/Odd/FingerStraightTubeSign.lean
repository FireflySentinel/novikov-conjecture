module

public import Novikov.WallSurgery.Odd.FingerStraightSign

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology MulOpposite
open Novikov.SmoothCobordism (HandleSphere CompactManifold)
open Novikov.SmoothCobordism.Slide
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover Orientation)
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Odd

universe u v

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover π Y} {ξ : ProjectionBundle Y} {k : ℕ}
  {z : OAI.Topology.SingularHomology.Chains ℤ U.space (2 * k + 1)} {ι : Type*}

local notation "w" => (1 : π →* ℤˣ)

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

theorem sign_det_coordDerivative_capPar (P : DegreeOneNormalMap.{u} w U A ξ k z)
    (s : FramedTube U P.map k)
    (hs : IsFramedTube P.framing P.degreeOne.orientation (oddCoordinates k) s) (b : Bool) :
    (SignType.sign (LinearMap.det (coordDerivative fun ww => (s (capPar b ww)).1.1)) : ℤ) =
      P.degreeOne.orientation.sign (s (capSphere' b 0,0)) * capSphereSign k b ∧
    capSphereSign k b ≠ 0 := by
  let X : (F₂ × F₁) →L[ℝ] (Fin (2*k+1) → ℝ) :=
    mfderiv (tubeModel (k+1) k) (manifoldModel (2*k+1)) (fun p => (s p).1.1)
      (capSphere' b 0,0)
  let c : F₂ →L[ℝ] F₂ := mfderiv 𝓘(ℝ, F₂) (𝓡 k) (capSphere' (d := k) b) 0
  have hX : (show (F₂ × F₁) →L[ℝ] (Fin (2*k+1) → ℝ) from mfderiv 𝓘(ℝ, F₂ × F₁)
      (manifoldModel (2*k+1)) (fun ww => (s (capPar b ww)).1.1) 0) =
      X.comp ((c.comp (ContinuousLinearMap.fst ℝ F₂ F₁)).prod
        (ContinuousLinearMap.snd ℝ F₂ F₁)) := by
    have h := (((hs.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff.mdifferentiableAt
      (by simp) : MDifferentiableAt (tubeModel (k+1) k) (manifoldModel (2*k+1))
        (fun p => (s p).1.1) (capPar b ((0,0) : F₂ × F₁))).hasMFDerivAt).comp
      ((0,0) : F₂ × F₁) (hasMFDerivAt_capPar (k := k) b)).mfderiv
    exact h
  let Y : (F₂ × F₁) →ₗ[ℝ] F₂ × F₁ :=
    tubeSplit k ∘ₗ (oddCoordinates k).symm.toContinuousLinearMap.toLinearMap ∘ₗ X.toLinearMap
  have hDY : coordDerivative (fun ww => (s (capPar b ww)).1.1) =
      Y ∘ₗ (c.toLinearMap.prodMap (LinearMap.id : F₁ →ₗ[ℝ] F₁)) := by
    unfold coordDerivative
    rw [hX]
    rfl
  have hdet : LinearMap.det (coordDerivative fun ww => (s (capPar b ww)).1.1) =
      LinearMap.det Y * LinearMap.det c.toLinearMap := by
    rw [hDY,LinearMap.det_comp,LinearMap.det_prodMap,LinearMap.det_id,mul_one]
  have hcs : capSphereSign k b = Even.sphereSign k (capSphere' b 0) *
      (SignType.sign (LinearMap.det c.toLinearMap) : ℤ) := capSphereSign_eq b
  have hts : (P.degreeOne.orientation.sign (s (capSphere' b 0,0)) : ℤ) *
      Even.sphereSign k (capSphere' b 0) * (SignType.sign (LinearMap.det Y) : ℤ) = 1 :=
    hs.tubeSign_eq (capSphere' b 0)
  have hc : LinearMap.det c.toLinearMap ≠ 0 := by
    have hi : Injective c.toLinearMap := injective_mfderiv_capSphere (k := k) b
    exact (LinearEquiv.ofInjectiveEndo c.toLinearMap hi).isUnit_det'.ne_zero
  have ho : (P.degreeOne.orientation.sign (s (capSphere' b 0,0)) : ℤ) = 1 ∨
      (P.degreeOne.orientation.sign (s (capSphere' b 0,0)) : ℤ) = -1 := by
    rcases Int.units_eq_one_or (P.degreeOne.orientation.sign (s (capSphere' b 0,0))) with h | h
    · exact Or.inl (by rw [h]; rfl)
    · exact Or.inr (by rw [h]; rfl)
  have hss : Even.sphereSign k (capSphere' b 0) = 1 ∨
      Even.sphereSign k (capSphere' b 0) = -1 :=
    Int.eq_one_or_neg_one_of_mul_eq_one (v := (P.degreeOne.orientation.sign
      (s (capSphere' b 0,0)) : ℤ) * (SignType.sign (LinearMap.det Y) : ℤ)) (by rw [← hts]; ring)
  have hsc : (SignType.sign (LinearMap.det c.toLinearMap) : ℤ) = 1 ∨
      (SignType.sign (LinearMap.det c.toLinearMap) : ℤ) = -1 := by
    rcases lt_or_gt_of_ne hc with h | h
    · exact Or.inr (by rw [sign_neg h]; rfl)
    · exact Or.inl (by rw [sign_pos h]; rfl)
  refine ⟨?_,?_⟩
  · have hy : (SignType.sign (LinearMap.det Y) : ℤ) =
        (P.degreeOne.orientation.sign (s (capSphere' b 0,0)) : ℤ) *
          Even.sphereSign k (capSphere' b 0) := by
      rcases ho with h1 | h1 <;> rcases hss with h2 | h2 <;>
        · rw [h1,h2] at hts
          rw [h1,h2]
          omega
    rw [hdet,sign_mul,SignType.coe_mul,hcs,hy,mul_assoc]
  · rw [hcs]
    rcases hss with h2 | h2 <;> rcases hsc with h3 | h3 <;> rw [h2,h3] <;> norm_num


end Novikov.WallSurgery.Odd
