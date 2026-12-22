module

public import Novikov.WallSurgery.Odd.FingerStraightTubeSign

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

private theorem mfderiv_precomp_zero {E E' H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] (J : ModelWithCorners ℝ E' H)
    [TopologicalSpace M] [ChartedSpace H M] (f : E → M) (T : E →L[ℝ] E)
    (hf : MDifferentiableAt 𝓘(ℝ, E) J f 0) :
    (show E →L[ℝ] E' from mfderiv 𝓘(ℝ, E) J (fun x => f (T x)) 0) =
      (show E →L[ℝ] E' from mfderiv 𝓘(ℝ, E) J f 0).comp T := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E) J f (T 0) := by rwa [T.map_zero]
  have h2 := mfderiv_comp (0 : E) h1 T.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv,T.fderiv,T.map_zero] at h2
  exact h2

theorem exists_framed_compatibility (P : DegreeOneNormalMap.{u} w U A ξ k z)
    (s s' : FramedTube U P.map k)
    (hs : IsFramedTube P.framing P.degreeOne.orientation (oddCoordinates k) s)
    (hs' : IsFramedTube P.framing P.degreeOne.orientation (oddCoordinates k) s')
    (T : (F₂ × F₁) →L[ℝ] F₂ × F₁) (hT : LinearMap.det T.toLinearMap < 0)
    (hor : P.degreeOne.orientation.sign (s' (capSphere' false 0,0)) =
      P.degreeOne.orientation.sign (s (capSphere' true 0,0))) :
    ∃ C : (F₂ × F₁) →L[ℝ] F₂ × F₁, 0 < C.det ∧
      (∀ v, (show (F₂ × F₁) →L[ℝ] (Fin (2*k+1) → ℝ) from
          mfderiv 𝓘(ℝ, F₂ × F₁) (manifoldModel (2*k+1))
            (fun ww => (s' (capPar false (T ww))).1.1) 0) v =
        (show (F₂ × F₁) →L[ℝ] (Fin (2*k+1) → ℝ) from
          mfderiv 𝓘(ℝ, F₂ × F₁) (manifoldModel (2*k+1)) (fun ww => (s (capPar true ww)).1.1) 0)
            (C v)) ∧
      Injective (mfderiv 𝓘(ℝ, F₂ × F₁) (manifoldModel (2*k+1))
        (fun ww => (s (capPar true ww)).1.1) 0) := by
  let j₂ (ww : F₂ × F₁) : P.manifold := (s (capPar true ww)).1.1
  let g₂ (ww : F₂ × F₁) : P.manifold := (s' (capPar false (T ww))).1.1
  have hDj := sign_det_coordDerivative_capPar P s hs true
  have hDg := sign_det_coordDerivative_capPar P s' hs' false
  have hDg2 : coordDerivative g₂ =
      coordDerivative (fun ww => (s' (capPar false ww)).1.1) ∘ₗ T.toLinearMap := by
    have h : (show (F₂ × F₁) →L[ℝ] (Fin (2*k+1) → ℝ) from
        mfderiv 𝓘(ℝ, F₂ × F₁) (manifoldModel (2*k+1)) g₂ 0) =
        (show (F₂ × F₁) →L[ℝ] (Fin (2*k+1) → ℝ) from mfderiv 𝓘(ℝ, F₂ × F₁)
          (manifoldModel (2*k+1)) (fun ww => (s' (capPar false ww)).1.1) 0).comp T := by
      exact mfderiv_precomp_zero (manifoldModel (2*k+1)) (fun ww => (s' (capPar false ww)).1.1) T
        (((hs'.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff).comp
          (contMDiff_capPar (d := k) (m := k) false)).mdifferentiableAt (by simp))
    change tubeSplit k ∘ₗ (oddCoordinates k).symm.toContinuousLinearMap.toLinearMap ∘ₗ
      (show (F₂ × F₁) →L[ℝ] (Fin (2*k+1) → ℝ) from
        mfderiv 𝓘(ℝ, F₂ × F₁) (manifoldModel (2*k+1)) g₂ 0).toLinearMap = _
    rw [h]
    rfl
  have hjinj : Injective (mfderiv 𝓘(ℝ, F₂ × F₁) (manifoldModel (2*k+1)) j₂ 0) := by
    have h := (mfderiv_comp ((0,0) : F₂ × F₁)
      (hs.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp) :
        MDifferentiableAt (tubeModel (k+1) k) (manifoldModel (2*k+1)) (fun p => (s p).1.1)
          (capPar true ((0,0) : F₂ × F₁)))
      (hasMFDerivAt_capPar (k := k) true).mdifferentiableAt)
    change Injective (mfderiv 𝓘(ℝ, F₂ × F₁) (manifoldModel (2*k+1))
      ((fun p => (s p).1.1) ∘ capPar true) (0,0))
    rw [h,(hasMFDerivAt_capPar (k := k) true).mfderiv]
    refine (hs.isSmoothOpenEmbedding.isLocalDiffeomorph _
      |>.mfderivToContinuousLinearEquiv (by simp)).injective.comp fun x y h => ?_
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (injective_mfderiv_capSphere (k := k) true h1) h2
  have hDinj : Injective (coordDerivative j₂) :=
    injective_tubeSplit.comp ((oddCoordinates k).symm.injective.comp hjinj)
  have hjdet : LinearMap.det (coordDerivative j₂) ≠ 0 :=
    (LinearEquiv.ofInjectiveEndo (coordDerivative j₂) hDinj).isUnit_det'.ne_zero
  have hTdet : (SignType.sign (LinearMap.det T.toLinearMap) : ℤ) = -1 := by
    rw [sign_neg hT]
    rfl
  have hsame : (SignType.sign (LinearMap.det (coordDerivative g₂)) : ℤ) =
      (SignType.sign (LinearMap.det (coordDerivative j₂)) : ℤ) := by
    rw [hDg2,LinearMap.det_comp,sign_mul,SignType.coe_mul,hTdet,hDg.1,hor]
    refine Eq.trans ?_ hDj.1.symm
    rw [capSphereSign_true]
    ring
  let C : (F₂ × F₁) →ₗ[ℝ] F₂ × F₁ :=
    (LinearEquiv.ofInjectiveEndo (coordDerivative j₂) hDinj).symm.toLinearMap ∘ₗ
      coordDerivative g₂
  have hDC : coordDerivative j₂ ∘ₗ C = coordDerivative g₂ := LinearMap.ext fun v =>
    (LinearEquiv.ofInjectiveEndo (coordDerivative j₂) hDinj).apply_symm_apply
      (coordDerivative g₂ v)
  have hCdet : 0 < LinearMap.det C := by
    have h := congrArg LinearMap.det hDC
    rw [LinearMap.det_comp] at h
    have h2 : SignType.sign (LinearMap.det (coordDerivative g₂)) =
        SignType.sign (LinearMap.det (coordDerivative j₂)) := by
      have h3 : Injective fun s : SignType => (s : ℤ) := by
        intro a b h
        cases a <;> cases b <;> first | rfl | (simp at h)
      exact h3 hsame
    rcases lt_or_gt_of_ne hjdet with hn | hp
    · rw [sign_neg hn,sign_eq_neg_one_iff,← h] at h2
      exact pos_of_mul_neg_right h2 hn.le
    · rw [sign_pos hp,sign_eq_one_iff,← h] at h2
      exact pos_of_mul_pos_right h2 hp.le
  refine ⟨C.toContinuousLinearMap,hCdet,fun v => ?_,hjinj⟩
  have h : coordDerivative j₂ (C v) = coordDerivative g₂ v := DFunLike.congr_fun hDC v
  have h' : (oddCoordinates k).symm ((show (F₂ × F₁) →L[ℝ] (Fin (2*k+1) → ℝ) from
      mfderiv 𝓘(ℝ, F₂ × F₁) (manifoldModel (2*k+1)) j₂ 0) (C v)) =
      (oddCoordinates k).symm ((show (F₂ × F₁) →L[ℝ] (Fin (2*k+1) → ℝ) from
        mfderiv 𝓘(ℝ, F₂ × F₁) (manifoldModel (2*k+1)) g₂ 0) v) := injective_tubeSplit h
  exact ((oddCoordinates k).symm.injective h').symm


end Novikov.WallSurgery.Odd
