module

public import Novikov.WallSurgery.Odd.FingerStraightGerm
public import Novikov.WallSurgery.Odd.Relations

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

def coordDerivative {M : Type u} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace (2*k+1)) M]
    (φ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k+1)) → M) :
    (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k+1))) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k+1)) :=
  tubeSplit k ∘ₗ (oddCoordinates k).symm.toContinuousLinearMap.toLinearMap ∘ₗ
    (show (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k+1))) →L[ℝ] (Fin (2*k+1) → ℝ) from
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k+1)))
        (manifoldModel (2*k+1)) φ 0).toLinearMap

theorem injective_tubeSplit : Injective (tubeSplit k) := fun x y h => by
  funext l
  obtain ⟨l,rfl⟩ := finSumFinEquiv.surjective l
  rcases l with l | l
  · exact congrArg (fun q => q.1 l) h
  · exact congrArg (fun q => q.2 l) h

theorem capSphereSign_eq (b : Bool) :
    capSphereSign k b = Even.sphereSign k (capSphere' b 0) *
      (SignType.sign (LinearMap.det (show F₂ →L[ℝ] F₂ from
        mfderiv 𝓘(ℝ, F₂) (𝓡 k) (capSphere' (d := k) b) 0).toLinearMap) : ℤ) := by
  let c : F₂ →L[ℝ] F₂ := mfderiv 𝓘(ℝ, F₂) (𝓡 k) (capSphere' (d := k) b) 0
  let Di : F₂ →L[ℝ] F₁ :=
    mfderiv (𝓡 (k+1-1)) 𝓘(ℝ, F₁) ((↑) : HandleSphere (k+1) → F₁) (capSphere' b 0)
  have hDi : fderiv ℝ (fun y : F₂ => (capSphere' b y : F₁)) 0 = Di.comp c := by
    have h := (((contMDiff_coe_handleSphere (k+1)).mdifferentiableAt (by simp) :
        MDifferentiableAt (𝓡 k) 𝓘(ℝ, F₁) ((↑) : HandleSphere (k+1) → F₁)
          (capSphere' b (0 : F₂))).hasMFDerivAt.comp (0 : F₂)
      (((contMDiff_capSphere' (d := k) b).mdifferentiableAt (by simp) :
        MDifferentiableAt 𝓘(ℝ, F₂) (𝓡 k) (capSphere' (d := k) b) 0).hasMFDerivAt)).mfderiv
    rw [mfderiv_eq_fderiv] at h
    exact h
  have hco : (LinearMap.toSpanSingleton ℝ _ (capSphere' b (0 : F₂) : F₁)).coprod
      (fderiv ℝ (fun y : F₂ => (capSphere' b y : F₁)) 0).toLinearMap =
      ((LinearMap.toSpanSingleton ℝ _ (capSphere' b (0 : F₂) : F₁)).coprod Di.toLinearMap) ∘ₗ
        ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap c.toLinearMap) := by
    rw [hDi]
    refine LinearMap.ext fun p => ?_
    rfl
  change capSphereSign k b = Even.sphereSign k (capSphere' b 0) *
    (SignType.sign (LinearMap.det c.toLinearMap) : ℤ)
  unfold capSphereSign Even.sphereSign
  rw [hco,← LinearMap.comp_assoc,LinearMap.det_comp,LinearMap.det_prodMap,LinearMap.det_id,
    one_mul,sign_mul,SignType.coe_mul]


end Novikov.WallSurgery.Odd
