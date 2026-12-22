module

public import Novikov.HomotopySphere.Framed.Obstruction.FramedParallel.Coordinates

@[expose] public section

noncomputable section

open Matrix Function Set Topology Filter Bundle Module Metric
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel)

variable {n m : ℕ} {M : OrientedHomotopySphere.{u} n}
  (DA : GaussDatum (closedModel n) M.space (m+1) (n+(m+1)))

def tubeFrameEquiv (x : M.space) :
    ((Fin n → ℝ) × (Fin (m+1) → ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n+(m+1))) :=
  (LinearEquiv.ofBijective (DA.toFun x).toLinearMap ⟨DA.injective x,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [finrank_prod, finrank_fin_fun, finrank_fin_fun, finrank_fin_fun])
      (f := (DA.toFun x).toLinearMap)).1 (DA.injective x)⟩).toContinuousLinearEquiv.trans
    (EuclideanSpace.equiv (Fin (n+(m+1))) ℝ).symm

theorem tubeFrameEquiv_apply (x : M.space) (z : (Fin n → ℝ) × (Fin (m+1) → ℝ)) :
    tubeFrameEquiv DA x z = (EuclideanSpace.equiv (Fin (n+(m+1))) ℝ).symm (DA.toFun x z) := rfl

def tubeFrameProj (x : M.space) :
    EuclideanSpace ℝ (Fin (n+(m+1))) →L[ℝ] EuclideanSpace ℝ (Fin (n+(m+1))) :=
  (tubeFrameEquiv DA x : _ →L[ℝ] EuclideanSpace ℝ (Fin (n+(m+1)))).comp ((frameKeep n m).comp
    ((tubeFrameEquiv DA x).symm : EuclideanSpace ℝ (Fin (n+(m+1))) →L[ℝ] _))

def tubeFrameRest (x : M.space) : EuclideanSpace ℝ (Fin (n+(m+1))) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (frameTail m).comp ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin (m+1) → ℝ)).comp
    ((tubeFrameEquiv DA x).symm : EuclideanSpace ℝ (Fin (n+(m+1))) →L[ℝ] _))

theorem tubeFrameProj_apply (x : M.space) (u : EuclideanSpace ℝ (Fin (n+(m+1)))) :
    tubeFrameProj DA x u = tubeFrameEquiv DA x (frameKeep n m ((tubeFrameEquiv DA x).symm u)) := rfl

theorem tubeFrameProj_mul_self (x : M.space) : tubeFrameProj DA x * tubeFrameProj DA x = tubeFrameProj DA x := by
  refine ContinuousLinearMap.ext fun u => ?_
  change tubeFrameProj DA x (tubeFrameProj DA x u) = tubeFrameProj DA x u
  rw [tubeFrameProj_apply, tubeFrameProj_apply, ContinuousLinearEquiv.symm_apply_apply,
    frameKeep_frameKeep]

theorem tubeFrameEquiv_symm_apply (x : M.space) (φ : OpenPartialHomeomorph M.space (Fin n → ℝ))
    (hd : (DA.chartMatrix M φ x).det ≠ 0) (u : EuclideanSpace ℝ (Fin (n+(m+1)))) :
    (tubeFrameEquiv DA x).symm u =
      (chartInverseDeriv M φ x ((appendEquiv n (m+1)).symm ((DA.chartMatrix M φ x)⁻¹ *ᵥ
          EuclideanSpace.equiv (Fin (n+(m+1))) ℝ u)).1,
        ((appendEquiv n (m+1)).symm ((DA.chartMatrix M φ x)⁻¹ *ᵥ
          EuclideanSpace.equiv (Fin (n+(m+1))) ℝ u)).2) := by
  apply (tubeFrameEquiv DA x).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, tubeFrameEquiv_apply]
  apply (EuclideanSpace.equiv (Fin (n+(m+1))) ℝ).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  have h6 : DA.chartMatrix M φ x *ᵥ ((DA.chartMatrix M φ x)⁻¹ *ᵥ
      EuclideanSpace.equiv (Fin (n+(m+1))) ℝ u) = EuclideanSpace.equiv (Fin (n+(m+1))) ℝ u := by
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd), one_mulVec]
  conv_lhs => rw [← h6]
  unfold GaussDatum.chartMatrix
  rw [LinearMap.toMatrix'_mulVec]
  rfl

def frameKeepMatrix (n m : ℕ) : Matrix (Fin (n+(m+1))) (Fin (n+(m+1))) ℝ :=
  LinearMap.toMatrix' (((appendEquiv n (m+1) : _ →L[ℝ] (Fin (n+(m+1)) → ℝ)).comp
    ((frameKeep n m).comp
      ((appendEquiv n (m+1)).symm : (Fin (n+(m+1)) → ℝ) →L[ℝ] _))).toLinearMap)

theorem frameKeepMatrix_mulVec (w : Fin (n+(m+1)) → ℝ) :
    frameKeepMatrix n m *ᵥ w =
      appendEquiv n (m+1) (frameKeep n m ((appendEquiv n (m+1)).symm w)) := by
  rw [frameKeepMatrix, LinearMap.toMatrix'_mulVec]
  rfl

theorem chartMatrix_mulVec_frameKeepMatrix (x : M.space)
    (φ : OpenPartialHomeomorph M.space (Fin n → ℝ)) (w : Fin (n+(m+1)) → ℝ) :
    DA.chartMatrix M φ x *ᵥ (frameKeepMatrix n m *ᵥ w) =
      DA.toFun x (frameKeep n m (chartInverseDeriv M φ x ((appendEquiv n (m+1)).symm w).1,
        ((appendEquiv n (m+1)).symm w).2)) := by
  rw [frameKeepMatrix_mulVec]
  unfold GaussDatum.chartMatrix
  rw [LinearMap.toMatrix'_mulVec]
  change DA.toFun x (chartInverseDeriv M φ x
      ((appendEquiv n (m+1)).symm (appendEquiv n (m+1)
        (frameKeep n m ((appendEquiv n (m+1)).symm w)))).1,
      ((appendEquiv n (m+1)).symm (appendEquiv n (m+1)
        (frameKeep n m ((appendEquiv n (m+1)).symm w)))).2) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

theorem tubeFrameProj_eq_chart (x : M.space) (φ : OpenPartialHomeomorph M.space (Fin n → ℝ))
    (hd : (DA.chartMatrix M φ x).det ≠ 0) :
    tubeFrameProj DA x = ((EuclideanSpace.equiv (Fin (n+(m+1))) ℝ).symm :
        (Fin (n+(m+1)) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n+(m+1)))).comp
      ((Matrix.toLin' (DA.chartMatrix M φ x * frameKeepMatrix n m *
          (DA.chartMatrix M φ x)⁻¹)).toContinuousLinearMap.comp
        (EuclideanSpace.equiv (Fin (n+(m+1))) ℝ :
          EuclideanSpace ℝ (Fin (n+(m+1))) →L[ℝ] (Fin (n+(m+1)) → ℝ))) := by
  refine ContinuousLinearMap.ext fun u => ?_
  change tubeFrameEquiv DA x (frameKeep n m ((tubeFrameEquiv DA x).symm u)) =
    (EuclideanSpace.equiv (Fin (n+(m+1))) ℝ).symm ((DA.chartMatrix M φ x * frameKeepMatrix n m *
      (DA.chartMatrix M φ x)⁻¹) *ᵥ EuclideanSpace.equiv (Fin (n+(m+1))) ℝ u)
  rw [tubeFrameEquiv_symm_apply DA x φ hd, tubeFrameEquiv_apply, ← mulVec_mulVec, ← mulVec_mulVec,
    chartMatrix_mulVec_frameKeepMatrix]

theorem tubeFrameRest_eq_chart (x : M.space) (φ : OpenPartialHomeomorph M.space (Fin n → ℝ))
    (hd : (DA.chartMatrix M φ x).det ≠ 0) :
    tubeFrameRest DA x = ((frameTail m).comp
        ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin (m+1) → ℝ)).comp
          ((appendEquiv n (m+1)).symm : (Fin (n+(m+1)) → ℝ) →L[ℝ] _))).comp
      ((Matrix.toLin' ((DA.chartMatrix M φ x)⁻¹)).toContinuousLinearMap.comp
        (EuclideanSpace.equiv (Fin (n+(m+1))) ℝ :
          EuclideanSpace ℝ (Fin (n+(m+1))) →L[ℝ] (Fin (n+(m+1)) → ℝ))) := by
  refine ContinuousLinearMap.ext fun u => ?_
  change frameTail m ((tubeFrameEquiv DA x).symm u).2 = frameTail m ((appendEquiv n (m+1)).symm
    ((DA.chartMatrix M φ x)⁻¹ *ᵥ EuclideanSpace.equiv (Fin (n+(m+1))) ℝ u)).2
  rw [tubeFrameEquiv_symm_apply DA x φ hd]

end Novikov.HomotopySphere
