module

public import Novikov.HomotopySphere.EvenSurgery.Disjoint.LocalIntersection
public import Novikov.PositiveDeterminantPath

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Module unitInterval
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (HandleSphere)
open SmoothCobordism.Whitney SmoothCobordism.Slide SmoothCobordism.Slide.Inverse

universe u

variable (q : ℕ)

local notation "𝔼" => EuclideanSpace ℝ (Fin (q + 2))

local notation "ℙ" => Fin (q + 2) → ℝ

def reflectCoordinate : ℙ →L[ℝ] ℙ :=
  LinearMap.toContinuousLinearMap
    (Matrix.toLin' (Matrix.diagonal (Function.update (fun _ => (1 : ℝ)) 0 (-1))))

theorem reflectCoordinate_apply (v : ℙ) (i : Fin (q + 2)) :
    reflectCoordinate q v i = Function.update (fun _ => (1 : ℝ)) 0 (-1) i * v i := by
  change Matrix.toLin' (Matrix.diagonal (Function.update (fun _ => (1 : ℝ)) 0 (-1))) v i = _
  rw [Matrix.toLin'_apply, Matrix.mulVec_diagonal]

theorem norm_reflectCoordinate (v : ℙ) : ‖reflectCoordinate q v‖ = ‖v‖ := by
  have h (w : ℙ) : ‖reflectCoordinate q w‖ ≤ ‖w‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    rw [reflectCoordinate_apply, norm_mul]
    have h1 : ‖Function.update (fun _ : Fin (q + 2) => (1 : ℝ)) 0 (-1) i‖ = 1 := by
      rcases eq_or_ne i 0 with rfl | hi
      · rw [Function.update_self, norm_neg, norm_one]
      · rw [Function.update_of_ne hi, norm_one]
    rw [h1, one_mul]
    exact norm_le_pi_norm w i
  have h2 : reflectCoordinate q (reflectCoordinate q v) = v := funext fun i => by
    rw [reflectCoordinate_apply, reflectCoordinate_apply]
    rcases eq_or_ne i 0 with rfl | hi
    · rw [Function.update_self]
      ring
    · rw [Function.update_of_ne hi]
      ring
  refine le_antisymm (h v) ?_
  conv_lhs => rw [← h2]
  exact h _

theorem det_reflectCoordinate : (reflectCoordinate q).det = -1 := by
  change LinearMap.det (Matrix.toLin' (Matrix.diagonal
    (Function.update (fun _ => (1 : ℝ)) 0 (-1)))) = -1
  rw [LinearMap.det_toLin', Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _),
    Finset.prod_const_one, mul_one]

theorem punctureMap_reflectCoordinate :
    PunctureMap ⟨reflectCoordinate q, (reflectCoordinate q).continuous⟩ := fun v hv h => hv (by
  have h' := congrArg norm h
  change ‖reflectCoordinate q v‖ = ‖(0 : ℙ)‖ at h'
  rw [norm_reflectCoordinate, norm_zero, norm_eq_zero] at h'
  exact h')

theorem localDegree_reflectCoordinate :
    localDegree ⟨reflectCoordinate q, (reflectCoordinate q).continuous⟩
      (punctureMap_reflectCoordinate q) = -1 := by
  have h := localDegree_eq_sign_det_linear (n := q + 1) (reflectCoordinate q)
    (by rw [det_reflectCoordinate]; norm_num)
    ⟨reflectCoordinate q, (reflectCoordinate q).continuous⟩ (punctureMap_reflectCoordinate q)
    (fun _ => rfl)
  rw [h, det_reflectCoordinate, sign_neg (by norm_num : (-1 : ℝ) < 0)]
  rfl

def reflectSphere : 𝔼 →L[ℝ] 𝔼 :=
  ((chartEquiv q).symm : ℙ →L[ℝ] 𝔼).comp ((reflectCoordinate q).comp (chartEquiv q : 𝔼 →L[ℝ] ℙ))

theorem det_reflectSphere : LinearMap.det (reflectSphere q : 𝔼 →ₗ[ℝ] 𝔼) = -1 := by
  have h := LinearMap.det_conj (reflectCoordinate q : ℙ →ₗ[ℝ] ℙ)
    (chartEquiv q).symm.toLinearEquiv
  have e : (reflectSphere q : 𝔼 →ₗ[ℝ] 𝔼) =
      ((chartEquiv q).symm.toLinearEquiv : ℙ →ₗ[ℝ] 𝔼) ∘ₗ (reflectCoordinate q : ℙ →ₗ[ℝ] ℙ) ∘ₗ
        ((chartEquiv q).symm.toLinearEquiv.symm : 𝔼 →ₗ[ℝ] ℙ) := rfl
  rw [e, h]
  exact det_reflectCoordinate q

theorem shrink_reflectCoordinate (ε : ℝ) (v : ℙ) :
    reflectSphere q (shrink q ε v) = shrink q ε (reflectCoordinate q v) := by
  change (chartEquiv q).symm (reflectCoordinate q
      (chartEquiv q ((chartEquiv q).symm (shrinkPi q ε v)))) =
    (chartEquiv q).symm (shrinkPi q ε (reflectCoordinate q v))
  rw [ContinuousLinearEquiv.apply_symm_apply]
  congr 1
  change reflectCoordinate q ((ε / Real.sqrt (1 + ‖v‖ ^ 2)) • v) =
    (ε / Real.sqrt (1 + ‖reflectCoordinate q v‖ ^ 2)) • reflectCoordinate q v
  rw [map_smul, norm_reflectCoordinate]

end Novikov.HomotopySphere.EvenSurgery
