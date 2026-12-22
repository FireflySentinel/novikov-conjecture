module

public import Novikov.WallSurgery.Tori.Signature.ClosureDef

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

variable {k n q : ℕ}

def headPart (u : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i => u i.castSucc

theorem continuous_headPart : Continuous (headPart (k := k)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => PiLp.continuous_apply 2 _ i.castSucc)

theorem norm_headPart_sq (u : HandleSphere (k + 1)) :
    ‖headPart (u : EuclideanSpace ℝ (Fin (k + 1)))‖ ^ 2 =
      1 - (u : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) ^ 2 := by
  have h : ‖(u : EuclideanSpace ℝ (Fin (k + 1)))‖ ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm.1 u.2, one_pow]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc] at h
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [headPart, PiLp.toLp_apply]
  linarith

theorem headPart_ne_zero {u : HandleSphere (k + 1)}
    (h : |(u : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)| < 1) :
    headPart (u : EuclideanSpace ℝ (Fin (k + 1))) ≠ 0 := by
  intro z
  have e := norm_headPart_sq u
  rw [z, norm_zero] at e
  have := (sq_lt_one_iff_abs_lt_one _).2 h
  linarith

end Novikov.WallSurgery.Tori
