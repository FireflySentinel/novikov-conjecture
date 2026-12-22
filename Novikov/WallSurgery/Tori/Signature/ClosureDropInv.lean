module

public import Novikov.WallSurgery.Tori.Signature.ClosureDrop

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

variable {k n q : ℕ}

theorem cornerPoint_dropPoint (v0 : HandleSphere k) (u : HandleSphere (k + 1))
    (h : |(u : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)| < 1) :
    cornerPoint (dropPoint v0 u)
      (Real.arcsin ((u : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k))) = u := by
  have ne := headPart_ne_zero h
  have hc : Real.cos (Real.arcsin ((u : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k))) =
      ‖headPart (u : EuclideanSpace ℝ (Fin (k + 1)))‖ := by
    rw [Real.cos_arcsin, ← norm_headPart_sq u, Real.sqrt_sq (norm_nonneg _)]
  have hd : (dropPoint v0 u : EuclideanSpace ℝ (Fin k)) =
      ‖headPart (u : EuclideanSpace ℝ (Fin (k + 1)))‖⁻¹ • headPart u := by
    unfold dropPoint
    rw [dite_eq_right ne]
  have e1 := headPart_cornerPoint (dropPoint v0 u)
    (Real.arcsin ((u : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)))
  rw [hc, hd, smul_inv_smul₀ (norm_ne_zero_iff.2 ne)] at e1
  have e2 := cornerPoint_last (dropPoint v0 u)
    (Real.arcsin ((u : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)))
  rw [Real.sin_arcsin (abs_le.1 h.le).1 (abs_le.1 h.le).2] at e2
  refine Subtype.ext (PiLp.ext fun i => ?_)
  induction i using Fin.lastCases with
  | last => exact e2
  | cast i =>
    have e := congrArg (fun w : EuclideanSpace ℝ (Fin k) => w i) e1
    simp only [headPart, PiLp.toLp_apply] at e
    exact e

end Novikov.WallSurgery.Tori
