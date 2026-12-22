module

public import Novikov.WallSurgery.Tori.Signature.ClosureSphere
public import Novikov.WallSurgery.Tori.Signature.ClosureCorner

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

variable {k n q : ℕ}

theorem headPart_cornerPoint (v : HandleSphere k) (θ : ℝ) :
    headPart (cornerPoint v θ : EuclideanSpace ℝ (Fin (k + 1))) =
      Real.cos θ • (v : EuclideanSpace ℝ (Fin k)) := by
  refine PiLp.ext fun i => ?_
  simp only [headPart, cornerPoint_coe, cornerCoords, PiLp.toLp_apply, Fin.snoc_castSucc,
    PiLp.smul_apply, smul_eq_mul]

def dropPoint (v0 : HandleSphere k) (u : HandleSphere (k + 1)) : HandleSphere k :=
  if h : headPart (u : EuclideanSpace ℝ (Fin (k + 1))) = 0 then v0
  else ⟨‖headPart (u : EuclideanSpace ℝ (Fin (k + 1)))‖⁻¹ •
      headPart (u : EuclideanSpace ℝ (Fin (k + 1))), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩

theorem dropPoint_cornerPoint (v0 v : HandleSphere k) {θ : ℝ} (h : |θ| < Real.pi / 2) :
    dropPoint v0 (cornerPoint v θ) = v := by
  have c : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo (abs_lt.1 h)
  have hv : ‖(v : EuclideanSpace ℝ (Fin k))‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
  have e := headPart_cornerPoint v θ
  have ne : headPart (cornerPoint v θ : EuclideanSpace ℝ (Fin (k + 1))) ≠ 0 := by
    rw [e]
    refine smul_ne_zero c.ne' fun z => ?_
    rw [z, norm_zero] at hv
    exact zero_ne_one hv
  unfold dropPoint
  rw [dite_eq_right ne]
  refine Subtype.ext ?_
  change ‖headPart (cornerPoint v θ : EuclideanSpace ℝ (Fin (k + 1)))‖⁻¹ •
    headPart (cornerPoint v θ : EuclideanSpace ℝ (Fin (k + 1))) = (v : EuclideanSpace ℝ (Fin k))
  rw [e, norm_smul, hv, mul_one, Real.norm_of_nonneg c.le, inv_smul_smul₀ c.ne']

end Novikov.WallSurgery.Tori
