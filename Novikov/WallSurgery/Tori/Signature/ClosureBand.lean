module

public import Novikov.WallSurgery.Tori.Signature.ClosureSphereInverse
public import Novikov.WallSurgery.Tori.CornerIntroduction

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

variable {k n q : ℕ}

def seamClamp (θ : ℝ) : ℝ := max (-(1 / 4)) (min θ (1 / 4))

theorem abs_seamClamp (θ : ℝ) : |seamClamp θ| ≤ 1 / 4 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

theorem seamClamp_eq {θ : ℝ} (h : |θ| ≤ 1 / 4) : seamClamp θ = θ := by
  obtain ⟨a, b⟩ := abs_le.1 h
  unfold seamClamp
  rw [min_eq_left b, max_eq_right a]

theorem cornerPoint_mem_band (v : HandleSphere k) {θ : ℝ} (h : |θ| ≤ 1 / 4) :
    cornerPoint v θ ∈ equatorBand k := by
  change |(cornerPoint v θ : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)| < Real.sin (Real.pi / 8)
  rw [cornerPoint_last]
  obtain ⟨a, b⟩ := abs_le.1 h
  have p := Real.pi_gt_three
  have s : Real.sin (1 / 4) < Real.sin (Real.pi / 8) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  refine abs_lt.2 ⟨?_, ?_⟩
  · have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := -(1 / 4)) (y := θ)
      (by linarith) (by linarith) a
    rw [Real.sin_neg] at this
    linarith
  · exact (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) b).trans_lt s

def seamBandPoint (v : HandleSphere k) (t : Fin n → ℝ) (θ r : ℝ) :
    collarDomain (k + 1) n (equatorBand k) :=
  ⟨(cornerPoint v (seamClamp θ), t, projIcc 0 1 zero_le_one (min r (1 / 4))),
    cornerPoint_mem_band v (abs_seamClamp θ), by
      change max 0 (min 1 (min r (1 / 4))) < 1
      exact max_lt zero_lt_one
        ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num)))⟩

theorem seamBandPoint_time {v : HandleSphere k} {t : Fin n → ℝ} {θ r : ℝ} (h0 : 0 ≤ r)
    (h : r ≤ 1 / 4) : ((seamBandPoint v t θ r).1.2.2 : ℝ) = r := by
  change (projIcc (0 : ℝ) 1 zero_le_one (min r (1 / 4)) : ℝ) = r
  rw [min_eq_left h, projIcc_of_mem zero_le_one ⟨h0, h.trans (by norm_num)⟩]

theorem seamBandPoint_val {v : HandleSphere k} {t : Fin n → ℝ} {θ r : ℝ} (hθ : |θ| ≤ 1 / 4)
    (h : r ≤ 1 / 4) : (seamBandPoint v t θ r).1 =
      (cornerPoint v θ, t, projIcc 0 1 zero_le_one r) := by
  change (cornerPoint v (seamClamp θ), t, projIcc 0 1 zero_le_one (min r (1 / 4))) = _
  rw [seamClamp_eq hθ, min_eq_left h]

end Novikov.WallSurgery.Tori
