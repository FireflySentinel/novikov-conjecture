module

public import Novikov.WallSurgery.Tori.CobordismFace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

variable {k n : ℕ}

def discX (w : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i => w i.castSucc

def merDir (w : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin k) :=
  ‖discX w‖⁻¹ • discX w

def merSig (w : EuclideanSpace ℝ (Fin (k + 1))) : ℝ :=
  4 / Real.pi * Real.arctan (w (Fin.last k) / ‖discX w‖)

def merDep (w : EuclideanSpace ℝ (Fin (k + 1))) : ℝ := 2 * (1 - ‖w‖)

def merPt (v : EuclideanSpace ℝ (Fin k)) (σ s : ℝ) : EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ)
    (fun i => (1 - s / 2) * Real.cos (Real.pi * σ / 4) * v i)
    ((1 - s / 2) * Real.sin (Real.pi * σ / 4)))

@[simp] theorem merPt_last (v : EuclideanSpace ℝ (Fin k)) (σ s : ℝ) :
    merPt v σ s (Fin.last k) = (1 - s / 2) * Real.sin (Real.pi * σ / 4) := by
  simp [merPt]

theorem discX_merPt (v : EuclideanSpace ℝ (Fin k)) (σ s : ℝ) :
    discX (merPt v σ s) = ((1 - s / 2) * Real.cos (Real.pi * σ / 4)) • v := by
  ext i
  simp [merPt, discX]

theorem norm_sq_discX (w : EuclideanSpace ℝ (Fin (k + 1))) :
    ‖w‖ ^ 2 = ‖discX w‖ ^ 2 + w (Fin.last k) ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, discX]
  rw [Fin.sum_univ_castSucc]

theorem disc_ext {w w' : EuclideanSpace ℝ (Fin (k + 1))} (h : discX w = discX w')
    (hl : w (Fin.last k) = w' (Fin.last k)) : w = w' := by
  ext i
  induction i using Fin.lastCases with
  | last => exact hl
  | cast i => exact congrArg (fun z : EuclideanSpace ℝ (Fin k) => z i) h

theorem norm_merPt {v : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ = 1) (σ : ℝ) {s : ℝ} (hs : s ≤ 2) :
    ‖merPt v σ s‖ = 1 - s / 2 := by
  have h0 : (0 : ℝ) ≤ 1 - s / 2 := by linarith
  refine (sq_eq_sq₀ (norm_nonneg _) h0).1 ?_
  rw [norm_sq_discX, discX_merPt, merPt_last, norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs,
    mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]

theorem angle_mem {σ : ℝ} (h : |σ| < 2) :
    -(Real.pi / 2) < Real.pi * σ / 4 ∧ Real.pi * σ / 4 < Real.pi / 2 := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 h
  have hp := Real.pi_pos
  constructor <;> nlinarith

theorem cos_angle_pos {σ : ℝ} (h : |σ| < 2) : 0 < Real.cos (Real.pi * σ / 4) :=
  Real.cos_pos_of_mem_Ioo (angle_mem h)

theorem norm_discX_merPt {v : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ = 1) {σ s : ℝ}
    (hσ : |σ| < 2) (hs : s < 2) :
    ‖discX (merPt v σ s)‖ = (1 - s / 2) * Real.cos (Real.pi * σ / 4) := by
  rw [discX_merPt, norm_smul, hv, mul_one, Real.norm_of_nonneg]
  exact mul_nonneg (by linarith) (cos_angle_pos hσ).le

theorem norm_discX_merPt_pos {v : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ = 1) {σ s : ℝ}
    (hσ : |σ| < 2) (hs : s < 2) : 0 < ‖discX (merPt v σ s)‖ := by
  rw [norm_discX_merPt hv hσ hs]
  exact mul_pos (by linarith) (cos_angle_pos hσ)

theorem merDir_merPt {v : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ = 1) {σ s : ℝ}
    (hσ : |σ| < 2) (hs : s < 2) : merDir (merPt v σ s) = v := by
  have h := norm_discX_merPt_pos hv hσ hs
  rw [norm_discX_merPt hv hσ hs] at h
  rw [merDir, norm_discX_merPt hv hσ hs, discX_merPt, inv_smul_smul₀ h.ne']

theorem merDep_merPt {v : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ = 1) (σ : ℝ) {s : ℝ}
    (hs : s ≤ 2) : merDep (merPt v σ s) = s := by
  rw [merDep, norm_merPt hv σ hs]
  ring

theorem merSig_merPt {v : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ = 1) {σ s : ℝ}
    (hσ : |σ| < 2) (hs : s < 2) : merSig (merPt v σ s) = σ := by
  have h0 : (0 : ℝ) < 1 - s / 2 := by linarith
  have h : (1 - s / 2) * Real.sin (Real.pi * σ / 4) / ((1 - s / 2) * Real.cos (Real.pi * σ / 4)) =
      Real.tan (Real.pi * σ / 4) := by
    rw [mul_div_mul_left _ _ h0.ne', Real.tan_eq_sin_div_cos]
  obtain ⟨h₁, h₂⟩ := angle_mem hσ
  rw [merSig, merPt_last, norm_discX_merPt hv hσ hs, h, Real.arctan_tan h₁ h₂]
  field_simp

theorem norm_merDir {w : EuclideanSpace ℝ (Fin (k + 1))} (h : 0 < ‖discX w‖) :
    ‖merDir w‖ = 1 := by
  rw [merDir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h.ne']

theorem abs_merSig_lt (w : EuclideanSpace ℝ (Fin (k + 1))) : |merSig w| < 2 := by
  have hp := Real.pi_pos
  have h : |Real.arctan (w (Fin.last k) / ‖discX w‖)| < Real.pi / 2 :=
    abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  rw [merSig, abs_mul, abs_of_pos (div_pos (by norm_num) hp)]
  calc 4 / Real.pi * |Real.arctan (w (Fin.last k) / ‖discX w‖)|
      < 4 / Real.pi * (Real.pi / 2) := mul_lt_mul_of_pos_left h (div_pos (by norm_num) hp)
    _ = 2 := by
      field_simp
      norm_num

theorem merPt_mer {w : EuclideanSpace ℝ (Fin (k + 1))} (h : 0 < ‖discX w‖) :
    merPt (merDir w) (merSig w) (merDep w) = w := by
  set t := w (Fin.last k) / ‖discX w‖ with ht
  have hang : Real.pi * merSig w / 4 = Real.arctan t := by
    rw [merSig, ← ht]
    field_simp
  have hn : ‖w‖ = ‖discX w‖ * Real.sqrt (1 + t ^ 2) := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), norm_sq_discX, ht]
    field_simp
  have hs : (0 : ℝ) < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hd : 1 - merDep w / 2 = ‖w‖ := by
    rw [merDep]
    ring
  refine disc_ext ?_ ?_
  · rw [discX_merPt, hang, hd, Real.cos_arctan, hn, merDir, smul_smul]
    have e : ‖discX w‖ * Real.sqrt (1 + t ^ 2) * (1 / Real.sqrt (1 + t ^ 2)) *
        ‖discX w‖⁻¹ = 1 := by
      field_simp
    rw [e, one_smul]
  · rw [merPt_last, hang, hd, Real.sin_arctan, hn, ht]
    field_simp

end Novikov.WallSurgery.Tori
