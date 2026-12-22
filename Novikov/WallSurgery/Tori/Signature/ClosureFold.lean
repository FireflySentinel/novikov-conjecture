module

public import Novikov.WallSurgery.Tori.Signature.Gluing
public import Novikov.HomotopySphere.Collar
public import Novikov.SmoothStructure.Collar.Boundary
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

@[expose] public section

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff NNReal

namespace Novikov.WallSurgery.Tori

open Novikov.HomotopySphere
open SmoothCobordism (closedModel)
open Novikov.LefschetzDuality

def upperRoot (z : ℂ) : ℂ :=
  if 0 ≤ (z ^ (2⁻¹ : ℂ)).im then z ^ (2⁻¹ : ℂ) else -(z ^ (2⁻¹ : ℂ))

theorem cpow_half_sq (z : ℂ) : (z ^ (2⁻¹ : ℂ)) ^ 2 = z :=
  Complex.cpow_nat_inv_pow z two_ne_zero

theorem upperRoot_sq (z : ℂ) : upperRoot z ^ 2 = z := by
  unfold upperRoot
  split_ifs
  · exact cpow_half_sq z
  · rw [neg_sq, cpow_half_sq]

theorem upperRoot_im (z : ℂ) : 0 ≤ (upperRoot z).im := by
  unfold upperRoot
  split_ifs with h
  · exact h
  · rw [Complex.neg_im]
    linarith

theorem cpow_half_of_re_pos {q : ℂ} (hq : 0 < q.re) : (q ^ 2) ^ (2⁻¹ : ℂ) = q := by
  have h := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hq))
  exact Complex.pow_cpow_ofNat_inv h.1 h.2.le

theorem upperRoot_eq {q z : ℂ} (hz : q ^ 2 = z) (hq : 0 < q.im ∨ q.im = 0 ∧ 0 ≤ q.re) :
    upperRoot z = q := by
  have h : upperRoot z ^ 2 = q ^ 2 := by rw [upperRoot_sq, hz]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · exact h
  have im := upperRoot_im z
  rw [h, Complex.neg_im] at im
  have q0 : q.im = 0 := by
    rcases hq with hq | hq
    · linarith
    · exact hq.1
  have qr : 0 ≤ q.re := by
    rcases hq with hq | hq
    · linarith
    · exact hq.2
  have e : q = ((q.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [q0])
  rcases eq_or_lt_of_le qr with r | r
  · have : q = 0 := by rw [e, ← r, Complex.ofReal_zero]
    rw [h, this, neg_zero]
  have c : z ^ (2⁻¹ : ℂ) = q := by rw [← hz, cpow_half_of_re_pos r]
  unfold upperRoot
  rw [c, ite_eq_left (le_of_eq q0.symm)]

def flatten (ε x : ℝ) : ℝ := ε * x / Real.sqrt (1 + x ^ 2)

def unflatten (ε t : ℝ) : ℝ := t / Real.sqrt (ε ^ 2 - t ^ 2)

theorem contDiff_flatten (ε : ℝ) : ContDiff ℝ ∞ (flatten ε) :=
  (contDiff_const.mul contDiff_id).div
    ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun x =>
      (show (0 : ℝ) < 1 + x ^ 2 by positivity).ne')
    fun x => (Real.sqrt_pos.2 (show (0 : ℝ) < 1 + x ^ 2 by positivity)).ne'

theorem abs_flatten_lt {ε : ℝ} (hε : 0 < ε) (x : ℝ) : |flatten ε x| < ε := by
  have h : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [flatten, abs_div, abs_mul, abs_of_pos hε, abs_of_pos h, div_lt_iff₀ h]
  refine mul_lt_mul_of_pos_left ?_ hε
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)

theorem flatten_nonneg {ε x : ℝ} (hε : 0 ≤ ε) (hx : 0 ≤ x) : 0 ≤ flatten ε x :=
  div_nonneg (mul_nonneg hε hx) (Real.sqrt_nonneg _)

theorem flatten_eq_zero_iff {ε x : ℝ} (hε : 0 < ε) : flatten ε x = 0 ↔ x = 0 := by
  have h : Real.sqrt (1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [flatten, div_eq_zero_iff, or_iff_left h, mul_eq_zero, or_iff_right hε.ne']

theorem unflatten_flatten {ε : ℝ} (hε : 0 < ε) (x : ℝ) : unflatten ε (flatten ε x) = x := by
  have h : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h2 : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have e : ε ^ 2 - flatten ε x ^ 2 = (ε / Real.sqrt (1 + x ^ 2)) ^ 2 := by
    rw [flatten, div_pow, div_pow, h2]
    field_simp
    ring
  rw [unflatten, e, Real.sqrt_sq (by positivity), flatten]
  field_simp

theorem flatten_unflatten {ε t : ℝ} (hε : 0 < ε) (ht : |t| < ε) : flatten ε (unflatten ε t) = t := by
  have p : 0 < ε ^ 2 - t ^ 2 := by
    have h := abs_lt.1 ht
    nlinarith
  have h : 0 < Real.sqrt (ε ^ 2 - t ^ 2) := Real.sqrt_pos.2 p
  have h2 : Real.sqrt (ε ^ 2 - t ^ 2) ^ 2 = ε ^ 2 - t ^ 2 := Real.sq_sqrt p.le
  have e : 1 + unflatten ε t ^ 2 = (ε / Real.sqrt (ε ^ 2 - t ^ 2)) ^ 2 := by
    rw [unflatten, div_pow, div_pow, h2]
    field_simp
    ring
  rw [flatten, e, Real.sqrt_sq (by positivity), unflatten]
  field_simp

theorem contDiffAt_unflatten {ε t : ℝ} (ht : |t| < ε) :
    ContDiffAt ℝ ∞ (unflatten ε) t := by
  have p : 0 < ε ^ 2 - t ^ 2 := by
    have h := abs_lt.1 ht
    nlinarith
  exact contDiffAt_id.div ((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt p.ne')
    (Real.sqrt_pos.2 p).ne'

def squash (ρ : ℝ) (z : ℂ) : ℂ := (ρ / Real.sqrt (1 + ‖z‖ ^ 2)) • z

def unsquash (ρ : ℝ) (z : ℂ) : ℂ := (Real.sqrt (ρ ^ 2 - ‖z‖ ^ 2))⁻¹ • z

theorem contDiff_squash (ρ : ℝ) : ContDiff ℝ ∞ (squash ρ) :=
  (contDiff_const.div ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun z =>
    (show (0 : ℝ) < 1 + ‖z‖ ^ 2 by positivity).ne') fun z =>
      (Real.sqrt_pos.2 (show (0 : ℝ) < 1 + ‖z‖ ^ 2 by positivity)).ne').smul contDiff_id

theorem norm_squash {ρ : ℝ} (hρ : 0 < ρ) (z : ℂ) : ‖squash ρ z‖ = flatten ρ ‖z‖ := by
  rw [squash, norm_smul, Real.norm_of_nonneg (div_nonneg hρ.le (Real.sqrt_nonneg _)), flatten,
    div_mul_eq_mul_div]

theorem norm_squash_lt {ρ : ℝ} (hρ : 0 < ρ) (z : ℂ) : ‖squash ρ z‖ < ρ := by
  rw [norm_squash hρ]
  exact lt_of_abs_lt (abs_flatten_lt hρ _)

theorem unsquash_squash {ρ : ℝ} (hρ : 0 < ρ) (z : ℂ) : unsquash ρ (squash ρ z) = z := by
  have h : 0 < Real.sqrt (1 + ‖z‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h2 : Real.sqrt (1 + ‖z‖ ^ 2) ^ 2 = 1 + ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)
  have e : ρ ^ 2 - ‖squash ρ z‖ ^ 2 = (ρ / Real.sqrt (1 + ‖z‖ ^ 2)) ^ 2 := by
    rw [norm_squash hρ, flatten, div_pow, div_pow, h2]
    field_simp
    ring
  rw [unsquash, e, Real.sqrt_sq (by positivity), squash, smul_smul,
    inv_mul_cancel₀ (div_pos hρ h).ne', one_smul]

theorem squash_unsquash {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : ‖z‖ < ρ) :
    squash ρ (unsquash ρ z) = z := by
  have p : 0 < ρ ^ 2 - ‖z‖ ^ 2 := by
    have := norm_nonneg z
    nlinarith
  have h : 0 < Real.sqrt (ρ ^ 2 - ‖z‖ ^ 2) := Real.sqrt_pos.2 p
  have h2 : Real.sqrt (ρ ^ 2 - ‖z‖ ^ 2) ^ 2 = ρ ^ 2 - ‖z‖ ^ 2 := Real.sq_sqrt p.le
  have n : ‖unsquash ρ z‖ = ‖z‖ / Real.sqrt (ρ ^ 2 - ‖z‖ ^ 2) := by
    rw [unsquash, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)),
      inv_mul_eq_div]
  have e : 1 + ‖unsquash ρ z‖ ^ 2 = (ρ / Real.sqrt (ρ ^ 2 - ‖z‖ ^ 2)) ^ 2 := by
    rw [n, div_pow, div_pow, h2]
    field_simp
    ring
  rw [squash, e, Real.sqrt_sq (by positivity), unsquash, smul_smul]
  have c : ρ / (ρ / Real.sqrt (ρ ^ 2 - ‖z‖ ^ 2)) * (Real.sqrt (ρ ^ 2 - ‖z‖ ^ 2))⁻¹ = 1 := by
    field_simp
  rw [c, one_smul]

theorem contDiffAt_unsquash {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : ‖z‖ < ρ) :
    ContDiffAt ℝ ∞ (unsquash ρ) z := by
  have p : 0 < ρ ^ 2 - ‖z‖ ^ 2 := by
    have := norm_nonneg z
    nlinarith
  exact (((contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt p.ne').inv
    (Real.sqrt_pos.2 p).ne').smul contDiffAt_id

def timeLine (t : ℝ) : EuclideanHalfSpace 1 := halfLine (max t 0) (le_max_right _ _)

theorem timeLine_coordinate (t : ℝ) : (timeLine t).1 0 = max t 0 := rfl

theorem continuous_timeLine : Continuous timeLine :=
  Continuous.subtype_mk (contMDiff_timeCoordinate.continuous.comp
    (continuous_id.max continuous_const)) _

theorem timeLine_coordinate_self (s : EuclideanHalfSpace 1) : timeLine (s.1 0) = s := by
  refine Subtype.ext (PiLp.ext fun j => ?_)
  rw [Subsingleton.elim j 0]
  exact max_eq_left s.2

theorem contMDiffOn_timeLine : ContMDiffOn 𝓘(ℝ) (𝓡∂ 1) ∞ timeLine (Ici 0) := by
  refine contMDiff_halfLine (contMDiff_timeCoordinate.contMDiffOn.congr fun t ht => ?_)
  change timeCoordinate (max t 0) = timeCoordinate t
  rw [max_eq_left ht]

theorem contMDiffAt_timeLine {t : ℝ} (ht : 0 < t) : ContMDiffAt 𝓘(ℝ) (𝓡∂ 1) ∞ timeLine t :=
  contMDiffOn_timeLine.contMDiffAt (Ici_mem_nhds ht)

end Novikov.WallSurgery.Tori
