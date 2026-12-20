module

public import Novikov.CorrectionPath
public import Novikov.TransferRate

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Operator unitInterval

namespace Novikov

variable {X B : Type*} [Fintype X] [NormedRing B]

local notation "D" => Matrix (X × X) (X × X) B

theorem domNorm_defect_change (a b : D) :
    domNorm (a - a * a) ≤ domNorm (b - b * b) +
      (1 + domNorm a + domNorm b) * domNorm (a - b) := by
  have he : a - a * a = b - b * b + ((a - b) - ((a - b) * a + b * (a - b))) := by
    rw [mul_sub, sub_mul]
    abel
  rw [he]
  refine (domNorm_add_le _ _).trans (add_le_add (le_refl _) ?_)
  refine (domNorm_sub_le _ _).trans ?_
  refine (add_le_add (le_refl _) ((domNorm_add_le _ _).trans
    (add_le_add (domNorm_mul_le _ _) (domNorm_mul_le _ _)))).trans_eq ?_
  ring

theorem cutoff_scale_bounds {u v : D} {x : ℝ} (hx : 0 ≤ x) (hc : 2048 ≤ Real.exp x)
    (hv : domNorm v + 1 ≤ Real.exp (2*x))
    (hd : domNorm (v - v * v) ≤ Real.exp (-99*x))
    (hu : domNorm (u - v) ≤ Real.exp (-99*x)) :
    domNorm u ≤ Real.exp (2*x) ∧ domNorm (u - u * u) ≤ Real.exp (-90*x) := by
  have he : Real.exp (-99*x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hv' : domNorm v ≤ Real.exp (2*x) := by linarith
  have hu' : domNorm u ≤ Real.exp (2*x) := by linarith [domNorm_via u v]
  refine ⟨hu', (domNorm_defect_change u v).trans ?_⟩
  have hr : 1 ≤ Real.exp (2*x) := Real.one_le_exp (by positivity)
  have h : 2 + domNorm u + domNorm v ≤ Real.exp (3*x) := by
    rw [show 3*x = x + 2*x by ring, Real.exp_add]
    nlinarith
  calc
    _ ≤ Real.exp (-99*x) + (1 + domNorm u + domNorm v) * Real.exp (-99*x) := by
      exact add_le_add hd (mul_le_mul_of_nonneg_left hu
        (by linarith [domNorm_nonneg u, domNorm_nonneg v]))
    _ = (2 + domNorm u + domNorm v) * Real.exp (-99*x) := by ring
    _ ≤ Real.exp (3*x) * Real.exp (-99*x) := mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith

theorem cutoff_small_defect {x : ℝ} {e : ℝ} (hx : 0 ≤ x) (hc : 2048 ≤ Real.exp x)
    (he : 0 ≤ e) (hd : e ≤ Real.exp (-90*x)) : 4*e < 1 := by
  have h := Cut.control_small hx hc he hd
  have hg : 1 ≤ Real.exp (2*x) ^ 3 := one_le_pow₀ (Real.one_le_exp (by positivity))
  nlinarith [mul_le_mul_of_nonneg_right hg he]

variable [NormedAlgebra ℝ B]

def cutoffSegment (v u : D) (t : I) := v + (t:ℝ) • (u-v)

omit [Fintype X] in
theorem cutoffSegment_continuous (v u : D) : Continuous (cutoffSegment v u) := by
  unfold cutoffSegment
  fun_prop

omit [Fintype X] in
@[simp] theorem cutoffSegment_zero (v u : D) : cutoffSegment v u 0 = v := by
  simp [cutoffSegment]

omit [Fintype X] in
@[simp] theorem cutoffSegment_one (v u : D) : cutoffSegment v u 1 = u := by
  simp [cutoffSegment]

theorem cutoffSegment_bound (v u : D) (t : I) :
    domNorm (cutoffSegment v u t - v) ≤ domNorm (u-v) := by
  rw [cutoffSegment, add_sub_cancel_left]
  exact (domNorm_smul_le _ _).trans (mul_le_of_le_one_left (domNorm_nonneg _)
    (by rw [Real.norm_of_nonneg t.property.1]; exact t.property.2))

theorem cutoffSegment_orthogonal [StarRing B] [StarModule ℝ B] {v u J : D}
    (hv : star v * J = J * v) (hu : star u * J = J * u) (t : I) :
    star (cutoffSegment v u t) * J = J * cutoffSegment v u t := by
  rw [cutoffSegment, star_add, star_smul, star_trivial (t:ℝ), star_sub, add_mul,
    smul_mul_assoc, sub_mul, hv, hu, mul_add, mul_smul_comm, mul_sub]

section Class

variable {d R : Type*} [Fintype d] [DecidableEq d] [DecidableEq X]
  [NormedRing R] [NormedAlgebra ℝ R] [StarRing R] [StarModule ℝ R] [ContinuousStar R]
  [CompleteSpace R]

local notation "P" => Matrix (X × X) (X × X) (Matrix d d R)

theorem cutoff_class {v u J : P} {x : ℝ} (hx : 0 ≤ x) (hc : 2048 ≤ Real.exp x)
    (hv : domNorm v + 1 ≤ Real.exp (2*x))
    (hd : domNorm (v - v * v) ≤ Real.exp (-99*x))
    (hu : domNorm (u - v) ≤ Real.exp (-99*x))
    (hJ : star J = J) (hJJ : J * J = 1)
    (hvo : star v * J = J * v) (huo : star u * J = J * u)
    (hvd : 4 * domNorm (v - v * v) < 1) (hud : 4 * domNorm (u - u * u) < 1) :
    correctedClass u J hud hJ hJJ huo = correctedClass v J hvd hJ hJJ hvo := by
  have hdt (t : I) : 4 * domNorm (cutoffSegment v u t -
      cutoffSegment v u t * cutoffSegment v u t) < 1 :=
    cutoff_small_defect hx hc (domNorm_nonneg _)
      (cutoff_scale_bounds hx hc hv hd ((cutoffSegment_bound v u t).trans hu)).2
  have h := correctedClass_constant (cutoffSegment v u) (cutoffSegment_continuous _ _) J
    hdt hJ hJJ (cutoffSegment_orthogonal hvo huo) 1 0
  simpa only [cutoffSegment_one, cutoffSegment_zero] using h

omit [NormedAlgebra ℝ R] [StarModule ℝ R] in
theorem truncated_class {u J : P} {k : ℕ} (hJ : star J = J) (hJJ : J * J = 1)
    (huo : star u * J = J * u)
    (hud : 4 * domNorm (u - u*u) < 1)
    (hwd : 4 * domNorm (idemTrunc k u - idemTrunc k u * idemTrunc k u) < 1)
    (h : idemFix (idemTrunc k u) = idemFix u) :
    correctedClass (idemTrunc k u) J hwd hJ hJJ (star_idemTrunc_intertwine huo k) =
      correctedClass u J hud hJ hJJ huo := by
  rw [correctedClass_eq_blockClass,correctedClass_eq_blockClass]
  congr 1

end Class

end Novikov
