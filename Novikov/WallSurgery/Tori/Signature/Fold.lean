module

public import Novikov.WallSurgery.Tori.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter

namespace Novikov.WallSurgery.Tori

abbrev SphereModel (k : ℕ) := sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1

def foldRadius {k : ℕ} (x : EuclideanSpace ℝ (Fin (k + 1))) : ℝ :=
  √(1 - ∑ i : Fin k, x i.castSucc ^ 2)

def foldCoordinates {k : ℕ} (x : EuclideanSpace ℝ (Fin (k + 1))) : Fin (k + 2) → ℝ :=
  Fin.snoc (α := fun _ => ℝ)
    (Fin.snoc (α := fun _ => ℝ) (fun i : Fin k => x i.castSucc)
      (-(foldRadius x * Real.cos (Real.pi * (x (Fin.last k) / foldRadius x)))))
    (-(foldRadius x * Real.sin (Real.pi * (x (Fin.last k) / foldRadius x))))

theorem continuous_foldRadius (k : ℕ) : Continuous (foldRadius (k := k)) := by
  unfold foldRadius
  fun_prop

theorem continuous_mul_bounded {X : Type*} [TopologicalSpace X] {r f : X → ℝ} (hr : Continuous r)
    (h0 : ∀ x, 0 ≤ r x) (hf : ∀ x, r x ≠ 0 → ContinuousAt f x) (hb : ∀ x, |f x| ≤ 1) :
    Continuous fun x => r x * f x := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : r x = 0
  · change Tendsto (fun x => r x * f x) (𝓝 x) (𝓝 (r x * f x))
    rw [hx, zero_mul]
    refine squeeze_zero_norm (fun z => ?_) (hx ▸ hr.tendsto x)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h0 z)]
    exact mul_le_of_le_one_right (h0 z) (hb z)
  · exact hr.continuousAt.mul (hf x hx)

theorem continuous_foldCoordinates (k : ℕ) : Continuous (foldCoordinates (k := k)) := by
  have hr := continuous_foldRadius k
  have ha : ∀ x : EuclideanSpace ℝ (Fin (k + 1)), foldRadius x ≠ 0 →
      ContinuousAt (fun z : EuclideanSpace ℝ (Fin (k + 1)) =>
        Real.pi * (z (Fin.last k) / foldRadius z)) x := fun x hx =>
    continuousAt_const.mul
      ((PiLp.continuous_apply 2 _ (Fin.last k)).continuousAt.div hr.continuousAt hx)
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin (k + 1)) =>
      foldRadius x * Real.cos (Real.pi * (x (Fin.last k) / foldRadius x)) :=
    continuous_mul_bounded hr (fun x => Real.sqrt_nonneg _)
      (fun x hx => Real.continuous_cos.continuousAt.comp (ha x hx))
      fun x => Real.abs_cos_le_one _
  have hs : Continuous fun x : EuclideanSpace ℝ (Fin (k + 1)) =>
      foldRadius x * Real.sin (Real.pi * (x (Fin.last k) / foldRadius x)) :=
    continuous_mul_bounded hr (fun x => Real.sqrt_nonneg _)
      (fun x hx => Real.continuous_sin.continuousAt.comp (ha x hx))
      fun x => Real.abs_sin_le_one _
  refine continuous_pi fun i => ?_
  induction i using Fin.lastCases with
  | last =>
    simp only [foldCoordinates, Fin.snoc_last]
    exact hs.neg
  | cast i =>
    induction i using Fin.lastCases with
    | last =>
      simp only [foldCoordinates, Fin.snoc_castSucc, Fin.snoc_last]
      exact hc.neg
    | cast i =>
      simpa only [foldCoordinates, Fin.snoc_castSucc] using
        PiLp.continuous_apply 2 (fun _ : Fin (k + 1) => ℝ) i.castSucc

theorem norm_foldCoordinates {k : ℕ} {x : EuclideanSpace ℝ (Fin (k + 1))} (hx : ‖x‖ ≤ 1) :
    ‖WithLp.toLp 2 (foldCoordinates x)‖ = 1 := by
  have h1 : ∑ i : Fin k, x i.castSucc ^ 2 ≤ 1 := by
    have h2 : ‖x‖ ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (norm_nonneg x) hx 2
      simpa using this
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc] at h2
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans h2
  have hr : foldRadius x ^ 2 = 1 - ∑ i : Fin k, x i.castSucc ^ 2 :=
    Real.sq_sqrt (sub_nonneg.2 h1)
  have h : ‖WithLp.toLp 2 (foldCoordinates x)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change ∑ i, foldCoordinates x i ^ 2 = 1
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [foldCoordinates, Fin.snoc_castSucc, Fin.snoc_last]
    linear_combination hr + foldRadius x ^ 2 *
      Real.cos_sq_add_sin_sq (Real.pi * (x (Fin.last k) / foldRadius x))
  exact (sq_eq_one_iff.1 h).resolve_right fun hn => by
    have := norm_nonneg (WithLp.toLp 2 (foldCoordinates x))
    linarith

def foldDisc (k : ℕ) : C(Disc (k + 1), SphereModel k) :=
  ⟨fun x => ⟨WithLp.toLp 2 (foldCoordinates x.1),
      mem_sphere_zero_iff_norm.2 (norm_foldCoordinates (mem_closedBall_zero_iff.1 x.2))⟩,
    ((PiLp.continuous_toLp 2 _).comp
      ((continuous_foldCoordinates k).comp continuous_subtype_val)).subtype_mk _⟩

def foldTarget (k n : ℕ) : C(Target (k + 1) n, SphereModel k × Torus n) :=
  (foldDisc k).prodMap (ContinuousMap.id (Torus n))

end Novikov.WallSurgery.Tori
