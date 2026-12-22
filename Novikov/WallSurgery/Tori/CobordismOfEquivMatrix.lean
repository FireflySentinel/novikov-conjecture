module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

noncomputable section

open Set Function Real

namespace Novikov.WallSurgery.Tori

variable {k : ℕ}

def faceMatrixFun (v : EuclideanSpace ℝ (Fin k)) (α a b c e : ℝ) (q : (Fin k → ℝ) × ℝ) :
    Fin (k + 1) → ℝ :=
  Fin.snoc (α := fun _ => ℝ)
    (fun i => (Real.cos α * (a * (∑ j, v j * q.1 j) + b * q.2) - Real.sin α * (c * q.2)) * v i +
      e * (q.1 i - (∑ j, v j * q.1 j) * v i))
    (Real.sin α * (a * (∑ j, v j * q.1 j) + b * q.2) + Real.cos α * (c * q.2))

def faceMatrix (v : EuclideanSpace ℝ (Fin k)) (α a b c e : ℝ) :
    ((Fin k → ℝ) × ℝ) →L[ℝ] (Fin (k + 1) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := faceMatrixFun v α a b c e
      map_add' := fun q r => by
        have h : ∑ j, v j * (q + r).1 j = ∑ j, v j * q.1 j + ∑ j, v j * r.1 j := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => mul_add _ _ _
        funext i
        induction i using Fin.lastCases with
        | last =>
          simp only [faceMatrixFun, Fin.snoc_last, Pi.add_apply, h, Prod.snd_add]
          ring
        | cast i =>
          simp only [faceMatrixFun, Fin.snoc_castSucc, Pi.add_apply]
          rw [h]
          simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply]
          ring
      map_smul' := fun t q => by
        have h : ∑ j, v j * (t • q).1 j = t * ∑ j, v j * q.1 j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
        funext i
        induction i using Fin.lastCases with
        | last =>
          simp only [faceMatrixFun, Fin.snoc_last, Pi.smul_apply, smul_eq_mul, h,
            Prod.smul_snd, RingHom.id_apply]
          ring
        | cast i =>
          simp only [faceMatrixFun, Fin.snoc_castSucc, Pi.smul_apply, RingHom.id_apply]
          rw [h]
          simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
          ring }

theorem faceMatrix_apply (v : EuclideanSpace ℝ (Fin k)) (α a b c e : ℝ)
    (q : (Fin k → ℝ) × ℝ) : faceMatrix v α a b c e q = faceMatrixFun v α a b c e q :=
  rfl

theorem faceMatrix_trivial (v : EuclideanSpace ℝ (Fin k)) (q : (Fin k → ℝ) × ℝ) :
    faceMatrix v 0 1 0 1 1 q = Fin.snoc (α := fun _ => ℝ) q.1 q.2 := by
  rw [faceMatrix_apply]
  unfold faceMatrixFun
  congr 1
  · funext i
    rw [Real.cos_zero, Real.sin_zero]
    ring
  · rw [Real.cos_zero, Real.sin_zero]
    ring

theorem faceMatrix_injective {v : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ = 1) (α b : ℝ)
    {a c e : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) (he : e ≠ 0) :
    Injective (faceMatrix v α a b c e) := by
  refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
  have hvv : ∑ j, v j * v j = 1 := by
    have h := EuclideanSpace.norm_sq_eq v
    rw [hv, one_pow] at h
    rw [h]
    exact Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs, sq]
  set P := a * (∑ j, v j * q.1 j) + b * q.2 with hP
  set Q := c * q.2 with hQ
  have hlast : Real.sin α * P + Real.cos α * Q = 0 := by
    have h := congrFun hq (Fin.last k)
    rwa [faceMatrix_apply, faceMatrixFun, Fin.snoc_last] at h
  have hi : ∀ i, (Real.cos α * P - Real.sin α * Q) * v i +
      e * (q.1 i - (∑ j, v j * q.1 j) * v i) = 0 := fun i => by
    have h := congrFun hq i.castSucc
    rwa [faceMatrix_apply, faceMatrixFun, Fin.snoc_castSucc] at h
  have hdot : Real.cos α * P - Real.sin α * Q = 0 := by
    have h : ∑ i, v i * ((Real.cos α * P - Real.sin α * Q) * v i +
        e * (q.1 i - (∑ j, v j * q.1 j) * v i)) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hi i, mul_zero]
    set S := ∑ j, v j * q.1 j with hS
    set A := Real.cos α * P - Real.sin α * Q with hA
    have e1 : ∑ i, v i * (A * v i + e * (q.1 i - S * v i)) =
        A * (∑ i, v i * v i) + e * (∑ i, v i * q.1 i) - e * S * (∑ i, v i * v i) := by
      have h1 : ∀ i, v i * (A * v i + e * (q.1 i - S * v i)) =
          A * (v i * v i) + e * (v i * q.1 i) - e * S * (v i * v i) := fun i => by ring
      rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [e1, hvv, ← hS] at h
    linear_combination h
  have hcs := Real.sin_sq_add_cos_sq α
  have hP0 : P = 0 := by
    linear_combination Real.cos α * hdot + Real.sin α * hlast - P * hcs
  have hQ0 : Q = 0 := by
    linear_combination Real.cos α * hlast - Real.sin α * hdot - Q * hcs
  have hq2 : q.2 = 0 := (mul_eq_zero.1 hQ0).resolve_left hc
  have hpar : ∑ j, v j * q.1 j = 0 := by
    rw [hP, hq2, mul_zero, add_zero] at hP0
    exact (mul_eq_zero.1 hP0).resolve_left ha
  refine Prod.ext (funext fun i => ?_) hq2
  have h := hi i
  rw [hdot, hpar, zero_mul, sub_zero, zero_add] at h
  exact (mul_eq_zero.1 h).resolve_left he

def faceClamp (x : ℝ) : ℝ := max 0 (min 1 x)

theorem faceClamp_nonneg (x : ℝ) : 0 ≤ faceClamp x := le_max_left _ _

theorem faceClamp_le_one (x : ℝ) : faceClamp x ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem faceClamp_of_one_le {x : ℝ} (h : 1 ≤ x) : faceClamp x = 1 := by
  rw [faceClamp, min_eq_left h, max_eq_right zero_le_one]

theorem faceClamp_of_nonpos {x : ℝ} (h : x ≤ 0) : faceClamp x = 0 :=
  max_eq_left ((min_le_right _ _).trans h)

theorem pos_of_faceClamp_ne_zero {x : ℝ} (h : faceClamp x ≠ 0) : 0 < x :=
  not_le.1 fun hx => h (faceClamp_of_nonpos hx)

theorem continuous_faceClamp : Continuous faceClamp :=
  continuous_const.max (continuous_const.min continuous_id)

theorem faceRot_band {v dv : Fin k → ℝ} {V : EuclideanSpace ℝ (Fin k)}
    (hV : ∀ i, V i = v i) (hn : ∑ i, v i * v i = 1) (hd : ∑ i, v i * dv i = 0)
    (σ dσ s ds d : ℝ) (hd2 : d < 2) :
    faceMatrix V (Real.pi * σ / 4) 16 (16 * σ) ((1 - s / 2) * Real.pi / 4)
        ((1 - s / 2) * Real.cos (Real.pi * σ / 4) / (1 - d / 2))
        ((1 - d / 2) • dv - (σ * dσ + ds / 32) • v, dσ) =
      Fin.snoc (α := fun _ => ℝ)
        (fun i => -(ds / 2) * Real.cos (Real.pi * σ / 4) * v i +
          (1 - s / 2) * (-Real.sin (Real.pi * σ / 4) * (Real.pi * dσ / 4)) * v i +
          (1 - s / 2) * Real.cos (Real.pi * σ / 4) * dv i)
        (-(ds / 2) * Real.sin (Real.pi * σ / 4) +
          (1 - s / 2) * (Real.cos (Real.pi * σ / 4) * (Real.pi * dσ / 4))) := by
  have hpar : ∑ j, V j * ((1 - d / 2) • dv - (σ * dσ + ds / 32) • v) j =
      -(σ * dσ + ds / 32) := by
    have e : ∀ j, V j * ((1 - d / 2) • dv - (σ * dσ + ds / 32) • v) j =
        (1 - d / 2) * (v j * dv j) - (σ * dσ + ds / 32) * (v j * v j) := fun j => by
      rw [hV, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hd, hn]
    ring
  have h1 : (1 - d / 2) ≠ 0 := (show (0 : ℝ) < 1 - d / 2 by linarith).ne'
  rw [faceMatrix_apply]
  unfold faceMatrixFun
  simp only [hpar]
  congr 1
  · funext i
    have e : ((1 - d / 2) • dv - (σ * dσ + ds / 32) • v) i - -(σ * dσ + ds / 32) * V i =
        (1 - d / 2) * dv i := by
      rw [hV, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    rw [e, hV, ← mul_assoc ((1 - s / 2) * Real.cos (Real.pi * σ / 4) / (1 - d / 2)),
      div_mul_cancel₀ _ h1]
    ring
  · ring

end Novikov.WallSurgery.Tori
