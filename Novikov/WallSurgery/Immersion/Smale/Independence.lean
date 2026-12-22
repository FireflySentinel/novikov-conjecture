module

public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

namespace Novikov.WallSurgery.Smale

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem smul_add_ne_add {a b u w a' b' : V} {Δ Δ' : ℝ} {d d' : ℝ}
    (hd : ∀ s : ℝ, d ≤ ‖a - s • a'‖) (hd' : ∀ s : ℝ, d' ≤ ‖a' - s • a‖)
    (hd0 : 0 < d') (hb : ‖b‖ ≤ d / 10) (hb' : ‖b'‖ ≤ d' / 10) (hw : ‖w‖ ≤ 1) (hu : ‖u‖ = 1)
    (hΔ : 10 * |Δ'| ≤ |Δ|) (hua : inner ℝ u a = (0 : ℝ)) (hua' : inner ℝ u a' = (0 : ℝ))
    (v : ℝ) : v • (a + b + Δ • u + Δ' • w) ≠ a' + b' := by
  intro h
  set x := a' - v • a with hx
  set y := b' - v • b with hy
  have hsum : x + y = v • (Δ • u + Δ' • w) := by
    have he : v • (a + b + Δ • u + Δ' • w) =
        v • a + v • b + v • (Δ • u + Δ' • w) := by
      module
    rw [he] at h
    rw [hx, hy, sub_add_sub_comm, ← h, add_sub_cancel_left]
  have hxd : d' ≤ ‖x‖ := hd' v
  have hvd : |v| * d ≤ ‖x‖ := by
    by_cases hv : v = 0
    · simp [hv]
    have he : x = -(v • (a - v⁻¹ • a')) := by
      rw [hx, smul_sub, smul_inv_smul₀ hv, neg_sub]
    rw [he, norm_neg, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hd v⁻¹) (abs_nonneg v)
  have hyx : ‖y‖ ≤ ‖x‖ / 5 := by
    have h1 : ‖y‖ ≤ ‖b'‖ + |v| * ‖b‖ := by
      rw [hy, ← Real.norm_eq_abs, ← norm_smul]
      exact norm_sub_le _ _
    have h2 : |v| * ‖b‖ ≤ |v| * (d / 10) := mul_le_mul_of_nonneg_left hb (abs_nonneg v)
    linarith
  have hx0 : 0 < ‖x‖ := hd0.trans_le hxd
  have hux : inner ℝ u x = (0 : ℝ) := by
    rw [hx, inner_sub_right, inner_smul_right, hua, hua', mul_zero, sub_zero]
  have huy : |inner ℝ u y| ≤ ‖y‖ := by
    simpa [hu] using abs_real_inner_le_norm u y
  have huw : |inner ℝ u w| ≤ 1 :=
    (abs_real_inner_le_norm u w).trans (by rw [hu, one_mul]; exact hw)
  have huu : inner ℝ u u = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hxw : inner ℝ x (x + y) = v * Δ' * inner ℝ x w := by
    have hxu : inner ℝ x u = (0 : ℝ) := by rw [real_inner_comm, hux]
    rw [hsum, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right, hxu]
    ring
  have huw' : inner ℝ u (x + y) = v * Δ + v * Δ' * inner ℝ u w := by
    rw [hsum, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right, huu]
    ring
  have hlow : 4 / 5 * ‖x‖ ≤ |v * Δ'| := by
    have h1 : ‖x‖ ^ 2 - ‖x‖ * ‖y‖ ≤ inner ℝ x (x + y) := by
      rw [inner_add_right, real_inner_self_eq_norm_sq]
      have := abs_real_inner_le_norm x y
      linarith [neg_abs_le (inner ℝ x y)]
    have h2 : inner ℝ x (x + y) ≤ |v * Δ'| * ‖x‖ := by
      rw [hxw]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm x w).trans ?_) (abs_nonneg _)
      exact mul_le_of_le_one_right (norm_nonneg _) hw
    refine le_of_mul_le_mul_right ?_ hx0
    nlinarith [mul_le_mul_of_nonneg_left hyx (norm_nonneg x)]
  have hup : |v * Δ + v * Δ' * inner ℝ u w| ≤ ‖x‖ / 5 := by
    rw [← huw', inner_add_right, hux, zero_add]
    exact huy.trans hyx
  have hbig : 10 * |v * Δ'| ≤ |v * Δ| := by
    rw [abs_mul, abs_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hΔ (abs_nonneg v)
  have hsmall : |v * Δ' * inner ℝ u w| ≤ |v * Δ'| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) huw
  have htri : |v * Δ| ≤ |v * Δ + v * Δ' * inner ℝ u w| + |v * Δ' * inner ℝ u w| := by
    simpa using abs_sub (v * Δ + v * Δ' * inner ℝ u w) (v * Δ' * inner ℝ u w)
  linarith

theorem add_smul_ne_zero {a b u w : V} {Δ Δ' d : ℝ} (hd : d ≤ ‖a‖) (hd0 : 0 < d)
    (hb : ‖b‖ ≤ d / 10) (hw : ‖w‖ ≤ 1) (hu : ‖u‖ = 1) (hΔ : 10 * |Δ'| ≤ |Δ|)
    (hua : inner ℝ u a = (0 : ℝ)) : a + b + Δ • u + Δ' • w ≠ 0 := by
  intro h
  have huu : inner ℝ u u = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have h1 : inner ℝ u b + Δ + Δ' * inner ℝ u w = 0 := by
    have h2 := congrArg (inner ℝ u) h
    rw [inner_add_right, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      hua, huu, inner_zero_right] at h2
    linarith
  have hub : |inner ℝ u b| ≤ ‖b‖ := by
    simpa [hu] using abs_real_inner_le_norm u b
  have huw : |inner ℝ u w| ≤ 1 :=
    (abs_real_inner_le_norm u w).trans (by rw [hu, one_mul]; exact hw)
  have hsmall : |Δ' * inner ℝ u w| ≤ |Δ'| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) huw
  have hΔb : |Δ| ≤ |inner ℝ u b| + |Δ' * inner ℝ u w| := by
    have he : Δ = -(inner ℝ u b + Δ' * inner ℝ u w) := by linarith
    calc |Δ| = |-(inner ℝ u b + Δ' * inner ℝ u w)| := congrArg abs he
      _ = |inner ℝ u b + Δ' * inner ℝ u w| := abs_neg _
      _ ≤ _ := abs_add_le _ _
  have ha : a = -(b + Δ • u + Δ' • w) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← h]
    abel
  have hn : ‖a‖ ≤ ‖b‖ + |Δ| + |Δ'| := by
    rw [ha, norm_neg]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)
    · rw [norm_smul, hu, mul_one, Real.norm_eq_abs]
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) hw
  linarith

end Novikov.WallSurgery.Smale
