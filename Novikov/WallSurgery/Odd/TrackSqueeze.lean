module

public import Novikov.WallSurgery.Odd.TubeModel

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter
open scoped ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Odd

section Squeeze

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def squeeze (μ : ℝ) (b : F) : F := √((1 - μ) + μ * fibreScale (‖b‖ ^ 2)) • b

theorem squeeze_zero (b : F) : squeeze 0 b = b := by
  rw [squeeze, sub_zero, zero_mul, add_zero, Real.sqrt_one, one_smul]

theorem squeeze_one (b : F) : squeeze 1 b = fibreStretch b := by
  rw [squeeze, sub_self, zero_add, one_mul, fibreStretch]

theorem squeeze_weight_pos {μ : ℝ} (h₀ : 0 ≤ μ) (h₁ : μ ≤ 1) (x : ℝ) :
    0 < (1 - μ) + μ * fibreScale x := by
  rcases h₁.lt_or_eq with h | h
  · have := mul_nonneg h₀ (fibreScale_pos x).le
    linarith
  · rw [h, sub_self, zero_add, one_mul]
    exact fibreScale_pos x

theorem contDiffAt_squeeze {μ : ℝ} (h₀ : 0 ≤ μ) (h₁ : μ ≤ 1) (b : F) :
    ContDiffAt ℝ ∞ (fun q : ℝ × F => squeeze q.1 q.2) (μ, b) := by
  have h : ContDiff ℝ ∞ fun q : ℝ × F => (1 - q.1) + q.1 * fibreScale (‖q.2‖ ^ 2) :=
    (contDiff_const.sub contDiff_fst).add
      (contDiff_fst.mul (contDiff_fibreScale.comp ((contDiff_norm_sq ℝ).comp contDiff_snd)))
  exact (h.contDiffAt.sqrt (squeeze_weight_pos h₀ h₁ _).ne').smul contDiffAt_snd

theorem injective_fderiv_squeeze {μ : ℝ} (h₀ : 0 ≤ μ) (h₁ : μ ≤ 1) (b : F) :
    Injective (fderiv ℝ (squeeze (F := F) μ) b) := by
  refine (injective_iff_map_eq_zero _).2 fun h hh => ?_
  set wt : ℝ → ℝ := fun x => (1 - μ) + μ * fibreScale x with hwdef
  have hwpos : ∀ x, 0 < wt x := squeeze_weight_pos h₀ h₁
  have hwd : Differentiable ℝ wt :=
    ((contDiff_const.add (contDiff_const.mul contDiff_fibreScale) : ContDiff ℝ ∞ wt)).differentiable
      (by simp)
  set x := ‖b‖ ^ 2 with hx
  have hderiv : wt x + deriv wt x * x = (1 - μ) + μ * fibreSpeed x := by
    have h₂ : HasDerivAt (fun y => wt y * y) (deriv wt x * x + wt x * 1) x :=
      (hwd x).hasDerivAt.mul (hasDerivAt_id x)
    have h₃ : (fun y => wt y * y) = fun y => (1 - μ) * y + μ * fibreRadius y := funext fun y => by
      rw [hwdef]
      dsimp only
      rw [← fibreScale_mul_self y]
      ring
    have h₄ : HasDerivAt (fun y => (1 - μ) * y + μ * fibreRadius y)
        ((1 - μ) * 1 + μ * fibreSpeed x) x :=
      ((hasDerivAt_id x).const_mul (1 - μ)).add ((hasDerivAt_fibreRadius x).const_mul μ)
    rw [h₃] at h₂
    have := h₂.unique h₄
    linarith
  have hpos : 0 < (1 - μ) + μ * fibreSpeed x := by
    rcases h₁.lt_or_eq with hlt | heq
    · have := mul_nonneg h₀ (fibreSpeed_pos x).le
      linarith
    · rw [heq, sub_self, zero_add, one_mul]
      exact fibreSpeed_pos x
  have hs : HasDerivAt (fun y => √(wt y)) (deriv wt x / (2 * √(wt x))) x :=
    (hwd x).hasDerivAt.sqrt (hwpos x).ne'
  have hd := (hs.comp_hasFDerivAt b (hasStrictFDerivAt_norm_sq b).hasFDerivAt).smul
    (hasFDerivAt_id b)
  have e : (fun y : F => √(wt (‖y‖ ^ 2)) • y) = squeeze μ := rfl
  have hD := DFunLike.congr_fun (hd.fderiv) h
  change fderiv ℝ (fun y : F => √(wt (‖y‖ ^ 2)) • y) b h = _ at hD
  rw [e, hh] at hD
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, Function.comp_apply, id_eq] at hD
  have hr : 0 < √(wt x) := Real.sqrt_pos.2 (hwpos x)
  have hsq : √(wt x) * √(wt x) = wt x := Real.mul_self_sqrt (hwpos x).le
  have hD' : wt x • h + (deriv wt x * ⟪b, h⟫) • b = 0 := by
    have := congrArg (fun y => √(wt x) • y) hD.symm
    simp only [smul_zero, smul_add, smul_smul] at this
    rw [hsq] at this
    have e₂ : √(wt x) * (deriv wt x / (2 * √(wt x))) • 2 • ⟪b, h⟫ = deriv wt x * ⟪b, h⟫ := by
      rw [two_nsmul, smul_eq_mul]
      field_simp
      ring
    rwa [e₂] at this
  have hbh : ⟪b, h⟫ = 0 := by
    have := congrArg (fun y => ⟪b, y⟫) hD'
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right,
      real_inner_self_eq_norm_sq, ← hx] at this
    have h₅ : ⟪b, h⟫ * (wt x + deriv wt x * x) = 0 := by linear_combination this
    rw [hderiv] at h₅
    exact (mul_eq_zero.1 h₅).resolve_right hpos.ne'
  rw [hbh, mul_zero, zero_smul, add_zero] at hD'
  exact (smul_eq_zero.1 hD').resolve_left (hwpos x).ne'

end Squeeze

section Weights

def hatWeight (n j : ℕ) (x : ℝ) : ℝ :=
  Real.smoothTransition (n * x - j + 1) - Real.smoothTransition (n * x - j)

theorem contDiff_hatWeight (n j : ℕ) : ContDiff ℝ ∞ (hatWeight n j) :=
  (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).sub contDiff_const).add contDiff_const)).sub
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem hatWeight_nonneg (n j : ℕ) (x : ℝ) : 0 ≤ hatWeight n j x :=
  sub_nonneg.2 (Real.smoothTransition.monotone (by linarith))

theorem sum_hatWeight (n : ℕ) {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) :
    ∑ j ∈ Finset.range (n + 1), hatWeight n j x = 1 := by
  set a : ℕ → ℝ := fun j => Real.smoothTransition (n * x - j + 1) with ha
  have e : ∀ j, hatWeight n j x = a j - a (j + 1) := fun j => by
    rw [ha, hatWeight]
    dsimp only
    congr 2
    push_cast
    ring
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_range_sub']
  have h₂ : a 0 = 1 := Real.smoothTransition.one_of_one_le (by
    rw [Nat.cast_zero, sub_zero]
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h₀
    linarith)
  have h₃ : a (n + 1) = 0 := Real.smoothTransition.zero_of_nonpos (by
    have := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) n) h₁
    push_cast
    linarith)
  rw [h₂, h₃, sub_zero]

theorem abs_lt_of_hatWeight_ne_zero {n j : ℕ} {x : ℝ} (h : hatWeight n j x ≠ 0) :
    |n * x - j| < 1 := by
  refine abs_lt.2 ⟨lt_of_not_ge fun hc => h ?_, lt_of_not_ge fun hc => h ?_⟩
  · rw [hatWeight, Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  · rw [hatWeight, Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le hc, sub_self]

theorem norm_sum_hatWeight_sub_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) (v : ℕ → E) (a : E) {ε : ℝ}
    (h : ∀ j ≤ n, |n * x - j| < 1 → ‖v j - a‖ ≤ ε) :
    ‖∑ j ∈ Finset.range (n + 1), hatWeight n j x • v j - a‖ ≤ ε := by
  have e : ∑ j ∈ Finset.range (n + 1), hatWeight n j x • v j - a =
      ∑ j ∈ Finset.range (n + 1), hatWeight n j x • (v j - a) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sum_hatWeight n h₀ h₁,
      one_smul]
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ Finset.range (n + 1), ‖hatWeight n j x • (v j - a)‖
      ≤ ∑ j ∈ Finset.range (n + 1), hatWeight n j x * ε := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [norm_smul, Real.norm_of_nonneg (hatWeight_nonneg _ _ _)]
        by_cases h0 : hatWeight n j x = 0
        · rw [h0, zero_mul, zero_mul]
        exact mul_le_mul_of_nonneg_left
          (h j (Nat.le_of_lt_succ (Finset.mem_range.1 hj)) (abs_lt_of_hatWeight_ne_zero h0))
          (hatWeight_nonneg _ _ _)
    _ = ε := by rw [← Finset.sum_mul, sum_hatWeight n h₀ h₁, one_mul]

theorem sum_hatWeight_smul_of_end {E : Type*} [AddCommGroup E] [Module ℝ E] (n : ℕ)
    (v : ℕ → E) {x : ℝ} (j₀ : ℕ) (hj : j₀ ≤ n) (hx : n * x = j₀) :
    ∑ j ∈ Finset.range (n + 1), hatWeight n j x • v j = v j₀ := by
  have e : ∀ j : ℕ, hatWeight n j x = if j = j₀ then 1 else 0 := fun j => by
    rw [hatWeight, hx]
    rcases lt_trichotomy j j₀ with h | h | h
    · have : (j : ℝ) + 1 ≤ j₀ := by exact_mod_cast h
      rw [ite_eq_right h.ne, Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith), sub_self]
    · rw [h, ite_eq_left rfl, sub_self, zero_add, Real.smoothTransition.one,
        Real.smoothTransition.zero, sub_zero]
    · have : (j₀ : ℝ) + 1 ≤ j := by exact_mod_cast h
      rw [ite_eq_right h.ne', Real.smoothTransition.zero_of_nonpos (by linarith),
        Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]
  simp only [e, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq' (Finset.range (n + 1)) j₀ v,
    ite_eq_left (Finset.mem_range.2 (Nat.lt_succ_of_le hj))]

end Weights

end Novikov.WallSurgery.Odd
