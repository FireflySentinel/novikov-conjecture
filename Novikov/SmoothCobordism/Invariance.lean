module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped NNReal

namespace Novikov.SmoothCobordism

theorem hasDerivAt_min_zero_sq (u : ℝ) :
    HasDerivAt (fun v : ℝ => (min 0 v) ^ 2) (2 * min 0 u) u := by
  rcases lt_trichotomy u 0 with h | rfl | h
  · have e : (fun v : ℝ => (min 0 v) ^ 2) =ᶠ[𝓝 u] fun v => v ^ 2 := by
      filter_upwards [Iio_mem_nhds h] with v hv
      rw [min_eq_right (le_of_lt hv)]
    rw [min_eq_right h.le]
    simpa using (hasDerivAt_pow 2 u).congr_of_eventuallyEq e
  · rw [min_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    have h₁ : (fun h : ℝ => h ^ 2) =o[𝓝 0] fun h => h :=
      (Asymptotics.isLittleO_pow_id one_lt_two)
    have h₂ : (fun h : ℝ => (min 0 h) ^ 2) =O[𝓝 0] fun h => h ^ 2 := by
      refine Asymptotics.isBigO_of_le _ fun h => ?_
      rw [norm_pow, norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rcases le_total 0 h with hh | hh
      · rw [min_eq_left hh, norm_zero]
        exact norm_nonneg _
      · rw [min_eq_right hh]
    simpa using h₂.trans_isLittleO h₁
  · have e : (fun v : ℝ => (min 0 v) ^ 2) =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds h] with v hv
      rw [min_eq_left (le_of_lt hv), zero_pow two_ne_zero]
    rw [min_eq_left h.le, mul_zero]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq e

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

theorem mem_orthant_of_hasDerivWithinAt {ℓ : ι → E →L[ℝ] ℝ} {ν : ι → E}
    {X : E → E} {L : ℝ≥0}
    (hX : LipschitzWith L X) {γ : ℝ → E} {T : ℝ}
    (hγ : ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (X (γ t)) (Icc 0 T) t) (h0 : ∀ i, 0 ≤ ℓ i (γ 0))
    (hface : ∀ t ∈ Icc 0 T, ∀ i, ℓ i (γ t) < 0 →
      0 ≤ ℓ i (X (γ t - ∑ j, min 0 (ℓ j (γ t)) • ν j))) :
    ∀ t ∈ Icc 0 T, ∀ i, 0 ≤ ℓ i (γ t) := by
  set m : ι → ℝ → ℝ := fun i t => min 0 (ℓ i (γ t))
  set g : ℝ → ℝ := fun t => ∑ i, (m i t) ^ 2
  set A : ℝ := ∑ i, ‖ℓ i‖
  set B : ℝ := ∑ j, ‖ν j‖
  set C : ℝ := 2 * (L : ℝ) * A * B * (Fintype.card ι : ℝ)
  have hγc : ContinuousOn γ (Icc 0 T) := fun t ht => (hγ t ht).continuousWithinAt
  have hgc : ContinuousOn g (Icc 0 T) := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    have h : ContinuousOn (fun t => ℓ i (γ t)) (Icc 0 T) := (ℓ i).continuous.comp_continuousOn hγc
    exact ((continuous_const.min continuous_id).comp_continuousOn h).pow 2
  have hgd : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt g (∑ i, 2 * m i t * ℓ i (X (γ t))) (Icc 0 T) t := by
    intro t ht
    refine HasDerivWithinAt.fun_sum fun i _ => ?_
    exact (hasDerivAt_min_zero_sq _).comp_hasDerivWithinAt t
      ((ℓ i).hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht))
  have hbound : ∀ t ∈ Icc 0 T, ∑ i, 2 * m i t * ℓ i (X (γ t)) ≤ C * g t := by
    intro t ht
    set z := γ t - ∑ j, m j t • ν j
    have hdist : ‖X (γ t) - X z‖ ≤ (L : ℝ) * ∑ j, |m j t| * ‖ν j‖ := by
      have h := hX.dist_le_mul (γ t) z
      rw [dist_eq_norm, dist_eq_norm] at h
      refine h.trans (mul_le_mul_of_nonneg_left ?_ L.2)
      rw [show γ t - z = ∑ j, m j t • ν j by simp [z]]
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
      rw [norm_smul, Real.norm_eq_abs]
    have hm : ∀ j, |m j t| ≤ Real.sqrt (g t) := by
      intro j
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq_abs]
      exact Finset.single_le_sum (f := fun i => (m i t) ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_univ j)
    have hdist' : ‖X (γ t) - X z‖ ≤ (L : ℝ) * (Real.sqrt (g t) * B) := by
      refine hdist.trans (mul_le_mul_of_nonneg_left ?_ L.2)
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hm j) (norm_nonneg _)
    have hterm : ∀ i, 2 * m i t * ℓ i (X (γ t)) ≤
        2 * Real.sqrt (g t) * (‖ℓ i‖ * ((L : ℝ) * (Real.sqrt (g t) * B))) := by
      intro i
      have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have hrhs : 0 ≤ 2 * Real.sqrt (g t) * (‖ℓ i‖ * ((L : ℝ) * (Real.sqrt (g t) * B))) := by
        have := Real.sqrt_nonneg (g t)
        positivity
      rcases lt_or_ge (ℓ i (γ t)) 0 with hneg | hpos
      swap
      · have h : m i t = 0 := min_eq_left hpos
        rw [h, mul_zero, zero_mul]
        exact hrhs
      have hmi : m i t ≤ 0 := min_le_left _ _
      have hz : 0 ≤ ℓ i (X z) := hface t ht i hneg
      have hsplit : ℓ i (X (γ t)) = ℓ i (X z) + ℓ i (X (γ t) - X z) := by
        rw [map_sub]
        ring
      have h₁ : 2 * m i t * ℓ i (X z) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hz
      have h₂ : 2 * m i t * ℓ i (X (γ t) - X z) ≤
          2 * |m i t| * (‖ℓ i‖ * ‖X (γ t) - X z‖) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul, abs_two, ← Real.norm_eq_abs (ℓ i _)]
        exact mul_le_mul_of_nonneg_left ((ℓ i).le_opNorm _) (by positivity)
      calc 2 * m i t * ℓ i (X (γ t))
          = 2 * m i t * ℓ i (X z) + 2 * m i t * ℓ i (X (γ t) - X z) := by
            rw [hsplit, mul_add]
        _ ≤ 0 + 2 * |m i t| * (‖ℓ i‖ * ‖X (γ t) - X z‖) := add_le_add h₁ h₂
        _ ≤ _ := by
            rw [zero_add]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hm i) two_pos.le)
              (mul_le_mul_of_nonneg_left hdist' (norm_nonneg _)) (by positivity)
              (by positivity)
    have hg0 : 0 ≤ g t := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) => hterm i
    refine hsum.trans ?_
    have e : ∑ i, 2 * Real.sqrt (g t) * (‖ℓ i‖ * ((L : ℝ) * (Real.sqrt (g t) * B))) =
        2 * (L : ℝ) * A * B * g t := by
      rw [← Finset.mul_sum, ← Finset.sum_mul]
      change 2 * Real.sqrt (g t) * (A * ((L : ℝ) * (Real.sqrt (g t) * B))) = _
      linear_combination (2 * (L : ℝ) * A * B) * Real.mul_self_sqrt hg0
    rw [e]
    rcases isEmpty_or_nonempty ι with hι | hι
    · have : g t = 0 := Finset.sum_of_isEmpty _
      rw [this, mul_zero, mul_zero]
    have hcard : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
    have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
    refine mul_le_mul_of_nonneg_right ?_ hg0
    exact le_mul_of_one_le_right (by positivity) hcard
  intro t ht i
  set h : ℝ → ℝ := fun s => g s * Real.exp (-C * s)
  have hhd : ∀ s ∈ Icc 0 T, HasDerivWithinAt h
      ((∑ i, 2 * m i s * ℓ i (X (γ s))) * Real.exp (-C * s) +
        g s * (Real.exp (-C * s) * (-C))) (Icc 0 T) s := by
    intro s hs
    have he : HasDerivAt (fun r => Real.exp (-C * r)) (Real.exp (-C * s) * (-C)) s := by
      simpa using ((hasDerivAt_id s).const_mul (-C)).exp
    exact (hgd s hs).mul he.hasDerivWithinAt
  have hanti : AntitoneOn h (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (hgc.mul (by fun_prop)) (fun s hs => (hhd s (interior_subset hs)).mono interior_subset)
      fun s hs => ?_
    have hb := hbound s (interior_subset hs)
    have he := Real.exp_pos (-C * s)
    nlinarith [mul_le_mul_of_nonneg_right hb he.le]
  have hg0 : g 0 = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    change (min 0 (ℓ j (γ 0))) ^ 2 = 0
    rw [min_eq_left (h0 j), zero_pow two_ne_zero]
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hle := hanti h0T ht ht.1
  have hgt : g t ≤ 0 := by
    have h₁ : g t * Real.exp (-C * t) ≤ 0 := by
      refine hle.trans_eq ?_
      change g 0 * Real.exp (-C * 0) = 0
      rw [hg0, zero_mul]
    exact nonpos_of_mul_nonpos_left h₁ (Real.exp_pos _)
  have hmi : (m i t) ^ 2 ≤ 0 :=
    (Finset.single_le_sum (f := fun j => (m j t) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans hgt
  have h0m : min 0 (ℓ i (γ t)) = 0 := by
    have := pow_eq_zero_iff (n := 2) two_ne_zero |>.mp (le_antisymm hmi (sq_nonneg _))
    exact this
  exact h0m ▸ min_le_right 0 (ℓ i (γ t))

end Novikov.SmoothCobordism
