module

public import NovikovDefinitions.Curvature

public import Mathlib

@[expose] public section

open scoped BigOperators ContDiff Matrix
open Matrix Finset Set Filter

namespace Novikov

noncomputable section

theorem finalCutoff_nonneg (t : ℝ) : 0 ≤ finalCutoff t := Real.smoothTransition.nonneg _

theorem finalCutoff_le_one (t : ℝ) : finalCutoff t ≤ 1 := Real.smoothTransition.le_one _

theorem finalCutoff_zero {t : ℝ} (ht : t ≤ 58/100) : finalCutoff t = 0 := by
  unfold finalCutoff
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

theorem finalCutoff_one {t : ℝ} (ht : 69/100 ≤ t) : finalCutoff t = 1 := by
  unfold finalCutoff
  exact Real.smoothTransition.one_of_one_le (by linarith)

theorem finalCutoff_smooth : ContDiff ℝ ∞ finalCutoff := Real.smoothTransition.contDiff.comp (by fun_prop)

theorem finalNormalizer_one {t : ℝ} (ht : t ≤ 1/2) : finalNormalizer t = 1 := by
  unfold finalNormalizer
  rw [Real.smoothTransition.one_of_one_le (by linarith),mul_one]
  ring

theorem finalNormalizer_eq {t : ℝ} (ht : 1 ≤ t) : finalNormalizer t = t := by
  unfold finalNormalizer
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),mul_zero,add_zero]

theorem finalNormalizer_ge (t : ℝ) : t ≤ finalNormalizer t := by
  rcases le_total 1 t with ht|ht
  · rw [finalNormalizer_eq ht]
  · unfold finalNormalizer
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ht) (Real.smoothTransition.nonneg _))

theorem finalNormalizer_half_le (t : ℝ) : 1/2 ≤ finalNormalizer t := by
  rcases le_total t (1/2) with ht|ht
  · rw [finalNormalizer_one ht]; norm_num
  · exact ht.trans (finalNormalizer_ge t)

theorem finalNormalizer_pos (t : ℝ) : 0 < finalNormalizer t := (by norm_num : (0:ℝ)<1/2).trans_le (finalNormalizer_half_le t)

theorem finalNormalizer_smooth : ContDiff ℝ ∞ finalNormalizer := by
  unfold finalNormalizer
  have h : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (2*(1-t))) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  exact contDiff_id.add ((by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => 1-t)).mul h)

theorem finalCutoff_deriv_zero {t : ℝ} (ht : t ≤ 58/100) : deriv finalCutoff t = 0 := by
  have h : IsMinOn finalCutoff univ t := by
    intro x hx
    rw [Set.mem_ofPred_eq,finalCutoff_zero ht]
    exact finalCutoff_nonneg _
  exact (h.isLocalMin Filter.univ_mem).deriv_eq_zero

theorem finalCutoff_deriv_support : HasCompactSupport (deriv finalCutoff) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (58/100:ℝ)) (b := (69/100:ℝ))) ?_
  intro t ht
  rcases lt_or_ge t (58/100) with hl|hl
  · exact finalCutoff_deriv_zero hl.le
  · have hu : 69/100 ≤ t := by by_contra! h; exact ht ⟨hl,h.le⟩
    have h : IsMaxOn finalCutoff univ t := by
      intro x hx
      rw [Set.mem_ofPred_eq,finalCutoff_one hu]
      exact finalCutoff_le_one _
    exact (h.isLocalMax Filter.univ_mem).deriv_eq_zero

theorem finalCutoff_deriv_bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |deriv finalCutoff t| ≤ C := by
  obtain ⟨C,hC⟩ := finalCutoff_deriv_support.exists_bound_of_continuous (finalCutoff_smooth.continuous_deriv (by simp))
  exact ⟨max C 0,le_max_right _ _,fun t => (hC t).trans (le_max_left _ _)⟩


theorem finalNormalizer_deriv_bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |deriv finalNormalizer t| ≤ C := by
  have hc : Continuous (fun t => |deriv finalNormalizer t|) :=
    (finalNormalizer_smooth.continuous_deriv (by simp)).abs
  obtain ⟨t, ht, hm⟩ := (isCompact_Icc (a := (1/2:ℝ)) (b := 1)).exists_isMaxOn
    ⟨1, by norm_num⟩ hc.continuousOn
  refine ⟨max 1 |deriv finalNormalizer t|,zero_le_one.trans (le_max_left _ _), fun x => ?_⟩
  by_cases hx : x ∈ Icc (1/2:ℝ) 1
  · exact (hm hx).trans (le_max_right _ _)
  · have hh : x < 1/2 ∨ 1 < x := by
      by_contra! h
      exact hx ⟨h.1,h.2⟩
    rcases hh with hh|hh
    · have he : finalNormalizer =ᶠ[nhds x] (fun _ => (1:ℝ)) :=
        by
          filter_upwards [Iio_mem_nhds hh] with y hy
          exact finalNormalizer_one (le_of_lt hy)
      rw [he.deriv_eq,deriv_const,abs_zero]
      exact zero_le_one.trans (le_max_left _ _)
    · have he : finalNormalizer =ᶠ[nhds x] (fun t : ℝ => t) :=
        by
          filter_upwards [Ioi_mem_nhds hh] with y hy
          exact finalNormalizer_eq (le_of_lt hy)
      rw [he.deriv_eq,deriv_id'',abs_one]
      exact le_max_left _ _

end
end Novikov
