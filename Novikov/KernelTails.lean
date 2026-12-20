module

public import NovikovDefinitions.KernelControl
public import NovikovDefinitions.KernelEstimates

public import Novikov.KernelLength

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Cut IntegratedWords MeasureTheory Set Filter
open scoped ENNReal Topology Classical

variable {G : Type*} [SeminormedGroup G] {l : RawSeries}

variable {a : ℝ} {f : WordPoint G l → ℝ≥0∞} {m k : ℕ}

theorem le_wordMoment (ha : 0 ≤ a) (x : WordPoint G l) :
    f x ≤ wordMoment a f x := by
  apply le_mul_of_one_le_left'
  exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp_iff.mpr
    (mul_nonneg ha (totalLength_nonneg _)))

theorem largeWords_le (ha : 0 ≤ a) (x : WordPoint G l) (hx : x.1.1 ≤ k) :
    largeWords k f x ≤ ENNReal.ofReal (Real.exp (-a*k)) * wordMoment a f x := by
  rw [largeWords]
  split
  · rename_i h
    have ht := h.resolve_left (not_lt.mpr hx)
    rw [wordMoment,← mul_assoc,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    apply le_mul_of_one_le_left'
    apply ENNReal.one_le_ofReal.mpr
    apply Real.one_le_exp_iff.mpr
    linarith [mul_le_mul_of_nonneg_left ht.le ha]
  · exact bot_le

omit [SeminormedGroup G] in
theorem massAtLength_mono {g : WordPoint G l → ℝ≥0∞} (h : ∀ x, x.1.1 = m → f x ≤ g x) :
    massAtLength l f m ≤ massAtLength l g m :=
  Finset.sum_le_sum fun _ _ => ENNReal.tsum_le_tsum fun _ => lintegral_mono fun _ => h _ rfl

omit [SeminormedGroup G] in
theorem massAtLength_smul {c : ℝ≥0∞} (hc : c ≠ ∞) :
    massAtLength l (fun x => c * f x) m = c * massAtLength l f m := by
  unfold massAtLength
  simp_rw [lintegral_const_mul' _ _ hc,ENNReal.tsum_mul_left,Finset.mul_sum]

variable {B : ℕ → ℝ≥0∞}

theorem tailMass_le (ha : 0 ≤ a) (hB : ∀ m, massAtLength l (wordMoment a f) m ≤ B m) (k : ℕ) :
    tailMass l f k ≤ (∑' m, if k < m then B m else 0) +
      ENNReal.ofReal (Real.exp (-a*k)) * ∑' m, B m := by
  rw [tailMass,lintegral_massAtLength,← ENNReal.tsum_mul_left,← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun m => ?_
  by_cases h : k < m
  · rw [ite_eq_left h]
    refine le_add_right ((massAtLength_mono ?_).trans (hB m))
    intro x hx
    rw [largeWords,ite_eq_left (Or.inl (hx.symm ▸ h))]
    exact le_wordMoment ha x
  · rw [ite_eq_right h,zero_add]
    refine (massAtLength_mono (fun x hx =>
      largeWords_le (f:=f) ha x (hx.symm ▸ le_of_not_gt h))).trans ?_
    rw [massAtLength_smul ENNReal.ofReal_ne_top]
    gcongr
    exact hB m

theorem mass_total_le (ha : 0 ≤ a) (hB : ∀ m, massAtLength l (wordMoment a f) m ≤ B m) :
    ∫⁻ x, f x ∂wordMeasure G l ≤ ∑' m, B m := by
  rw [lintegral_massAtLength]
  exact ENNReal.tsum_le_tsum fun m =>
    (massAtLength_mono (fun x _ => le_wordMoment ha x)).trans (hB m)



end Novikov.PathCalculus
