module

public import Novikov.Correction
public import Bost.Analytic.DenseMatrixInverse
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal Matrix.Norms.Operator

namespace Novikov

variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  (f : A →ₐ[ℂ] B) (hf : ∀ a,IsUnit (f a) → IsUnit a)

include hf in
omit [CompleteSpace A] [CompleteSpace B] in
theorem spectrum_eq_of_inverseClosed (a : A) : spectrum ℂ a=spectrum ℂ (f a) := by
  ext z
  rw [spectrum.mem_iff,spectrum.mem_iff]
  have he : f (algebraMap ℂ A z-a)=algebraMap ℂ B z-f a := by simp
  rw [← he]
  exact not_congr ⟨fun h=>h.map f,hf _⟩

include hf in
theorem summable_norm_powers_of_map_norm_lt_one (a : A) (ha : ‖f a‖<1) :
    Summable (fun n : ℕ=>‖a^n‖) := by
  have hr : spectralRadius ℂ a < 1 := by
    have he : spectralRadius ℂ a=spectralRadius ℂ (f a) := by
      rw [spectralRadius_eq_of_unital,spectralRadius_eq_of_unital,spectrum_eq_of_inverseClosed f hf a]
    rw [he]
    refine (spectralRadius_le_nnnorm (f a)).trans_lt ?_
    exact_mod_cast ha
  obtain ⟨q,h₁,h₂⟩ := exists_between hr
  have hqfin : q≠⊤ := ne_of_lt (h₂.trans (by simp))
  have hqpos : 0<q := zero_le.trans_lt h₁
  let r := q.toReal
  have hr0 : 0≤r := ENNReal.toReal_nonneg
  have hr1 : r<1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_lt_toReal hqfin ENNReal.one_ne_top |>.2 h₂
  have hlim := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius a
  have hbound : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (‖a^n‖ ^ (1/n:ℝ)) < q :=
    hlim.eventually_lt tendsto_const_nhds h₁
  have hbound' : ∀ᶠ n : ℕ in atTop, ‖a^n‖ ≤ r^n := by
    filter_upwards [hbound,eventually_ge_atTop 1] with n hn hn1
    have hnr : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn1)
    have hn' : ‖a^n‖ ^ (1/n:ℝ) < r := by
      rw [← ENNReal.ofReal_toReal hqfin] at hn
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)).mp hn
    have he : (‖a^n‖ ^ (1/n:ℝ)) ^ (n:ℝ)=‖a^n‖ := by
      rw [← Real.rpow_mul (norm_nonneg _),one_div_mul_cancel (ne_of_gt hnr),Real.rpow_one]
    have hn'' := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hn'.le hnr.le
    rw [he,Real.rpow_natCast] at hn''
    exact hn''
  obtain ⟨N,hN⟩ := eventually_atTop.mp hbound'
  have hs : Summable (fun n : ℕ=>r^n) := summable_geometric_of_lt_one hr0 hr1
  rw [← summable_nat_add_iff N] at hs ⊢
  exact hs.of_nonneg_of_le (fun _=>norm_nonneg _) (fun n=>hN (n+N) (by omega))

include hf in
theorem summable_tc_of_map_norm_lt (a : A) (ha : 4*‖f a‖<1) :
    Summable (fun n : ℕ=>‖tc n • a^n‖) := by
  have hsmall : ‖f (4•a)‖<1 := by rw [map_nsmul]; exact norm_nsmul_le.trans_lt (by simpa using ha)
  have hs := summable_norm_powers_of_map_norm_lt_one f hf (4•a) hsmall
  apply hs.of_nonneg_of_le (fun _=>norm_nonneg _)
  intro n
  refine norm_nsmul_le.trans ?_
  calc
    (tc n:ℝ)*‖a^n‖ ≤ (4:ℝ)^n*‖a^n‖ := mul_le_mul_of_nonneg_right (by exact_mod_cast tc_le n) (norm_nonneg _)
    _ = ‖(4•a)^n‖ := by
      rw [show (4•a)^n=(4^n:ℕ) • a^n from smul_pow (4:ℕ) a n, ← Nat.cast_smul_eq_nsmul ℂ, norm_smul]
      simp

include hf in
theorem map_hT_of_inverseClosed (hcont : Continuous f) (a : A) (ha : 4*‖f a‖<1) :
    f (hT a)=hT (f a) := by
  have hs := (summable_tc_of_map_norm_lt f hf a ha).of_norm
  unfold hT
  rw [hs.map_tsum f hcont]
  simp only [map_nsmul,map_pow]

include hf in
theorem map_idemFix_of_inverseClosed (hcont : Continuous f) (a : A) (ha : 4*‖f a-f a*f a‖<1) :
    f (idemFix a)=idemFix (f a) := by
  unfold idemFix
  rw [map_add,map_mul,map_sub,map_add,map_one,map_hT_of_inverseClosed f hf hcont (a-a*a) (by simpa using ha),map_sub,map_mul]

end Novikov
