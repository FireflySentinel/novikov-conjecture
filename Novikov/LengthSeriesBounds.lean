module

public import NovikovDefinitions.KernelControl
public import Novikov.KernelTails

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Cut IntegratedWords MeasureTheory Set Filter
open scoped ENNReal Topology Classical

variable {K ζ γ ε a c t : ℝ} {n : ℕ}

theorem kernelLengthTerm_nonneg (hK : 0 ≤ K) (hζ : 0 ≤ ζ) (n m : ℕ) :
    0 ≤ kernelLengthTerm K ζ n m := by
  unfold kernelLengthTerm
  positivity

theorem lengthBound_sum (hK : 0 ≤ K) (hζ : 0 ≤ ζ) (t : ℝ)
    (hs : Summable (kernelLengthTerm K ζ n))
    (h : ∑' m, kernelLengthTerm K ζ n m ≤ 3 * Real.exp (ε * n)) :
    (∑' m, lengthBound K ζ n t m) ≤ ENNReal.ofReal (Real.exp t * (3 * Real.exp (ε*n))) := by
  have hnn (m : ℕ) := mul_nonneg (Real.exp_pos t).le (kernelLengthTerm_nonneg hK hζ n m)
  unfold lengthBound
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn (hs.mul_left _),tsum_mul_left]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)

theorem lengthBound_tail (hK : 0 ≤ K) (hζ : 0 ≤ ζ) (t : ℝ)
    (hs : Summable (kernelLengthTerm K ζ n))
    (h : (∑' m, if n^2 < m then kernelLengthTerm K ζ n m else 0) ≤ 2 * (1/2:ℝ)^(n^2)) :
    (∑' m, if n^2 < m then lengthBound K ζ n t m else 0) ≤
      ENNReal.ofReal (Real.exp t * (2 * (1/2:ℝ)^(n^2))) := by
  let v m := if n^2 < m then kernelLengthTerm K ζ n m else 0
  have hv m : 0 ≤ v m := by
    unfold v
    split
    · exact kernelLengthTerm_nonneg hK hζ n m
    · exact le_rfl
  have hs' : Summable v := hs.of_nonneg_of_le hv (fun m => by
    unfold v
    split
    · exact le_rfl
    · exact kernelLengthTerm_nonneg hK hζ n m)
  have hnn m := mul_nonneg (Real.exp_pos t).le (hv m)
  have he (m : ℕ) : (if n^2 < m then lengthBound K ζ n t m else 0) =
      ENNReal.ofReal (Real.exp t * v m) := by
    unfold v
    split <;> simp [lengthBound]
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn (hs'.mul_left _),tsum_mul_left]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)

theorem exp_length_tail_eventually (ha : 0 < a) (hγ : 0 < γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    Real.exp (γ/2*n) * (2 * (1/2:ℝ)^(n^2)) + Real.exp (-a*↑(n^2)) * Real.exp (γ*n) ≤
      Real.exp (-(c*(n:ℝ)^2)) := by
  let c := min a (Real.log 2) / 2
  have hc : 0 < c := half_pos (lt_min ha (Real.log_pos (by norm_num)))
  have hca : 2*c ≤ a := by dsimp [c]; linarith [min_le_left a (Real.log 2)]
  have hcl : 2*c ≤ Real.log 2 := by dsimp [c]; linarith [min_le_right a (Real.log 2)]
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop 1, (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop ((γ + 2 * Real.log 2)/c))] with n hn hn'
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hb : γ*n + 2*Real.log 2 ≤ c*(n:ℝ)^2 := by
    have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hn') (Nat.cast_nonneg n)
    nlinarith [Real.log_pos (by norm_num : (1:ℝ)<2)]
  have he : 2 = Real.exp (Real.log 2) := (Real.exp_log (by norm_num : (0:ℝ)<2)).symm
  have he' : (1/2:ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg,← he,one_div]
  have h₁ : Real.exp (γ/2*n) * (2 * (1/2:ℝ)^(n^2)) * 2 ≤ Real.exp (-(c*(n:ℝ)^2)) := by
    rw [he',← Real.exp_nat_mul,mul_assoc,mul_right_comm (2:ℝ)]
    rw [show (2:ℝ)*2 = Real.exp (Real.log 2+Real.log 2) by rw [Real.exp_add,← he],
      ← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    push_cast
    linarith [mul_le_mul_of_nonneg_right hcl (sq_nonneg (n:ℝ)),mul_nonneg hγ.le (Nat.cast_nonneg n)]
  have h₂ : Real.exp (-a*↑(n^2)) * Real.exp (γ*n) * 2 ≤ Real.exp (-(c*(n:ℝ)^2)) := by
    calc
      _ = Real.exp (-a*(n:ℝ)^2 + γ*n + Real.log 2) := by
        rw [Real.exp_add,Real.exp_add,← he]
        push_cast
        rfl
      _ ≤ _ := Real.exp_le_exp.mpr (by
        linarith [mul_le_mul_of_nonneg_right hca (sq_nonneg (n:ℝ)),Real.log_pos (by norm_num : (1:ℝ)<2)])
  linarith

theorem lengthEstimates_eventually {c₀ : ℝ}
    (ha : 0 < a) (hK : 1 ≤ K) (hγ : 0 < γ) (hc₀ : 101*γ ≤ c₀) :
    ∃ ζ₀ c : ℝ, 0 < ζ₀ ∧ 0 < c ∧ ∀ ζ : ℝ, 0 < ζ → ζ ≤ ζ₀ →
      ∀ᶠ n : ℕ in atTop, LengthEstimates a K ζ γ c₀ c n := by
  have hε : 0 < γ/4 := by positivity
  obtain ⟨ζ₀,hζ₀,h⟩ := kernelLengthSeries K (γ/4) hK hε
  obtain ⟨c,hc,hc'⟩ := exp_length_tail_eventually ha hγ
  refine ⟨ζ₀,c,hζ₀,hc,fun ζ hζ hζ' => ?_⟩
  filter_upwards [eventually_ge_atTop 1,hc',exp_eventually_ge hε 3] with n hn htail he
  obtain ⟨hs,hsum,ht⟩ := h ζ n hζ hζ' hn
  have hK₀ := zero_le_one.trans hK
  have hbase (t : ℝ) : (∑' m, lengthBound K ζ n t m) ≤
      ENNReal.ofReal (Real.exp (t + γ/2*n)) := by
    refine (lengthBound_sum hK₀ hζ.le t hs hsum).trans (ENNReal.ofReal_le_ofReal ?_)
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)
      (Real.exp_pos _).le).trans_eq
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  have hall := hbase (γ/2*n)
  rw [show γ/2*n+γ/2*n=γ*n by ring] at hall
  refine ⟨hall,?_,?_⟩
  · have ht' := lengthBound_tail hK₀ hζ.le (γ/2*n) hs ht
    refine (add_le_add ht' (mul_le_mul_right hall _)).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_add (by positivity)
      (by positivity)]
    exact ENNReal.ofReal_le_ofReal htail
  · apply (hbase _).trans
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_right hc₀ (Nat.cast_nonneg n)]))

end Novikov.PathCalculus
