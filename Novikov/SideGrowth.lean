module

public import Novikov.InputJet

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Filter

variable {B C γ κ ζ : ℝ} {d len m k r t n s : ℕ}

def sideGrowth (C κ : ℝ) (s : ℕ) : ℝ :=
  (2:ℝ)^((2+2*s)*s+5+2*s) * C^(5+2*s) * jumpConstant κ^(1+s)

theorem sideGrowth_ge_one (hC : 1 ≤ C) (hκ : 0 < κ) (s : ℕ) : 1 ≤ sideGrowth C κ s :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hC))
    (one_le_pow₀ (jumpConstant_ge_one hκ))

theorem outerCoefficient_le (hB : 0 ≤ B) (ht : t ≤ s) (d : ℕ) :
    ((d:ℝ)+(2:ℝ)^(d+s)*B)^t ≤ (2:ℝ)^((d+s)*s)*(1+B)^s := by
  have hd : (d:ℝ) ≤ (2:ℝ)^d := by exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
  have hx := hd.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (Nat.le_add_right d s))
  have he : (d:ℝ)+(2:ℝ)^(d+s)*B ≤ (2:ℝ)^(d+s)*(1+B) := by linarith
  have hone : 1 ≤ (2:ℝ)^(d+s)*(1+B) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith)
  rw [pow_mul,←mul_pow]
  exact (pow_le_pow_left₀ (by positivity) he t).trans (pow_le_pow_right₀ hone ht)

theorem sideGrowth_pow (hC : 1 ≤ C) (hκ : 0 < κ) (hd : d ≤ 2*m+s)
    (hr : r ≤ m) (hlen : len ≤ 3*m+s+1) (hk : k ≤ m+s) :
    (2:ℝ)^((d+s)*s) * 2^(s+d+2*r+1) * C^(len+k+1) * jumpConstant κ^k ≤
      sideGrowth C κ s ^ (m+1) := by
  have hj := jumpConstant_ge_one hκ
  rw [sideGrowth,mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_add]
  have hh : (d+s)*s+s+d+2*r+1 ≤ ((2+2*s)*s+5+2*s)*(m+1) := by
    nlinarith [Nat.mul_le_mul_right s hd,Nat.zero_le (s*s*m)]
  gcongr <;> norm_num <;> nlinarith

theorem side_total_growth (hC : 1 ≤ C) (hκ : 0 < κ) (hn : 0 < (n:ℝ)) (hζ : 1 ≤ ζ*n)
    (hB : 0 ≤ B) (hBn : (1+B)^s ≤ Real.exp (γ/32*n)) (ht : t ≤ s)
    (hd : d ≤ 2*m+s) (hr : r ≤ m) (hlen : len ≤ 3*m+s+1) (hk : k ≤ m+s)
    (V Λ H : ℝ) :
    ((d:ℝ)+(2:ℝ)^(d+s)*B)^t * (2^(s+d+2*r+1) * traceJetMajorant C ζ (γ/32) κ Λ H n len k V) ≤
      sideGrowth C κ s ^ (m+1) * Real.exp (γ/16*n + κ/2*(V+Λ) + H) *
        (ζ*n)^(k+t) * degreeScale n (k+t) := by
  have hz : 0 < ζ := pos_of_mul_pos_left (zero_lt_one.trans_le hζ) hn.le
  have hj := jumpConstant_ge_one hκ
  have hA := traceJetMajorant_nonneg hC hz.le hκ (γ/32) Λ H n len k V
  have hb := (outerCoefficient_le hB ht d).trans
    (mul_le_mul_of_nonneg_left hBn (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) _))
  have hc := sideGrowth_pow hC hκ hd hr hlen hk
  have hp := coefficientPower_mono ζ n hn hζ (Nat.le_add_right k t)
  have hzero : 0 ≤ coefficientPower ζ n k := by unfold coefficientPower; positivity
  refine (mul_le_mul_of_nonneg_right hb (by positivity :
    0 ≤ (2:ℝ)^(s+d+2*r+1)*traceJetMajorant C ζ (γ/32) κ Λ H n len k V)).trans ?_
  have he : γ/16*n + κ/2*(V+Λ) + H = γ/32*n + γ/32*n + κ/2*(V+Λ) + H := by ring
  have hu := sideGrowth_ge_one hC hκ s
  calc
    _ = ((2:ℝ)^((d+s)*s) * 2^(s+d+2*r+1) * C^(len+k+1) * jumpConstant κ^k) *
        Real.exp (γ/16*n + κ/2*(V+Λ) + H) * coefficientPower ζ n k := by
      rw [he,Real.exp_add,Real.exp_add,Real.exp_add]
      unfold traceJetMajorant
      ring
    _ ≤ sideGrowth C κ s ^ (m+1) * Real.exp (γ/16*n + κ/2*(V+Λ) + H) *
        coefficientPower ζ n (k+t) := mul_le_mul (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le) hp
          hzero (by positivity)
    _ = _ := by rw [coefficientPower,degreeScale,←mul_assoc]

end Novikov.PathCalculus
