module

public import Novikov.KernelPenalty

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Cut IntegratedWords MeasureTheory Set Filter
open scoped ENNReal Topology Classical Matrix.Norms.Operator

def degreeScale (n k : ℕ) : ℝ := (1 + (k:ℝ)/n)^((k:ℝ)/4)

def degreeConstant (c : ℕ) : ℝ := Real.exp ((c:ℝ)*(c+2))

variable {n k m c : ℕ}

theorem degreeScale_nonneg (n k : ℕ) : 0 ≤ degreeScale n k := by
  unfold degreeScale
  positivity

theorem degreeConstant_ge_one (c : ℕ) : 1 ≤ degreeConstant c :=
  Real.one_le_exp_iff.mpr (by positivity)

theorem degreeScale_le (hn : 1 ≤ (n:ℝ)) (hk : k ≤ m+c) :
    degreeScale n k ≤ degreeConstant c ^ (m+1) * degreeScale n m := by
  have hn' : (0:ℝ) < n := zero_lt_one.trans_le hn
  have hk' : (k:ℝ) ≤ m+c := by exact_mod_cast hk
  have hl : Real.log (1+(k:ℝ)/n) ≤ (c:ℝ) + Real.log (1+(m:ℝ)/n) := by
    rw [← Real.log_exp (c:ℝ),← Real.log_mul (Real.exp_pos _).ne' (by positivity)]
    apply Real.log_le_log (by positivity)
    have hc := Real.add_one_le_exp (c:ℝ)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α:=ℝ) c)]

  have h0 : 0 ≤ Real.log (1+(m:ℝ)/n) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have h1 : Real.log (1+(m:ℝ)/n) ≤ (m:ℝ) := by
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    linarith [div_le_self (Nat.cast_nonneg (α:=ℝ) m) hn]
  rw [degreeScale,degreeScale,degreeConstant,Real.rpow_def_of_pos (by positivity),
    Real.rpow_def_of_pos (by positivity),← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  push_cast
  have he := mul_le_mul hl (div_le_div_of_nonneg_right hk' (by norm_num : (0:ℝ) ≤ 4))
    (by positivity) (by positivity)
  refine he.trans ?_
  nlinarith [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α:=ℝ) c),
    show 0 ≤ (m:ℝ)*c*c by positivity, show 0 ≤ (m:ℝ)*c by positivity]

theorem degreeScale_mul (n k l : ℕ) :
    degreeScale n k * degreeScale n l ≤ degreeScale n (k+l) := by
  unfold degreeScale
  rw [Nat.cast_add,add_div (k:ℝ) l 4,Real.rpow_add (by positivity)]
  gcongr <;> linarith

theorem degreeRatio_le {k₁ k₂ I₁ I₂ J₁ J₂ : ℕ} {W : ℝ} (hW : 1 ≤ W)
    (h : k₁+k₂+J₁+J₂ ≤ m+I₁+I₂) :
    W^(k₁+J₁)/W^I₁ * (W^(k₂+J₂)/W^I₂) ≤ W^m := by
  have hW₀ : 0 < W := zero_lt_one.trans_le hW
  rw [div_mul_div_comm,div_le_iff₀ (by positivity),← pow_add,← pow_add,← pow_add]
  exact pow_le_pow_right₀ hW (by omega)

variable {G : Type*} [SeminormedGroup G] {κ ζ : ℝ}

theorem SmoothedWord.weightedRowCoefficient_scale (w : SmoothedWord G) (C : ChartConnection G)
    (i : RowIndex G) (J : w.Monomial) {H U Λ : ℝ} (hκ : 0 ≤ κ)
    (hW : 0 < ζ*n) (hv : pathVariation dist w.path ≤ Λ)
    (h : |w.rowCoefficient C i J| ≤ H * Real.exp U * (ζ*n)^k * degreeScale n k) :
    |w.weightedRowCoefficient C (RowIndex.weight κ ζ n (pathVariation dist)) i J| ≤
      H * Real.exp (U + κ*(Λ - pathVariation dist i.path)) * degreeScale n k *
        ((ζ*n)^(k+J.card)/(ζ*n)^i.monomial.card) := by
  rw [SmoothedWord.weightedRowCoefficient,abs_div,abs_mul,RowIndex.weight,RowIndex.weight,
    SmoothedWord.output_path,SmoothedWord.output,RowIndex.ofPath_monomial,Finset.card_map,
    abs_of_nonneg (by positivity : 0 ≤ Real.exp (κ*pathVariation dist w.path) * (ζ*n)^J.card),
    abs_of_nonneg (by positivity : 0 ≤ Real.exp (κ*pathVariation dist i.path) * (ζ*n)^i.monomial.card)]
  refine le_trans (b:= H * Real.exp U * (ζ*n)^k * degreeScale n k *
    (Real.exp (κ*Λ)*(ζ*n)^J.card) /
    (Real.exp (κ*pathVariation dist i.path)*(ζ*n)^i.monomial.card)) ?_ ?_
  · exact div_le_div_of_nonneg_right
      (mul_le_mul h (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv hκ)) (by positivity))
        (by positivity) ((abs_nonneg _).trans h)) (by positivity)
  rw [Real.exp_add,mul_sub,Real.exp_sub,pow_add]
  exact le_of_eq (by ring)

end Novikov.PathCalculus
