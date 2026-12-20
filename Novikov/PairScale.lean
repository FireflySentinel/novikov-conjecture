module

public import Novikov.DegreeScale

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Cut IntegratedWords MeasureTheory Set Filter
open scoped ENNReal Topology Classical Matrix.Norms.Operator

variable {G : Type*} [SeminormedGroup G] {a κ ζ H γ loss Λ : ℝ} {n m c : ℕ}

def pairConstant (H : ℝ) (c : ℕ) : ℝ := H * H * degreeConstant c

theorem pairConstant_ge_one (hH : 1 ≤ H) (c : ℕ) : 1 ≤ pairConstant H c :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hH hH) (degreeConstant_ge_one _)

def coefficientExponent (C : ChartConnection G) (w : SmoothedWord G) (i : RowIndex G)
    (κ γ Λ : ℝ) (n : ℕ) :=
  γ/16*n + κ/2*(pathVariation dist i.path + Λ) + rowTransportLog C w i

def RowCoefficientEstimate (C : ChartConnection G) (w : SmoothedWord G) (i : RowIndex G)
    (J : w.Monomial) (κ γ Λ H ζ : ℝ) (m n k : ℕ) : Prop :=
  |w.rowCoefficient C i J| ≤ H^(m+1) * Real.exp (coefficientExponent C w i κ γ Λ n) *
    (ζ*n)^k * degreeScale n k

variable (C : ChartConnection G) (w z : SmoothedWord G) (i j : RowIndex G)

theorem coefficientExponent_pair (hΛ : 0 ≤ Λ) (hκ : 4*κ ≤ a)
    (h : rowTransportLog C w i + rowTransportLog C z j ≤
      γ/8*n + κ/2*(inputVariation i j + 2*Λ) - loss) :
    Real.exp (coefficientExponent C w i κ γ Λ n + κ*(Λ - pathVariation dist i.path)) *
      Real.exp (coefficientExponent C z j κ γ Λ n + κ*(Λ - pathVariation dist j.path)) ≤
        Real.exp (γ/4*n - loss) * Real.exp (a*Λ) := by
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  unfold coefficientExponent
  unfold inputVariation at h
  linarith only [h,mul_le_mul_of_nonneg_right hκ hΛ]

theorem pair_scale_product {E F R S : ℝ} {k l : ℕ}
    (hH : 0 ≤ H) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hn : 1 ≤ (n:ℝ)) (hk : k+l ≤ m+c)
    (he : E*F ≤ Real.exp (γ/4*n-loss)*Real.exp (a*Λ))
    (hd : R*S ≤ (ζ*n)^m) :
    H^(m+1)*E*degreeScale n k*R * (H^(m+1)*F*degreeScale n l*S) ≤
      pairConstant H c^(m+1)*Real.exp (γ/4*n-loss)*lengthFactor ζ n m*Real.exp (a*Λ) := by
  have hs := (degreeScale_mul n k l).trans (degreeScale_le hn hk)
  have h₁ := degreeScale_nonneg n k
  have h₂ := degreeScale_nonneg n l
  have h₃ := degreeScale_nonneg n m
  have h₄ : 0 ≤ degreeConstant c := zero_le_one.trans (degreeConstant_ge_one _)
  calc
    _ = (H*H)^(m+1) * (E*F) * (degreeScale n k * degreeScale n l) * (R*S) := by
        rw [mul_pow]
        ring
    _ ≤ (H*H)^(m+1) * (Real.exp (γ/4*n-loss)*Real.exp (a*Λ)) *
        (degreeConstant c^(m+1)*degreeScale n m) * (ζ*n)^m := by gcongr
    _ = _ := by
      rw [pairConstant,mul_pow,lengthFactor,degreeScale]
      ring

theorem pair_scale (I : w.Monomial) (J : z.Monomial) {k l : ℕ}
    (hH : 0 ≤ H) (hΛ : 0 ≤ Λ) (hκ : 0 ≤ κ) (ha : 4*κ ≤ a)
    (hn : 1 ≤ (n:ℝ)) (hζ : 1 ≤ ζ*n) (hv : pathVariation dist w.path ≤ Λ)
    (hv' : pathVariation dist z.path ≤ Λ)
    (h : rowTransportLog C w i + rowTransportLog C z j ≤
      γ/8*n + κ/2*(inputVariation i j + 2*Λ) - loss)
    (hk : k+l ≤ m+c) (hd : k+l+I.card+J.card ≤ m+i.monomial.card+j.monomial.card)
    (hi : RowCoefficientEstimate C w i I κ γ Λ H ζ m n k)
    (hj : RowCoefficientEstimate C z j J κ γ Λ H ζ m n l) :
    |w.weightedRowCoefficient C (RowIndex.weight κ ζ n (pathVariation dist)) i I| *
      |z.weightedRowCoefficient C (RowIndex.weight κ ζ n (pathVariation dist)) j J| ≤
      pairConstant H c^(m+1)*Real.exp (γ/4*n-loss)*lengthFactor ζ n m*Real.exp (a*Λ) := by
  have hW := zero_lt_one.trans_le hζ
  have hi' := w.weightedRowCoefficient_scale C i I hκ hW hv hi
  have hj' := z.weightedRowCoefficient_scale C j J hκ hW hv' hj
  exact (mul_le_mul hi' hj' (abs_nonneg _) ((abs_nonneg _).trans hi')).trans
    (pair_scale_product hH
      (by positivity) (by positivity) hn hk
      (coefficientExponent_pair C w z i j hΛ ha h) (degreeRatio_le hζ hd))

end Novikov.PathCalculus
