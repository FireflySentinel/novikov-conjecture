module

public import Novikov.DiscardEstimate

@[expose] public section

noncomputable section

open Bost Filter MeasureTheory
open scoped Matrix Matrix.Norms.Operator

namespace Novikov.Cut

universe u v w

variable {G : Type u} {A : Type v} {d : Type} {X : Type u} [Group G]
    [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
    [Fintype d] [Fintype X] {m : ℕ} {Ω : Type w} [MeasurableSpace Ω] {ν : Measure Ω}

local notation "T" => TransferMatrix α X d

attribute [local instance] transferMatrixNorm transferMatrixENorm transferMatrixComplete

theorem integral_stage_norm {F : Ω → SampleSummand α X d}
    (hf : Integrable (fun u => (F u).value) ν) (hb : Integrable (fun u => (F u).weight) ν)
    (E₀ : T) (hE : domNorm E₀ ≤ 1)
    {x : ℝ} (hc : 2048 ≤ Real.exp x)
    (hsize : 2 * (Fintype.card d : ℝ) ≤ Real.exp x)
    (hbound : (∫ u, (F u).weight ∂ν) ≤ Real.exp x) :
    domNorm (E₀ + ∫ u, (F u).value ∂ν) + 1 ≤ Real.exp (2*x) := by
  have h := (integral_value_bound hf hb).trans (mul_le_mul_of_nonneg_left hbound
    (Nat.cast_nonneg (Fintype.card d)))
  rw [two_mul x, Real.exp_add]
  have h' := domNorm_add_le E₀ (∫ u, (F u).value ∂ν)
  nlinarith [mul_le_mul_of_nonneg_right hsize (Real.exp_pos x).le]

variable [DecidableEq X] [DecidableEq d]

omit [DecidableEq X] in
theorem integral_stage_defect (v : T) {x y : ℝ}
    (hsize : (Fintype.card d : ℝ) ≤ Real.exp x) (hy : 100*x ≤ y)
    (hd : pairNorm (v*v-v) ≤ Real.exp (-y)) :
    domNorm (v - v*v) ≤ Real.exp (-99*x) := by
  rw [domNorm_sub_rev]
  refine (domNorm_le_pairNorm _).trans ?_
  calc
    _ ≤ Real.exp x * Real.exp (-y) := mul_le_mul hsize hd (pairNorm_nonneg _) (Real.exp_pos _).le
    _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith

theorem eventually_stage_scales (d : Type) [Fintype d] {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, 2048 ≤ Real.exp (γ*n) ∧
      2 * (Fintype.card d : ℝ) ≤ Real.exp (γ*n) ∧
      (Fintype.card d : ℝ)^2 ≤ Real.exp (γ*n) ∧
      100 * (γ*n) ≤ c * (n:ℝ)^2 := by
  filter_upwards [exp_eventually_ge hγ 2048, exp_eventually_ge hγ (2 * Fintype.card d),
    exp_eventually_ge hγ ((Fintype.card d : ℝ)^2),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (100 * γ / c))] with n h h' h'' hn
  refine ⟨h,h',h'',?_⟩
  have H := mul_le_mul_of_nonneg_right ((div_le_iff₀' hc).mp hn) (Nat.cast_nonneg n)
  linarith

variable [α.PreservesStar]

theorem assemble_integral_estimate (s : SamplePosition X G m) (deg : X → ZMod 2)
    (n : ℕ) (x y : ℝ) (Jc : Matrix d d ℂ) (hJ : Jcᴴ = Jc) (hJJ : Jc * Jc = 1)
    (b : HermitianForm (CutAlgebra α))
    (hm : 0 < m) (hx : 0 ≤ x) (hc : 2048 ≤ Real.exp x)
    (hsize : 2 * (Fintype.card d : ℝ) ≤ Real.exp x)
    (hsize' : (Fintype.card d : ℝ)^2 ≤ Real.exp x) (hy : 100*x ≤ y)
    {F : Ω → SampleSummand α X d} (hcell : ∀ᵐ u ∂ν, (F u).inCells s (radius n))
    (hf : Integrable (fun u => (F u).value) ν) (hb : Integrable (fun u => (F u).weight) ν)
    (hl : Integrable (fun u => (F u).leftWeight s (radius n)) ν)
    (hr : Integrable (fun u => (F u).rightWeight s (radius n)) ν)
    (hbound : (∫ u, (F u).weight ∂ν) ≤ Real.exp x)
    (hl' : (∫ u, (F u).leftWeight s (radius n) ∂ν) ≤ Real.exp (-100*x))
    (hr' : (∫ u, (F u).rightWeight s (radius n) ∂ν) ≤ Real.exp (-100*x))
    (E₀ v : T) (hv : v = E₀ + ∫ u, (F u).value ∂ν)
    (hd : pairNorm (v*v-v) ≤ Real.exp (-y))
    (hvo : star v * transferPairing α deg Jc = transferPairing α deg Jc * v)
    (hE : E₀ * E₀ = E₀) (hEo : star E₀ * transferPairing α deg Jc = transferPairing α deg Jc * E₀)
    (hEs : isScalar E₀) (hEn : domNorm E₀ ≤ 1)
    (hEp : Propagates s.positions 0 (Matrix.compRingEquiv _ _ _ E₀))
    (hclass : ∀ h : 4 * domNorm (v - v*v) < 1,
      correctedClass v (transferPairing α deg Jc) h (transferPairing_star deg hJ)
        (transferPairing_sq deg hJJ) hvo -
      blockClass E₀ (transferPairing α deg Jc) hE (transferPairing_star deg hJ)
        (transferPairing_sq deg hJJ) hEo = 2 • Witt.of b) :
    let S := assembleStage s deg v E₀ n
    S.hasClass Jc m b ∧ S.prop ≤ finalRadius m n ∧ S.norm ≤ Real.exp (4*x) ∧
    S.error ≤ Real.exp (-(83 + 89 * truncDegree n) * x) := by
  have hD := integral_stage_defect v (show (Fintype.card d : ℝ) ≤ Real.exp x by
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card d)]) hy hd
  have hdv := cutoff_small_defect hx hc (domNorm_nonneg _) (hD.trans
    (Real.exp_le_exp.mpr (show -99*x ≤ -90*x by linarith)))
  refine assembleStage_estimate s deg v E₀ n x Jc hJ hJJ b hm hx hc hsize' ?_ hD ?_
    hvo hE hEo hEs hEp hdv (hclass hdv)
  · rw [hv]
    exact integral_stage_norm hf hb E₀ hEn hc hsize hbound
  · rw [hv]
    exact cutoff_integral_bound s (radius n) hcell hf hl hr E₀ hsize hl' hr'

end Novikov.Cut
