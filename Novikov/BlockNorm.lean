module

public import NovikovDefinitions.BlockNorm

public import Novikov.Domination
public import Novikov.BottSupport
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix

@[expose] public section

noncomputable section

open Bost WithLp
open scoped Matrix.Norms.Operator

namespace Novikov.Cut

variable {d X G A : Type*} [Fintype d] [NonUnitalCStarAlgebra A]

theorem cNorm_nonneg (a : Matrix d d A) : 0 ≤ cNorm a := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  exact norm_nonneg (CStarMatrix.ofMatrix a)

theorem le_cNorm (a : Matrix d d A) (i j : d) : ‖a i j‖ ≤ cNorm a := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  exact CStarMatrix.norm_entry_le_norm (M := CStarMatrix.ofMatrix a) (i := i) (j := j)

open CStarMatrix WithCStarModule in
theorem cNorm_le_sum (a : Matrix d d A) :
    cNorm a ≤ ∑ j, ∑ i, ‖a i j‖ := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  let M := CStarMatrix.ofMatrix a
  change ‖M‖ ≤ ∑ j, ∑ i, ‖M i j‖
  rw [CStarMatrix.norm_def]
  refine (toCLM M).opNorm_le_bound (by positivity) fun v => ?_
  simp only [toCLM_apply_eq_sum, Finset.sum_mul]
  apply pi_norm_le_sum_norm _ |>.trans
  gcongr with i _
  apply norm_sum_le _ _ |>.trans
  gcongr with j _
  apply norm_mul_le _ _ |>.trans
  rw [mul_comm]
  gcongr
  exact norm_apply_le_norm v j

variable [Group G] {α : IsometricAction ℂ G A}

theorem blockNorm_nonneg (a : Matrix d d (CutAlgebra α)) : 0 ≤ blockNorm a :=
  add_nonneg (cNorm_nonneg _) (tsum_nonneg fun _ => cNorm_nonneg _)

theorem hasSum_coeff_entries (a : Matrix d d (CutAlgebra α)) :
    HasSum (fun g => ∑ j, ∑ i, ‖coeffBlock a g i j‖)
      (∑ j, ∑ i, ‖(ofLp (a i j)).snd‖) := by
  apply hasSum_sum
  intro j _
  apply hasSum_sum
  intro i _
  rw [CrossedProduct.norm_eq_tsum]
  exact (CrossedProduct.summable_norm _).hasSum

theorem summable_cNorm_coeff (a : Matrix d d (CutAlgebra α)) :
    Summable fun g => cNorm (coeffBlock a g) :=
  .of_nonneg_of_le (fun _ => cNorm_nonneg _) (fun _ => cNorm_le_sum _)
    (hasSum_coeff_entries a).summable

theorem blockNorm_le_sum (a : Matrix d d (CutAlgebra α)) :
    blockNorm a ≤ ∑ j, ∑ i, ‖a i j‖ := by
  have hc := (summable_cNorm_coeff a).tsum_le_tsum
    (fun g => cNorm_le_sum (coeffBlock a g)) (hasSum_coeff_entries a).summable
  rw [(hasSum_coeff_entries a).tsum_eq] at hc
  refine (add_le_add (cNorm_le_sum (scalarBlock a)) hc).trans_eq ?_
  simp only [unitization_norm_def, scalarBlock, Matrix.map_apply, Finset.sum_add_distrib]

theorem entry_le_blockNorm (a : Matrix d d (CutAlgebra α)) (i j : d) :
    ‖a i j‖ ≤ blockNorm a := by
  rw [unitization_norm_def, CrossedProduct.norm_eq_tsum]
  exact add_le_add (le_cNorm (scalarBlock a) i j)
    ((CrossedProduct.summable_norm _).tsum_le_tsum (fun g => le_cNorm (coeffBlock a g) i j)
      (summable_cNorm_coeff a))

theorem blockNorm_le_op (a : Matrix d d (CutAlgebra α)) :
    blockNorm a ≤ (Fintype.card d : ℝ) ^ 2 * ‖a‖ := by
  refine (blockNorm_le_sum a).trans ?_
  calc
    _ ≤ ∑ _ : d, ∑ _ : d, ‖a‖ :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => norm_entry_le_op a i j
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem op_le_blockNorm (a : Matrix d d (CutAlgebra α)) :
    ‖a‖ ≤ Fintype.card d * blockNorm a := by
  refine row_bound_op (mul_nonneg (Nat.cast_nonneg _) (blockNorm_nonneg a)) _ fun i => ?_
  calc
    _ ≤ ∑ _ : d, blockNorm a := Finset.sum_le_sum fun j _ => entry_le_blockNorm a i j
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable [Fintype X]

local notation "T" => Matrix (X × X) (X × X) (Matrix d d (CutAlgebra α))

theorem pairNorm_nonneg (a : T) : 0 ≤ pairNorm a := domNorm_nonneg _

theorem pairNorm_le_domNorm (a : T) :
    pairNorm a ≤ (Fintype.card d : ℝ) ^ 2 * domNorm a := by
  have h : domNorm (a.map blockNorm) ≤ domNorm ((Fintype.card d ^ 2) • a) := by
    apply domNorm_mono
    intro i j
    rw [Matrix.map_apply, Real.norm_of_nonneg (blockNorm_nonneg _), Matrix.smul_apply,
      ← Nat.cast_smul_eq_nsmul ℂ, norm_smul, Complex.norm_natCast, Nat.cast_pow]
    exact blockNorm_le_op _
  exact h.trans ((domNorm_nsmul_le _ _).trans_eq (by rw [Nat.cast_pow]))

theorem domNorm_le_pairNorm (a : T) :
    domNorm a ≤ Fintype.card d * pairNorm a := by
  refine le_trans (b := domNorm ((Fintype.card d : ℝ) • a.map blockNorm)) ?_
    ((domNorm_smul_le _ _).trans_eq (by rw [Real.norm_natCast]; rfl))
  apply domNorm_mono
  intro i j
  rw [Matrix.smul_apply, norm_smul, Real.norm_natCast, Matrix.map_apply,
    Real.norm_of_nonneg (blockNorm_nonneg _)]
  exact op_le_blockNorm _

end Novikov.Cut
