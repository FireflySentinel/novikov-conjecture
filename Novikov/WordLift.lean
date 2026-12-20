module

public import NovikovDefinitions.KernelEstimates

public import Novikov.CoefficientLift
public import Novikov.PathWordEvaluation

@[expose] public section

noncomputable section

open Bost Bost.Analytic Bost.CrossedProduct WithLp Novikov.PathCalculus
open scoped Matrix Matrix.Norms.Operator Classical

namespace Novikov.Cut

variable {G A : Type*} [Group G] [NonUnitalCStarAlgebra A]
    {α : IsometricAction ℂ G A}
    {d : Type} [Fintype d] [DecidableEq d]



theorem wordBlock_nil (p : Matrix d d (CutAlgebra α)) : wordBlock p [] = 1 := rfl

theorem wordBlock_cons (p : Matrix d d (CutAlgebra α)) (g : G) (l : List G) :
    wordBlock p (g :: l) = Moment.coefficientTerm p g * wordBlock p l := by
  simp only [wordBlock, List.map_cons, List.prod_cons]

theorem wordBlock_append (p : Matrix d d (CutAlgebra α)) (l l' : List G) :
    wordBlock p (l ++ l') = wordBlock p l * wordBlock p l' := by
  simp only [wordBlock, List.map_append, List.prod_append]

theorem wordBlock_supported (p : Matrix d d (CutAlgebra α)) (l : List G) :
    MatrixSupported (fun _ _ => {l.prod}) (wordBlock p l) := by
  induction l with
  | nil => exact matrixSupported_one fun _ => rfl
  | cons g l ih =>
    rw [wordBlock_cons, List.prod_cons]
    apply matrixSupported_mul (S := fun _ _ => {g}) (coefficientTerm_supported p g) ih
    rintro _ _ _ h (rfl : h = g) k (rfl : k = l.prod)
    exact Set.mem_singleton _

private theorem coefficientLift_fold (p : Matrix d d (CutAlgebra α)) (l : List G)
    (b : G) (a : Matrix d d (BanachUnitization ℂ A)) :
    single b a * coefficientLift α d (wordBlock p l) =
      single (b * l.prod)
        (l.foldl (fun (h,c) g => (h*g, c * wordAction α d h (coefficientLift α d p g))) (b,a)).2 := by
  induction l generalizing b a with
  | nil => simp only [wordBlock_nil, map_one, mul_one, List.prod_nil, List.foldl_nil]
  | cons g l ih =>
    rw [wordBlock_cons, map_mul, coefficientLift_term, ← mul_assoc, single_mul_single, ih]
    simp only [List.prod_cons, List.foldl_cons, mul_assoc]

theorem coefficientLift_word (p : Matrix d d (CutAlgebra α)) (l : List G) :
    coefficientLift α d (wordBlock p l) =
      single l.prod (groupCoefficient (wordAction α d) (coefficientLift α d p) l).2 := by
  have H := coefficientLift_fold p l 1 1
  rw [← one_def, one_mul, one_mul] at H
  exact H

theorem coefficientLift_word_apply (p : Matrix d d (CutAlgebra α)) (l : List G) :
    coefficientLift α d (wordBlock p l) l.prod =
      (groupCoefficient (wordAction α d) (coefficientLift α d p) l).2 := by
  rw [coefficientLift_word, single_apply_self]

theorem entryNorm_single {g : G} {a : CutAlgebra α} (h : EntrySupported {g} a) :
    ‖a‖ = ‖crossedUnitizationLift α a g‖ := by
  rw [unitization_norm_def, unitization_norm_def, lift_fst, lift_snd,
    CrossedProduct.norm_eq_tsum, tsum_eq_single g]
  · by_cases hg : g = 1
    · rw [ite_eq_left hg]
    · have hz : (ofLp a).fst = 0 := by
        by_contra hn
        exact hg (Eq.symm (show (1:G) = g from h.1 hn))
      simp [hg, hz]
  · intro k hk
    exact norm_eq_zero.mpr (h.2 k hk)

theorem wordBlock_bound (p : Matrix d d (CutAlgebra α)) (l : List G) :
    blockNorm (wordBlock p l) ≤ (Fintype.card d : ℝ)^2 *
      ‖(groupCoefficient (wordAction α d) (coefficientLift α d p) l).2‖ := by
  rw [← coefficientLift_word_apply]
  refine (blockNorm_le_sum _).trans ?_
  calc
    _ ≤ ∑ _ : d, ∑ _ : d, ‖coefficientLift α d (wordBlock p l) l.prod‖ := by
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
      rw [entryNorm_single (wordBlock_supported p l i j), ← coefficientLift_apply]
      exact norm_entry_le_op _ i j
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem wordBlock_moment (p : Matrix d d (CutAlgebra α)) (L : G → ℝ) (κ : ℝ)
    (h : Summable fun g => Real.exp (κ * L g) * pointWeight p g) (m : ℕ) :
    Summable (fun g : Fin (m+1) → G =>
        Real.exp (κ * ∑ i, L (g i)) * blockNorm (wordBlock p (List.ofFn g))) ∧
      (∑' g : Fin (m+1) → G, Real.exp (κ * ∑ i, L (g i)) * blockNorm (wordBlock p (List.ofFn g))) ≤
        (Fintype.card d : ℝ)^2 * (∑' g, Real.exp (κ * L g) * ‖coefficientLift α d p g‖)^(m+1) := by
  obtain ⟨hs, hb⟩ := coefficient_moment (m := m) (wordAction α d)
    (coefficientLift α d p) κ L (coefficientLift_moment p h)
  have hd := hs.mul_left ((Fintype.card d : ℝ)^2)
  have hle (g : Fin (m+1) → G) :
      Real.exp (κ * ∑ i, L (g i)) * blockNorm (wordBlock p (List.ofFn g)) ≤
        (Fintype.card d : ℝ)^2 * (Real.exp (κ * ∑ i, L (g i)) *
          ‖(groupCoefficient (wordAction α d) (coefficientLift α d p) (List.ofFn g)).2‖) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (wordBlock_bound p _) (Real.exp_pos _).le
  have hsum := Summable.of_nonneg_of_le
    (fun g => mul_nonneg (Real.exp_pos _).le (blockNorm_nonneg _)) hle hd
  refine ⟨hsum, (hsum.tsum_le_tsum hle hd).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)


def prefixCoefficientProduct (p : Matrix d d (CutAlgebra α)) (b : G) : List G → Matrix d d (BanachUnitization ℂ A)
  | [] => 1
  | g :: l => wordAction α d b (coefficientLift α d p g) * prefixCoefficientProduct p (b*g) l

private theorem coefficientFold_product (p : Matrix d d (CutAlgebra α)) (l : List G)
    (b : G) (a : Matrix d d (BanachUnitization ℂ A)) :
    (l.foldl (fun (h,c) g => (h*g,c * wordAction α d h (coefficientLift α d p g))) (b,a)).2 =
      a * prefixCoefficientProduct p b l := by
  induction l generalizing b a with
  | nil => simp [prefixCoefficientProduct]
  | cons g l ih =>
    rw [List.foldl_cons, ih]
    simp [prefixCoefficientProduct, mul_assoc]

theorem coefficientLift_word_formula (p : Matrix d d (CutAlgebra α)) (l : List G) :
    coefficientLift α d (wordBlock p l) = single l.prod (prefixCoefficientProduct p 1 l) := by
  rw [coefficientLift_word, groupCoefficient, coefficientFold_product, one_mul]

theorem wordCoefficient_moment (p : Matrix d d (CutAlgebra α)) (L : G → ℝ) (κ : ℝ)
    (h : Summable fun g => Real.exp (κ * L g) * pointWeight p g) (m : ℕ) :
    Summable (fun g : Fin (m+1) → G =>
        Real.exp (κ * ∑ i, L (g i)) * ‖coefficientLift α d (wordBlock p (List.ofFn g))‖) ∧
      (∑' g : Fin (m+1) → G, Real.exp (κ * ∑ i, L (g i)) * ‖coefficientLift α d (wordBlock p (List.ofFn g))‖) ≤
        (∑' g, Real.exp (κ * L g) * ‖coefficientLift α d p g‖)^(m+1) := by
  simpa only [coefficientLift_word, CrossedProduct.norm_single] using
    coefficient_moment (m := m) (wordAction α d) (coefficientLift α d p) κ L (coefficientLift_moment p h)


theorem wordBlock_moment_uniform (p : Matrix d d (CutAlgebra α)) (L : G → ℝ) (κ : ℝ)
    (h : Summable fun g => Real.exp (κ * L g) * pointWeight p g) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ m : ℕ,
      Summable (fun g : Fin (m+1) → G =>
        Real.exp (κ * ∑ i, L (g i)) * blockNorm (wordBlock p (List.ofFn g))) ∧
      (∑' g : Fin (m+1) → G, Real.exp (κ * ∑ i, L (g i)) * blockNorm (wordBlock p (List.ofFn g))) ≤ M^(m+1) := by
  let A : ℝ := max 1 ((Fintype.card d:ℝ)^2)
  let B : ℝ := ∑' g, Real.exp (κ * L g) * ‖coefficientLift α d p g‖
  have hA : 1 ≤ A := le_max_left _ _
  have hB : 0 ≤ B := tsum_nonneg fun _ => by positivity
  refine ⟨max 1 (A*B),le_max_left _ _,fun m => ?_⟩
  obtain ⟨hs,hbound⟩ := wordBlock_moment p L κ h m
  refine ⟨hs,hbound.trans ?_⟩
  calc (Fintype.card d:ℝ)^2 * B^(m+1) ≤ A * B^(m+1) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    _ ≤ A^(m+1)*B^(m+1) := mul_le_mul_of_nonneg_right
          (by simpa only [pow_one] using pow_le_pow_right₀ hA (show 1 ≤ m + 1 by omega)) (by positivity)
    _ = (A*B)^(m+1) := (mul_pow _ _ _).symm
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hA) hB) (le_max_right _ _) _

end Novikov.Cut
