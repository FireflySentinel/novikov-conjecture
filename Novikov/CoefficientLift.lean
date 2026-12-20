module

public import NovikovDefinitions.CoefficientLift
public import Novikov.Initial
public import Novikov.CrossedProduct.Unitization
public import Novikov.CrossedProduct.MatrixEquivalence

@[expose] public section

noncomputable section

open Bost Bost.Analytic Bost.CrossedProduct WithLp
open scoped Matrix Matrix.Norms.Operator Classical

namespace Novikov.Cut

variable {G A : Type*} [Group G] [NonUnitalCStarAlgebra A]
    {α : IsometricAction ℂ G A}

theorem lift_fst (a : CutAlgebra α) (g : G) :
    (ofLp (crossedUnitizationLift α a g)).fst = if g = 1 then (ofLp a).fst else 0 := by
  rw [crossedUnitizationLift_apply, algebraMap_eq_single, CrossedProduct.add_apply, single_apply]
  split
  · exact add_zero _
  · exact add_zero _

theorem lift_snd (a : CutAlgebra α) (g : G) :
    (ofLp (crossedUnitizationLift α a g)).snd = (ofLp a).snd g := by
  rw [crossedUnitizationLift_apply, algebraMap_eq_single, CrossedProduct.add_apply, single_apply]
  split <;> exact zero_add _

theorem lift_injective (α : IsometricAction ℂ G A) :
    Function.Injective (crossedUnitizationLift α) := by
  intro a b h
  apply ofLp_injective 1
  apply Unitization.ext
  · simpa only [lift_fst, ite_true] using
      congrArg (fun z : CrossedProduct (unitizationAction α) => (ofLp (z 1)).fst) h
  · apply CrossedProduct.ext
    intro g
    rw [← lift_snd a g, ← lift_snd b g, h]

theorem lift_star [α.PreservesStar] (a : CutAlgebra α) (g : G) :
    crossedUnitizationLift α (star a) g =
      unitizationAction α g (star (crossedUnitizationLift α a g⁻¹)) := by
  apply ofLp_injective 1
  apply Unitization.ext
  · change _ = (ofLp (star (crossedUnitizationLift α a g⁻¹))).fst
    simp only [lift_fst, unitizationStar_apply, Unitization.fst_star, inv_eq_one]
    split <;> simp
  · change _ = α g (ofLp (star (crossedUnitizationLift α a g⁻¹))).snd
    simp only [lift_snd, unitizationStar_apply, Unitization.snd_star, CrossedProduct.star_apply]

variable {d : Type} [Fintype d] [DecidableEq d]

theorem coefficientLift_apply (a : Matrix d d (CutAlgebra α)) (g : G) (i j : d) :
    coefficientLift α d a g i j = crossedUnitizationLift α (a i j) g := rfl

theorem coefficientLift_injective (α : IsometricAction ℂ G A) (d : Type)
    [Fintype d] [DecidableEq d] : Function.Injective (coefficientLift α d) := by
  intro a b h
  apply Matrix.ext
  intro i j
  apply lift_injective α
  apply CrossedProduct.ext
  intro g
  rw [← coefficientLift_apply a, ← coefficientLift_apply b, h]

theorem coefficientLift_star [α.PreservesStar] (a : Matrix d d (CutAlgebra α)) (g : G) :
    coefficientLift α d aᴴ g =
      wordAction α d g ((coefficientLift α d a g⁻¹)ᴴ) := by
  apply Matrix.ext
  intro i j
  exact lift_star (a j i) g

theorem coefficientLift_norm (a : Matrix d d (CutAlgebra α)) (g : G) :
    ‖coefficientLift α d a g‖ ≤ Fintype.card d * pointWeight a g := by
  have h := pointWeight_nonneg a g
  apply row_bound_op (by positivity)
  intro i
  calc
    _ ≤ ∑ _ : d, pointWeight a g := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [coefficientLift_apply, unitization_norm_def, lift_fst, lift_snd, pointWeight, add_comm]
      refine add_le_add (le_cNorm (coeffBlock a g) i j) ?_
      split
      · exact le_cNorm (scalarBlock a) i j
      · rw [norm_zero]
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem coefficientLift_moment (a : Matrix d d (CutAlgebra α)) {L : G → ℝ} {κ : ℝ}
    (h : Summable fun g => Real.exp (κ * L g) * pointWeight a g) :
    Summable fun g => Real.exp (κ * L g) * ‖coefficientLift α d a g‖ := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    (h.mul_left (Fintype.card d : ℝ))
  intro g
  rw [mul_left_comm (Fintype.card d : ℝ)]
  exact mul_le_mul_of_nonneg_left (coefficientLift_norm _ _) (Real.exp_pos _).le

omit [Fintype d] [DecidableEq d] in
theorem coefficientTerm_supported (a : Matrix d d (CutAlgebra α)) (g : G) (i j : d) :
    EntrySupported {g} (Moment.coefficientTerm a g i j) := by
  constructor
  · change (if g=1 then (ofLp (a i j)).fst else 0) ≠ 0 → (1:G) ∈ ({g} : Set G)
    by_cases h : g = 1 <;> simp [h]
  · intro k hk
    exact CrossedProduct.single_apply_of_ne (show k ≠ g from hk) _

theorem coefficientLift_term (a : Matrix d d (CutAlgebra α)) (g : G) :
    coefficientLift α d (Moment.coefficientTerm a g) = single g (coefficientLift α d a g) := by
  apply CrossedProduct.ext
  intro k
  rw [single_apply]
  apply Matrix.ext
  intro i j
  apply ofLp_injective 1
  apply Unitization.ext
  · rw [coefficientLift_apply, lift_fst]
    by_cases h : k = g
    · subst k
      rw [ite_eq_left rfl, coefficientLift_apply, lift_fst]
      change (if g = 1 then (if g = 1 then (ofLp (a i j)).fst else 0) else 0) = _
      split <;> rfl
    · by_cases hk : k=1
      · subst k
        simp [Moment.coefficientTerm, h, Ne.symm h]
      · simp [hk, h]
  · rw [coefficientLift_apply, lift_snd]
    by_cases h : k=g
    · subst k
      rw [ite_eq_left rfl, coefficientLift_apply, lift_snd]
      exact CrossedProduct.single_apply_self _ _
    · simp [h, Moment.coefficientTerm, CrossedProduct.single_apply]

end Novikov.Cut
