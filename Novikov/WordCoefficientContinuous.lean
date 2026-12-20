module

public import Novikov.WordKernel

@[expose] public section

noncomputable section

namespace Novikov.Cut

open Bost Bost.Analytic WithLp
open scoped Matrix.Norms.Operator Novikov.Cut

variable {G A : Type*} [Group G] [NonUnitalCStarAlgebra A]
  {α : IsometricAction ℂ G A} {d : Type} [Fintype d] [DecidableEq d]

theorem coefficientLift_entry_norm_le (a : Matrix d d (CutAlgebra α)) (g : G) (i j : d) :
    ‖coefficientLift α d a g i j‖ ≤ ‖a i j‖ := by
  rw [coefficientLift_apply,unitization_norm_def,unitization_norm_def,lift_fst,lift_snd]
  apply add_le_add
  · split <;> simp
  · exact CrossedProduct.norm_apply_le _ _

theorem coefficientLift_op_norm_le (a : Matrix d d (CutAlgebra α)) (g : G) : ‖coefficientLift α d a g‖ ≤ ‖a‖ := by
  apply row_bound_op (norm_nonneg _)
  intro i
  exact (Finset.sum_le_sum fun j _ => coefficientLift_entry_norm_le a g i j).trans (norm_row_le_op a i)

def coefficientLiftCLM (g : G) : Matrix d d (CutAlgebra α) →L[ℝ] Matrix d d (BanachUnitization ℂ A) :=
  LinearMap.mkContinuous
    { toFun := fun a => coefficientLift α d a g
      map_add' := fun a b => by rw [map_add]; rfl
      map_smul' := fun r a => by
        change coefficientLift α d ((r:ℂ) • a) g = (r:ℂ) • coefficientLift α d a g
        rw [map_smul]
        rfl }
    1 (fun a => by rw [one_mul]; exact coefficientLift_op_norm_le a g)

@[simp] theorem coefficientLiftCLM_apply (g : G) (a : Matrix d d (CutAlgebra α)) :
    coefficientLiftCLM g a = coefficientLift α d a g := rfl

end Novikov.Cut
