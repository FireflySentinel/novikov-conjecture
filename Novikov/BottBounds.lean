module

public import Novikov.BottLocal
public import Novikov.Domination

@[expose] public section

noncomputable section

open scoped Classical Matrix
open Matrix

namespace Novikov.Cut

section ScalarResidual

variable {S : Type*} [Ring S] [Algebra ℂ S]

theorem uniformClutch_mul (u : ℂ) (hu : star u*u=1) (v : S) :
    (1+star (u-1) • v)*(1+(u-1) • v) =
      1+(star (u-1)*(u-1)) • (v*v-v) := by
  let c := u-1
  have hc : star c + c = -(star c*c) := by
    dsimp [c]
    rw [map_sub,map_one]
    change (starRingEnd ℂ) u*u=1 at hu
    linear_combination hu
  change (1+star c • v)*(1+c • v)=1+(star c*c) • (v*v-v)
  rw [add_mul,mul_add,mul_add,one_mul,one_mul,mul_one,smul_mul_smul_comm]
  calc
    _ = 1 + (star c+c) • v + (star c*c) • (v*v) := by
      rw [add_smul]
      abel
    _ = _ := by rw [hc,neg_smul,smul_sub]; abel

theorem uniformClutch_defects (u : ℂ) (hu : star u*u=1) (v : S) :
    1-(1+star (u-1) • v)*(1+(u-1) • v) =
      -((star (u-1)*(u-1)) • (v*v-v)) ∧
    1-(1+(u-1) • v)*(1+star (u-1) • v) =
      -((star (u-1)*(u-1)) • (v*v-v)) := by
  have hcomm : Commute (1+star (u-1) • v) (1+(u-1) • v) := by
    apply Commute.add_left (Commute.one_left _)
    exact (Commute.add_right (Commute.one_right _) (((Commute.refl v).smul_left _).smul_right _))
  constructor
  · rw [uniformClutch_mul u hu]
    abel
  · rw [← hcomm.eq,uniformClutch_mul u hu]
    abel

end ScalarResidual

theorem dom_unitaryLoop_sub_le (ξ : ℝ) : ‖loop ξ-1‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [loop_norm,norm_one]
  norm_num

end Novikov.Cut
