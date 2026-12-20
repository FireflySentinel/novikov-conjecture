module

public import NovikovDefinitions.ProjectionMesh
public import Novikov.OperatorParityExtension
public import Novikov.PathSampleAdjoint

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Matrix Cut
open scoped Matrix.Norms.Operator

variable {X A : Type*} (deg : X → ZMod 2)

theorem pairParitySign_one (i : X × X) : pairParitySign deg 1 i = 1 := by
  change paritySign (0 * deg i.1 + 0 * deg i.2) = 1
  simp [paritySign]

theorem pairParitySign_mul (g h : ParityIndex) (i : X × X) :
    pairParitySign deg (g*h) i = pairParitySign deg g i * pairParitySign deg h i := by
  unfold pairParitySign
  rw [paritySign_mul]
  congr 1
  change (g.toAdd.1+h.toAdd.1)*deg i.1+(g.toAdd.2+h.toAdd.2)*deg i.2 = _
  ring

theorem pairParitySign_swap (g : ParityIndex) (i : X × X) :
    pairParitySign deg g i.swap = pairParitySign deg (paritySwap g) i := by
  change paritySign (g.toAdd.1 * deg i.2 + g.toAdd.2 * deg i.1) =
    paritySign (g.toAdd.2 * deg i.1 + g.toAdd.1 * deg i.2)
  rw [add_comm]

theorem pairParitySign_norm (g : ParityIndex) (i : X × X) : ‖pairParitySign deg g i‖ = 1 := by
  unfold pairParitySign paritySign
  split <;> norm_num

section Matrix

variable [DecidableEq X] [Ring A] [Algebra ℝ A]

local notation "S" => Matrix (X × X) (X × X) A
local notation "P" => sampleParityMatrix (A := A) deg

variable [Fintype X]

omit [Fintype X] in
theorem sampleParityMatrix_one : P 1 = (1:S) := by
  simp only [sampleParityMatrix,pairParitySign_one,one_smul,diagonal_one]

theorem sampleParityMatrix_mul (g h : ParityIndex) : P g * P h = P (g*h) := by
  unfold sampleParityMatrix
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  rw [smul_mul_assoc,mul_smul_comm,one_mul,smul_smul,pairParitySign_mul]

theorem sampleParityMatrix_square (g : ParityIndex) : P g * P g = (1:S) := by
  rw [sampleParityMatrix_mul,parityIndex_square,sampleParityMatrix_one]

theorem mul_sampleParityMatrix_apply (g : ParityIndex) (a : S) (i j : X × X) :
    (a*P g) i j = pairParitySign deg g j • a i j := by
  rw [sampleParityMatrix,mul_diagonal,mul_smul_comm,mul_one]

theorem sampleParityMatrix_mul_apply (g : ParityIndex) (a : S) (i j : X × X) :
    (P g*a) i j = pairParitySign deg g i • a i j := by
  rw [sampleParityMatrix,diagonal_mul,smul_mul_assoc,one_mul]

theorem pair_mul_sampleParityMatrix (g : ParityIndex) (J : A) :
    Cut.pair deg J * P g = P (paritySwap g) * Cut.pair deg J := by
  apply Matrix.ext
  intro i j
  rw [mul_sampleParityMatrix_apply,sampleParityMatrix_mul_apply]
  by_cases h : i.swap=j
  · subst j
    rw [pairParitySign_swap]
  · simp [Cut.pair,h]

omit [Fintype X] in
theorem sampleParityMatrix_star [StarRing A] [StarModule ℝ A] (g : ParityIndex) :
    star (P g) = P g := by
  apply Matrix.ext
  intro i j
  by_cases h : i=j
  · subst j
    simp [sampleParityMatrix,star_smul,star_trivial]
  · simp [sampleParityMatrix,h,Ne.symm h]

theorem sampleParityMatrix_sharp_mul [StarRing A] [StarModule ℝ A] (g : ParityIndex) (a : S) (J : A) :
    Cut.pair deg J * star (a*P g) * Cut.pair deg J =
      P (paritySwap g) * (Cut.pair deg J * star a * Cut.pair deg J) := by
  rw [star_mul,sampleParityMatrix_star,← mul_assoc,pair_mul_sampleParityMatrix]
  simp only [mul_assoc]

theorem sampleParityMatrix_product (g h : ParityIndex) (a b : S) :
    (a*P g) * (b*P h) = (a*(P g*b*P g))*P (g*h) := by
  rw [← sampleParityMatrix_mul]
  simp only [mul_assoc]
  rw [← mul_assoc (P g) (P g),sampleParityMatrix_square,one_mul]

end Matrix

local notation "S" => Matrix (X × X) (X × X) A
local notation "P" => sampleParityMatrix (A := A) deg

variable [Fintype X]

theorem domNorm_pairParity_twist [NormedAddCommGroup A] [NormedSpace ℝ A] (g : ParityIndex) (a : S) :
    domNorm (Matrix.of fun (i j : X × X) => pairParitySign deg g j • a i j) = domNorm a := by
  have he (i j : X × X) : ‖pairParitySign deg g j • a i j‖ = ‖a i j‖ := by
    rw [norm_smul,pairParitySign_norm,one_mul]
  exact le_antisymm (domNorm_mono fun i j => (he i j).le) (domNorm_mono fun i j => (he i j).ge)

theorem domNorm_mul_sampleParityMatrix [DecidableEq X] [NormedRing A] [NormedAlgebra ℝ A] (g : ParityIndex) (a : S) :
    domNorm (a*P g) = domNorm a := by
  have he : a*P g = Matrix.of fun (i j : X × X) => pairParitySign deg g j • a i j := by
    apply Matrix.ext
    exact mul_sampleParityMatrix_apply deg g a
  rw [he,domNorm_pairParity_twist]

end Novikov.PathCalculus
