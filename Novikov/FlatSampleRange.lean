module

public import Novikov.FlatColumn
public import Novikov.SampleMoment
public import Novikov.Sampling

@[expose] public section

noncomputable section

namespace Novikov.Sampling

open Matrix HermitianFormData
open scoped Matrix BigOperators Classical

variable {R X : Type*} [NormedRing R] [StarRing R] [NormedAlgebra ℝ R] [StarModule ℝ R]
  [Fintype X] [DecidableEq X]

theorem flatColumn_range_apply (zeroMonomial : X → Prop) (w : X → ℝ)
    (deg : X → ZMod 2) (hz : ∀ x, zeroMonomial x → deg x=0)
    (J : R) (hJ : star J=J) (hJJ : J*J=1) (c : X → R)
    (x y : X × X) :
    (flatColumn zeroMonomial w J c *
      adjointBetween (scalarUnit J) (Cut.pair deg J) (flatColumn zeroMonomial w J c)) x y =
      if zeroMonomial x.1 ∧ zeroMonomial x.2 ∧ zeroMonomial y.1 ∧ zeroMonomial y.2 then
        ((w x.2/w x.1)*(w y.1/w y.2)) • (sharp J (c x.2)*c y.1) else 0 := by
  rw [Matrix.mul_apply,Fintype.sum_unique,flatColumn_adjoint_apply _ _ _ hz J hJ hJJ]
  by_cases hx : zeroMonomial x.1 ∧ zeroMonomial x.2 <;>
    by_cases hy : zeroMonomial y.1 ∧ zeroMonomial y.2 <;>
    simp [flatColumn,hx,hy,smul_smul]
  congr 1
  ring

def flatScalarSample (zeroMonomial : X → Prop) (w : X → ℝ) (ℓ : X) : Matrix X X ℝ :=
  Matrix.of fun x y => if zeroMonomial x ∧ y=ℓ then w ℓ/w x else 0

def sampledFlatR (zeroMonomial : X → Prop) (w : X → ℝ) (J : R)
    (c : X → R) : Matrix (X × X) (X × X) R :=
  ∑ ℓ : X, ∑ ℓ' : X,
    pairedTensor (flatScalarSample zeroMonomial w ℓ) (flatScalarSample zeroMonomial w ℓ')
      (sharp J (c ℓ') * c ℓ)

theorem sampledFlatR_factor (zeroMonomial : X → Prop) (w : X → ℝ)
    (deg : X → ZMod 2) (hz : ∀ x, zeroMonomial x → deg x=0)
    (J : R) (hJ : star J=J) (hJJ : J*J=1) (c : X → R)
    (hc : ∀ x, ¬zeroMonomial x → c x=0) :
    sampledFlatR zeroMonomial w J c = flatColumn zeroMonomial w J c *
      adjointBetween (scalarUnit J) (Cut.pair deg J) (flatColumn zeroMonomial w J c) := by
  ext x y
  rw [flatColumn_range_apply _ _ _ hz J hJ hJJ]
  simp only [sampledFlatR,Matrix.sum_apply,pairedTensor,Matrix.of_apply,flatScalarSample]
  rw [Finset.sum_eq_single y.1]
  · rw [Finset.sum_eq_single x.2]
    · by_cases h₁ : zeroMonomial x.1 <;> by_cases h₂ : zeroMonomial x.2 <;>
        by_cases h₃ : zeroMonomial y.1 <;> by_cases h₄ : zeroMonomial y.2 <;>
        simp [h₁,h₂,h₃,h₄,hc,sharp]
      congr 1
      simp only [div_eq_mul_inv]
      ring
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro k _
    simp [Ne.symm hj]
  · simp

end Novikov.Sampling
