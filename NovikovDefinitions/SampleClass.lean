module

public import NovikovDefinitions.Cut
public import NovikovDefinitions.RowPartition
public import NovikovDefinitions.SamplePairing

@[expose] public section

noncomputable section

open Bost Matrix
open scoped Classical Matrix Matrix.Norms.Operator Topology Novikov.Cut

namespace Novikov.Cut

variable {G A : Type*} [Group G] [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
  [α.PreservesStar]

abbrev OriginalIndex (b : HermitianForm (CutAlgebra α)) := Fin b.size ⊕ Fin b.size

structure InitialProjection (b : HermitianForm (CutAlgebra α)) (L : G → ℝ) where
  p : Matrix (OriginalIndex b) (OriginalIndex b) (CutAlgebra α)
  κ₀ : ℝ
  positive : 0 < κ₀
  idem : p * p = p
  orthogonal : pᴴ * freeHyperbolicPairing = freeHyperbolicPairing * p
  form : b.data.Isometry (HermitianFormData.projectionForm p freeHyperbolicPairing idem
    (by simp [freeHyperbolicPairing, Matrix.fromBlocks_conjTranspose])
    (by simp [freeHyperbolicPairing, Matrix.fromBlocks_multiply]) orthogonal)
  expansion : HasSum (Moment.coefficientTerm p) p
  moment : Summable fun g => Real.exp (κ₀ * L g) * pointWeight p g

end Novikov.Cut

namespace Novikov.PathCalculus

open Cut Sampling HermitianFormData

universe u v

variable {G X : Type u} {A : Type v} [NonUnitalCStarAlgebra A]

section

variable [Group G] {α : IsometricAction ℂ G A} [α.PreservesStar]
    {d : Type} [Fintype d] [DecidableEq d] [Fintype X] [DecidableEq X]

def SampleClass (v E₀ J : TransferMatrix α X d) (c : Witt (CutAlgebra α)) : Prop :=
  ∃ (hJ : star J = J) (hJJ : J * J = 1) (hd : 4 * domNorm (v - v * v) < 1)
    (ho : star v * J = J * v) (hi : E₀ * E₀ = E₀) (hio : star E₀ * J = J * E₀),
    correctedClass v J hd hJ hJJ ho - blockClass E₀ J hi hJ hJJ hio = 2 • c

end

variable [SeminormedGroup G] {α : IsometricAction ℂ G A} [α.PreservesStar]

def transferScalar (b : HermitianForm (CutAlgebra α)) :=
  fourPairing (freeHyperbolicPairing (ι := Fin b.size) (R := ℂ))

variable {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)

def sampleDegree (n : ℕ) (x : RowSample G n (hδ n)) := (RowSample.point x).degree

end Novikov.PathCalculus
