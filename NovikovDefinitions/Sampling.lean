module

public import NovikovDefinitions.ProjectionMesh
public import NovikovDefinitions.SampleClass

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Cut Sampling IntegratedWords Filter
open scoped Matrix Matrix.Norms.Operator Classical

variable {G A : Type*} [SeminormedGroup G] [DecidableEq G] [Countable G]
    [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A} {d : Type} [Fintype d] [DecidableEq d]

structure ProjectionSampling (α : IsometricAction ℂ G A) (d : Type) where
  W : ProjectionWeightedProduct
  D : ℝ
  H : ℝ
  T : ℝ
  ζ : ℝ
  γ : ℝ
  c : ℝ
  s : ℕ
  N : ℕ
  δ : ℕ → ℝ
  hδ : ∀ n, 0 < δ n
  sizes : ∀ n, Fintype (RowSample G n (hδ n))
  dec : ∀ n, DecidableEq (RowSample G n (hδ n))
  V : ∀ n, ProjectionPathTime → Matrix (Fin 4) (Fin 4) (TransferMatrix α (RowSample G n (hδ n)) d)

namespace ProjectionSampling

variable (S : ProjectionSampling α d) (p : Matrix d d (CutAlgebra α)) (κ₀ : ℝ)

abbrev sample (n : ℕ) (t : ProjectionPathTime) :=
  letI := S.sizes
  letI := S.dec
  sampledFour (S.V n t)

def GoodAt (n : ℕ) : Prop :=
  letI := S.sizes
  letI := S.dec
  ∃ h : KernelControl p κ₀ S.D S.H S.T S.ζ S.γ S.c S.s S.N n,
    S.V n = S.W.sampledBlocks h (S.hδ n) ∧
    (∀ (j : RowSample G n (S.hδ n)) (x y : RowIndex G),
      x ∈ RowSample.cell j → y ∈ RowSample.cell j →
      |h.rows.position.q x.path - h.rows.position.q y.path| < 0.01 ∧
        dist (h.rows.position.π x.path) (h.rows.position.π y.path) < radius n/4) ∧
    Continuous (S.V n) ∧ Continuous (S.sample n) ∧
    ∀ t, let E := S.sample n t
         domNorm (E*E-E) ≤ Real.exp (-(S.c/2*(n:ℝ)^2)) ∧
         4 * domNorm (E*E-E) < 1 ∧
         (Fintype.card (FourIndex d) : ℝ)^2 * domNorm (E*E-E) ≤ Real.exp (-(S.c/2*(n:ℝ)^2))

end ProjectionSampling

end Novikov.PathCalculus
