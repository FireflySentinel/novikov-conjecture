module

public import Novikov.SampleParityMatrix
public import Novikov.SeriesSample

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Cut Sampling MeasureTheory Set IntegratedWords
open scoped Matrix.Norms.Operator

variable {G A X : Type*} [Group G] [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
    {d : Type} [Fintype d] [DecidableEq d] [Fintype X] [DecidableEq X]
    (deg : X → ZMod 2)

theorem discard_parity (S : X × X → X × X → Set G) (g : ParityIndex)
    (a : TransferMatrix α X d) :
    discardCLM S (a * sampleParityMatrix deg g) = discardCLM S a * sampleParityMatrix deg g := by
  rw [discardCLM_apply,discardCLM_apply]
  apply Matrix.ext
  intro i j
  simp only [Matrix.sub_apply,retain,Matrix.of_apply,mul_sampleParityMatrix_apply,retainBlock_real,smul_sub]

theorem parity_sum_bound (F : ParityIndex → TransferMatrix α X d) {B : ℝ}
    (hf : ∀ g, domNorm (F g) ≤ B) :
    domNorm (∑ g, F g * sampleParityMatrix deg g) ≤ (Fintype.card ParityIndex : ℝ) * B := by
  refine (domNorm_sum_le _ _).trans ?_
  simp_rw [domNorm_mul_sampleParityMatrix]
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) (fun g _ => hf g)

theorem parity_samples_bounds (S : X × X → X × X → Set G) (F : ParityIndex → TransferMatrix α X d)
    {B B' : ℝ} (hf : ∀ g, domNorm (F g) ≤ B ∧ domNorm (discardCLM S (F g)) ≤ B') :
    let v := ∑ g, F g * sampleParityMatrix deg g
    domNorm v ≤ (Fintype.card ParityIndex : ℝ) * B ∧
      domNorm (discardCLM S v) ≤ (Fintype.card ParityIndex : ℝ) * B' := by
  refine ⟨parity_sum_bound deg F (fun g => (hf g).1),?_⟩
  rw [map_sum]
  simp_rw [discard_parity]
  exact parity_sum_bound deg _ fun g => (hf g).2

end Novikov.PathCalculus
