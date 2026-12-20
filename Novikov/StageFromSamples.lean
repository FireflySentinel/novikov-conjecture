module

public import Novikov.ParityTransferBounds
public import Novikov.IntegrateTransfer

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Sampling Cut MeasureTheory IntegratedWords Set Function Filter
open scoped Classical Matrix Matrix.Norms.Operator ENNReal

universe u v

variable {G X : Type u} [Group G] {N : ℕ} (C : ChartConnection G) (weight : RowIndex G → ℝ)
    (s : PositionField G N) (cells : X → Set (RowIndex G)) (points : X → RowIndex G)
    {A : Type v} [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
    {d D I : Type} [Fintype d] [DecidableEq d] [Fintype D] [Fintype I] [Fintype X] [DecidableEq X]
    (p : Matrix d d (CutAlgebra α)) (e : I → d → D) (l : I × I → ParityIndex → RawSeries) (deg : X → ZMod 2)

def sampleFactor (D I d : Type) [Fintype D] [Fintype I] [Fintype d] :=
  (Fintype.card D : ℝ) * Fintype.card (I × I) * (Fintype.card ParityIndex * Fintype.card d)

variable [Countable G] (hC : Invariant C) (hw : Measurable weight)
    (hcell : ∀ j, MeasurableSet (cells j)) (hd : Pairwise (Disjoint on cells))
    (he : ∀ j : D, ∃ k i, e k i = j) (hl : ∀ t g, IsAdmissible (l t g))
    (hq : ∀ t g m, ∀ q ∈ l t g m, NormalWord q.word)
    {n : ℕ} (hsmall : s.sample.smallCells (radius n) cells points)
    {x : ℝ} (hB : ∀ t g, absoluteBounds C weight s (radius n) p (l t g) x)
    (v E₀ : TransferMatrix α X D)
    (hv : ∀ t, blockSlice e t (v-E₀) =
      ∑ g, seriesSample C weight s cells points p (l t g) * sampleParityMatrix deg g)

include hC hw hcell hd he hl hq hsmall hB hv

theorem stage_samples_bounds (hE₀ : domNorm E₀ ≤ 1)
    (hc : 2048 ≤ Real.exp x) (hsize : 2 * sampleFactor D I d ≤ Real.exp x) :
    domNorm v + 1 ≤ Real.exp (2*x) ∧
    domNorm ((s.sample.onSample points).cutoff (radius n) v E₀ - v) ≤ Real.exp (-99*x) := by
  let S := (s.sample.onSample points).keep (radius n)
  have hb (t : I × I) := parity_samples_bounds deg S
    (fun g => seriesSample C weight s cells points p (l t g))
    (fun g => seriesSample_bounds C weight s (radius n) cells points p hC hw
      hcell hd hsmall (l t g) (hl t g) (hq t g) (hB t g))
  constructor
  · have H := domNorm_of_blockSlices e he (v-E₀)
      (b:=Fintype.card ParityIndex * (Fintype.card d * Real.exp x)) fun t => by rw [hv t]; exact (hb t).1
    have hh := domNorm_add_le (v-E₀) E₀
    rw [sub_add_cancel] at hh
    rw [two_mul x,Real.exp_add]
    unfold sampleFactor at hsize
    nlinarith [mul_le_mul_of_nonneg_right hsize (Real.exp_pos x).le]
  · have H : (s.sample.onSample points).cutoff (radius n) v E₀ - v =
        -(discardCLM S (v-E₀)) := by
      rw [SamplePosition.cutoff,discardCLM_apply]
      dsimp only [S]
      abel
    rw [H,domNorm_neg]
    apply (domNorm_of_blockSlices e he (discardCLM S (v-E₀))
      (b:=Fintype.card ParityIndex * (Fintype.card d * (Real.exp (-100*x) + Real.exp (-100*x)))) ?_).trans
    · calc
        _ = 2 * sampleFactor D I d * Real.exp (-100*x) := by unfold sampleFactor; ring
        _ ≤ Real.exp x * Real.exp (-100*x) := mul_le_mul_of_nonneg_right hsize (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    · intro t
      rw [blockSlice_discard,hv]
      exact (hb t).2

variable [DecidableEq D] [α.PreservesStar]

theorem assembleStage_of_samples {y : ℝ}
    (Jc : Matrix D D ℂ) (hJ : Jcᴴ = Jc) (hJJ : Jc * Jc = 1) (b : HermitianForm (CutAlgebra α))
    (hm : 0 < N) (hx : 0 ≤ x) (hc : 2048 ≤ Real.exp x)
    (hsize : (Fintype.card D : ℝ)^2 ≤ Real.exp x)
    (hf : 2 * sampleFactor D I d ≤ Real.exp x)
    (hdim : (Fintype.card D : ℝ) ≤ Real.exp x) (hy : 100*x ≤ y)
    (hinit : domNorm E₀ ≤ 1) (hdef : pairNorm (v*v-v) ≤ Real.exp (-y))
    (hvo : star v * transferPairing α deg Jc = transferPairing α deg Jc * v)
    (hE : E₀ * E₀ = E₀) (hEo : star E₀ * transferPairing α deg Jc = transferPairing α deg Jc * E₀)
    (hEs : isScalar E₀)
    (hEp : Propagates (s.sample.onSample points).positions 0 (Matrix.compRingEquiv _ _ _ E₀))
    (hvd : 4 * domNorm (v - v * v) < 1)
    (hclass : correctedClass v (transferPairing α deg Jc) hvd (transferPairing_star deg hJ)
        (transferPairing_sq deg hJJ) hvo -
      blockClass E₀ (transferPairing α deg Jc) hE (transferPairing_star deg hJ)
        (transferPairing_sq deg hJJ) hEo = 2 • Witt.of b) :
    let S := assembleStage (s.sample.onSample points) deg v E₀ n
    S.hasClass Jc N b ∧ S.prop ≤ finalRadius N n ∧ S.norm ≤ Real.exp (4*x) ∧
    S.error ≤ Real.exp (-(83 + 89 * truncDegree n) * x) := by
  obtain ⟨hn,hu⟩ := stage_samples_bounds C weight s cells points p e l deg hC hw hcell hd he
    hl hq hsmall hB v E₀ hv hinit hc hf
  exact assembleStage_estimate (s.sample.onSample points) deg v E₀ n x Jc hJ hJJ b hm hx hc
    hsize hn (integral_stage_defect v hdim hy hdef) hu hvo hE hEo hEs hEp hvd hclass

end Novikov.PathCalculus
