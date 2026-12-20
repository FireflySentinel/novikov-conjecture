module

public import Novikov.SampleParityActual
public import Novikov.FlatProjectionPath
public import Novikov.KernelMajorant

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Sampling Cut Bost Bost.Analytic IntegratedWords MeasureTheory Set Function
open scoped Matrix Matrix.Norms.Operator Classical Novikov.Cut ENNReal

theorem KernelSyntax.sideParity {D T : ℝ} {c : ℕ} {l : RawSeries} (h : KernelSyntax D T c l) (s : Side) :
    KernelSyntax D T c (sideParityRaw s l) := by
  refine ⟨fun m => by simpa only [sideParityRaw,List.length_map] using h.count m,?_,?_,?_⟩
  · intro m q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    exact h.words m r hr
  · intro m q hq u hu ht
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    exact mul_eq_zero_of_right _ (h.support m r hr u hu ht)
  · intro m q hq u hu
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    change |(sideWordSign s r.word : ℝ)*r.multiplier u| ≤ _
    rcases sideWordSign_cases s r.word with hsign|hsign <;> simpa [hsign] using h.size m r hr u hu

theorem sideParityRaw_normal {l : RawSeries} (hl : ∀ m,∀ q∈l m,NormalWord q.word) (s : Side) :
    ∀ m,∀ q∈sideParityRaw s l m,NormalWord q.word := by
  intro m q hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  exact hl m r hr

def sideParityIndex : Side → ParityIndex
  | .x => parityX
  | .y => parityY

variable {G : Type*} [Group G]

theorem RowIndex.test_parityPower_zero (i : RowIndex G) (F : TestForm G) : i.test (F.parityPower 0) = i.test F := by
  rw [TestForm.parityPower,ite_eq_left rfl]

theorem RowIndex.test_parityPower_one (i : RowIndex G) (F : TestForm G) : i.test (F.parityPower 1) = (i.test F).parity := by
  rw [TestForm.parityPower,ite_eq_right (show (1:ZMod 2)≠0 by decide)]
  rfl

theorem pairParitySign_rowProbe (s : Side) (i : RowIndex G × RowIndex G) (F H : TestForm G) :
    pairParitySign RowIndex.degree (sideParityIndex s) i = parityProbeSign s (i.1.test F) (i.2.test H) := by
  cases s
  · change paritySign (1*i.1.degree+0*i.2.degree) = (-1)^i.1.monomial.card
    rw [one_mul,zero_mul,add_zero,RowIndex.degree,paritySign_natCast]
  · change paritySign (0*i.1.degree+1*i.2.degree) = (-1)^i.2.monomial.card
    rw [one_mul,zero_mul,zero_add,RowIndex.degree,paritySign_natCast]

private theorem sideParity_test_left (u : Side) (i : RowIndex G) (F : TestForm G) :
    parityProbeLeft u (i.test F) = i.test (F.parityPower (sideParityIndex u).toAdd.1) := by
  cases u
  · exact (RowIndex.test_parityPower_one i F).symm
  · exact (RowIndex.test_parityPower_zero i F).symm

private theorem sideParity_test_right (u : Side) (i : RowIndex G) (F : TestForm G) :
    parityProbeRight u (i.test F) = i.test (F.parityPower (sideParityIndex u).toAdd.2) := by
  cases u
  · exact (RowIndex.test_parityPower_zero i F).symm
  · exact (RowIndex.test_parityPower_one i F).symm

theorem KernelSyntax.parityTransform {D T : ℝ} {c : ℕ} {l : AdmissibleSeries}
    (h : KernelSyntax D T c l.1) (g : ParityIndex) : KernelSyntax D T c (Novikov.PathCalculus.parityTransform g l).1 := by
  unfold Novikov.PathCalculus.parityTransform
  split_ifs
  · exact h
  · exact h.sideParity .x
  · exact h.sideParity .y
  · exact (h.sideParity .y).sideParity .x

section Evaluation

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (C : ChartConnection G) (α : IsometricAction ℂ G A) (p : CrossedProduct α)

local instance realParityCoeff : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

omit [CompleteSpace A] in
theorem evaluateSeries_parityTransform_row (g : ParityIndex) (l : AdmissibleSeries)
    (i : RowIndex G × RowIndex G) (F H : TestForm G) (h : G) :
    evaluateSeries C α p (parityTransform g l).1 (i.1.test F) (i.2.test H) h =
      pairParitySign RowIndex.degree g i • evaluateSeries C α p l.1
        (i.1.test (F.parityPower g.toAdd.1)) (i.2.test (H.parityPower g.toAdd.2)) h := by
  rcases g with ⟨a,b⟩
  have hF : (i.1.test F).monomial.card=i.1.monomial.card := rfl
  have hH : (i.2.test H).monomial.card=i.2.monomial.card := rfl
  fin_cases a <;> fin_cases b
  · change evaluateSeries C α p l.1 (i.1.test F) (i.2.test H) h =
      paritySign (0*i.1.degree+0*i.2.degree) •
        evaluateSeries C α p l.1 (i.1.test (F.parityPower 0)) (i.2.test (H.parityPower 0)) h
    simp [RowIndex.test_parityPower_zero,paritySign]
  · change evaluateSeries C α p (sideParityRaw .y l.1) (i.1.test F) (i.2.test H) h =
      paritySign (0*i.1.degree+1*i.2.degree) •
        evaluateSeries C α p l.1 (i.1.test (F.parityPower 0)) (i.2.test (H.parityPower 1)) h
    rw [evaluateSeries_sideParity]
    simp [parityProbeSign,parityProbeLeft,parityProbeRight,RowIndex.test_parityPower_zero,
      RowIndex.test_parityPower_one,RowIndex.degree,paritySign_natCast,hH]
  · change evaluateSeries C α p (sideParityRaw .x l.1) (i.1.test F) (i.2.test H) h =
      paritySign (1*i.1.degree+0*i.2.degree) •
        evaluateSeries C α p l.1 (i.1.test (F.parityPower 1)) (i.2.test (H.parityPower 0)) h
    rw [evaluateSeries_sideParity]
    simp [parityProbeSign,parityProbeLeft,parityProbeRight,RowIndex.test_parityPower_zero,
      RowIndex.test_parityPower_one,RowIndex.degree,paritySign_natCast,hF]
  · change evaluateSeries C α p (sideParityRaw .x (sideParityRaw .y l.1)) (i.1.test F) (i.2.test H) h =
      paritySign (1*i.1.degree+1*i.2.degree) •
        evaluateSeries C α p l.1 (i.1.test (F.parityPower 1)) (i.2.test (H.parityPower 1)) h
    rw [evaluateSeries_sideParity,evaluateSeries_sideParity,← paritySign_mul]
    simp [parityProbeSign,parityProbeLeft,parityProbeRight,RowIndex.test_parityPower_one,
      RowIndex.degree,paritySign_natCast,hF,hH,smul_smul]

end Evaluation

section Sample

variable {A : Type*} [Countable G] [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
    {d : Type} [Fintype d] [DecidableEq d] {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1) (p : Matrix d d (CutAlgebra α))
    (s : PositionField G N) (r : ℝ) (dG : G → G → ℝ) (κ ζ : ℝ) (n : ℕ) (g : ParityIndex)
    (l : AdmissibleSeries)

local notation "C₀" => R.connection τ
local notation "wt" => RowIndex.weight κ ζ n (pathVariation dG)

theorem seriesSample_parityTransform
    (hn : ∀ m,∀ q∈l.1 m,NormalWord q.word) (hn' : ∀ m,∀ q∈(parityTransform g l).1 m,NormalWord q.word)
    (h : absoluteSum C₀ wt p s r none l.1 ≠ ∞) (h' : absoluteSum C₀ wt p s r none (parityTransform g l).1 ≠ ∞)
    (hs : ∀ t, HasSideSupport l.1 t 2) (hw : ∀ j, 1≤wt j)
    (cells : ι → Set (RowIndex G)) (pt : ι → RowIndex G)
    (hc : ∀ j, MeasurableSet (cells j)) (hd : Pairwise (Disjoint on cells))
    (hdeg : ∀ j z, z∈cells j → RowIndex.degree z=(pt j).degree) :
    let P := sampleParityMatrix (A:=Matrix d d (CutAlgebra α)) (fun j => (pt j).degree) g
    P*seriesSample C₀ wt s cells pt p l.1*P = seriesSample C₀ wt s cells pt p (parityTransform g l).1 := by
  exact seriesSample_parity_normalRepresentative R τ p s r dG κ ζ n l.2 hn (parityTransform g l).2 hn' h h'
    cells pt hc hd g hs (fun t => parityTransform_support g l t (hs t)) hw hdeg
    (evaluateSeries_parityTransform_row C₀ (wordAction α d) (coefficientLift α d p) g l)

end Sample

end Novikov.PathCalculus
