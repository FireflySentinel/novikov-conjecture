module

public import NovikovDefinitions.ProjectionMesh
public import Novikov.WordKernel
public import Novikov.PathSampling
public import Novikov.DiscardEstimate

@[expose] public section

noncomputable section

open MeasureTheory Bost Set Function
open scoped Matrix.Norms.Operator Classical NNReal ENNReal

namespace Novikov.Cut

open PathCalculus

variable {G X : Type*} [Group G] {m : ℕ}

namespace SamplePosition

def pullback {Y : Type*} (s : SamplePosition X G m) (f : Y → X) : SamplePosition Y G m where
  q := s.q ∘ f
  π := s.π ∘ f
  nonneg y := s.nonneg (f y)
  support y := s.support (f y)
  card y := s.card (f y)
  mass y := s.mass (f y)

theorem pullback_μ {Y : Type*} (s : SamplePosition X G m) (f : Y → X) (y : Y) :
    (s.pullback f).μ y = s.μ (f y) := rfl

variable (s : SamplePosition (Path G) G m) (r : ℝ) (cells : X → Set (RowIndex G))
    (points : X → RowIndex G)

def onSample (s : SamplePosition (Path G) G m) (points : X → RowIndex G) :=
  s.pullback (RowIndex.path ∘ points)

def smallCells : Prop :=
  ∀ j z, z ∈ cells j → |s.q (points j).path - s.q z.path| < 0.01 ∧
    (0.72 < s.q z.path → dist2 (s.μ z.path) (s.μ (points j).path) ≤ r/4)

end SamplePosition

variable (C : ChartConnection G) (weight : RowIndex G → ℝ)
    (cells : X → Set (RowIndex G)) (points : X → RowIndex G)

theorem sampledRows_mem (w : SmoothedWord G) (hC : ∀ j, MeasurableSet (cells j)) {i j : X}
    (h : w.sampledRows C weight cells points i j ≠ 0) :
    ∃ z ∈ cells j, RowIndex.path z = w.path := by
  rw [w.sampledRows_apply C weight cells points hC] at h
  by_contra! hn
  refine h (Finset.sum_eq_zero fun J _ => ?_)
  exact ite_eq_right (fun hj => hn (w.output J) hj (w.output_path J))

theorem sampledRows_located (s : SamplePosition (Path G) G m) (r : ℝ)
    (hsmall : s.smallCells r cells points) (w : SmoothedWord G)
    (hC : ∀ j, MeasurableSet (cells j)) {i j : X}
    (h : w.sampledRows C weight cells points i j ≠ 0) :
    |(s.onSample points).q j - s.q w.path| < 0.01 ∧
      (0.72 < s.q w.path → dist2 (s.μ w.path) ((s.onSample points).μ j) ≤ r/4) := by
  obtain ⟨z,hz,he⟩ := sampledRows_mem C weight cells points w hC h
  rw [← he]
  exact hsmall j z hz

variable {A : Type*} [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
    {d : Type} [Fintype d] [DecidableEq d]
    (s : SamplePosition (Path G) G m)
    (w z : SmoothedWord G) (p : Matrix d d (CutAlgebra α)) (l : List G) (a : ℝ)

theorem sampledWord_inCells {r : ℝ} (hC : ∀ j, MeasurableSet (cells j))
    (hsmall : s.smallCells r cells points) :
    (sampledWord C weight cells points s w z p l a).inCells (s.onSample points) r := by
  refine ⟨wordBlock_supported p l,?_,fun _ _ h =>
    sampledRows_located C weight cells points s r hsmall z hC h⟩
  intro i j h
  have hne : w.sampledRows C weight cells points i j ≠ 0 := by
    intro e
    apply h
    change a • w.sampledRows C weight cells points i j = (0:ℝ)
    rw [e,smul_zero]
  obtain ⟨h₁,h₂⟩ := sampledRows_located C weight cells points s r hsmall w hC hne
  exact ⟨h₁, fun hq => (dist2_translate _ _ _).trans_le (h₂ hq)⟩

theorem sampledWord_value :
    (sampledWord C weight cells points s w z p l a).value =
      a • samplePairWord C weight cells points w z (wordBlock p l) := by
  apply Matrix.ext
  intro i j
  change ((a * w.sampledRows C weight cells points i.1 j.1) *
    z.sampledRows C weight cells points j.2 i.2) • wordBlock p l =
    a • ((w.sampledRows C weight cells points i.1 j.1 *
      z.sampledRows C weight cells points j.2 i.2) • wordBlock p l)
  rw [mul_assoc,mul_smul]

theorem sampledWord_weight [Fintype X] (hC : ∀ j, MeasurableSet (cells j)) (hd : Pairwise (Disjoint on cells))
    {M N : ℝ≥0}
    (hM : ∀ i, (w.weightedRows C weight (points i)).variation univ ≤ M)
    (hN : ∀ i, (z.weightedRows C weight (points i)).variation univ ≤ N) :
    (sampledWord C weight cells points s w z p l a).weight ≤
      |a| * M * N * blockNorm (wordBlock p l) := by
  unfold SampleSummand.weight sampledWord
  dsimp only
  rw [norm_smul,Real.norm_eq_abs]
  have h₁ := w.norm_sampledRows_le C weight cells points hC hd hM
  have h₂ := z.norm_sampledRows_le C weight cells points hC hd hN
  have h₃ := blockNorm_nonneg (wordBlock p l)
  gcongr

end Novikov.Cut
