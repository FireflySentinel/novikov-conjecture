module

public import Novikov.ClassFromSamples

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Sampling Cut IntegratedWords Filter
open scoped Matrix Matrix.Norms.Operator Topology Novikov.Cut

universe u v

variable {G : Type u} {A : Type v} [SeminormedGroup G] [NonUnitalCStarAlgebra A]
    {α : IsometricAction ℂ G A} [α.PreservesStar] (b : HermitianForm (CutAlgebra α))
    (P : InitialProjection b norm) {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    [∀ n, Fintype (RowSample G n (hδ n))] [∀ n, DecidableEq (RowSample G n (hδ n))]
    (κ ζ γ c : ℝ) (N : ℕ)

local notation "D" => FourIndex (OriginalIndex b)
local notation "pt" => RowSample.point
local notation "wt" => RowIndex.weight κ ζ

def SampleExpansion (n : ℕ) (v : TransferSample b hδ n) : Prop :=
  pairNorm (v*v-v) ≤ Real.exp (-(c*(n:ℝ)^2)) ∧
  ∃ (C : ChartConnection G) (s : PositionField G N) (l : Four × Four → ParityIndex → RawSeries),
    Invariant C ∧
    s.sample.smallCells (radius n) (RowSample.cell (G:=G) (n:=n) (hδ:=hδ n)) pt ∧
    (∀ t g, IsAdmissible (l t g)) ∧
    (∀ t g m, ∀ q ∈ l t g m, NormalWord q.word) ∧
    (∀ t g, absoluteBounds C (wt n (pathVariation dist)) s (radius n) P.p (l t g) (γ*n)) ∧
    ∀ t, blockSlice slot t (v-initialRaw) =
      ∑ g, seriesSample C (wt n (pathVariation dist)) s RowSample.cell pt P.p (l t g) *
        sampleParityMatrix (sampleDegree hδ n) g

variable [Countable G] {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (E : ∀ n, T → TransferSample b hδ n) (tflat tcurved : T)

theorem transfer_of_samples
    (hζ : 0 < ζ) (hγ : 0 < γ) (hc : 0 < c) (hN : 0 < N)
    (hball : ∀ n : ℕ, (Metric.closedBall (1:G) ((n:ℝ)^2)).Finite)
    (hE : ∀ᶠ n : ℕ in atTop, SamplePath b P hδ κ ζ E tflat n)
    (hcurved : ∀ᶠ n : ℕ in atTop, SampleExpansion b P hδ κ ζ γ c N n (E n tcurved)) :
    HermitianTransfer b := by
  have hcls := sampleClass_of_path b P hδ κ ζ E tflat hζ hball hE
  refine transfer_of_stage_estimates b (transferScalar b) (transferScalar_star b)
    (transferScalar_sq b) N γ hγ ?_
  filter_upwards [hcls,hcurved,eventually_stage_scales D hγ hc,
    exp_eventually_ge hγ (2 * sampleFactor D Four (OriginalIndex b)),
    exp_eventually_ge hγ (Fintype.card D)] with n hcls' hv hscale hsize hdim
  obtain ⟨hlarge,_,hd₂,hy⟩ := hscale
  obtain ⟨hdef,C,s,l,hC,hsmall,hl,hq,hB,hs⟩ := hv
  obtain ⟨_,_,hvd,hvo,hE₀,hEo,hclass⟩ := hcls' tcurved
  let a := s.sample.onSample (RowSample.point (n:=n) (hδ:=hδ n))
  refine ⟨assembleStage a (sampleDegree hδ n) (E n tcurved) initialRaw n,?_⟩
  exact assembleStage_of_samples C (wt n (pathVariation dist)) s
    (RowSample.cell (G:=G) (n:=n) (hδ:=hδ n)) pt P.p slot l (sampleDegree hδ n) hC (pathWeight_measurable _ _ _ _)
    RowSample.cell_measurable RowSample.disjoint slot_cover hl hq hsmall hB
    (E n tcurved) initialRaw hs (transferScalar b) (transferScalar_star b)
    (transferScalar_sq b) b hN (mul_nonneg hγ.le (Nat.cast_nonneg n)) hlarge hd₂ hsize hdim
    hy domNorm_initialRaw hdef hvo hE₀ hEo initialRaw_scalar (initialRaw_propagates a.z)
    hvd hclass

end Novikov.PathCalculus
