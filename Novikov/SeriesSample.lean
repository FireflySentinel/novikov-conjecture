module

public import NovikovDefinitions.ProjectionMesh
public import Novikov.SampleIntegral
public import Novikov.RowNormMeasurable
public import Novikov.BlockSlices

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Sampling Cut MeasureTheory IntegratedWords Set Function Filter
open scoped Classical Matrix.Norms.Operator ENNReal

variable {G X : Type*} [Group G] {N : ℕ} (C : ChartConnection G) (weight : RowIndex G → ℝ)
    (s : PositionField G N) (r : ℝ) (cells : X → Set (RowIndex G)) (points : X → RowIndex G)
    {A : Type*} [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
    {d : Type} [Fintype d] [DecidableEq d] [Fintype X] (p : Matrix d d (CutAlgebra α))

attribute [local instance] transferMatrixNorm transferMatrixENorm transferMatrixComplete

def absoluteBounds (l : RawSeries) (x : ℝ) : Prop :=
  absoluteSum C weight p s r none l ≤ ENNReal.ofReal (Real.exp x) ∧
  ∀ t : Side, absoluteSum C weight p s r (some t) l ≤ ENNReal.ofReal (Real.exp (-100*x))

variable [Countable G] (hC : Invariant C) (hw : Measurable weight)
    (hcell : ∀ j, MeasurableSet (cells j)) (hd : Pairwise (Disjoint on cells))
    (hsmall : s.sample.smallCells r cells points)

include hC hw hcell hd hsmall in
theorem seriesSample_bounds (l : RawSeries)
    (hl : IsAdmissible l) (hq : ∀ m, ∀ q ∈ l m, NormalWord q.word) {x : ℝ}
    (hB : absoluteBounds C weight s r p l x) :
    let v := seriesSample C weight s cells points p l
    domNorm v ≤ Fintype.card d * Real.exp x ∧
      domNorm (discardCLM ((s.sample.onSample points).keep r) v) ≤
        Fintype.card d * (Real.exp (-100*x) + Real.exp (-100*x)) := by
  let F := fun a : WordPoint G l => sampleTerm a C weight p s cells points
  have ha (b : Option Side) {B : ℝ} (h : absoluteSum C weight p s r b l ≤ ENNReal.ofReal (Real.exp B)) :
      Integrable (fun a => sampleCost s r b points (F a)) (wordMeasure G l) ∧
        (∫ a, sampleCost s r b points (F a) ∂wordMeasure G l) ≤ Real.exp B :=
    ⟨sampleCost_integrable C weight s r b cells points p hl hq hC hw hcell hd
      (ne_of_lt (lt_of_le_of_lt h ENNReal.ofReal_lt_top)),
      integral_sampleCost_le C weight s r b cells points p l hcell hd (Real.exp_pos _).le h⟩
  have hv := sampleTerm_integrable C weight s r cells points p hl hq hC hw hcell hd
    (ne_of_lt (lt_of_le_of_lt hB.1 ENNReal.ofReal_lt_top))
  obtain ⟨h₀,B₀⟩ := ha none hB.1
  obtain ⟨hx,Bx⟩ := ha (some .x) (hB.2 .x)
  obtain ⟨hy,By⟩ := ha (some .y) (hB.2 .y)
  have hf : ∀ᵐ a ∂wordMeasure G l, (F a).inCells (s.sample.onSample points) r :=
    ae_of_all _ fun _ => sampleTerm_inCells _ _ _ _ _ _ _ _ hcell hsmall
  constructor
  · exact (integral_value_bound (F:=F) hv h₀).trans (mul_le_mul_of_nonneg_left B₀ (Nat.cast_nonneg _))
  · exact (integral_discard_bound _ _ hf hv hx hy).trans
      (mul_le_mul_of_nonneg_left (add_le_add Bx By) (Nat.cast_nonneg _))

end Novikov.PathCalculus
