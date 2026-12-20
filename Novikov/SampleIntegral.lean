module

public import Novikov.SampleMeasurable
public import Novikov.IntegrateTransfer

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Sampling MeasureTheory Function Set Filter IntegratedWords Bost Cut
open scoped Classical Matrix.Norms.Operator ENNReal

variable {G X : Type*} [Group G] {N : ℕ} {l : RawSeries}
    (C : ChartConnection G) (weight : RowIndex G → ℝ) (s : PositionField G N)
    (r : ℝ) (b : Option Side) (cells : X → Set (RowIndex G)) (points : X → RowIndex G)
    {A : Type*} [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
    {d : Type} [Fintype d] [DecidableEq d] (p : Matrix d d (CutAlgebra α))
    [Countable G] [Fintype X]
    (hl : IsAdmissible l) (hq : ∀ m, ∀ q ∈ l m, NormalWord q.word)
    (hC : Invariant C) (hw : Measurable weight) (hcell : ∀ i, MeasurableSet (cells i))
    (hd : Pairwise (Disjoint on cells))

local notation "cost" => fun x => sampleCost s r b points (sampleTerm x C weight p s cells points)
local notation "val" => fun x => SampleSummand.value (sampleTerm x C weight p s cells points)
local notation "terms" => wordMeasure G l

attribute [local instance] transferMatrixNorm transferMatrixENorm transferMatrixComplete

private theorem continuous_pairedTensor {I B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] :
    Continuous (fun x : (Matrix I I ℝ × Matrix I I ℝ) × B => pairedTensor x.1.1 x.1.2 x.2) := by
  apply continuous_matrix
  intro i j
  exact ((continuous_fst.fst.matrix_elem i.1 j.1).mul
    (continuous_fst.snd.matrix_elem j.2 i.2)).smul continuous_snd

include hl hq hC hw hcell in
theorem sampleCost_measurable : AEStronglyMeasurable (cost) (terms) := by
  have ha : AEStronglyMeasurable
      (fun x => blockNorm (wordBlock p x.increments)) (terms) :=
    aestronglyMeasurable_wordMeasure_iff.mpr fun i =>
      aestronglyMeasurable_const (b:=blockNorm (wordBlock p (List.ofFn i.2.2)))
  have hM := termMatrix_measurable C weight s r b cells points hC hw hcell hq
  simp_rw [sampleTerm_cost]
  exact (((scalar_measurable hl).smul (hM .x)).norm.mul (hM .y).norm).mul ha

include hl hq hC hw hcell hd in
theorem sampleCost_integrable (hb : absoluteSum C weight p s r b l ≠ ∞) :
    Integrable (cost) (terms) :=
  ⟨sampleCost_measurable _ _ _ _ _ _ _ _ hl hq hC hw hcell,
    lt_of_le_of_lt (lintegral_sampleCost_le _ _ _ _ _ _ _ _ l hcell hd) (lt_top_iff_ne_top.mpr hb)⟩

omit [Countable G] in
theorem integral_sampleCost_le (l : RawSeries) (hcell : ∀ i, MeasurableSet (cells i))
    (hd : Pairwise (Disjoint on cells)) {B : ℝ} (hB : 0 ≤ B)
    (hb : absoluteSum C weight p s r b l ≤ ENNReal.ofReal B) :
    (∫ x, sampleCost s r b points (sampleTerm x C weight p s cells points) ∂wordMeasure G l) ≤ B := by
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs,← ENNReal.ofReal_le_ofReal_iff hB,ofReal_norm]
  exact (enorm_integral_le_lintegral_enorm _).trans
    ((lintegral_sampleCost_le _ _ _ _ _ _ _ _ _ hcell hd).trans hb)

include hl hq hC hw hcell in
theorem sampleTerm_measurable : AEStronglyMeasurable (val) (terms) := by
  let : TopologicalSpace.PseudoMetrizableSpace (Matrix d d (CutAlgebra α)) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (d → d → CutAlgebra α))
  have ha : AEStronglyMeasurable
      (fun x => wordBlock p x.increments) (terms) :=
    aestronglyMeasurable_wordMeasure_iff.mpr fun i =>
      aestronglyMeasurable_const (b:=wordBlock p (List.ofFn i.2.2))
  have hM := termMatrix_measurable C weight s 0 none cells points hC hw hcell hq
  have hm := (((scalar_measurable hl).smul (hM .x)).prodMk (hM .y)).prodMk ha
  refine (continuous_pairedTensor.comp_aestronglyMeasurable hm).congr (ae_of_all _ fun x => ?_)
  exact (sampleTerm_value x C weight s 0 cells points p).symm

include hl hq hC hw hcell hd in
theorem sampleTerm_integrable (hb : absoluteSum C weight p s r none l ≠ ∞) :
    Integrable (val) (terms) := by
  have hi := sampleCost_integrable C weight s r none cells points p hl hq hC hw hcell hd hb
  apply Integrable.mono' ((hi.const_mul (Fintype.card d : ℝ)).const_mul
    (Fintype.card (X × X) : ℝ)) (sampleTerm_measurable _ _ _ _ _ _ hl hq hC hw hcell)
  exact ae_of_all _ fun x => (opNorm_le_card_domNorm _).trans
    (mul_le_mul_of_nonneg_left (sampleTerm x C weight p s cells points).value_bound
      (Nat.cast_nonneg _))

end Novikov.PathCalculus
