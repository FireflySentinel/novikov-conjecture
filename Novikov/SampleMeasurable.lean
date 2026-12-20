module

public import Novikov.PositionMeasurable

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Sampling MeasureTheory Function Set Filter IntegratedWords Bost Cut
open scoped Classical Matrix.Norms.Operator

variable {G X : Type*} [Group G] {N : ℕ} {l : RawSeries}
    (x : WordPoint G l) (C : ChartConnection G) (weight : RowIndex G → ℝ)
    (s : PositionField G N) (r : ℝ) (b : Option Side)
    (cells : X → Set (RowIndex G)) (points : X → RowIndex G)

def termMatrix (t : Side) : Matrix X X ℝ :=
  Matrix.of fun i j =>
    if s.keepRow r b t x.increments.prod (points i) (endpoint x.1.term x.1.2.2 t x.2)
    then sideSample x.1.term x.1.2.2 t C (points i) weight (cells j) x.2 else 0

theorem termMatrix_eq (h : x.active) (t : Side) :
    termMatrix x C weight s r b cells points t =
      filterRows (fun i _ => s.keepRow r b t x.increments.prod (points i) (x.side h t).path)
        ((x.side h t).sampledRows C weight cells points) := by
  ext i j
  have hu : longTimes x.1.term x.2 := h
  simp only [termMatrix,Matrix.of_apply,sideSample,dite_eq_left hu]
  rfl

theorem termMatrix_zero (h : ¬x.active) (t : Side) :
    termMatrix x C weight s r b cells points t = 0 := by
  have hn : ¬longTimes x.1.term x.2 := h
  ext i j
  simp [termMatrix,sideSample,hn]

theorem termMatrix_full (h : x.active) (t : Side) (hb : b ≠ some t) :
    termMatrix x C weight s r b cells points t =
      (x.side h t).sampledRows C weight cells points := by
  rw [termMatrix_eq _ _ _ _ _ _ _ _ h]
  ext i j
  simp [filterRows,PositionField.keepRow,hb]

theorem termMatrix_measurable [Countable G] [Fintype X]
    (hC : Invariant C) (hw : Measurable weight) (hcell : ∀ i, MeasurableSet (cells i))
    (hq : ∀ m, ∀ q ∈ l m, NormalWord q.word) (t : Side) :
    AEStronglyMeasurable (fun x => termMatrix x C weight s r b cells points t)
      (wordMeasure G l) := by
  let : TopologicalSpace.PseudoMetrizableSpace (Matrix X X ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (X → X → ℝ))
  apply aestronglyMeasurable_wordMeasure_iff.mpr
  intro k
  change AEStronglyMeasurable (fun u => fun i j =>
    termMatrix (⟨k,u⟩ : WordPoint G l) C weight s r b cells points t i j)
      (volume.restrict (orthant k.1))
  apply AEMeasurable.aestronglyMeasurable
  refine aemeasurable_pi_iff.mpr fun i => aemeasurable_pi_iff.mpr fun j => ?_
  exact (sideSample_aemeasurable k.term k.2.2 t C (points i) hC (hq _ _ k.term_mem)
    weight hw _ (hcell j)).indicator
      (s.measurable_keepRow r b t (List.ofFn k.2.2).prod (points i) k.term k.2.2)

theorem scalar_measurable [Countable G] (hl : IsAdmissible l) :
    AEStronglyMeasurable (fun x : WordPoint G l => x.scalar) (wordMeasure G l) := by
  apply aestronglyMeasurable_wordMeasure_iff.mpr
  intro k
  obtain ⟨T,c,B,_,_,_,hs⟩ := hl
  have hq : AEStronglyMeasurable k.term.multiplier (volume.restrict (orthant k.1)) :=
    (hs _ _ k.term_mem).2.1.continuousOn.aestronglyMeasurable (orthant_measurable k.1)
  refine ((hq.mul (aestronglyMeasurable_const (b:=wordSign k.term 0 k.2.2 .x))).mul
    (aestronglyMeasurable_const (b:=wordSign k.term 0 k.2.2 .y))).congr ?_
  exact ae_of_all _ fun u => by
    change _ = k.term.multiplier u * wordSign k.term u k.2.2 .x * wordSign k.term u k.2.2 .y
    rw [wordSign_constant k.term k.2.2 .x u 0,wordSign_constant k.term k.2.2 .y u 0]
    rfl

variable {A : Type*} [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
    {d : Type} [Fintype d] [DecidableEq d] (p : Matrix d d (CutAlgebra α))

local notation "M" => termMatrix x C weight s r
local notation "F" => sampleTerm x C weight p s cells points

theorem sampleTerm_value :
    (F).value = pairedTensor (x.scalar • M none cells points .x) (M none cells points .y)
      (wordBlock p x.increments) := by
  by_cases h : x.active
  · rw [sampleTerm,dite_eq_left h,termMatrix_full _ _ _ _ _ _ _ _ h _ (by simp),
      termMatrix_full _ _ _ _ _ _ _ _ h _ (by simp)]
    rfl
  · rw [sampleTerm,dite_eq_right h,termMatrix_zero _ _ _ _ _ _ _ _ h,termMatrix_zero _ _ _ _ _ _ _ _ h]
    ext i j
    simp [SampleSummand.value,emptySummand,pairedTensor]

variable [Fintype X]

theorem sampleTerm_cost :
    sampleCost s r b points (F) =
      ‖x.scalar • M b cells points .x‖ * ‖M b cells points .y‖ * blockNorm (wordBlock p x.increments) := by
  by_cases h : x.active
  · rw [sampleTerm,dite_eq_left h]
    match b with
    | none =>
      rw [termMatrix_full _ _ _ _ _ _ _ _ h _ (by simp),
        termMatrix_full _ _ _ _ _ _ _ _ h _ (by simp)]
      rfl
    | some .x =>
      rw [termMatrix_eq _ _ _ _ _ _ _ _ h .x,termMatrix_full _ _ _ _ _ _ _ _ h .y (by simp)]
      have e := sampledWord_leftBad s r (x.side h .x) (x.side h .y) C weight cells points p x.increments x.scalar
      simp only [sampleCost,SampleSummand.leftWeight]
      simp only [show ∀ i, (sampledWord C weight cells points s.sample (x.side h .x)
          (x.side h .y) p x.increments x.scalar).leftBad (s.sample.onSample points) r i =
        s.leftBad r (x.side h .x) x.increments.prod (points i) from congrFun e]
      simp only [PositionField.keepRow,ne_eq,not_true_eq_false,false_or,PositionField.leftBad,sampledWord]
      rw [filterRows_smul]
    | some .y =>
      rw [termMatrix_eq _ _ _ _ _ _ _ _ h .y,termMatrix_full _ _ _ _ _ _ _ _ h .x (by simp)]
      have e := sampledWord_rightBad s r (x.side h .x) (x.side h .y) C weight cells points p x.increments x.scalar
      simp only [sampleCost,SampleSummand.rightWeight]
      simp only [show ∀ i, (sampledWord C weight cells points s.sample (x.side h .x)
          (x.side h .y) p x.increments x.scalar).rightBad (s.sample.onSample points) r i =
        s.rightBad r (x.side h .y) x.increments.prod (points i) from congrFun e]
      simp only [PositionField.keepRow,ne_eq,not_true_eq_false,false_or,PositionField.rightBad,sampledWord]
  · rw [sampleTerm,dite_eq_right h,termMatrix_zero _ _ _ _ _ _ _ _ h,termMatrix_zero _ _ _ _ _ _ _ _ h]
    match b with
    | none => simp [sampleCost,SampleSummand.weight,emptySummand]
    | some .x => simp [sampleCost,SampleSummand.leftWeight,emptySummand]
    | some .y => simp [sampleCost,SampleSummand.rightWeight,emptySummand]

end Novikov.PathCalculus
