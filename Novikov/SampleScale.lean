module

public import Novikov.SampleAdd
public import Novikov.OperatorAlgebra

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Sampling Cut Bost IntegratedWords MeasureTheory Set Function
open scoped Classical ENNReal Matrix.Norms.Operator

variable {G : Type*} {l : RawSeries} (a : ℝ)

def scaleWordIndexEquiv (G : Type*) (l : RawSeries) : WordIndex G l ≃ WordIndex G (smulRaw a l) :=
  Equiv.sigmaCongrRight fun m => Equiv.prodCongr (finCongr (by simp [smulRaw])) (Equiv.refl _)

def scaleWordPoint (x : WordPoint G l) : WordPoint G (smulRaw a l) :=
  ⟨scaleWordIndexEquiv a G l x.1,x.2⟩

theorem scaleWordPoint_term (x : WordPoint G l) : (scaleWordPoint a x).1.term =
    {x.1.term with multiplier := fun u => a*x.1.term.multiplier u} := by
  rcases x with ⟨⟨m,j,g⟩,u⟩
  change ((l m).map (fun q => {q with multiplier := fun u => a*q.multiplier u}))[j.val] = _
  rw [List.getElem_map]
  rfl

theorem scaleWordPoint_measurable : Measurable (scaleWordPoint (G:=G) (l:=l) a) := by
  intro E hE
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro i
  exact measurable_sigma_mk (scaleWordIndexEquiv a G l i) hE

theorem scaleWordPoint_measurableEmbedding : MeasurableEmbedding (scaleWordPoint (G:=G) (l:=l) a) := by
  apply wordPoint_measurableEmbedding_of_indices _ (scaleWordIndexEquiv a G l)
    (scaleWordIndexEquiv a G l).injective (scaleWordPoint_measurable a) (fun _=>rfl)
  intro i
  exact ⟨MeasurableEquiv.refl _,fun _=>rfl⟩

theorem wordMeasure_smulRaw : wordMeasure G (smulRaw a l) = (wordMeasure G l).map (scaleWordPoint a) := by
  let E := scaleWordIndexEquiv a G l
  let F := wordFiberMeasure (G:=G) (l:=smulRaw a l)
  have h (i : WordIndex G l) : (wordFiberMeasure i).map (scaleWordPoint a) = F (E i) := by
    unfold wordFiberMeasure F
    rw [Measure.map_map (scaleWordPoint_measurable a) (measurable_sigma_mk i)]
    rfl
  change Measure.sum F = (Measure.sum (wordFiberMeasure (G:=G) (l:=l))).map (scaleWordPoint a)
  rw [Measure.map_sum (scaleWordPoint_measurable a).aemeasurable]
  simp_rw [h]
  apply Measure.ext
  intro S hS
  rw [Measure.sum_apply _ hS,Measure.sum_apply _ hS,(E.tsum_eq (fun i=>F i S))]

variable {X A : Type*} [Group G] [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
    {d : Type} [Fintype d] [DecidableEq d] [Fintype X] {N : ℕ}
    (C : ChartConnection G) (weight : RowIndex G → ℝ) (p : Matrix d d (CutAlgebra α)) (s : PositionField G N)
    (cells : X→Set (RowIndex G)) (points : X→RowIndex G)

omit [Fintype X] in
theorem sampleTerm_smul (x : WordPoint G l) :
    (sampleTerm (scaleWordPoint a x) C weight p s cells points).value = a • (sampleTerm x C weight p s cells points).value := by
  have he := scaleWordPoint_term a x
  have hp : (scaleWordPoint a x).active ↔ x.active := by
    unfold WordPoint.active
    rw [he]
    rfl
  unfold sampleTerm
  by_cases h : x.active
  · rw [dite_eq_left (hp.mpr h),dite_eq_left h,sampledWord_value,sampledWord_value]
    have hs (t : Side) : (scaleWordPoint a x).side (hp.mpr h) t = x.side h t := by
      unfold WordPoint.side
      refine (kernelSide_congr_term he (scaleWordPoint a x).2 (scaleWordPoint a x).1.2.2 h.1 (hp.mpr h).2 (by exact h.2) t).trans ?_
      rfl
    rw [hs .x,hs .y]
    have hc : (scaleWordPoint a x).scalar = a*x.scalar := by
      unfold WordPoint.scalar
      rw [he]
      change a*x.1.term.multiplier x.2 * wordSign x.1.term x.2 x.1.2.2 .x * wordSign x.1.term x.2 x.1.2.2 .y = _
      ring
    rw [hc,mul_smul]
    rfl
  · rw [dite_eq_right (fun hx=>h (hp.mp hx)),dite_eq_right h]
    apply Matrix.ext
    intro i j
    simp [SampleSummand.value,emptySummand,pairedTensor]

attribute [local instance] transferMatrixNorm transferMatrixENorm transferMatrixComplete

theorem seriesSample_smulRaw :
    seriesSample C weight s cells points p (smulRaw a l) = a • seriesSample C weight s cells points p l := by
  unfold seriesSample
  rw [wordMeasure_smulRaw,(scaleWordPoint_measurableEmbedding a).integral_map]
  simp_rw [sampleTerm_smul]
  rw [integral_smul]

end Novikov.PathCalculus
