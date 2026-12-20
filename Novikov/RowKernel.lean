module

public import NovikovDefinitions.KernelEstimates

public import Novikov.RowDifferential
public import Novikov.SamplingAtomic

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open MeasureTheory Gr FullChart
open scoped Topology ContDiff

variable {G : Type*} [Group G]





namespace SmoothedWord

variable (w : SmoothedWord G)

def valid : Prop :=
  positiveLengths w.letters ∧ (-1 : ℝ) ∉ freshCuts w.letters







theorem output_path (J : w.Monomial) : (w.output J).path = w.path :=
  RowIndex.ofPath_path _ _

theorem output_injective : Function.Injective w.output := by
  intro J K e
  exact Finset.map_injective (axisIndex _) (congrArg RowIndex.monomial e)

theorem terminal_eq (i : RowIndex G) : (i.full.terminal w.letters).2.path = w.path :=
  terminal_independent _ _ _ (by linarith [w.time])

theorem path_jumps :
    w.path.jumps.card ≤ intervalNumber w.letters :=
  jumps_card_le _ _ (by linarith [w.time])











omit [Group G] in
theorem eval_sign (i : RowIndex G) (f : ChartFamily G) :
    i.eval (parityOperator^[w.parity.toNat] f) = w.sign i * i.eval f := by
  cases hp : w.parity <;> simp [hp,sign,RowIndex.eval,parityOperator_def,Gr.bar_apply,
    zsmul_eq_mul]

theorem basisInput_eq {i j : RowIndex G} (h : i.1.1 = j.1.1) (J : w.Monomial) :
    w.basisInput i J = w.basisInput j J := by
  rw [basisInput,basisInput,terminal_liftedBasis (c := i.full) (d := j.full)
    h w.letters (by linarith [w.time])]

theorem outputColumn_smooth (C : ChartConnection G) (i : RowIndex G) (J : w.Monomial) :
    chartSmooth (w.outputColumn C i J) :=
  smooth_single_word C _ (fun _ _ => Gr.GCD.const _)

theorem chart_expansion (C : ChartConnection G) (i : RowIndex G) (f : TestForm G) (hw : w.valid) :
    onChart i.chart.labels (applySingleWord C w.letters f.charts)
      (combineCharts (fun J => (w.output J).eval f.charts) (w.outputColumn C i)) := by
  intro v I _
  let j : RowIndex G := ⟨i.1,v⟩
  have H := eval_terminal_test C j.full w.letters
    (terminal_regular j.strict _ hw.1 (by linarith [w.time]) hw.2) w.path (w.terminal_eq j) f
  have h (J : w.Monomial) :
      (j.full.terminal w.letters).liftedBasis w.path J =
      (i.full.terminal w.letters).liftedBasis w.path J :=
    terminal_liftedBasis (c := j.full) (d := i.full) rfl _ (by linarith [w.time]) _ _
  simp only [h] at H
  exact congrArg (fun a : Gr ℝ => a I) H

theorem evaluate (C : ChartConnection G) (i : RowIndex G) (f : TestForm G) (hw : w.valid) :
    i.eval (w.operator C f.charts) =
      ∑ J : w.Monomial, w.rowCoefficient C i J * (w.output J).eval f.charts := by
  have h := ((w.chart_expansion C i f hw).iterate C w.outer) i.2 i.monomial i.monomial_axes
  rw [iterate_D_combineCharts C _ _ (w.outputColumn_smooth C i)] at h
  rw [operator,w.eval_sign]
  unfold RowIndex.eval
  erw [h]
  rw [combineCharts,Gr.sum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [Gr.smul_apply,smul_eq_mul,rowCoefficient,RowIndex.eval,RowIndex.chart,labelChart]
  ring

theorem rowCoefficient_continuous (C : ChartConnection G) (k : RowLabel G) (J : w.Monomial) :
    Continuous fun v : OpenCuts k.1 => w.rowCoefficient C ⟨k,v⟩ J := by
  by_cases h : Nonempty (OpenCuts k.1)
  · let i : RowIndex G := ⟨k,h.some⟩
    have hd := iterate_D_smooth C (w.outputColumn_smooth C i J) w.outer
    have hcon := (CD_cutCoordinates (n := k.1) (hd k.1 k.2.1.val i.monomial)).continuous
    refine (continuous_const (y := w.sign i)).mul (hcon.comp continuous_subtype_val) |>.congr ?_
    intro v
    rw [rowCoefficient,outputColumn,outputColumn,w.basisInput_eq (i := ⟨k,v⟩) (j := i) rfl J]
    rfl
  · exact continuous_iff_continuousAt.mpr fun v => (h ⟨v⟩).elim

theorem rowCoefficient_measurable (C : ChartConnection G) (J : w.Monomial) :
    Measurable (fun i => w.rowCoefficient C i J) :=
  measurable_of_sigma fun k => (w.rowCoefficient_continuous C k J).measurable



theorem rows_measurable (C : ChartConnection G) (U : Set (RowIndex G)) (hU : MeasurableSet U) :
    StronglyMeasurable (fun i => w.rows C i U) :=
  Sampling.atomicRow_stronglyMeasurable_eval w.output _ (w.rowCoefficient_measurable C) U hU

theorem rows_restrict (C : ChartConnection G) (i : RowIndex G)
    {U : Set (RowIndex G)} (hU : MeasurableSet U) (hmem : ∀ J, w.output J ∈ U) :
    (w.rows C i).restrict U = w.rows C i :=
  Sampling.atomicRow_restrict _ _ hU hmem

open MeasureTheory.VectorMeasure

instance measurable_row_singleton [Countable G] : MeasurableSingletonClass (RowIndex G) where
  measurableSet_singleton x := by
    let f := fun i : RowIndex G => (i.path,i.monomial)
    have h : MeasurableEmbedding f := RowIndex.embedding
    rw [← Set.preimage_image_eq ({x} : Set (RowIndex G)) h.injective]
    exact h.measurable (by simp)

theorem integrate_rows [Countable G] (C : ChartConnection G) (i : RowIndex G)
    (f : RowIndex G → ℝ) :
    (∫ᵛ x, f x ∂[Sampling.rowMul; w.rows C i]) =
      ∑ J : w.Monomial, w.rowCoefficient C i J * f (w.output J) := by
  have hint (J : w.Monomial) : (VectorMeasure.dirac (w.output J) (w.rowCoefficient C i J)).Integrable f := by
    rw [VectorMeasure.Integrable, variation_dirac]
    exact (integrable_dirac (by finiteness)).smul_measure (by finiteness)
  rw [rows, Sampling.atomicRow, integral_finsetSum_vectorMeasure (fun J _ => hint J)]
  exact Finset.sum_congr rfl fun J _ => by rw [VectorMeasure.integral_dirac]; rfl

theorem integral_representation [Countable G] (C : ChartConnection G) (i : RowIndex G)
    (f : TestForm G) (hw : w.valid) :
    i.eval (w.operator C f.charts) =
      ∫ᵛ x, x.eval f.charts ∂[Sampling.rowMul; w.rows C i] := by
  rw [w.integrate_rows,w.evaluate C i f hw]

end SmoothedWord

end Novikov.PathCalculus
