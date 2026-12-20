module

public import Novikov.KernelMeasurable

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Sampling MeasureTheory Function Set Filter IntegratedWords
open scoped Classical

variable {G : Type*} [Group G] [Countable G] {N m : ℕ}

omit [Group G] [Countable G] in
theorem PathContinuous.row {Y : Type*} [TopologicalSpace Y] {f : Path G → Y}
    (hf : PathContinuous f) (k : RowLabel G) :
    Continuous fun v : OpenCuts k.1 => f (RowIndex.path ⟨k,v⟩) := by
  have hc : Continuous (closeCuts (k := k.1)) :=
    continuous_subtype_val.subtype_mk _
  exact (hf k.1 k.2.1.val).comp hc

omit [Group G] [Countable G] in
theorem PathContinuous.row_measurable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {f : Path G → Y} (hf : PathContinuous f) :
    Measurable (fun i : RowIndex G => f i.path) :=
  measurable_of_sigma fun k => (hf.row k).measurable

theorem PathContinuous.measurable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {f : Path G → Y} (hf : PathContinuous f) : Measurable f := by
  have h : Measurable fun p : Path G => RowIndex.ofPath p ∅ := by
    rw [← RowIndex.embedding.measurable_comp_iff]
    simp only [Function.comp_def,RowIndex.ofPath_path,RowIndex.ofPath_monomial,Finset.map_empty]
    exact measurable_id.prodMk measurable_const
  simpa only [Function.comp_def,RowIndex.ofPath_path] using hf.row_measurable.comp h

omit [Countable G] in
theorem PathContinuous.translate {Y : Type*} [TopologicalSpace Y] {f : Path G → Y}
    (hf : PathContinuous f) (g : G) : PathContinuous (fun p => f (p.translate g)) := by
  intro k b
  simp only [← Chart.translate_path]
  exact hf k (fun i => g * b i)

variable (s : PositionField G N) (r : ℝ)

theorem PositionField.measurable_bad (p : Path G) :
    MeasurableSet {y | s.bad r p y} := by
  have h : PathContinuous (fun y => dist (s.π p) (s.π y)) :=
    fun k b => continuous_const.dist (s.continuous_π k b)
  exact (measurableSet_le (measurable_const.min s.continuous_q.measurable) measurable_const).union
    (measurableSet_lt measurable_const h.measurable)

def PositionField.keepRow (b : Option Side) (t : Side) (h : G) (i : RowIndex G) (p : Path G) :=
  b ≠ some t ∨ match t with
    | .x => s.bad r i.path (p.translate h)
    | .y => s.bad r (i.path.translate h) p

theorem PositionField.measurable_keepRow (b : Option Side) (t : Side) (h : G) (i : RowIndex G)
    (q : IntegratedWord m) (g : Fin (m+1) → G) :
    MeasurableSet {u | s.keepRow r b t h i (endpoint q g t u)} := by
  apply (MeasurableSet.const (b ≠ some t)).union
  cases t with
  | x => exact ((endpoint_fixedLabels q g .x).translate h).measurable (s.measurable_bad r i.path)
  | y => exact (endpoint_measurable q g .y) (s.measurable_bad r (i.path.translate h))

end Novikov.PathCalculus
