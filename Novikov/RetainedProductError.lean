module

public import Novikov.RetainedWordSampling
public import Novikov.RetainedRowBound
public import Novikov.KernelLength

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Cut Sampling MeasureTheory Set Function IntegratedWords Filter
open scoped Classical ENNReal NNReal Matrix.Norms.Operator Topology

variable {G A : Type*} [SeminormedGroup G] [DecidableEq G] [Countable G]
    [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A} {d : Type} [Fintype d] [DecidableEq d]
    {l r : RawSeries} {N : ℕ} (P : CurvatureParameters G) (R : RegularPathConnection G)
    (p : Matrix d d (CutAlgebra α)) (s : PositionField G N) (κ ζ : ℝ) (n : ℕ)

local notation "wt" => RowIndex.weight κ ζ n (pathVariation dist)
local notation "D" => Matrix d d (CutAlgebra α)
attribute [local instance] productCoeffNormed productCoeffAddCommMonoid productCoeffTopologicalSpace productCoeffENorm productCoeffComplete

def wordRetainedMass {a : RawSeries} (x : WordPoint G a) (t : Side) : ℝ≥0∞ :=
  retainedSideMass x.1.term x.1.2.2 t P κ ζ n x.2

def wordRetainedOscillation {a : RawSeries} (x : WordPoint G a) (t : Side) (δ : ℝ) : ℝ≥0∞ :=
  retainedOscillation x.1.term x.1.2.2 t P κ ζ n δ x.2

def retainedProductError (δ : ℝ) (x : WordPoint G l) (y : WordPoint G r) : ℝ :=
  ((wordRetainedMass P κ ζ n x .x).toReal * (wordRetainedOscillation P κ ζ n y .x δ).toReal *
    ((wordRetainedMass P κ ζ n y .y).toReal*(wordRetainedMass P κ ζ n x .y).toReal) +
    ((wordRetainedMass P κ ζ n x .x).toReal*(wordRetainedMass P κ ζ n y .x).toReal) *
      ((wordRetainedMass P κ ζ n y .y).toReal*(wordRetainedOscillation P κ ζ n x .y δ).toReal)) *
        (‖x.scalar • wordBlock p x.increments‖*‖y.scalar • wordBlock p y.increments‖)

omit [Countable G] in
theorem retainedProductError_nonneg (δ : ℝ) (x : WordPoint G l) (y : WordPoint G r) :
    0≤retainedProductError P p κ ζ n δ x y := by
  unfold retainedProductError
  positivity

variable (hball : (Metric.closedBall (1:G) ((n:ℝ)^2)).Finite)

include hball in
theorem wordRetainedMass_ne_top {a : RawSeries} (x : WordPoint G a) (t : Side) :
    wordRetainedMass P κ ζ n x t ≠ ∞ :=
  retainedSideMass_ne_top x.1.term x.1.2.2 t P κ ζ n hball x.2

include hball in
theorem wordRetainedOscillation_ne_top {a : RawSeries} (x : WordPoint G a) (t : Side) (δ : ℝ) :
    wordRetainedOscillation P κ ζ n x t δ ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨wordRetainedMass_ne_top P κ ζ n hball x t,wordRetainedMass_ne_top P κ ζ n hball x t⟩)
    (retainedOscillation_le_retainedSideMass x.1.term x.1.2.2 t P κ ζ n δ x.2)

omit [Countable G] in
include hball in
theorem retainedProductError_tendsto (x : WordPoint G l) (y : WordPoint G r) :
    Tendsto (fun j : ℕ => retainedProductError P p κ ζ n (1/((j:ℝ)+1)) x y) atTop (𝓝 0) := by
  have h₁ := retainedOscillation_tendsto y.1.term y.1.2.2 .x P κ ζ n hball y.2
  have h₂ := retainedOscillation_tendsto x.1.term x.1.2.2 .y P κ ζ n hball x.2
  have h₁' : Tendsto (fun j : ℕ => (wordRetainedOscillation P κ ζ n y .x (1/((j:ℝ)+1))).toReal) atTop (𝓝 0) := by
    simpa only [ENNReal.toReal_zero,Function.comp_def,wordRetainedOscillation] using (ENNReal.continuousAt_toReal (by simp : (0:ℝ≥0∞) ≠ ∞)).tendsto.comp h₁
  have h₂' : Tendsto (fun j : ℕ => (wordRetainedOscillation P κ ζ n x .y (1/((j:ℝ)+1))).toReal) atTop (𝓝 0) := by
    simpa only [ENNReal.toReal_zero,Function.comp_def,wordRetainedOscillation] using (ENNReal.continuousAt_toReal (by simp : (0:ℝ≥0∞) ≠ ∞)).tendsto.comp h₂
  unfold retainedProductError
  simpa only [mul_zero,zero_mul,add_zero] using ((tendsto_const_nhds.mul h₁').mul tendsto_const_nhds).add
    (tendsto_const_nhds.mul (tendsto_const_nhds.mul h₂')) |>.mul tendsto_const_nhds

theorem retainedProductError_aemeasurable (hL : ∀ m, ∀ q∈l m, NormalWord q.word) (hR : ∀ m, ∀ q∈r m, NormalWord q.word)
    (hl : IsAdmissible l) (hr : IsAdmissible r) (δ : ℝ) :
    AEStronglyMeasurable (fun z : WordPoint G l×WordPoint G r => retainedProductError P p κ ζ n δ z.1 z.2)
      ((wordMeasure G l).prod (wordMeasure G r)) := by
  have hMass {a : RawSeries} (hA : ∀ m, ∀ q∈a m, NormalWord q.word) (t : Side) :
      AEStronglyMeasurable (fun x : WordPoint G a => (wordRetainedMass P κ ζ n x t).toReal) (wordMeasure G a) := by
    apply aestronglyMeasurable_wordMeasure_iff.mpr
    intro i
    exact (ENNReal.measurable_toReal.comp_aemeasurable (retainedSideMass_aemeasurable i.term i.2.2 t P κ ζ n (hA _ _ i.term_mem))).aestronglyMeasurable
  have hOsc {a : RawSeries} (hA : ∀ m, ∀ q∈a m, NormalWord q.word) (t : Side) :
      AEStronglyMeasurable (fun x : WordPoint G a => (wordRetainedOscillation P κ ζ n x t δ).toReal) (wordMeasure G a) := by
    apply aestronglyMeasurable_wordMeasure_iff.mpr
    intro i
    exact (ENNReal.measurable_toReal.comp_aemeasurable (retainedOscillation_aemeasurable i.term i.2.2 t P κ ζ n (hA _ _ i.term_mem) δ)).aestronglyMeasurable
  have hBlock {a : RawSeries} (ha : IsAdmissible a) :
      AEStronglyMeasurable (fun x : WordPoint G a => ‖x.scalar • wordBlock p x.increments‖) (wordMeasure G a) := by
    have hb : AEStronglyMeasurable (fun x : WordPoint G a=> wordBlock p x.increments) (wordMeasure G a) :=
      aestronglyMeasurable_wordMeasure_iff.mpr fun i=>aestronglyMeasurable_const (b:=wordBlock p (List.ofFn i.2.2))
    exact ((scalar_measurable ha).smul hb).norm
  have hfst : QuasiMeasurePreserving Prod.fst ((wordMeasure G l).prod (wordMeasure G r)) (wordMeasure G l) := Measure.quasiMeasurePreserving_fst
  have hsnd : QuasiMeasurePreserving Prod.snd ((wordMeasure G l).prod (wordMeasure G r)) (wordMeasure G r) := Measure.quasiMeasurePreserving_snd
  have hMx := (hMass hL .x).comp_quasiMeasurePreserving hfst
  have hMy := (hMass hL .y).comp_quasiMeasurePreserving hfst
  have hNx := (hMass hR .x).comp_quasiMeasurePreserving hsnd
  have hNy := (hMass hR .y).comp_quasiMeasurePreserving hsnd
  have hDx := (hOsc hR .x).comp_quasiMeasurePreserving hsnd
  have hDy := (hOsc hL .y).comp_quasiMeasurePreserving hfst
  have hBx := (hBlock hl).comp_quasiMeasurePreserving hfst
  have hBy := (hBlock hr).comp_quasiMeasurePreserving hsnd
  exact (((hMx.mul hDx).mul (hNy.mul hMy)).add ((hMx.mul hNx).mul (hNy.mul hDy))).mul (hBx.mul hBy)

include hball in
theorem sampledWordProduct_short_error (hP : R.connection = P.connection) (τ : Icc (0:ℝ) 1)
    {δ : ℝ} (hδ : 0<δ) [Fintype (RowSample G n hδ)]
    (x : WordPoint G l) (y : WordPoint G r) (hx : x.active) (hy : y.active)
    (hm₁ : x.1.1≤n^2) (hm₂ : y.1.1≤n^2) (hg₁ : totalLength x.1.2.2≤(n:ℝ)^2) (hg₂ : totalLength y.1.2.2≤(n:ℝ)^2) :
    domNorm (sampledWordProduct R τ wt p (RowSample.cell (G:=G) (n:=n) (hδ:=hδ)) RowSample.point x y -
      (sampleTerm x (R.connection τ) wt p s (RowSample.cell (G:=G) (n:=n) (hδ:=hδ)) RowSample.point).value *
      (sampleTerm y (R.connection τ) wt p s (RowSample.cell (G:=G) (n:=n) (hδ:=hδ)) RowSample.point).value) ≤ retainedProductError P p κ ζ n δ x y := by
  let : NormedRing D := Matrix.linftyOpNormedRing
  let M₁ := (wordRetainedMass P κ ζ n x .x).toNNReal
  let M₂ := (wordRetainedMass P κ ζ n x .y).toNNReal
  let N₁ := (wordRetainedMass P κ ζ n y .x).toNNReal
  let N₂ := (wordRetainedMass P κ ζ n y .y).toNNReal
  let D₁ := (wordRetainedOscillation P κ ζ n y .x δ).toNNReal
  let D₂ := (wordRetainedOscillation P κ ζ n x .y δ).toNNReal
  have hM {a : RawSeries} (z : WordPoint G a) (hz : z.active) (t : Side) :
      (z.side hz t).rowNorm (R.connection τ) wt (fun i=>i∈retainRows G n) ≤ (wordRetainedMass P κ ζ n z t).toNNReal := by
    rw [ENNReal.coe_toNNReal (wordRetainedMass_ne_top P κ ζ n hball z t),hP]
    exact retainedSideMass_le_row z.1.term z.1.2.2 t P κ ζ n z.2 hz τ
  have hosc {a : RawSeries} (z : WordPoint G a) (hz : z.active) (t : Side) (j : RowSample G n hδ) (v : RowIndex G) (hv : v∈RowSample.cell j) :
      ((z.side hz t).weightedRows (R.connection τ) wt v-(z.side hz t).weightedRows (R.connection τ) wt (RowSample.point j)).variation univ ≤
        (wordRetainedOscillation P κ ζ n z t δ).toNNReal := by
    rw [ENNReal.coe_toNNReal (wordRetainedOscillation_ne_top P κ ζ n hball z t δ),hP]
    exact retainedOscillation_cell z.1.term z.1.2.2 t P κ ζ n z.2 hz τ j v _ hv (RowSample.point_mem j)
  have hc₁ (J : (x.side hx .x).Monomial) : (x.side hx .x).output J∈⋃ j : RowSample G n hδ, RowSample.cell j := by
    rw [RowSample.cover]
    exact retained_terminal x.1.term x.2 x.1.2.2 hx.1 hx.2 .x hm₁ hg₁ J
  have hc₂ (J : (y.side hy .y).Monomial) : (y.side hy .y).output J∈⋃ j : RowSample G n hδ, RowSample.cell j := by
    rw [RowSample.cover]
    exact retained_terminal y.1.term y.2 y.1.2.2 hy.1 hy.2 .y hm₂ hg₂ J
  rw [sampledWordProduct_eq R τ wt p _ _ x y hx hy RowSample.cell_measurable,
    sampleTerm_eq_pairWord R τ wt p s _ _ x hx,sampleTerm_eq_pairWord R τ wt p s _ _ y hy]
  exact SmoothedWord.samplePairWord_product_bound_restricted (R.connection τ) wt (retainRows G n) (retainRows_measurable n)
    (x.side hx .x) (x.side hx .y) (y.side hy .x) (y.side hy .y)
    (M₁:=M₁) (M₂:=M₂) (N₁:=N₁) (N₂:=N₂) (D₁:=D₁) (D₂:=D₂)
    (hM x hx .x) (hM x hx .y) (hM y hy .x) (hM y hy .y) (pathWeight_measurable dist κ ζ n)
    RowSample.cell RowSample.point RowSample.cell_measurable RowSample.disjoint
    (fun j => RowSample.cell_subset j (RowSample.point_mem j)) RowSample.cell_subset hc₁ hc₂ (hosc y hy .x) (hosc x hx .y) _ _

end Novikov.PathCalculus
