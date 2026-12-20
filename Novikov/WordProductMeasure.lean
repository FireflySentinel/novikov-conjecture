module

public import Novikov.WordProductRow

@[expose] public section

noncomputable section


namespace Novikov.PathCalculus

open Bost Bost.Analytic Cut Sampling MeasureTheory MeasureTheory.VectorMeasure Set Function Filter IntegratedWords
open scoped Matrix.Norms.Operator Novikov.Cut ENNReal VectorMeasure Classical

variable {G A : Type*} {d : Type} [Group G] [Countable G] [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
  [Fintype d] [DecidableEq d] {l r : RawSeries} {N : ℕ}
  (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1) (p : Matrix d d (CutAlgebra α))
  (s : PositionField G N) (a : ℝ) (dG : G→G→ℝ) (κ ζ : ℝ) (k : ℕ)

local notation "D" => Matrix d d (CutAlgebra α)
local notation "C" => R.connection τ
local notation "μ" => Measure.prod (wordMeasure G l) (wordMeasure G r)
local notation "wt" => RowIndex.weight κ ζ k (pathVariation dG)
attribute [local instance] productCoeffNormed productCoeffAddCommMonoid productCoeffTopologicalSpace productCoeffENorm productCoeffComplete


def wordProductCost (z : WordPoint G l × WordPoint G r) : ℝ :=
  ((Fintype.card d:ℝ) * (absoluteTerm z.1 C wt p s a none).toReal) *
    ((Fintype.card d:ℝ) * (absoluteTerm z.2 C wt p s a none).toReal)

local notation "cost" => wordProductCost (l:=l) (r:=r) R τ p s a dG κ ζ k

variable (hl : IsAdmissible l) (hr : IsAdmissible r)
    (hL : ∀ m,∀ q∈l m, NormalWord q.word) (hR : ∀ m,∀ q∈r m, NormalWord q.word)
    (hbL : absoluteSum (R.connection τ) (RowIndex.weight κ ζ k (pathVariation dG)) p s a none l ≠ ∞)
    (hbR : absoluteSum (R.connection τ) (RowIndex.weight κ ζ k (pathVariation dG)) p s a none r ≠ ∞)

include hl hr hL hR hbL hbR

theorem wordProductPairRow_cost_integrable : Integrable cost μ := by
  have hC : Invariant C := R.invariant τ
  have h₁ := @absoluteCost_integrable G A _ _ _ α d _ _ N l C p s a dG κ ζ k hl hL hC hbL
  have h₂ := @absoluteCost_integrable G A _ _ _ α d _ _ N r C p s a dG κ ζ k hr hR hC hbR
  exact h₁.mul_prod h₂

theorem wordProductPairRow_cost_bound (i : RowIndex G×RowIndex G) :
    ∀ᵐ x ∂μ, 0≤cost x ∧ (wordProductPairRow R τ wt p x.1 x.2 i).variation univ ≤ ENNReal.ofReal (cost x) := by
  have hC : Invariant C := R.invariant τ
  have hL' := @absoluteCost_ae_ne_top G A _ _ _ α d _ _ N l C p s a dG κ ζ k hl hL hC hbL
  have hR' := @absoluteCost_ae_ne_top G A _ _ _ α d _ _ N r C p s a dG κ ζ k hr hR hC hbR
  have hfst : QuasiMeasurePreserving Prod.fst μ (wordMeasure G l) := Measure.quasiMeasurePreserving_fst
  have hsnd : QuasiMeasurePreserving Prod.snd μ (wordMeasure G r) := Measure.quasiMeasurePreserving_snd
  filter_upwards [hfst.ae hL',hsnd.ae hR'] with z h₁ h₂
  refine ⟨by unfold wordProductCost; positivity,(wordProductPairRow_variation_le R τ wt p s a z.1 z.2 i).trans_eq ?_⟩
  unfold wordProductCost
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal h₁.ne, ENNReal.ofReal_toReal h₂.ne]
  ring

def integratedWordProductPairRow (hw : ∀ i, 1≤wt i) (i : RowIndex G×RowIndex G) : VectorMeasure (RowIndex G×RowIndex G) D :=
  integralRow μ (fun z => wordProductPairRow R τ wt p z.1 z.2 i)
    (wordProductPairRow_measurable R τ wt p hl hr hL hR (pathWeight_measurable dG κ ζ k) (fun j => (zero_lt_one.trans_le (hw j)).ne') i) cost
    (wordProductPairRow_cost_integrable R τ p s a dG κ ζ k hl hr hL hR hbL hbR)
    (wordProductPairRow_cost_bound R τ p s a dG κ ζ k hl hr hL hR hbL hbR i)

theorem integratedWordProductPairRow_finite (hw : ∀ i, 1≤wt i) (i : RowIndex G×RowIndex G) :
    IsFiniteMeasure (integratedWordProductPairRow R τ p s a dG κ ζ k hl hr hL hR hbL hbR hw i).variation :=
  ⟨(integralRow_variation _ _ _ _ _ _).trans_lt ENNReal.ofReal_lt_top⟩

omit hl hr hL hR hbL hbR in
theorem wordProductPairRow_removeWeight (hw : ∀ j, 0<wt j) (x : WordPoint G l) (y : WordPoint G r) (i : RowIndex G×RowIndex G) :
    differentialMeasure (wordProductPairRow R τ wt p x y i) (inversePairWeight wt i) = wordProductPairRow R τ (fun _=>1) p x y i := by
  by_cases hx : x.active <;> by_cases hy : y.active
  · simp only [wordProductPairRow,dite_eq_left hx,dite_eq_left hy]
    exact composedPairWordRow_removeWeight C wt hw _ _ _ _ i _
  all_goals simp [wordProductPairRow,hx,hy,differentialMeasure]

theorem integratedWordProductPairRow_inverse_test (hw : ∀ i, 1≤wt i) (i : RowIndex G×RowIndex G)
    (f : RowIndex G×RowIndex G → ℝ) (hf : Measurable f) (B : ℝ) (hB : 0≤B) (hfB : ∀ j, ‖f j‖≤B) :
    (∫ᵛ j, f j ∂•(differentialMeasure (integratedWordProductPairRow R τ p s a dG κ ζ k hl hr hL hR hbL hbR hw i) (inversePairWeight wt i))) =
      ∫ z : WordPoint G l×WordPoint G r, (∫ᵛ j, f j ∂•(wordProductPairRow R τ (fun _=>1) p z.1 z.2 i)) ∂μ := by
  let η := inversePairWeight wt i
  let B' := wt i.1 * wt i.2
  have hη : Measurable η := inversePairWeight_measurable wt (pathWeight_measurable dG κ ζ k) i
  have hB' : 0≤B' := mul_nonneg (by linarith [hw i.1]) (by linarith [hw i.2])
  have hηB : ∀ j, ‖η j‖≤B' := inversePairWeight_bound wt hw i
  unfold integratedWordProductPairRow
  rw [integralRow_density _ _ _ _ _ _ η hη B' hB' hηB,integralRow_integral_bounded _ _ _ _ _ _ f hf B hB hfB]
  apply MeasureTheory.integral_congr_ae
  exact ae_of_all _ fun z => by
    dsimp only [η]
    rw [wordProductPairRow_removeWeight R τ p dG κ ζ k (fun j => zero_lt_one.trans_le (hw j)) z.1 z.2 i]

omit hl hr hL hR hbL hbR in
def wordProductTestValue (x : WordPoint G l) (y : WordPoint G r) (i : RowIndex G×RowIndex G) (F H : TestForm G) : D :=
  if hx : x.active then if hy : y.active then
    (i.1.eval ((x.side hx .x).operator C ((y.side hy .x).operator C F.charts)) *
      i.2.eval ((y.side hy .y).operator C ((x.side hx .y).operator C H.charts))) •
        ((x.scalar*y.scalar) • (wordBlock p x.increments * wordBlock p y.increments)) else 0 else 0

omit hl hr hL hR hbL hbR in
theorem wordProductPairRow_testValue (x : WordPoint G l) (y : WordPoint G r) (hxreg : RegularTimes x.2) (hyreg : RegularTimes y.2)
    (i : RowIndex G×RowIndex G) (F H : TestForm G) :
    (∫ᵛ j, j.1.eval F.charts*j.2.eval H.charts ∂•(wordProductPairRow R τ (fun _=>1) p x y i)) =
      wordProductTestValue R τ p x y i F H := by
  by_cases hx : x.active <;> by_cases hy : y.active
  · simp only [wordProductPairRow,wordProductTestValue,dite_eq_left hx,dite_eq_left hy]
    exact composedPairWordRow_test (x.side hx .x) (x.side hx .y) (y.side hy .x) (y.side hy .y) i _ R τ F H
      (kernelSide_valid x.1.2.2 hx.1 hx.2 hxreg .x) (kernelSide_valid x.1.2.2 hx.1 hx.2 hxreg .y)
      (kernelSide_valid y.1.2.2 hy.1 hy.2 hyreg .x) (kernelSide_valid y.1.2.2 hy.1 hy.2 hyreg .y)
  all_goals simp [wordProductPairRow,wordProductTestValue,hx,hy]

theorem integratedWordProductPairRow_testValue (hw : ∀ j, 1≤wt j) (i : RowIndex G×RowIndex G) (F H : TestForm G)
    (hf : Measurable (fun j : RowIndex G×RowIndex G => j.1.eval F.charts*j.2.eval H.charts)) (B : ℝ) (hB : 0≤B)
    (hfB : ∀ j : RowIndex G×RowIndex G, ‖j.1.eval F.charts*j.2.eval H.charts‖≤B) :
    (∫ᵛ j, j.1.eval F.charts*j.2.eval H.charts ∂•(differentialMeasure
      (integratedWordProductPairRow R τ p s a dG κ ζ k hl hr hL hR hbL hbR hw i) (inversePairWeight wt i))) =
      ∫ z : WordPoint G l×WordPoint G r, wordProductTestValue R τ p z.1 z.2 i F H ∂μ := by
  rw [integratedWordProductPairRow_inverse_test R τ p s a dG κ ζ k hl hr hL hR hbL hbR hw i _ hf B hB hfB]
  apply MeasureTheory.integral_congr_ae
  have hxreg : ∀ᵐ x : WordPoint G l ∂wordMeasure G l, RegularTimes x.2 := ae_wordMeasure_iff.mpr fun k => regularTimes_ae k.1
  have hyreg : ∀ᵐ x : WordPoint G r ∂wordMeasure G r, RegularTimes x.2 := ae_wordMeasure_iff.mpr fun k => regularTimes_ae k.1
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hxreg,Measure.quasiMeasurePreserving_snd.ae hyreg] with z hx hy
  exact wordProductPairRow_testValue R τ p z.1 z.2 hx hy i F H

end Novikov.PathCalculus
