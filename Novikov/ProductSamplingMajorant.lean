module

public import Novikov.ProductSamplingBound

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus.SmoothedWord

open Sampling Set Function MeasureTheory MeasureTheory.VectorMeasure
open scoped Classical ENNReal NNReal Matrix.Norms.Operator

variable {G : Type*} [Group G] [Countable G] (C : ChartConnection G) (weight : RowIndex G → ℝ)

theorem composedWeightedRows_mass_le (w z : SmoothedWord G) (i : RowIndex G) :
    (w.composedWeightedRows C weight z i).variation univ ≤
      w.rowNorm C weight (fun _=>True) * z.rowNorm C weight (fun _=>True) := by
  unfold composedWeightedRows
  refine ((variation_finsetSum_le Finset.univ (fun J : w.Monomial => w.weightedRowCoefficient C weight i J • z.weightedRows C weight (w.output J))) univ).trans ?_
  rw [Measure.finsetSum_apply _ _ univ]
  calc
    _ ≤ ∑ J : w.Monomial, ‖w.weightedRowCoefficient C weight i J‖ₑ * z.rowNorm C weight (fun _=>True) := by
      refine Finset.sum_le_sum fun J _ => ?_
      rw [variation_smul,Measure.smul_apply]
      have hb : (z.weightedRows C weight (w.output J)).variation univ ≤ z.rowNorm C weight (fun _=>True) := le_iSup₂_of_le _ trivial le_rfl
      change ‖w.weightedRowCoefficient C weight i J‖ₑ * (z.weightedRows C weight (w.output J)).variation univ ≤ _
      exact mul_le_mul_right hb _
    _ = _ * z.rowNorm C weight (fun _=>True) := by rw [Finset.sum_mul]
    _ ≤ _ := by
      rw [← w.weightedRows_mass_eq C weight i]
      have hb : (w.weightedRows C weight i).variation univ ≤ w.rowNorm C weight (fun _=>True) := le_iSup₂_of_le _ trivial le_rfl
      exact mul_le_mul_left hb _

variable {ι : Type*} [Fintype ι]

theorem composedSample_enorm (w z : SmoothedWord G) (cells : ι→Set (RowIndex G)) (points : ι→RowIndex G)
    (hC : ∀ j, MeasurableSet (cells j)) (hd : Pairwise (Disjoint on cells)) :
    ‖cellSample cells points (w.composedWeightedRows C weight z)‖ₑ ≤
      w.rowNorm C weight (fun _=>True) * z.rowNorm C weight (fun _=>True) := by
  apply matrix_enorm_le
  intro i
  let μ := w.composedWeightedRows C weight z (points i)
  refine (Finset.sum_le_sum (fun j _ => enorm_measure_le_variation μ (cells j))).trans ?_
  refine (sum_measure_le_measure_univ (μ:=μ.variation) (s:=Finset.univ) (t:=cells)
    (fun j _ => (hC j).nullMeasurableSet) (fun i _ j _ h => Disjoint.aedisjoint (hd h))).trans ?_
  exact composedWeightedRows_mass_le C weight w z (points i)

end Novikov.PathCalculus.SmoothedWord

namespace Novikov.PathCalculus

open Bost Bost.Analytic Cut Sampling MeasureTheory Set Function IntegratedWords
open scoped Classical ENNReal NNReal Matrix.Norms.Operator

variable {G A : Type*} [Group G] [Countable G] [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
    {d : Type} [Fintype d] [DecidableEq d] {l r : RawSeries} {N : ℕ} {X : Type*} [Fintype X]
    (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1) (weight : RowIndex G → ℝ)
    (p : Matrix d d (CutAlgebra α)) (s : PositionField G N) (cells : X → Set (RowIndex G)) (points : X → RowIndex G)
    (a : ℝ)

local notation "C" => R.connection τ
local notation "D" => Matrix d d (CutAlgebra α)
attribute [local instance] productCoeffNormed productCoeffAddCommMonoid productCoeffTopologicalSpace productCoeffENorm productCoeffComplete

theorem sampledWordProduct_enorm (x : WordPoint G l) (y : WordPoint G r)
    (hC : ∀ j, MeasurableSet (cells j)) (hd : Pairwise (Disjoint on cells)) :
    ENNReal.ofReal (domNorm (sampledWordProduct R τ weight p cells points x y)) ≤
      (ENNReal.ofReal (Fintype.card d))^2 * absoluteTerm x C weight p s a none * absoluteTerm y C weight p s a none := by
  by_cases hx : x.active <;> by_cases hy : y.active
  · rw [sampledWordProduct_eq R τ weight p cells points x y hx hy hC]
    let w := x.side hx .x
    let z := x.side hx .y
    let v := y.side hy .x
    let u := y.side hy .y
    let B₁ := x.scalar • wordBlock p x.increments
    let B₂ := y.scalar • wordBlock p y.increments
    have h₁ := w.composedSample_enorm C weight v cells points hC hd
    have h₂ := u.composedSample_enorm C weight z cells points hC hd
    have hc (v : List G) : ‖wordBlock p v‖ₑ ≤ ENNReal.ofReal (Fintype.card d)*ENNReal.ofReal (blockNorm (wordBlock p v)) := by
      rw [← ENNReal.ofReal_mul (by positivity),← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (op_le_blockNorm _)
    have hB₁ : ‖B₁‖ₑ ≤ ‖x.1.term.multiplier x.2‖ₑ * (ENNReal.ofReal (Fintype.card d)*ENNReal.ofReal (blockNorm (wordBlock p x.increments))) := by
      change ‖x.scalar • wordBlock p x.increments‖ₑ ≤ _
      rw [enorm_smul,x.scalar_norm]
      exact mul_le_mul_right (hc _) _
    have hB₂ : ‖B₂‖ₑ ≤ ‖y.1.term.multiplier y.2‖ₑ * (ENNReal.ofReal (Fintype.card d)*ENNReal.ofReal (blockNorm (wordBlock p y.increments))) := by
      change ‖y.scalar • wordBlock p y.increments‖ₑ ≤ _
      rw [enorm_smul,y.scalar_norm]
      exact mul_le_mul_right (hc _) _
    refine (ENNReal.ofReal_le_ofReal (domNorm_pairedTensor_le _ _ _)).trans ?_
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),ofReal_norm,ofReal_norm,ofReal_norm]
    have hm : ‖B₁*B₂‖ₑ ≤ ‖B₁‖ₑ*‖B₂‖ₑ := by
      rw [← ofReal_norm,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (Matrix.linfty_opNorm_mul _ _)
    refine (mul_le_mul' (mul_le_mul' h₁ h₂) (hm.trans (mul_le_mul' hB₁ hB₂))).trans_eq ?_
    rw [absoluteTerm,dite_eq_left hx,absoluteTerm,dite_eq_left hy]
    simp only [rowProduct,reduceCtorEq,ite_false,w,z,u,v]
    ring
  all_goals
    rw [show sampledWordProduct R τ weight p cells points x y = 0 by
      ext i j
      simp [sampledWordProduct,wordProductPairRow,hx,hy]]
    simp

omit [Countable G] in
theorem sampledTerm_enorm (x : WordPoint G l) (hC : ∀ j, MeasurableSet (cells j)) (hd : Pairwise (Disjoint on cells)) :
    ENNReal.ofReal (domNorm (sampleTerm x C weight p s cells points).value) ≤
      ENNReal.ofReal (Fintype.card d)*absoluteTerm x C weight p s a none := by
  refine (ENNReal.ofReal_le_ofReal (sampleTerm x C weight p s cells points).value_bound).trans ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_right (sampleCost_bound x C weight p s a none cells points hC hd) _

theorem sampledWordProduct_error_majorant (x : WordPoint G l) (y : WordPoint G r)
    (hC : ∀ j, MeasurableSet (cells j)) (hd : Pairwise (Disjoint on cells)) :
    ENNReal.ofReal (domNorm (sampledWordProduct R τ weight p cells points x y -
      (sampleTerm x C weight p s cells points).value * (sampleTerm y C weight p s cells points).value)) ≤
      2*((ENNReal.ofReal (Fintype.card d))^2 * absoluteTerm x C weight p s a none * absoluteTerm y C weight p s a none) := by
  let : NormedRing D := Matrix.linftyOpNormedRing
  refine (ENNReal.ofReal_le_ofReal (domNorm_sub_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (domNorm_nonneg _) (domNorm_nonneg _),two_mul]
  apply add_le_add (sampledWordProduct_enorm R τ weight p s cells points a x y hC hd)
  refine (ENNReal.ofReal_le_ofReal (domNorm_mul_le _ _)).trans ?_
  rw [ENNReal.ofReal_mul (domNorm_nonneg _)]
  refine (mul_le_mul' (sampledTerm_enorm R τ weight p s cells points a x hC hd) (sampledTerm_enorm R τ weight p s cells points a y hC hd)).trans_eq ?_
  ring

end Novikov.PathCalculus
