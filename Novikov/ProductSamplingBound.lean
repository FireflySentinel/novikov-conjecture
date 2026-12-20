module

public import Novikov.WordProductRow
public import Novikov.RowOscillationMeasurable

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Bost.Analytic Cut Sampling MeasureTheory MeasureTheory.VectorMeasure Set Function IntegratedWords
open scoped Classical ENNReal NNReal Matrix.Norms.Operator

variable {G A : Type*} [Group G] [Countable G] [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
    {d : Type} [Fintype d] [DecidableEq d] {l r : RawSeries} {N : ℕ} {X : Type*} [Fintype X]
    (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1) (weight : RowIndex G → ℝ)
    (p : Matrix d d (CutAlgebra α)) (s : PositionField G N) (cells : X → Set (RowIndex G)) (points : X → RowIndex G)

local notation "C" => R.connection τ
local notation "D" => Matrix d d (CutAlgebra α)
attribute [local instance] productCoeffNormed productCoeffAddCommMonoid productCoeffTopologicalSpace productCoeffENorm productCoeffComplete

def sampledWordProduct (x : WordPoint G l) (y : WordPoint G r) : Matrix (X×X) (X×X) D :=
  Matrix.of fun i j => wordProductPairRow R τ weight p x y (points i.1,points j.2) (cells j.1 ×ˢ cells i.2)

omit [Countable G] [Fintype X] in
theorem sampleTerm_eq_pairWord (x : WordPoint G l) (hx : x.active) :
    (sampleTerm x C weight p s cells points).value =
      samplePairWord C weight cells points (x.side hx .x) (x.side hx .y) (x.scalar • wordBlock p x.increments) := by
  rw [sampleTerm,dite_eq_left hx,sampledWord_value]
  ext i j
  simp only [samplePairWord,pairedTensor,Matrix.smul_apply,Matrix.of_apply,smul_smul]
  congr 1
  ring

omit [Countable G] in
theorem sampledWordProduct_eq (x : WordPoint G l) (y : WordPoint G r) (hx : x.active) (hy : y.active)
    (hC : ∀ j, MeasurableSet (cells j)) :
    sampledWordProduct R τ weight p cells points x y = pairedTensor
      (cellSample cells points ((x.side hx .x).composedWeightedRows C weight (y.side hy .x)))
      (cellSample cells points ((y.side hy .y).composedWeightedRows C weight (x.side hx .y)))
      ((x.scalar • wordBlock p x.increments)*(y.scalar • wordBlock p y.increments)) := by
  rw [sample_composedPairWord_measure C weight (x.side hx .x) (x.side hx .y) (y.side hy .x) (y.side hy .y) _ cells points hC]
  ext i j
  simp only [sampledWordProduct,Matrix.of_apply,wordProductPairRow,dite_eq_left hx,dite_eq_left hy,smul_mul_smul_comm]

theorem sampledWordProduct_error (x : WordPoint G l) (y : WordPoint G r) (hx : x.active) (hy : y.active)
    {M₁ M₂ N₁ N₂ δ₁ δ₂ : ℝ≥0}
    (hM₁ : (x.side hx .x).rowNorm C weight (fun _ => True) ≤ M₁)
    (hM₂ : (x.side hx .y).rowNorm C weight (fun _ => True) ≤ M₂)
    (hN₁ : (y.side hy .x).rowNorm C weight (fun _ => True) ≤ N₁)
    (hN₂ : (y.side hy .y).rowNorm C weight (fun _ => True) ≤ N₂)
    (hw : Measurable weight) (hC : ∀ j, MeasurableSet (cells j)) (hd : Pairwise (Disjoint on cells))
    (hcover₁ : ∀ J, (x.side hx .x).output J ∈ ⋃ j, cells j)
    (hcover₂ : ∀ J, (y.side hy .y).output J ∈ ⋃ j, cells j)
    (hosc₁ : ∀ j, ∀ z∈cells j, ((y.side hy .x).weightedRows C weight z - (y.side hy .x).weightedRows C weight (points j)).variation univ ≤ δ₁)
    (hosc₂ : ∀ j, ∀ z∈cells j, ((x.side hx .y).weightedRows C weight z - (x.side hx .y).weightedRows C weight (points j)).variation univ ≤ δ₂) :
    domNorm (sampledWordProduct R τ weight p cells points x y - (sampleTerm x C weight p s cells points).value *
      (sampleTerm y C weight p s cells points).value) ≤
      ((M₁:ℝ)*δ₁*(N₂*M₂:ℝ)+(M₁*N₁:ℝ)*((N₂:ℝ)*δ₂))*
        (‖x.scalar • wordBlock p x.increments‖ * ‖y.scalar • wordBlock p y.increments‖) := by
  let : NormedRing D := Matrix.linftyOpNormedRing
  rw [sampledWordProduct_eq R τ weight p cells points x y hx hy hC,
    sampleTerm_eq_pairWord R τ weight p s cells points x hx,sampleTerm_eq_pairWord R τ weight p s cells points y hy]
  exact SmoothedWord.samplePairWord_product_bound C weight (x.side hx .x) (x.side hx .y) (y.side hy .x) (y.side hy .y)
    hM₁ hM₂ hN₁ hN₂ hw cells points hC hd hcover₁ hcover₂ hosc₁ hosc₂ _ _

end Novikov.PathCalculus
