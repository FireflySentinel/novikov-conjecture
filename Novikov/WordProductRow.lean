module

public import Novikov.ComposedKernelMeasurable
public import Novikov.IntegratedPairMeasure

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Bost.Analytic Cut Sampling MeasureTheory MeasureTheory.VectorMeasure Set Function Filter IntegratedWords
open scoped Matrix.Norms.Operator Novikov.Cut ENNReal VectorMeasure Classical

variable {G A : Type*} {d : Type} [Group G] [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
  [Fintype d] [DecidableEq d] {l r : RawSeries}
  (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1) (weight : RowIndex G → ℝ) (p : Matrix d d (CutAlgebra α))

local notation "D" => Matrix d d (CutAlgebra α)
local notation "C" => R.connection τ
local notation "μ" => Measure.prod (wordMeasure G l) (wordMeasure G r)
local instance productCoeffNormed : NormedAddCommGroup D := Matrix.linftyOpNormedAddCommGroup
local instance productCoeffAddCommMonoid : AddCommMonoid D := productCoeffNormed.toAddCommGroup.toAddCommMonoid
local instance productCoeffTopologicalSpace : TopologicalSpace D := productCoeffNormed.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
local instance productCoeffENorm : ESeminormedAddCommMonoid D := SeminormedAddCommGroup.toESeminormedAddCommMonoid
local instance productCoeffComplete : CompleteSpace D := inferInstanceAs (CompleteSpace (d → d → CutAlgebra α))

def wordProductPairRow (x : WordPoint G l) (y : WordPoint G r) (i : RowIndex G × RowIndex G) :
    VectorMeasure (RowIndex G×RowIndex G) D :=
  if hx : x.active then if hy : y.active then
    composedPairWordRow C weight (x.side hx .x) (x.side hx .y) (y.side hy .x) (y.side hy .y) i
      ((x.scalar*y.scalar) • (wordBlock p x.increments * wordBlock p y.increments)) else 0 else 0

theorem wordProductPairRow_rect (x : WordPoint G l) (y : WordPoint G r) (i : RowIndex G × RowIndex G)
    (E F : Set (RowIndex G)) (hE : MeasurableSet E) (hF : MeasurableSet F) :
    wordProductPairRow R τ weight p x y i (E ×ˢ F) =
      (composedSideSample x.1.term x.1.2.2 y.1.term y.1.2.2 .x R τ i.1 weight E (x.2,y.2) *
        composedSideSample y.1.term y.1.2.2 x.1.term x.1.2.2 .y R τ i.2 weight F (y.2,x.2)) •
        ((x.scalar*y.scalar) • (wordBlock p x.increments * wordBlock p y.increments)) := by
  by_cases hx : x.active <;> by_cases hy : y.active
  · rw [wordProductPairRow,dite_eq_left hx,dite_eq_left hy,composedPairWordRow_rect _ _ _ _ _ _ _ _ _ _ hE hF]
    have h : longTimes x.1.term x.2 ∧ longTimes y.1.term y.2 := ⟨hx,hy⟩
    have h' : longTimes y.1.term y.2 ∧ longTimes x.1.term x.2 := ⟨hy,hx⟩
    simp only [composedSideSample,dite_eq_left h,dite_eq_left h',WordPoint.side]
  · have h : ¬(longTimes x.1.term x.2 ∧ longTimes y.1.term y.2) := fun h => hy h.2
    simp [wordProductPairRow,hx,hy,composedSideSample,h]
  · have h : ¬(longTimes x.1.term x.2 ∧ longTimes y.1.term y.2) := fun h => hx h.1
    simp [wordProductPairRow,hx,composedSideSample,h]
  · have h : ¬(longTimes x.1.term x.2 ∧ longTimes y.1.term y.2) := fun h => hx h.1
    simp [wordProductPairRow,hx,composedSideSample,h]

variable [Countable G]

theorem wordProductPairRow_measurable (hl : IsAdmissible l) (hr : IsAdmissible r)
    (hL : ∀ m, ∀ q∈l m, NormalWord q.word) (hR : ∀ m, ∀ q∈r m, NormalWord q.word)
    (hw : Measurable weight) (hw0 : ∀ i, weight i ≠ 0) (i : RowIndex G×RowIndex G)
    (S : Set (RowIndex G×RowIndex G)) (hS : MeasurableSet S) :
    AEStronglyMeasurable (fun x : WordPoint G l×WordPoint G r => wordProductPairRow R τ weight p x.1 x.2 i S) μ := by
  apply aestronglyMeasurable_vectorKernel_of_rect μ _ _ S hS
  intro E F hE hF
  apply aestronglyMeasurable_wordMeasure_prod_iff.mpr
  intro z
  let x := z.1
  let y := z.2
  let μ₁ := volume.restrict (orthant x.1)
  let μ₂ := volume.restrict (orthant y.1)
  have h₁ := composedSideSample_aemeasurable x.term x.2.2 y.term y.2.2 .x R τ i.1 (hL _ _ x.term_mem) (hR _ _ y.term_mem)
    weight hw hw0 E hE
  have h₂ := composedSideSample_aemeasurable y.term y.2.2 x.term x.2.2 .y R τ i.2 (hR _ _ y.term_mem) (hL _ _ x.term_mem)
    weight hw hw0 F hF
  have hswap : MeasurePreserving (@Prod.swap (Times x.1) (Times y.1)) (μ₁.prod μ₂) (μ₂.prod μ₁) := Measure.measurePreserving_swap
  have h₂' := h₂.comp_quasiMeasurePreserving hswap.quasiMeasurePreserving
  have hx := (aestronglyMeasurable_wordMeasure_iff.mp (scalar_measurable hl)) x
  have hy := (aestronglyMeasurable_wordMeasure_iff.mp (scalar_measurable hr)) y
  have hc : AEStronglyMeasurable (fun u : Times x.1×Times y.1 => (WordPoint.scalar (⟨x,u.1⟩ : WordPoint G l) * WordPoint.scalar (⟨y,u.2⟩ : WordPoint G r))) (μ₁.prod μ₂) :=
    (hx.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul (hy.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  simp_rw [wordProductPairRow_rect R τ weight p _ _ i E F hE hF]
  change AEStronglyMeasurable (fun u : Times x.1×Times y.1 =>
    (composedSideSample x.term x.2.2 y.term y.2.2 .x R τ i.1 weight E u * composedSideSample y.term y.2.2 x.term x.2.2 .y R τ i.2 weight F u.swap) •
      ((WordPoint.scalar (⟨x,u.1⟩ : WordPoint G l) * WordPoint.scalar (⟨y,u.2⟩ : WordPoint G r)) •
        (wordBlock p (List.ofFn x.2.2)*wordBlock p (List.ofFn y.2.2)))) (μ₁.prod μ₂)
  exact (h₁.mul h₂').aestronglyMeasurable.smul (hc.smul aestronglyMeasurable_const)

variable {N : ℕ} (s : PositionField G N) (a : ℝ)

theorem wordProductPairRow_variation_le (x : WordPoint G l) (y : WordPoint G r) (i : RowIndex G×RowIndex G) :
    (wordProductPairRow R τ weight p x y i).variation univ ≤
      (ENNReal.ofReal (Fintype.card d))^2 * absoluteTerm x C weight p s a none * absoluteTerm y C weight p s a none := by
  by_cases hx : x.active <;> by_cases hy : y.active
  · rw [wordProductPairRow,dite_eq_left hx,dite_eq_left hy,absoluteTerm,dite_eq_left hx,absoluteTerm,dite_eq_left hy]
    refine (composedPairWordRow_variation_le _ _ _ _ _ _ _ _).trans ?_
    have h₁ : ((x.side hx .x).weightedRows C weight i.1).variation univ ≤ (x.side hx .x).rowNorm C weight (fun _ => True) :=
      le_iSup₂_of_le i.1 trivial le_rfl
    have h₂ : ((y.side hy .y).weightedRows C weight i.2).variation univ ≤ (y.side hy .y).rowNorm C weight (fun _ => True) :=
      le_iSup₂_of_le i.2 trivial le_rfl
    have hc (u : List G) : ‖wordBlock p u‖ₑ ≤ ENNReal.ofReal (Fintype.card d) * ENNReal.ofReal (blockNorm (wordBlock p u)) := by
      rw [← ENNReal.ofReal_mul (by positivity),← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (op_le_blockNorm _)
    simp only [rowProduct,reduceCtorEq,ite_false,enorm_smul,enorm_mul,x.scalar_norm,y.scalar_norm]
    calc
      _ ≤ (x.side hx .x).rowNorm C weight (fun _ => True) * (y.side hy .y).rowNorm C weight (fun _ => True) *
        (y.side hy .x).rowNorm C weight (fun _ => True) * (x.side hx .y).rowNorm C weight (fun _ => True) *
          ((‖x.1.term.multiplier x.2‖ₑ*‖y.1.term.multiplier y.2‖ₑ) *
          ((ENNReal.ofReal (Fintype.card d)*ENNReal.ofReal (blockNorm (wordBlock p x.increments)))*
            (ENNReal.ofReal (Fintype.card d)*ENNReal.ofReal (blockNorm (wordBlock p y.increments))))) := by
        gcongr
        have hm : ‖wordBlock p x.increments * wordBlock p y.increments‖ₑ ≤ ‖wordBlock p x.increments‖ₑ * ‖wordBlock p y.increments‖ₑ := by
          rw [← ofReal_norm,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (Matrix.linfty_opNorm_mul _ _)
        exact hm.trans (mul_le_mul' (hc _) (hc _))
      _ = _ := by ring
  all_goals simp [wordProductPairRow,hx,hy]

end Novikov.PathCalculus
