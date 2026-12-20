module

public import Novikov.RowNormMeasurable

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Cut MeasureTheory IntegratedWords Filter
open scoped ENNReal Matrix.Norms.Operator

variable {G A : Type*} [Group G] [Countable G] [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
  {d : Type} [Fintype d] [DecidableEq d] {N : ℕ} {l : RawSeries} (C : ChartConnection G)
  (p : Matrix d d (CutAlgebra α)) (s : PositionField G N) (r : ℝ) (dG : G→G→ℝ) (κ ζ : ℝ) (n : ℕ)

local notation "wt" => RowIndex.weight κ ζ n (pathVariation dG)

theorem absoluteCost_integrable (hl : IsAdmissible l) (hq : ∀ m,∀ q∈l m, NormalWord q.word)
    (hC : Invariant C) (hb : absoluteSum C wt p s r none l ≠ ∞) :
    Integrable (fun x : WordPoint G l => (Fintype.card d : ℝ) * (absoluteTerm x C wt p s r none).toReal) (wordMeasure G l) := by
  let a : WordPoint G l → ℝ≥0∞ := fun x => absoluteTerm x C wt p s r none
  have hm : AEMeasurable a (wordMeasure G l) := @absoluteTerm_aemeasurable G _ _ N l C dG κ ζ n s r none A _ α d _ _ p hC hl hq
  have hf : (∫⁻ x, a x ∂wordMeasure G l) ≠ ∞ := hb
  exact (integrable_toReal_of_lintegral_ne_top (μ := wordMeasure G l) (f := a) hm hf).const_mul _

theorem absoluteCost_ae_ne_top (hl : IsAdmissible l) (hq : ∀ m,∀ q∈l m, NormalWord q.word)
    (hC : Invariant C) (hb : absoluteSum C wt p s r none l ≠ ∞) :
    ∀ᵐ x : WordPoint G l ∂wordMeasure G l, absoluteTerm x C wt p s r none < ∞ := by
  let a : WordPoint G l → ℝ≥0∞ := fun x => absoluteTerm x C wt p s r none
  have hm : AEMeasurable a (wordMeasure G l) := @absoluteTerm_aemeasurable G _ _ N l C dG κ ζ n s r none A _ α d _ _ p hC hl hq
  have hf : (∫⁻ x, a x ∂wordMeasure G l) ≠ ∞ := hb
  exact ae_lt_top' (μ := wordMeasure G l) (f := a) hm hf

end Novikov.PathCalculus
