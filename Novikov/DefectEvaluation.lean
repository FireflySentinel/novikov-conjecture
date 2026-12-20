module

public import Novikov.Substitution
public import Novikov.PathWordEvaluation

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Novikov.IntegratedWords Novikov.Formal Novikov.Formal.Ser MeasureTheory

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

local instance instNormedAlgebraRealDefectEvaluation : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

def wordKernel (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (x y : ChartTestValue G) (h : G) (m : ℕ) (u : Times m) (w : OperatorWord) : A :=
  if hlen : wordIntervals w = m then ∑' g : Fin (m+1) → G, evaluateTerm C α p ⟨w, hlen, fun _ => 0⟩ u g x y h else 0

omit [CompleteSpace A] in
theorem wordKernel_eq (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (x y : ChartTestValue G) (h : G) (m : ℕ) (q : IntegratedWord m) (u : Times m) :
    wordKernel C α p x y h m u q.word = ∑' g : Fin (m+1) → G, evaluateTerm C α p q u g x y h := by
  unfold wordKernel
  rw [dite_eq_left q.length_eq]
  congr 1

omit [CompleteSpace A] in
theorem evaluateIntegratedWord_eq (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (x y : ChartTestValue G) (h : G) (m : ℕ) (q : IntegratedWord m) :
    evaluateIntegratedWord C α p q x y h = ∫ u in orthant m, q.multiplier u • wordKernel C α p x y h m u q.word := by
  unfold evaluateIntegratedWord
  simp_rw [wordKernel_eq]
  congr 1

omit [CompleteSpace A] in
theorem evaluateSeries_eq (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (x y : ChartTestValue G) (h : G) (s : RawSeries) :
    evaluateSeries C α p s x y h = evalAllLayers s (wordKernel C α p x y h) := by
  unfold evaluateSeries evalAllLayers evalLayer
  congr 1; funext m
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  exact evaluateIntegratedWord_eq C α p x y h m q

def SeriesIntegrable (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (x y : ChartTestValue G) (h : G) (s : RawSeries) : Prop :=
  ∀ m q, q ∈ s m → IntegrableOn (fun u => q.multiplier u • wordKernel C α p x y h m u q.word) (orthant m)

def SeriesSummable (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (x y : ChartTestValue G) (h : G) (s : RawSeries) : Prop :=
  Summable fun m => ((s m).map fun q => evaluateIntegratedWord C α p q x y h).sum

omit [CompleteSpace A] in
theorem evaluateSeries_coeff_eq (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (x y : ChartTestValue G) (h : G) (a b : RawSeries)
    (he : ∀ m u, u ∈ orthant m → coeffEval (a m) u = coeffEval (b m) u)
    (ha : SeriesIntegrable C α p x y h a) (hb : SeriesIntegrable C α p x y h b) :
    evaluateSeries C α p a x y h = evaluateSeries C α p b x y h := by
  rw [evaluateSeries_eq,evaluateSeries_eq]
  exact evalAllLayers_coeff_eq a b (wordKernel C α p x y h) he ha hb

omit [CompleteSpace A] in
theorem evaluateSeries_coeff_sub_eq (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (x y : ChartTestValue G) (h : G) (a b c : RawSeries)
    (he : ∀ m u, u ∈ orthant m → coeffEval (a m) u - coeffEval (b m) u = coeffEval (c m) u)
    (ha : SeriesIntegrable C α p x y h a) (hb : SeriesIntegrable C α p x y h b) (hc : SeriesIntegrable C α p x y h c)
    (hsA : SeriesSummable C α p x y h a) (hsB : SeriesSummable C α p x y h b) :
    evaluateSeries C α p a x y h - evaluateSeries C α p b x y h = evaluateSeries C α p c x y h := by
  simp_rw [evaluateSeries_eq]
  apply evalAllLayers_coeff_sub_eq a b c (wordKernel C α p x y h) he ha hb hc
  · simpa only [SeriesSummable,evalLayer,evaluateIntegratedWord_eq] using hsA
  · simpa only [SeriesSummable,evalLayer,evaluateIntegratedWord_eq] using hsB

omit [CompleteSpace A] in
theorem evaluateSeries_productError (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (x y : ChartTestValue G) (h : G) (a b : Ser) (ha : SeriesBound a 2) (hb : SeriesBound b 2) (hab : SeriesBound (a*b) 2)
    (hi₁ : SeriesIntegrable C α p x y h (mulRaw (Achi a ha) (Achi b hb)))
    (hi₂ : SeriesIntegrable C α p x y h (productErrors (Achi a ha) (Achi b hb)))
    (hi₃ : SeriesIntegrable C α p x y h (Achi (a*b) hab))
    (hs₁ : SeriesSummable C α p x y h (mulRaw (Achi a ha) (Achi b hb)))
    (hs₂ : SeriesSummable C α p x y h (productErrors (Achi a ha) (Achi b hb))) :
    evaluateSeries C α p (mulRaw (Achi a ha) (Achi b hb)) x y h - evaluateSeries C α p (productErrors (Achi a ha) (Achi b hb)) x y h =
    evaluateSeries C α p (Achi (a*b) hab) x y h := by
  exact evaluateSeries_coeff_sub_eq C α p x y h _ _ _ (fun m u _ => coeffEval_Achi_product a b ha hb hab m u) hi₁ hi₂ hi₃ hs₁ hs₂

omit [CompleteSpace A] in
theorem evaluateSeries_cutoffSplit (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (x y : ChartTestValue G) (h : G) (s : RawSeries)
    (hi₁ : SeriesIntegrable C α p x y h s)
    (hi₂ : SeriesIntegrable C α p x y h (sumRaw (splitSeries s .x) (splitSeries s .y))) :
    evaluateSeries C α p s x y h = evaluateSeries C α p (sumRaw (splitSeries s .x) (splitSeries s .y)) x y h := by
  apply evaluateSeries_coeff_eq C α p x y h _ _ _ hi₁ hi₂
  intro m u hu
  rw [sumRaw,coeffEval_append]
  exact coeffEval_split (s m) u


theorem parity_D (C : ChartConnection G) (f : ChartFamily G) (hf : chartSmooth f) :
    parityOperator (C.D f) = fun n labels v => -(C.D (parityOperator f) n labels v) := by
  funext n labels v
  simp only [parityOperator_def]
  unfold ChartConnection.D covariant
  rw [map_add,Gr.bar_d _ ((hf n labels).of_le (by simp)),map_mul]
  simp [ChartConnection.form,Gr.bar_oneForm,neg_mul,add_comm]

theorem totalDifferential_square_at (C : ChartConnection G) (x y : ChartTestValue G)
    :
    x.evaluate (C.D (C.D x.form.charts))*y.evaluate y.form.charts +
      x.evaluate (parityOperator (parityOperator x.form.charts))*y.evaluate (C.D (C.D y.form.charts)) +
      x.evaluate (C.D (parityOperator x.form.charts))*y.evaluate (C.D y.form.charts) +
      x.evaluate (parityOperator (C.D x.form.charts))*y.evaluate (C.D y.form.charts) =
      x.evaluate (C.O x.form.charts)*y.evaluate y.form.charts + x.evaluate x.form.charts*y.evaluate (C.O y.form.charts) := by
  rw [C.D_square _ x.form.smooth,C.D_square _ y.form.smooth,parityOperator_square,parity_D C _ x.form.smooth]
  have he : x.evaluate (fun n labels v => -(C.D (parityOperator x.form.charts) n labels v)) =
      -(x.evaluate (C.D (parityOperator x.form.charts))) := by simp [ChartTestValue.evaluate,Gr.neg_apply]
  rw [he]; ring

end Novikov.PathCalculus
