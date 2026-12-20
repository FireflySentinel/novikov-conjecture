module

public import Novikov.PathNoDifferentialConvergence
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Novikov.IntegratedWords MeasureTheory Set
open scoped BigOperators

variable {G A : Type*} [Group G] [Countable G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem evaluateIntegratedWord_groupInterchange_summable_of_bound {m : ℕ} (C : ChartConnection G)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (q : IntegratedWord m) (x y : ChartTestValue G) (h : G)
    (T B : ℝ) (hB : 0≤B) (hcont : ContinuousOn q.multiplier (orthant m))
    (hsupp : ∀ u∈orthant m, T < totalTime u → q.multiplier u=0)
    (hb : ∀ u∈timeSimplex m T, ∀ g, |evaluatedScalar C q u g x y| ≤ B) :
    Summable (fun g : Fin (m+1)→G => ‖∫ u in orthant m, ((q.multiplier u:ℝ):ℂ) • evaluateTerm C α p q u g x y h‖) ∧
    evaluateIntegratedWord C α p q x y h =
      ∑' g : Fin (m+1)→G, ∫ u in orthant m, ((q.multiplier u:ℝ):ℂ) • evaluateTerm C α p q u g x y h := by
  let S := timeSimplex m T
  let μ := (volume : Measure (Times m)).restrict S
  let F := fun (g : Fin (m+1)→G) u => ((q.multiplier u:ℝ):ℂ) • evaluateTerm C α p q u g x y h
  obtain ⟨K,hK⟩ := (timeSimplex_isCompact m T).exists_bound_of_continuousOn (hcont.mono inter_subset_left)
  let K' := max K 0
  have hK' : 0 ≤ K' := le_max_right _ _
  have hF (g : Fin (m+1)→G) : Integrable (F g) μ :=
    ((Complex.continuous_ofReal.comp_continuousOn (hcont.mono inter_subset_left)).smul
      ((evaluateTerm_continuousOn C α p q g x y h).mono inter_subset_left)).integrableOn_compact (timeSimplex_isCompact m T)
  let : IsFiniteMeasure μ := ⟨by simpa [μ,Measure.restrict_apply_univ] using
      (lt_top_iff_ne_top.mpr (timeSimplex_measure_ne_top m T))⟩
  have hnorm (g : Fin (m+1)→G) : ∫ u, ‖F g u‖ ∂μ ≤ (K'*B*∏ i, ‖p (g i)‖)*μ.real univ := by
    have hle : ∀ᵐ u ∂μ, ‖F g u‖ ≤ K'*B*∏ i, ‖p (g i)‖ := by
      filter_upwards [ae_restrict_mem (measurableSet_timeSimplex m T)] with u hu
      rw [show ‖F g u‖ = |q.multiplier u| * ‖evaluateTerm C α p q u g x y h‖ by simp [F,norm_smul,Real.norm_eq_abs]]
      calc _ ≤ K'*(B*∏ i, ‖p (g i)‖) := by
             apply mul_le_mul
             · exact (by simpa [Real.norm_eq_abs] using hK u hu : |q.multiplier u| ≤ K).trans (le_max_left _ _)
             · exact (evaluateTerm_norm_le C α p q x y h u g).trans
                 (mul_le_mul_of_nonneg_right (hb u hu g) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
             · positivity
             · positivity
           _ = _ := by ring
    have hle' : ∀ᵐ u ∂μ, ‖‖F g u‖‖ ≤ K'*B*∏ i, ‖p (g i)‖ := hle.mono (fun u hu => by simpa using hu)
    have hh := norm_integral_le_of_norm_le_const hle'
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hh
    exact hh
  have hsum : Summable (fun g => ∫ u, ‖F g u‖ ∂μ) := by
    obtain ⟨hs,ht⟩ := summable_tuple_prod (fun g:G => ‖p g‖) p.summable_norm (fun _=>norm_nonneg _) (m+1)
    exact Summable.of_nonneg_of_le (fun _=>integral_nonneg (fun _=>norm_nonneg _)) hnorm ((hs.mul_left (K'*B)).mul_right (μ.real univ))
  have hI := integral_tsum_of_summable_integral_norm hF hsum
  have hS (g : Fin (m+1)→G) : (∫ u in orthant m, F g u) = ∫ u, F g u ∂μ := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (orthant_measurable m) inter_subset_left
    intro u hu
    have ht : T<totalTime u := lt_of_not_ge (fun ht=>hu.2 ⟨hu.1,ht⟩)
    simp [F,hsupp u hu.1 ht]
  have he : evaluateIntegratedWord C α p q x y h = ∫ u, (∑' g : Fin (m+1)→G, F g u) ∂μ := by
    unfold evaluateIntegratedWord
    calc
      _ = ∫ u, ((q.multiplier u:ℝ):ℂ) • (∑' g : Fin (m+1)→G, evaluateTerm C α p q u g x y h) ∂μ := by
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (orthant_measurable m) inter_subset_left
        intro u hu
        have ht : T<totalTime u := lt_of_not_ge (fun ht=>hu.2 ⟨hu.1,ht⟩)
        simp [hsupp u hu.1 ht]
      _ = _ := by
        apply setIntegral_congr_fun (measurableSet_timeSimplex m T)
        intro u hu
        change _ = ∑' g : Fin (m+1)→G, ((q.multiplier u:ℝ):ℂ) • evaluateTerm C α p q u g x y h
        rw [(evaluateTerm_summable C α p q x y h u B hB (hb u hu)).1.of_norm.tsum_const_smul]
  constructor
  · apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ hsum
    intro g
    change ‖∫ u in orthant m,F g u‖ ≤ _
    rw [hS g]
    exact norm_integral_le_integral_norm _
  · rw [he,← hI]
    apply tsum_congr
    intro g
    exact (hS g).symm

theorem evaluateIntegratedWord_groupInterchange_of_bound {m : ℕ} (C : ChartConnection G)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (q : IntegratedWord m) (x y : ChartTestValue G) (h : G)
    (T B : ℝ) (hB : 0≤B) (hcont : ContinuousOn q.multiplier (orthant m))
    (hsupp : ∀ u∈orthant m, T < totalTime u → q.multiplier u=0)
    (hb : ∀ u∈timeSimplex m T, ∀ g, |evaluatedScalar C q u g x y| ≤ B) :
    evaluateIntegratedWord C α p q x y h =
      ∑' g : Fin (m+1)→G, ∫ u in orthant m, ((q.multiplier u:ℝ):ℂ) • evaluateTerm C α p q u g x y h :=
  (evaluateIntegratedWord_groupInterchange_summable_of_bound C α p q x y h T B hB hcont hsupp hb).2

theorem evaluateIntegratedWord_groupInterchange {m : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (q : IntegratedWord m) (x y : ChartTestValue G) (h : G)
    (T : ℝ) (hT : 0≤T) (c : ℕ) (hq : SyntaxBound c q.word) (hd : noDifferentialWord q.word)
    (hcont : ContinuousOn q.multiplier (orthant m))
    (hsupp : ∀ u∈orthant m, T<totalTime u → q.multiplier u=0) :
    evaluateIntegratedWord (R.connection τ) α p q x y h =
      ∑' g : Fin (m+1)→G, ∫ u in orthant m, ((q.multiplier u:ℝ):ℂ) • evaluateTerm (R.connection τ) α p q u g x y h := by
  obtain ⟨L,hL,hb⟩ := regular_noDifferential_fixedCoefficient_bound R x y T hT c
  exact evaluateIntegratedWord_groupInterchange_of_bound (R.connection τ) α p q x y h T _
    (fixedCoefficientMajorant_nonneg _ (by linarith) _ _ _) hcont hsupp (hb τ m q hq hd)

end Novikov.PathCalculus
