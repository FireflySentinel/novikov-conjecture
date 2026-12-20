module

public import Novikov.ZeroFaceEvaluation
public import Novikov.PathIntegralInterchange

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Novikov.IntegratedWords Novikov.Formal Novikov.Formal.Ser MeasureTheory Set
open scoped BigOperators

variable {G A : Type*} [Group G] [Countable G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem zeroFaceInterchange_summable {n : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (q : IntegratedWord (n+1)) (i : Fin (n+1)) (x y : ChartTestValue G) (h : G)
    (hd : noDifferentialWord q.word) :
    Summable (fun g : Fin (n+2)→G => ‖∫ v in orthant n, ((cutoff (totalTime v):ℝ):ℂ) • evaluateTerm (R.connection τ) α p q (i.insertNth 0 v) g x y h‖) ∧
    (∫ v in orthant n, ((cutoff (totalTime v):ℝ):ℂ) •
      (∑' g : Fin (n+2)→G, evaluateTerm (R.connection τ) α p q (i.insertNth 0 v) g x y h)) =
      ∑' g : Fin (n+2)→G, ∫ v in orthant n, ((cutoff (totalTime v):ℝ):ℂ) • evaluateTerm (R.connection τ) α p q (i.insertNth 0 v) g x y h := by
  let C := R.connection τ
  let c := wordWeight q.word+wordExceptions q.word
  have hc : SyntaxBound c q.word := by unfold SyntaxBound c; omega
  obtain ⟨L,hL,hbound⟩ := regular_noDifferential_fixedCoefficient_bound R x y 7 (by norm_num) c
  let B := fixedCoefficientMajorant L (x.n+y.n) (c+2) (n+1)
  have hB : 0≤B := fixedCoefficientMajorant_nonneg _ (by linarith) _ _ _
  let S := timeSimplex n 7
  let μ := (volume : Measure (Times n)).restrict S
  let F := fun (g : Fin (n+2)→G) v =>
    ((cutoff (totalTime v):ℝ):ℂ) • evaluateTerm C α p q (i.insertNth 0 v) g x y h
  have hb (v : Times n) (hv : v∈S) (g : Fin (n+2)→G) :
      |evaluatedScalar C q (i.insertNth 0 v) g x y| ≤ B := by
    apply hbound τ (n+1) q hc hd _ _ g
    refine ⟨faceMap_orthant i v hv.1,?_⟩
    change totalTime (i.insertNth 0 v)≤7
    rw [totalTime_insert,add_zero]
    exact hv.2
  have hφcont : Continuous (fun v : Times n=>cutoff (totalTime v)) :=
    cutoff_smooth.continuous.comp (continuous_finsetSum _ fun i _ => continuous_apply i)
  obtain ⟨K,hK⟩ := (timeSimplex_isCompact n 7).exists_bound_of_continuousOn hφcont.continuousOn
  let K' := max K 0
  have hK' : 0≤K' := le_max_right _ _
  have hF (g : Fin (n+2)→G) : Integrable (F g) μ := by
    have he := (evaluateTerm_continuousOn C α p q g x y h).comp (faceMap_smooth i).continuous.continuousOn
      (fun v hv => faceMap_orthant i v hv)
    exact ((Complex.continuous_ofReal.comp_continuousOn hφcont.continuousOn).smul he).mono inter_subset_left |>.integrableOn_compact (timeSimplex_isCompact n 7)
  let : IsFiniteMeasure μ := ⟨by simpa [μ,Measure.restrict_apply_univ] using
      (lt_top_iff_ne_top.mpr (timeSimplex_measure_ne_top n 7))⟩
  have hnorm (g : Fin (n+2)→G) : ∫ v, ‖F g v‖ ∂μ ≤ (K'*B*∏ j, ‖p (g j)‖)*μ.real univ := by
    have hle : ∀ᵐ v ∂μ, ‖F g v‖ ≤ K'*B*∏ j, ‖p (g j)‖ := by
      filter_upwards [ae_restrict_mem (measurableSet_timeSimplex n 7)] with v hv
      rw [show ‖F g v‖ = |cutoff (totalTime v)| * ‖evaluateTerm C α p q (i.insertNth 0 v) g x y h‖ by simp [F,norm_smul,Real.norm_eq_abs]]
      calc _ ≤ K'*(B*∏ j, ‖p (g j)‖) := by
             apply mul_le_mul
             · exact (by simpa [Real.norm_eq_abs] using hK v hv : |cutoff (totalTime v)| ≤ K).trans (le_max_left _ _)
             · exact (evaluateTerm_norm_le C α p q x y h _ g).trans
                 (mul_le_mul_of_nonneg_right (hb v hv g) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
             · positivity
             · positivity
           _ = _ := by ring
    have hle' : ∀ᵐ v ∂μ, ‖‖F g v‖‖ ≤ K'*B*∏ j, ‖p (g j)‖ := hle.mono (fun v hv => by simpa using hv)
    have hh := norm_integral_le_of_norm_le_const hle'
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hh
    exact hh
  have hsum : Summable (fun g => ∫ u, ‖F g u‖ ∂μ) := by
    obtain ⟨hs,ht⟩ := summable_tuple_prod (fun g:G => ‖p g‖) p.summable_norm (fun _=>norm_nonneg _) (n+2)
    exact Summable.of_nonneg_of_le (fun _=>integral_nonneg (fun _=>norm_nonneg _)) hnorm ((hs.mul_left (K'*B)).mul_right (μ.real univ))
  have hI := integral_tsum_of_summable_integral_norm hF hsum
  have hS (g : Fin (n+2)→G) : (∫ v in orthant n, F g v) = ∫ v, F g v ∂μ := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (orthant_measurable n) inter_subset_left
    intro v hv
    have ht : 7<totalTime v := lt_of_not_ge (fun ht=>hv.2 ⟨hv.1,ht⟩)
    simp [F,cutoff_zero ht.le]
  constructor
  · apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ hsum
    intro g
    change ‖∫ v in orthant n,F g v‖ ≤ _
    rw [hS g]
    exact norm_integral_le_integral_norm _
  calc
    _ = ∫ v, ((cutoff (totalTime v):ℝ):ℂ) •
        (∑' g : Fin (n+2)→G, evaluateTerm C α p q (i.insertNth 0 v) g x y h) ∂μ := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (orthant_measurable n) inter_subset_left
      intro v hv
      have ht : 7<totalTime v := lt_of_not_ge (fun ht=>hv.2 ⟨hv.1,ht⟩)
      simp [cutoff_zero ht.le]
    _ = ∫ v, (∑' g : Fin (n+2)→G, F g v) ∂μ := by
      apply setIntegral_congr_fun (measurableSet_timeSimplex n 7)
      intro v hv
      change _ = ∑' g : Fin (n+2)→G, ((cutoff (totalTime v):ℝ):ℂ) • evaluateTerm C α p q (i.insertNth 0 v) g x y h
      rw [(evaluateTerm_summable C α p q x y h (i.insertNth 0 v) B hB (hb v hv)).1.of_norm.tsum_const_smul]
    _ = _ := by
      rw [← hI]
      apply tsum_congr
      intro g
      exact (hS g).symm

theorem zeroFaceInterchange {n : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (q : IntegratedWord (n+1)) (i : Fin (n+1)) (x y : ChartTestValue G) (h : G)
    (hd : noDifferentialWord q.word) :
    (∫ v in orthant n, ((cutoff (totalTime v):ℝ):ℂ) •
      (∑' g : Fin (n+2)→G, evaluateTerm (R.connection τ) α p q (i.insertNth 0 v) g x y h)) =
      ∑' g : Fin (n+2)→G, ∫ v in orthant n, ((cutoff (totalTime v):ℝ):ℂ) • evaluateTerm (R.connection τ) α p q (i.insertNth 0 v) g x y h :=
  (zeroFaceInterchange_summable R τ α p q i x y h hd).2

end Novikov.PathCalculus
