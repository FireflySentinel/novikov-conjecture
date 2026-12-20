module

public import Novikov.PathWordEvaluation
public import Novikov.PathSimplex
public import Novikov.PathContinuity

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open MeasureTheory IntegratedWords Set
open scoped BigOperators ENNReal

variable {G : Type*} [Group G] {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

def evaluatedScalar {m : ℕ} (C : ChartConnection G) (q : IntegratedWord m) (u : Times m)
    (g : Fin (m+1) → G) (x y : ChartTestValue G) : ℝ :=
  let w := expandWord (timeAssignment q.word u) g
  x.evaluate (evaluateFirst C w x.form.charts) * y.evaluate (evaluateSecond C w y.form.charts)

omit [CompleteSpace A] in
theorem evaluateTerm_norm_le {m : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (q : IntegratedWord m) (x y : ChartTestValue G) (h : G)
    (u : Times m) (g : Fin (m+1) → G) :
    ‖evaluateTerm C α p q u g x y h‖ ≤ |evaluatedScalar C q u g x y| * ∏ i, ‖p (g i)‖ := by
  change ‖((evaluatedScalar C q u g x y:ℝ):ℂ) • coefficientAt α p (List.ofFn g) h‖ ≤ _
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (coefficientAt_bound α p g h) (abs_nonneg _)

theorem evaluateTerm_summable {m : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (q : IntegratedWord m) (x y : ChartTestValue G) (h : G)
    (u : Times m) (B : ℝ) (_hB : 0≤B) (hb : ∀ g, |evaluatedScalar C q u g x y| ≤ B) :
    Summable (fun g => ‖evaluateTerm C α p q u g x y h‖) ∧
      (∑' g, ‖evaluateTerm C α p q u g x y h‖) ≤ B * ‖p‖ ^ (m+1) := by
  obtain ⟨hs,ht⟩ := summable_tuple_prod (fun g => ‖p g‖) p.summable_norm (fun g => norm_nonneg _) (m+1)
  have hle (g : Fin (m+1) → G) : ‖evaluateTerm C α p q u g x y h‖ ≤ B * ∏ i, ‖p (g i)‖ :=
    (evaluateTerm_norm_le C α p q x y h u g).trans
      (mul_le_mul_of_nonneg_right (hb g) (Finset.prod_nonneg fun i _ => norm_nonneg _))
  have hm := hs.mul_left B
  have hs' := Summable.of_nonneg_of_le (fun g => norm_nonneg _) hle hm
  exact ⟨hs', (hs'.tsum_le_tsum hle hm).trans_eq (by rw [tsum_mul_left,ht,Bost.CrossedProduct.norm_eq_tsum])⟩

theorem evaluateIntegratedWord_norm_le {m : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (q : IntegratedWord m) (x y : ChartTestValue G) (h : G)
    (T B K : ℝ) (hT : 0≤T) (hB : 0≤B) (hK : 0≤K)
    (hsupp : ∀ u ∈ orthant m, T < totalTime u → q.multiplier u = 0)
    (hmult : ∀ u ∈ orthant m, |q.multiplier u| ≤ K)
    (hb : ∀ u ∈ timeSimplex m T, ∀ g, |evaluatedScalar C q u g x y| ≤ B) :
    ‖evaluateIntegratedWord C α p q x y h‖ ≤ K * B * ‖p‖^(m+1) * T^m / m.factorial := by
  let f := fun u : Times m => ((q.multiplier u : ℝ):ℂ) • (∑' g : Fin (m+1) → G, evaluateTerm C α p q u g x y h)
  have he : evaluateIntegratedWord C α p q x y h = ∫ u in timeSimplex m T, f u := by
    unfold evaluateIntegratedWord
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (orthant_measurable _) inter_subset_left
    intro u hu
    rw [hsupp u hu.1 (lt_of_not_ge (fun ht => hu.2 ⟨hu.1,ht⟩)),Complex.ofReal_zero,zero_smul]
  rw [he]
  let μ := (volume : Measure (Times m)).restrict (timeSimplex m T)
  let : IsFiniteMeasure μ := ⟨by simpa [μ,Measure.restrict_apply_univ] using (lt_top_iff_ne_top.mpr (timeSimplex_measure_ne_top m T))⟩
  have hbound : ∀ᵐ u ∂μ, ‖f u‖ ≤ K * B * ‖p‖^(m+1) := by
    filter_upwards [ae_restrict_mem (measurableSet_timeSimplex m T)] with u hu
    obtain ⟨hs,hg⟩ := evaluateTerm_summable C α p q x y h u B hB (hb u hu)
    unfold f
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
    apply mul_le_mul (hmult u hu.1) ((norm_tsum_le_tsum_norm hs).trans hg) (norm_nonneg _) hK
  calc
    _ ≤ (K*B*‖p‖^(m+1)) * μ.real univ := norm_integral_le_of_norm_le_const hbound
    _ = _ := by simp [μ,Measure.real,timeSimplex_volume m T hT,mul_div_assoc]

def fixedCoefficientMajorant (C : ℝ) (d c m : ℕ) : ℝ :=
    C^(d+m+1) * (1+(d:ℝ)+m)^c * (1+(m:ℝ))^((3/4:ℝ)*m)

theorem fixedCoefficientMajorant_nonneg (C : ℝ) (hC : 0≤C) (d c m : ℕ) :
    0≤fixedCoefficientMajorant C d c m := by unfold fixedCoefficientMajorant; positivity

theorem evaluateSeries_summable_of_supported_coefficient_bound
    (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (s : AdmissibleSeries) (x y : ChartTestValue G) (h : G)
    (hb : ∀ T, 0≤T → ∃ L : ℝ, 0≤L ∧ ∃ c : ℕ, ∀ m q, q∈s.1 m → ∀ u∈timeSimplex m T, ∀ g,
      |evaluatedScalar C q u g x y| ≤ fixedCoefficientMajorant L (x.n+y.n) c m) :
    Summable (fun m => ((s.1 m).map fun q => ‖evaluateIntegratedWord C α p q x y h‖).sum) := by
  obtain ⟨T,e,K,hT,hK,hcount,hword⟩ := s.2
  obtain ⟨L,hL,c,hb⟩ := hb T hT
  have hK0 : 0≤K 0 := hK 0
  let d := x.n+y.n
  let R := max 1 L * max 1 (K 0) ^ 2 * max 1 ‖p‖
  have hR : 0≤R := by unfold R; positivity
  have hmaj : Summable (fun m : ℕ => fixedCoefficientMajorant R d c m * T^m / m.factorial) :=
    summable_fixedn_majorant R T hR hT d c
  refine Summable.of_nonneg_of_le (fun m => List.sum_nonneg fun x hx => by obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx; positivity) (fun m => ?_) hmaj
  have hsingle (q : IntegratedWord m) (hq : q ∈ s.1 m) : ‖evaluateIntegratedWord C α p q x y h‖ ≤
      (K 0)^(m+1) * fixedCoefficientMajorant L d c m * ‖p‖^(m+1) * T^m / m.factorial := by
    obtain ⟨_,_,hsupp,hmult⟩ := hword m q hq
    exact evaluateIntegratedWord_norm_le C α p q x y h T _ _ hT (fixedCoefficientMajorant_nonneg L hL d c m)
      (pow_nonneg (hK 0) _) hsupp (fun u hu => by simpa [coordDerivs] using hmult [] u hu) (fun u hu => hb m q hq u hu)
  have hsum (l : List (IntegratedWord m)) (hl : ∀ q ∈ l, q ∈ s.1 m) :
      (l.map fun q => ‖evaluateIntegratedWord C α p q x y h‖).sum ≤
      (l.length:ℝ) * ((K 0)^(m+1) * fixedCoefficientMajorant L d c m * ‖p‖^(m+1) * T^m / m.factorial) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      rw [add_comm (l.length:ℝ) 1,add_mul,one_mul]
      exact add_le_add (hsingle a (hl a (by simp))) (ih fun q hq => hl q (by simp [hq]))
  calc
    _ ≤ ((s.1 m).length:ℝ) * ((K 0)^(m+1) * fixedCoefficientMajorant L d c m * ‖p‖^(m+1) * T^m / m.factorial)  := hsum _ (fun q hq => hq)
    _ ≤ (K 0)^(m+1) * ((K 0)^(m+1) * fixedCoefficientMajorant L d c m * ‖p‖^(m+1) * T^m / m.factorial) := by
      exact mul_le_mul_of_nonneg_right (hcount m 0) (by have := fixedCoefficientMajorant_nonneg L hL d c m; positivity)
    _ ≤ fixedCoefficientMajorant R d c m * T^m / m.factorial := by
      have hh (b : ℝ) (hb : 0≤b) : b^(m+1) ≤ (max 1 b)^(d+m+1) :=
        (pow_le_pow_left₀ hb (le_max_right _ _) _).trans (pow_le_pow_right₀ (le_max_left _ _) (by omega))
      have hL' : L^(d+m+1) ≤ (max 1 L)^(d+m+1) := pow_le_pow_left₀ hL (le_max_right _ _) _
      have hK' := hh (K 0) (hK 0)
      have hp' := hh ‖p‖ (norm_nonneg p)
      unfold fixedCoefficientMajorant R
      rw [mul_pow,mul_pow,← pow_mul]
      calc
        _ ≤ (max 1 (K 0))^(d+m+1) * ((max 1 (K 0))^(d+m+1) *
            ((max 1 L)^(d+m+1)* (1+(d:ℝ)+m)^c * (1+(m:ℝ))^((3/4:ℝ)*m)) *
            (max 1 ‖p‖)^(d+m+1) * T^m / m.factorial) := by
          gcongr
        _ = _ := by rw [mul_comm 2 (d+m+1),pow_mul,pow_two]; ring

theorem evaluateSeries_summable_of_coefficient_bound
    (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (s : AdmissibleSeries) (x y : ChartTestValue G) (h : G)
    (L : ℝ) (hL : 0≤L) (c : ℕ)
    (hb : ∀ m q, q ∈ s.1 m → ∀ u ∈ orthant m, ∀ g,
      |evaluatedScalar C q u g x y| ≤ fixedCoefficientMajorant L (x.n+y.n) c m) :
    Summable (fun m => ((s.1 m).map fun q => ‖evaluateIntegratedWord C α p q x y h‖).sum) := by
  exact evaluateSeries_summable_of_supported_coefficient_bound C α p s x y h (fun T hT => ⟨L,hL,c,fun m q hq u hu g => hb m q hq u hu.1 g⟩)

theorem timeSimplex_isCompact (m : ℕ) (T : ℝ) : IsCompact (timeSimplex m T) := by
  have horth : IsClosed (orthant m) := by
    have e : orthant m = ⋂ i : Fin m, {u : Times m | 0 ≤ u i} := by ext u; simp [orthant]
    rw [e]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have hclosed : IsClosed (timeSimplex m T) :=
    horth.inter (isClosed_le (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const)
  exact (isCompact_univ_pi fun _ : Fin m => isCompact_Icc).of_isClosed_subset hclosed (timeSimplex_subset_cube m T)

theorem evaluateGroupSum_continuousOn {m : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (q : IntegratedWord m) (x y : ChartTestValue G) (h : G)
    (T B : ℝ) (_hB : 0≤B) (hb : ∀ u ∈ timeSimplex m T, ∀ g, |evaluatedScalar C q u g x y| ≤ B) :
    ContinuousOn (fun u => ∑' g : Fin (m+1) → G, evaluateTerm C α p q u g x y h) (timeSimplex m T) := by
  apply continuousOn_tsum (u := fun g : Fin (m+1) → G => B * ∏ i, ‖p (g i)‖)
  · intro g
    exact (evaluateTerm_continuousOn C α p q g x y h).mono inter_subset_left
  · exact (summable_tuple_prod (fun g => ‖p g‖) p.summable_norm (fun _ => norm_nonneg _) (m+1)).1.mul_left B
  · intro g u hu
    exact (evaluateTerm_norm_le C α p q x y h u g).trans
      (mul_le_mul_of_nonneg_right (hb u hu g) (Finset.prod_nonneg fun i _ => norm_nonneg _))

theorem evaluateIntegratedWord_integrable {m : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (q : IntegratedWord m) (x y : ChartTestValue G) (h : G)
    (T B : ℝ) (_hB : 0≤B) (hb : ∀ u ∈ timeSimplex m T, ∀ g, |evaluatedScalar C q u g x y| ≤ B)
    (hcont : ContinuousOn q.multiplier (orthant m))
    (hsupp : ∀ u ∈ orthant m, T < totalTime u → q.multiplier u = 0) :
    IntegrableOn (fun u => ((q.multiplier u : ℝ):ℂ) • (∑' g : Fin (m+1) → G, evaluateTerm C α p q u g x y h)) (orthant m) := by
  let f := fun u : Times m => ((q.multiplier u : ℝ):ℂ) • (∑' g : Fin (m+1) → G, evaluateTerm C α p q u g x y h)
  have hc : ContinuousOn f (timeSimplex m T) :=
    (Complex.continuous_ofReal.comp_continuousOn (hcont.mono inter_subset_left)).smul
      (evaluateGroupSum_continuousOn C α p q x y h T B _hB hb)
  have hi : IntegrableOn f (timeSimplex m T) := hc.integrableOn_compact (timeSimplex_isCompact m T)
  have hind : Integrable ((timeSimplex m T).indicator f) := hi.integrable_indicator (measurableSet_timeSimplex m T)
  apply IntegrableOn.congr_fun hind.integrableOn _ (orthant_measurable m)
  intro u hu
  by_cases hT : totalTime u ≤ T
  · exact indicator_of_mem (show u ∈ timeSimplex m T from ⟨hu,hT⟩) f
  · rw [indicator_of_notMem (show u ∉ timeSimplex m T from fun h => hT h.2)]
    simp [hsupp u hu (lt_of_not_ge hT)]

end Novikov.PathCalculus
