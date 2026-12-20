module

public import Novikov.OperatorDomination
public import Novikov.PathGeneralDerivativeBound
public import Novikov.RawProductExpansion
public import Novikov.TimeProductIntegration

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open IntegratedWords MeasureTheory Set Bost Filter
open scoped Classical

private theorem split_rpow_le (m n : ℕ) :
    (1 + ((m+n:ℕ):ℝ)) ^ ((3/4:ℝ)*m) ≤
      (1+(m:ℝ)) ^ ((3/4:ℝ)*m) * Real.exp 1 ^ n := by
  push_cast
  have hp : 0 < 1 + (m:ℝ) := by positivity
  have hle : 1 + ((m:ℝ)+n) ≤ (1+(m:ℝ))*Real.exp ((n:ℝ)/(1+m)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hp.le)
    rw [mul_add,mul_div_cancel₀ _ hp.ne']
    exact le_of_eq (by ring)
  refine le_trans (Real.rpow_le_rpow (by positivity) hle (by positivity)) ?_
  rw [Real.mul_rpow hp.le (Real.exp_pos _).le,← Real.exp_mul,← Real.exp_nat_mul]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (Nat.cast_nonneg (α:=ℝ) n)]

theorem fixedCoefficientMajorant_add_le (L : ℝ) (hL : 0 ≤ L) (d c m n : ℕ) :
    fixedCoefficientMajorant L d c (m+n) ≤
      fixedCoefficientMajorant (max 1 L * Real.exp 1) d c m *
        fixedCoefficientMajorant (max 1 L * Real.exp 1) d c n := by
  let K := max 1 L
  have hK : 1 ≤ K := le_max_left _ _
  have hE : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
  have hL' : L^(d+(m+n)+1) ≤ K^(d+m+1) * K^(d+n+1) := by
    rw [← pow_add]
    exact (pow_le_pow_left₀ hL (le_max_right _ _) _).trans (pow_le_pow_right₀ hK (by omega))
  have hc : (1+(d:ℝ)+((m+n:ℕ):ℝ))^c ≤ (1+(d:ℝ)+m)^c * (1+(d:ℝ)+n)^c := by
    rw [← mul_pow,Nat.cast_add]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (Nat.cast_nonneg (α:=ℝ) n),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (Nat.cast_nonneg (α:=ℝ) m),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (Nat.cast_nonneg (α:=ℝ) n)]
  have hm := (split_rpow_le m n).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hE (show n ≤ d+n+1 by omega)) (by positivity))
  have hn := (split_rpow_le n m).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hE (show m ≤ d+m+1 by omega)) (by positivity))
  rw [Nat.add_comm n m] at hn
  unfold fixedCoefficientMajorant
  rw [show (3/4:ℝ)*((m+n:ℕ):ℝ) = 3/4*m+3/4*n by push_cast;ring,
    Real.rpow_add (by positivity)]
  have hmn := mul_le_mul hm hn (by positivity) (by positivity)
  refine (mul_le_mul (mul_le_mul hL' hc (by positivity) (by positivity)) hmn
    (by positivity) (by positivity)).trans_eq ?_
  unfold K
  rw [mul_pow,mul_pow]
  ring

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] {α : IsometricAction ℂ G A}
  {m n : ℕ} {l r : RawSeries}
  (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1) (p : CrossedProduct α)
  (x y : ChartTestValue G) (h : G)

local notation "C" => R.connection τ

theorem expandedProductCoefficient_scalar (q : IntegratedWord m) (q' : IntegratedWord n)
    (g : (Fin (m+1)→G)×(Fin (n+1)→G)) :
    ∃ k : Fin (m+n+1)→G, ∀ u,
     expandedProductCoefficient q q' u C α p x y h g =
       (evaluatedScalar C (concatWord q q') u k x y : ℂ) • coefficientAt α p (List.ofFn g.1 ++ List.ofFn g.2) h := by
  let i := boundaryIndex (m:=m) (n:=n)
  obtain ⟨⟨k,a⟩,he⟩ := (tupleCompressionEquiv G i).surjective (concatIncrements g.1 g.2)
  change splitTuple i k a = _ at he
  refine ⟨k,fun u => ?_⟩
  obtain ⟨P,o,S,ho,hraw,hprod⟩ := productExpanded_split q q' u k
  let b := a⁻¹*k i
  have hab : a*b = k i := mul_inv_cancel_left a _
  obtain ⟨hf,hs⟩ := evaluate_moveExpandedInstantWord R τ b (P++[.translation a]) o S ho x y
  have h₁ : evaluateFirst C (P++[.translation a]++o++[.translation b]++S) x.form.charts =
      evaluateFirst C (P++[.translation (k i)]++o++S) x.form.charts := by
    rw [hf]
    simpa only [List.append_assoc,List.cons_append,List.nil_append,hab] using
      evaluateFirst_compressTranslation C P (o++S) a b x.form.charts
  have h₂ : evaluateSecond C (P++[.translation a]++o++[.translation b]++S) y.form.charts =
      evaluateSecond C (P++[.translation (k i)]++o++S) y.form.charts := by
    rw [hs]
    simpa only [List.append_assoc,List.cons_append,List.nil_append,hab] using
      evaluateSecond_compressTranslation C P (o++S) a b y.form.charts
  unfold expandedProductCoefficient evaluateExpandedCoefficient evaluatedScalar
  rw [← productExpanded_concatIncrements q q' u g.1 g.2,← he,hprod,hraw]
  dsimp only
  rw [h₁,h₂]

theorem coefficientAt_append_bound (g : Fin (m+1)→G) (g' : Fin (n+1)→G) :
    ‖coefficientAt α p (List.ofFn g ++ List.ofFn g') h‖ ≤
      (∏ i, ‖p (g i)‖) * (∏ i, ‖p (g' i)‖) := by
  have hle := coefficientAt_bound α p (concatIncrements g g') h
  have e : (∏ i, ‖p (concatIncrements g g' i)‖) =
      (∏ i, ‖p (g i)‖) * (∏ i, ‖p (g' i)‖) := by
    have eq := congrArg (fun l => (l.map (fun z => ‖p z‖)).prod) (ofFn_concatIncrements g g')
    simpa only [List.map_append,List.prod_append,List.map_ofFn,List.prod_ofFn,Function.comp_def] using eq
  rw [e,ofFn_concatIncrements] at hle
  exact hle

def productIntegrand (z : WordPoint G l × WordPoint G r) : A :=
  ((z.1.1.term.multiplier z.1.2 * z.2.1.term.multiplier z.2.2 : ℝ) : ℂ) •
    evaluateExpandedCoefficient C α p
      (expandWord (timeAssignment z.1.1.term.word z.1.2) z.1.1.2.2 ++
        expandWord (timeAssignment z.2.1.term.word z.2.2) z.2.1.2.2)
      (List.ofFn z.1.1.2.2 ++ List.ofFn z.2.1.2.2) x y h

theorem productIntegrand_split (i : WordIndex G l) (j : WordIndex G r) (u : Times (i.1+j.1)) :
    productIntegrand R τ p x y h (⟨i,frontTimes u⟩,⟨j,backTimes u⟩) =
      ((i.term.multiplier (frontTimes u) * j.term.multiplier (backTimes u) : ℝ) : ℂ) •
        expandedProductCoefficient i.term j.term u C α p x y h (i.2.2,j.2.2) := rfl

theorem productIntegrand_measurable [Countable G] (hl : IsAdmissible l) (hr : IsAdmissible r) :
    AEStronglyMeasurable (productIntegrand R τ p x y h) ((wordMeasure G l).prod (wordMeasure G r)) := by
  obtain ⟨_,_,_,_,_,_,h₁⟩ := hl
  obtain ⟨_,_,_,_,_,_,h₂⟩ := hr
  apply aestronglyMeasurable_wordMeasure_prod_iff.mpr
  rintro ⟨i,j⟩
  have he := splitTimesEquiv_measurePreserving i.1 j.1
  rw [← he.map_eq,(splitTimesEquiv i.1 j.1).measurableEmbedding.aestronglyMeasurable_map_iff]
  have hc := concatWord_smooth i.term j.term (h₁ _ _ i.term_mem).2.1 (h₂ _ _ j.term_mem).2.1
  obtain ⟨k,hk⟩ := expandedProductCoefficient_scalar R τ p x y h i.term j.term (i.2.2,j.2.2)
  have hs : ContinuousOn (fun u => evaluatedScalar C (concatWord i.term j.term) u k x y) (orthant (i.1+j.1)) :=
    evaluatedDerivativeScalar_continuousOn C (concatWord i.term j.term) k x y [] []
  let v := coefficientAt α p (List.ofFn i.2.2 ++ List.ofFn j.2.2) h
  have hcont := (Complex.continuous_ofReal.comp_continuousOn hc.continuousOn).smul
    ((Complex.continuous_ofReal.comp_continuousOn hs).smul (continuousOn_const (c:=v)))
  apply ContinuousOn.aestronglyMeasurable _ (orthant_measurable _)
  refine hcont.congr ?_
  intro u _
  exact congrArg (fun a => ((i.term.multiplier (frontTimes u) * j.term.multiplier (backTimes u) : ℝ) : ℂ) • a) (hk u)

theorem productIntegrand_integrable [Countable G] (hl : IsAdmissible l) (hr : IsAdmissible r) :
    Integrable (productIntegrand R τ p x y h) ((wordMeasure G l).prod (wordMeasure G r)) := by
  have hm := productIntegrand_measurable R τ p x y h hl hr
  obtain ⟨T,b,K,hT,hK,hc₁,h₁⟩ := hl
  obtain ⟨U,b',K',hU,hK',hc₂,h₂⟩ := hr
  obtain ⟨L,hL,hb⟩ := regular_general_fixedCoefficient_bound R x y (T+U) (add_nonneg hT hU) (b+b')
  let L' := max 1 L * Real.exp 1
  have hL' : 0 ≤ L' := by unfold L'; positivity
  let d := x.n+y.n
  let c := 13*(b+b')+4
  have hi₁ := fixedWordBound_integrable p hT (hK 0) hL' d c (fun m => hc₁ m 0)
  have hi₂ := fixedWordBound_integrable p hU (hK' 0) hL' d c (fun m => hc₂ m 0)
  refine (hi₁.mul_prod hi₂).mono' hm ?_
  apply ae_wordMeasure_prod_iff.mpr
  rintro ⟨i,j⟩
  have he := splitTimesEquiv_measurePreserving i.1 j.1
  rw [← he.map_eq,(splitTimesEquiv i.1 j.1).measurableEmbedding.ae_map_iff]
  filter_upwards [ae_restrict_mem (orthant_measurable (i.1+j.1))] with u hu
  have hu₁ : frontTimes u ∈ orthant i.1 := fun k => hu (Fin.castAdd j.1 k)
  have hu₂ : backTimes u ∈ orthant j.1 := fun k => hu (Fin.natAdd i.1 k)
  obtain ⟨hs₁,_,ht₁,hk₁⟩ := h₁ _ _ i.term_mem
  obtain ⟨hs₂,_,ht₂,hk₂⟩ := h₂ _ _ j.term_mem
  have hn := mul_nonneg (fixedWordBound_nonneg (T:=T) (d:=d) (c:=c) p (hK 0) hL' (⟨i,frontTimes u⟩ : WordPoint G l))
    (fixedWordBound_nonneg (T:=U) (d:=d) (c:=c) p (hK' 0) hL' (⟨j,backTimes u⟩ : WordPoint G r))
  change ‖productIntegrand R τ p x y h (⟨i,frontTimes u⟩,⟨j,backTimes u⟩)‖ ≤ _
  rw [productIntegrand_split]
  by_cases ht : totalTime (frontTimes u) ≤ T
  · by_cases ht' : totalTime (backTimes u) ≤ U
    · obtain ⟨k,hk⟩ := expandedProductCoefficient_scalar R τ p x y h i.term j.term (i.2.2,j.2.2)
      have hu' : u ∈ timeSimplex (i.1+j.1) (T+U) := ⟨hu,by
        change totalTime u ≤ T+U
        rw [totalTime_concat]
        exact add_le_add ht ht'⟩
      have hb' := (hb τ _ (concatWord i.term j.term) (syntaxBound_append hs₁ hs₂) u hu' k).trans
        (fixedCoefficientMajorant_add_le L hL d c i.1 j.1)
      have ha₁ : |i.term.multiplier (frontTimes u)| ≤ K 0^(i.1+1) := hk₁ [] _ hu₁
      have ha₂ : |j.term.multiplier (backTimes u)| ≤ K' 0^(j.1+1) := hk₂ [] _ hu₂
      rw [hk,norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul]
      change _ ≤ fixedWordBound p T (K 0) L' d c ⟨i,frontTimes u⟩ * fixedWordBound p U (K' 0) L' d c ⟨j,backTimes u⟩
      unfold fixedWordBound
      rw [indicator_of_mem (show frontTimes u ∈ timeSimplex i.1 T from ⟨hu₁,ht⟩),
        indicator_of_mem (show backTimes u ∈ timeSimplex j.1 U from ⟨hu₂,ht'⟩)]
      have hg := coefficientAt_append_bound p h i.2.2 j.2.2
      have hf := mul_le_mul hb' hg (norm_nonneg _) ((abs_nonneg _).trans hb')
      refine (mul_le_mul (mul_le_mul ha₁ ha₂ (abs_nonneg _) (pow_nonneg (hK _) _)) hf
        (by positivity) (mul_nonneg (pow_nonneg (hK _) _) (pow_nonneg (hK' _) _))).trans_eq ?_
      dsimp only [fixedWordMass,L',d,c]
      ring
    · rw [ht₂ _ hu₂ (lt_of_not_ge ht'),mul_zero,Complex.ofReal_zero,zero_smul,norm_zero]
      exact hn
  · rw [ht₁ _ hu₁ (lt_of_not_ge ht),zero_mul,Complex.ofReal_zero,zero_smul,norm_zero]
    exact hn

end Novikov.PathCalculus
