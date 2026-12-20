module

public import NovikovDefinitions.KernelControl
public import Novikov.TimeIntegration

@[expose] public section

noncomputable section

namespace Novikov.IntegratedWords

open MeasureTheory Set
open scoped BigOperators ENNReal

theorem measurableSet_timeSimplex (n : ℕ) (T : ℝ) : MeasurableSet (timeSimplex n T) := by
  apply (orthant_measurable n).inter
  exact isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const |>.measurableSet

theorem timeSimplex_subset_cube (n : ℕ) (T : ℝ) :
    timeSimplex n T ⊆ Set.pi univ (fun _ : Fin n => Icc 0 T) := by
  intro u hu
  change (∀ i,0≤u i) ∧ totalTime u ≤ T at hu
  simp only [mem_pi,mem_univ,true_implies,mem_Icc]
  intro i
  exact ⟨hu.1 i,(Finset.single_le_sum (fun j _ => hu.1 j) (Finset.mem_univ i)).trans hu.2⟩

theorem timeSimplex_measure_ne_top (n : ℕ) (T : ℝ) : volume (timeSimplex n T) ≠ ∞ := by
  apply ne_of_lt
  apply lt_of_le_of_lt (measure_mono (timeSimplex_subset_cube n T))
  exact (isCompact_univ_pi fun _ : Fin n => isCompact_Icc).measure_lt_top

private theorem integral_simplex_indicator (n : ℕ) (T : ℝ) :
    (∫ u in orthant n, (timeSimplex n T).indicator (fun _ => (1:ℝ)) u) =
      (volume (timeSimplex n T)).toReal := by
  rw [integral_indicator (measurableSet_timeSimplex n T),Measure.restrict_restrict (measurableSet_timeSimplex n T)]
  have h : timeSimplex n T ∩ orthant n = timeSimplex n T := inter_eq_left.mpr inter_subset_left
  rw [h,integral_const]
  simp [Measure.real]

theorem integral_orthant_slice_outer {n : ℕ} (i : Fin (n+1)) (f : Times (n+1) → ℝ)
    (hf : IntegrableOn f (orthant (n+1))) :
    (∫ u in orthant (n+1), f u) = ∫ t in Ici (0:ℝ), ∫ v in orthant n, f (i.insertNth t v) := by
  let e : ℝ × Times n ≃ᵐ Times (n+1) := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => (volume : Measure ℝ).restrict (Ici 0)) i).symm (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i)
  rw [← orthant_measure n,← orthant_measure (n+1)] at he
  have hi := he.integrable_comp_of_integrable hf
  rw [← he.integral_comp' f]
  exact integral_prod (f ∘ e) hi

theorem timeSimplex_volume (n : ℕ) (T : ℝ) (hT : 0≤T) :
    (volume (timeSimplex n T)).toReal = T^n / n.factorial := by
  induction n generalizing T with
  | zero =>
    have h : timeSimplex 0 T = univ := by ext u; simp [timeSimplex,orthant,totalTime,hT]
    rw [h,MeasureTheory.volume_pi]
    simp
  | succ n ih =>
    let f := (timeSimplex (n+1) T).indicator (fun _ => (1:ℝ))
    have hf : IntegrableOn f (orthant (n+1)) := by
      apply Integrable.integrableOn
      exact (integrable_indicator_iff (measurableSet_timeSimplex _ _)).mpr (integrableOn_const (timeSimplex_measure_ne_top _ _))
    rw [← integral_simplex_indicator,integral_orthant_slice_outer 0 f hf]
    have hout : (∫ t in Ici (0:ℝ), ∫ v in orthant n, f ((0:Fin (n+1)).insertNth t v))
        = ∫ t in Icc (0:ℝ) T, ∫ v in orthant n, f ((0:Fin (n+1)).insertNth t v) := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici Icc_subset_Ici_self
      intro t ht
      have htT : T < t := lt_of_not_ge (fun h => ht.2 ⟨ht.1,h⟩)
      have hz : ∀ v ∈ orthant n, f ((0:Fin (n+1)).insertNth t v) = 0 := by
        intro v hv
        apply indicator_of_notMem
        intro h
        have h1 : totalTime ((0:Fin (n+1)).insertNth t v) ≤ T := h.2
        rw [totalTime_insert] at h1
        have h2 : 0≤totalTime v := Finset.sum_nonneg (fun j _ => hv j)
        linarith
      exact setIntegral_eq_zero_of_forall_eq_zero hz
    rw [hout]
    have hinner : (∫ t in Icc (0:ℝ) T, ∫ v in orthant n, f ((0:Fin (n+1)).insertNth t v)) =
        ∫ t in Icc (0:ℝ) T, (T-t)^n / n.factorial := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      change (∫ v in orthant n, f ((0:Fin (n+1)).insertNth t v)) = (T-t)^n / n.factorial
      have hi : (∫ v in orthant n, f ((0:Fin (n+1)).insertNth t v)) =
          ∫ v in orthant n, (timeSimplex n (T-t)).indicator (fun _ => (1:ℝ)) v := by
        apply setIntegral_congr_fun (orthant_measurable n)
        intro v hv
        unfold f
        have hmem : (0:Fin (n+1)).insertNth t v ∈ timeSimplex (n+1) T ↔ v ∈ timeSimplex n (T-t) := by
          change ((∀ i, 0 ≤ ((0:Fin (n+1)).insertNth t v : Times (n+1)) i) ∧ totalTime ((0:Fin (n+1)).insertNth t v) ≤ T) ↔ ((∀ i,0≤v i) ∧ totalTime v ≤ T-t)
          rw [totalTime_insert]
          constructor
          · intro h
            exact ⟨hv,by linarith [h.2]⟩
          · intro h
            refine ⟨?_,by linarith [h.2]⟩
            intro i
            refine (0:Fin (n+1)).succAboveCases ?_ (fun j => ?_) i
            · simpa using ht.1
            · simpa using hv j
        by_cases hh : v ∈ timeSimplex n (T-t)
        · simp only [indicator_of_mem hh,indicator_of_mem (hmem.mpr hh)]
        · simp only [indicator_of_notMem hh,indicator_of_notMem (fun h => hh (hmem.mp h))]
      rw [hi,integral_simplex_indicator,ih _ (sub_nonneg.mpr ht.2)]
    rw [hinner,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hT,intervalIntegral.integral_div]
    have hpow : (∫ t in (0:ℝ)..T, (T-t)^n) = T^(n+1)/(n+1) := by
      let g := fun t : ℝ => -(T-t)^(n+1)/(n+1)
      have hderiv (t : ℝ) : HasDerivAt g ((T-t)^n) t := by
        have hh := (((hasDerivAt_id t).const_sub T).pow (n+1)).neg.div_const (n+1:ℝ)
        convert hh using 1 <;> simp [g]; field_simp
      have hc : Continuous (fun t : ℝ => (T-t)^n) := (continuous_const.sub continuous_id).pow _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) (hc.intervalIntegrable 0 T)]
      simp [g,neg_div]
    rw [hpow,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp

end Novikov.IntegratedWords
