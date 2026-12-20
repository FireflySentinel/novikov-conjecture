module

public import Novikov.MultiplierDerivatives
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section

namespace Novikov.IntegratedWords

open MeasureTheory Set Filter Novikov.Formal
open scoped Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem orthant_measurable (n : ℕ) : MeasurableSet (orthant n) := by
  have h : orthant n = Set.pi Set.univ (fun _ : Fin n => Ici (0:ℝ)) := by ext u; simp [orthant]; rfl
  rw [h]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ici

theorem orthant_measure (n : ℕ) : (volume : Measure (Times n)).restrict (orthant n) = Measure.pi (fun _ : Fin n => (volume : Measure ℝ).restrict (Ici 0)) := by
  have h : orthant n = Set.pi Set.univ (fun _ : Fin n => Ici (0:ℝ)) := by ext u; simp [orthant]; rfl
  rw [h]
  exact Measure.restrict_pi_pi _ _

omit [CompleteSpace E] in
theorem integral_orthant_slice {n : ℕ} (i : Fin (n+1)) (f : Times (n+1) → E) (hf : IntegrableOn f (orthant (n+1))) :
    (∫ u in orthant (n+1), f u) = ∫ v in orthant n, ∫ t in Ici (0:ℝ), f (i.insertNth t v) := by
  let e : ℝ × Times n ≃ᵐ Times (n+1) := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => (volume : Measure ℝ).restrict (Ici 0)) i).symm (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i)
  rw [← orthant_measure n,← orthant_measure (n+1)] at he
  have hi := he.integrable_comp_of_integrable hf
  rw [← he.integral_comp' f]
  exact integral_prod_symm (f ∘ e) hi

theorem cutoff_integration_by_parts_Ici (f : ℝ → E) (hf : ContDiff ℝ 1 f) (s : ℝ) (hs : 0 ≤ s) :
    (∫ u in Ici (0:ℝ), cutoff (s+u) • deriv f u) =
      -(cutoff s • f 0) - ∫ u in Ici (0:ℝ), deriv cutoff (s+u) • f u := by
  have hL : (∫ u in Ici (0:ℝ), cutoff (s+u) • deriv f u) = ∫ u in (0:ℝ)..7, cutoff (s+u) • deriv f u := by
    rw [intervalIntegral.integral_of_le (by norm_num),← integral_Icc_eq_integral_Ioc]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici Icc_subset_Ici_self
    intro t ht
    have ht' : (7:ℝ) < t := by
      rcases ht with ⟨h0,hn⟩
      exact lt_of_not_ge (fun h => hn ⟨h0,h⟩)
    rw [cutoff_zero (by linarith),zero_smul]
  have hR : (∫ u in Ici (0:ℝ), deriv cutoff (s+u) • f u) = ∫ u in (0:ℝ)..7, deriv cutoff (s+u) • f u := by
    rw [intervalIntegral.integral_of_le (by norm_num),← integral_Icc_eq_integral_Ioc]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici Icc_subset_Ici_self
    intro t ht
    have ht' : (7:ℝ) < t := by
      rcases ht with ⟨h0,hn⟩
      exact lt_of_not_ge (fun h => hn ⟨h0,h⟩)
    rw [cutoff_deriv_zero_of_gt (by linarith),zero_smul]
  rw [hL,hR]
  exact cutoff_integration_by_parts f hf s hs

theorem totalTime_insert {n : ℕ} (i : Fin (n+1)) (t : ℝ) (v : Times n) : totalTime (i.insertNth t v) = totalTime v + t := by
  unfold totalTime
  rw [i.sum_univ_succAbove]
  simp [add_comm]

def slicePartial {n : ℕ} (i : Fin (n+1)) (f : Times (n+1) → E) (u : Times (n+1)) : E :=
  deriv (fun t => f (i.insertNth t (fun j => u (i.succAbove j)))) (u i)

omit [CompleteSpace E] in
theorem slicePartial_insert {n : ℕ} (i : Fin (n+1)) (f : Times (n+1) → E) (t : ℝ) (v : Times n) :
    slicePartial i f (i.insertNth t v) = deriv (fun t => f (i.insertNth t v)) t := by
  simp [slicePartial]

theorem insertNth_smooth {n : ℕ} (i : Fin (n+1)) (v : Times n) : ContDiff ℝ (⊤:ℕ∞) (fun t : ℝ => (i.insertNth t v : Times (n+1))) := by
  apply contDiff_pi.mpr
  intro j
  refine i.succAboveCases ?_ (fun j => ?_) j
  · simp only [Fin.insertNth_apply_same]
    change ContDiff ℝ (⊤:ℕ∞) (id : ℝ→ℝ)
    exact contDiff_id
  · simpa using (contDiff_const : ContDiff ℝ (⊤:ℕ∞) (fun _ : ℝ => v j))

theorem cutoff_multidim_integration_by_parts {n : ℕ} (i : Fin (n+1)) (f : Times (n+1) → E)
    (hf : ContDiff ℝ 1 f)
    (hL : IntegrableOn (fun u => cutoff (totalTime u) • slicePartial i f u) (orthant (n+1)))
    (hR : IntegrableOn (fun u => deriv cutoff (totalTime u) • f u) (orthant (n+1)))
    (hFace : IntegrableOn (fun v => cutoff (totalTime v) • f (i.insertNth 0 v)) (orthant n)) :
    (∫ u in orthant (n+1), cutoff (totalTime u) • slicePartial i f u) =
      -(∫ v in orthant n, cutoff (totalTime v) • f (i.insertNth 0 v)) - ∫ u in orthant (n+1), deriv cutoff (totalTime u) • f u := by
  rw [integral_orthant_slice i _ hL,integral_orthant_slice i _ hR]
  have hInner : IntegrableOn (fun v => ∫ t in Ici (0:ℝ), deriv cutoff (totalTime (i.insertNth t v)) • f (i.insertNth t v)) (orthant n) := by
    let e : ℝ × Times n ≃ᵐ Times (n+1) := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
    have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => (volume : Measure ℝ).restrict (Ici 0)) i).symm (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i)
    rw [← orthant_measure n,← orthant_measure (n+1)] at he
    exact (he.integrable_comp_of_integrable hR).integral_prod_right
  have hFaceNeg : IntegrableOn (fun v => -(cutoff (totalTime v) • f (i.insertNth 0 v))) (orthant n) := hFace.neg
  rw [← integral_neg,← integral_sub hFaceNeg hInner]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (orthant_measurable n)] with v hv
  have hv' : 0 ≤ totalTime v := Finset.sum_nonneg (fun j _ => hv j)
  have hsmooth : ContDiff ℝ 1 (fun t => f (i.insertNth t v)) := hf.comp ((insertNth_smooth i v).of_le (by simp))
  simp_rw [totalTime_insert,slicePartial_insert]
  exact cutoff_integration_by_parts_Ici _ hsmooth _ hv'

end Novikov.IntegratedWords
