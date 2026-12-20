module

public import NovikovDefinitions.Curvature

public import Novikov.Curvature.Density
public import Novikov.Curvature.TimeKernel

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal

namespace Novikov

noncomputable section

theorem windowDensity_probability {ρ : ℝ} (hρ : 0 < ρ) : IsProbabilityMeasure (windowDensity ρ) := by
  constructor
  unfold windowDensity
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (Cdf.mo_integrable hρ) (Eventually.of_forall (Cdf.mo_nonneg hρ)),
    Cdf.mo_int hρ, ENNReal.ofReal_one]

theorem windowDensity_support {ρ : ℝ} (hρ : 0 < ρ) : ∀ᵐ t ∂windowDensity ρ, |t| ≤ ρ := by
  unfold windowDensity
  rw [ae_withDensity_iff ((Cdf.mo_cont ρ).measurable.ennreal_ofReal)]
  exact Eventually.of_forall fun t h => by
    by_contra! ht
    exact h (by rw [Cdf.mo_zero hρ ht.le, ENNReal.ofReal_zero])

theorem windowDensity_bound {ρ C : ℝ} (_hρ : 0 < ρ) (hC : ∀ t, Cdf.mo ρ t ≤ C) :
    windowDensity ρ ≤ ENNReal.ofReal C • volume := by
  unfold windowDensity
  rw [← withDensity_const]
  exact withDensity_mono (Eventually.of_forall fun t => ENNReal.ofReal_le_ofReal (hC t))

theorem volume_conv_probability (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    (volume : Measure ℝ) ∗ Q = volume := by
  rw [Measure.conv_comm]
  ext A hA
  unfold Measure.conv
  rw [Measure.map_apply (by fun_prop) hA, Measure.prod_apply (measurable_add hA)]
  have h (x : ℝ) : volume ((Prod.mk x) ⁻¹' ((fun p : ℝ×ℝ => p.1+p.2) ⁻¹' A)) = volume A := by
    change volume ((fun y : ℝ => x+y) ⁻¹' A) = volume A
    exact (measurePreserving_add_left volume x).measure_preimage hA.nullMeasurableSet
  simp_rw [h]
  simp

theorem density_conv_probability (P Q : Measure ℝ) [IsProbabilityMeasure Q] (C : ℝ≥0∞)
    (hP : P ≤ C • volume) : P ∗ Q ≤ C • volume := by
  refine (Measure.map_mono (Measure.prod_mono hP (le_refl Q)) (by fun_prop)).trans_eq ?_
  rw [Measure.prod_smul_left, Measure.map_smul C (by fun_prop)]
  change C • ((volume : Measure ℝ) ∗ Q) = _
  rw [volume_conv_probability]

theorem conv_support (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {c R ρ : ℝ} (hP : ∀ᵐ t ∂P, |t-c| ≤ R) (hQ : ∀ᵐ t ∂Q, |t| ≤ ρ) :
    ∀ᵐ t ∂(P ∗ Q), |t-c| ≤ R+ρ := by
  unfold Measure.conv
  rw [ae_map_iff (by fun_prop : AEMeasurable (fun p : ℝ×ℝ => p.1+p.2) (P.prod Q)) (by measurability)]
  rw [Measure.ae_prod_iff_ae_ae (by measurability)]
  filter_upwards [hP] with x hx
  filter_upwards [hQ] with y hy
  rw [show x+y-c=(x-c)+y by ring]
  exact (abs_add_le _ _).trans (add_le_add hx hy)


theorem mollifier_sup {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    Cdf.mo ρ t ≤ (ρ*Cdf.bumpSquareMass)⁻¹ := by
  unfold Cdf.mo Cdf.mu Cdf.bump
  have h : (Cdf.muB (t/ρ))^2 ≤ 1 := by
    have h := pow_le_pow_left₀ (Cdf.muB.nonneg (x := t/ρ)) Cdf.muB.le_one 2
    simpa using h
  calc ρ⁻¹ * ((Cdf.muB (t/ρ))^2/Cdf.bumpSquareMass) ≤ ρ⁻¹*(1/Cdf.bumpSquareMass) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h Cdf.bumpSquareMass_pos.le) (inv_nonneg.mpr hρ.le)
    _ = _ := by rw [one_div,mul_inv]

theorem curvatureWindowAux_probability {δ : ℕ → ℝ} (hδ : ∀ j, 0 < δ j) (J k : ℕ) :
    IsProbabilityMeasure (curvatureWindowAux δ J k) := by
  induction k with
  | zero => exact Measure.dirac.isProbabilityMeasure
  | succ k ih =>
      let := ih
      let := windowDensity_probability (hδ (J-k))
      change IsProbabilityMeasure ((curvatureWindowAux δ J k) ∗ windowDensity (δ (J-k)))
      unfold Measure.conv
      infer_instance

theorem curvatureWindowAux_domination {δ : ℕ → ℝ} (hδ : ∀ j, 0 < δ j) (J : ℕ) {k : ℕ} (hk : 0 < k) :
    curvatureWindowAux δ J k ≤ ENNReal.ofReal ((δ J*Cdf.bumpSquareMass)⁻¹) • volume := by
  induction k with
  | zero => omega
  | succ k ih =>
      by_cases hk' : k = 0
      · subst k
        simp only [curvatureWindowAux,Nat.sub_zero]
        let := windowDensity_probability (hδ J)
        rw [Measure.dirac_conv]
        have hQ := windowDensity_bound (hδ J) (mollifier_sup (hδ J))
        refine (Measure.map_mono hQ (measurable_const.add measurable_id)).trans_eq ?_
        rw [Measure.map_smul _ (measurable_const.add measurable_id).aemeasurable]
        change ENNReal.ofReal ((δ J*Cdf.bumpSquareMass)⁻¹) •
          volume.map (fun x : ℝ => -1/2+x) = _
        rw [(measurePreserving_add_left volume (-1/2:ℝ)).map_eq]
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk'
        let := windowDensity_probability (hδ (J-k))
        exact density_conv_probability _ _ _ (ih hkpos)

theorem curvatureWindowAux_support {δ : ℕ → ℝ} (hδ : ∀ j, 0 < δ j) (J k : ℕ) :
    ∀ᵐ t ∂curvatureWindowAux δ J k, |t-(-1/2:ℝ)| ≤ ∑ i ∈ Finset.range k, δ (J-i) := by
  induction k with
  | zero => simp [curvatureWindowAux]
  | succ k ih =>
      let := curvatureWindowAux_probability hδ J k
      let := windowDensity_probability (hδ (J-k))
      have hs := conv_support (curvatureWindowAux δ J k) (windowDensity (δ (J-k))) ih
        (windowDensity_support (hδ (J-k)))
      simpa only [curvatureWindowAux,Finset.sum_range_succ] using hs

theorem curvatureTimeKernel_bound {δ : ℕ → ℝ} (hδ : ∀ j, 0 < δ j) (J j : ℕ) (hj : j<J) (t u : ℝ) :
    |curvatureTimeKernel δ J j t u| ≤ (δ J*Cdf.bumpSquareMass)⁻¹ := by
  unfold curvatureTimeKernel curvatureWindows
  by_cases h0 : J-(j+1)=0
  · have hJ : j+1=J := by omega
    rw [h0,curvatureWindowAux,hJ]
    exact timeKernel_bound (Measure.dirac (-1/2)) (Cdf.mo (δ J)) (Cdf.mo_integrable (hδ J))
      (Cdf.mo_nonneg (hδ J)) (Cdf.mo_int (hδ J)) (Cdf.mo_cont (δ J)) _ (mollifier_sup (hδ J)) t u
  · exact timeKernel_bound_of_density _ _ (Cdf.mo_integrable (hδ (j+1)))
      (Cdf.mo_nonneg (hδ (j+1))) (Cdf.mo_int (hδ (j+1))) _ (inv_nonneg.mpr (mul_nonneg (hδ J).le Cdf.bumpSquareMass_pos.le))
      (curvatureWindowAux_domination hδ J (Nat.pos_of_ne_zero h0)) t u

theorem curvatureTimeKernel_support {δ : ℕ → ℝ} (hδ : ∀ j, 0 < δ j) (J j : ℕ) {t u : ℝ}
    (ht : 2*δ (j+1) < |u-t|) : curvatureTimeKernel δ J j t u = 0 :=
  timeKernel_support _ _ _ (fun _x h => Cdf.mo_zero (hδ (j+1)) h.le) ht

theorem curvatureTimeKernel_window_support {δ : ℕ → ℝ} (hδ : ∀ j, 0 < δ j) (J j : ℕ) {t u : ℝ}
    (ht : (∑ i ∈ Finset.range (J-(j+1)), δ (J-i)) + δ (j+1) < |t-(-1/2:ℝ)|) :
    curvatureTimeKernel δ J j t u = 0 :=
  timeKernel_support_time_of_ae _ _ (fun _x h => Cdf.mo_zero (hδ (j+1)) h.le)
    (curvatureWindowAux_support hδ J (J-(j+1))) ht

end
end Novikov
