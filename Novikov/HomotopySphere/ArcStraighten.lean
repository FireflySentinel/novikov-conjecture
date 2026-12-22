module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Banach

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter
open scoped ContDiff

namespace Novikov.HomotopySphere

theorem exists_collarStraightening {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (F : E × ℝ → E × ℝ) {O : Set (E × ℝ)} (hO : IsOpen O) {a ε : ℝ}
    (ha : ((0 : E), a) ∈ O) (hF : ContDiffOn ℝ ∞ F O) (h0 : F (0, a) = (0, ε)) (hε : 0 < ε)
    (hd : Injective (fderiv ℝ F (0, a))) (hσ : 0 < (fderiv ℝ F (0, a) (0, 1)).2) {N : Set E}
    (hN : N ∈ 𝓝 (0 : E)) :
    ∃ (H : E × ℝ → E × ℝ) (A : E ≃L[ℝ] E) (r t₀ m η : ℝ), 0 < r ∧ 0 < η ∧ 0 < m ∧
      t₀ + η < a - 2 * η ∧ ContDiffOn ℝ ∞ H (ball (0 : E) r ×ˢ Iio (a + η)) ∧
      (∀ v ∈ ball (0 : E) r, ∀ t < t₀ + η, H (v, t) = (A v, m * (t - t₀))) ∧
      (∀ v ∈ ball (0 : E) r, ∀ t ∈ Ioo (a - η) (a + η), (v, t) ∈ O ∧ H (v, t) = F (v, t)) ∧
      (∀ t < a + η, Injective (fderiv ℝ H (0, t))) ∧
      (∀ t ∈ Ico t₀ (a + η), (H (0, t)).1 ∈ N) ∧
      StrictMonoOn (fun t => (H (0, t)).2) (Icc t₀ a) ∧ (H (0, a)).2 = ε := by
  set α : ℝ → E := fun t => (F (0, t)).1 with hα
  set σ : ℝ → ℝ := fun t => (F (0, t)).2 with hσdef
  set Dv : ℝ → E →L[ℝ] E × ℝ := fun t =>
    (fderiv ℝ F (0, t)).comp (ContinuousLinearMap.inl ℝ E ℝ) with hDv
  set Dt : ℝ → E × ℝ := fun t => fderiv ℝ F (0, t) (0, 1) with hDt
  set B : ℝ → E →L[ℝ] E := fun t =>
    (ContinuousLinearMap.fst ℝ E ℝ).comp (Dv t) -
      (((ContinuousLinearMap.snd ℝ E ℝ).comp (Dv t)).smulRight ((Dt t).2⁻¹ • (Dt t).1)) with hB
  have hDF : ContinuousAt (fun t : ℝ => fderiv ℝ F (0, t)) a := by
    have h := (hF.continuousOn_fderiv_of_isOpen hO (by simp)).continuousAt (hO.mem_nhds ha)
    exact h.comp (continuous_const.prodMk continuous_id).continuousAt
  have hsplit : ∀ t (w : E) (τ : ℝ),
      fderiv ℝ F (0, t) (w, τ) = Dv t w + τ • Dt t := fun t w τ => by
    have e : ((w, τ) : E × ℝ) = (w, 0) + τ • ((0 : E), (1 : ℝ)) := by simp
    rw [e, map_add, map_smul]
    rfl
  have hDta : 0 < (Dt a).2 := hσ
  have hBa : Injective (B a) := by
    refine (injective_iff_map_eq_zero (B a)).2 fun w hw => ?_
    have h₁ : (Dv a w).1 - (Dv a w).2 • ((Dt a).2⁻¹ • (Dt a).1) = 0 := hw
    set τ : ℝ := -((Dv a w).2 * (Dt a).2⁻¹) with hτ
    have h₂ : fderiv ℝ F (0, a) (w, τ) = 0 := by
      rw [hsplit]
      refine Prod.ext ?_ ?_
      · change (Dv a w).1 + τ • (Dt a).1 = 0
        rw [hτ, neg_smul, ← sub_eq_add_neg, mul_smul]
        exact h₁
      · change (Dv a w).2 + τ * (Dt a).2 = 0
        rw [hτ, neg_mul, mul_assoc, inv_mul_cancel₀ hDta.ne', mul_one, add_neg_cancel]
    have h₃ := hd (h₂.trans (map_zero _).symm)
    exact congrArg Prod.fst h₃
  obtain ⟨A, hA⟩ : ∃ A : E ≃L[ℝ] E, (A : E →L[ℝ] E) = B a := by
    refine ⟨(LinearEquiv.ofInjectiveEndo (B a : E →ₗ[ℝ] E) hBa).toContinuousLinearEquiv, ?_⟩
    ext w
    rfl
  have hBc : ContinuousAt B a := by
    have h₁ : ContinuousAt Dv a := hDF.clm_comp continuousAt_const
    have h₂ : ContinuousAt Dt a := hDF.clm_apply continuousAt_const
    refine ((continuousAt_const.clm_comp h₁).sub ?_)
    have h₃ : ContinuousAt (fun t => (ContinuousLinearMap.snd ℝ E ℝ).comp (Dv t)) a :=
      continuousAt_const.clm_comp h₁
    have h₄ : ContinuousAt (fun t => (Dt t).2⁻¹ • (Dt t).1) a :=
      (h₂.snd.inv₀ hDta.ne').smul h₂.fst
    exact ((ContinuousLinearMap.smulRightL ℝ E E).continuous.continuousAt.comp h₃).clm_apply h₄
  have hinv : ∀ᶠ t in 𝓝 a, ∀ c ∈ Icc (0 : ℝ) 1,
      Injective ((1 - c) • (A : E →L[ℝ] E) + c • B t) := by
    set K : ℝ := ‖(A.symm : E →L[ℝ] E)‖ with hK
    have h₁ : Tendsto (fun t => K * ‖B t - B a‖) (𝓝 a) (𝓝 (K * ‖B a - B a‖)) :=
      (continuousAt_const.mul (hBc.sub continuousAt_const).norm)
    rw [sub_self, norm_zero, mul_zero] at h₁
    filter_upwards [h₁.eventually_lt_const one_pos] with t ht c hc
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have h₂ : A w = -(c • (B t - B a) w) := by
      rw [eq_neg_iff_add_eq_zero]
      refine Eq.trans ?_ hw
      have e : B a w = A w := by rw [← hA]; rfl
      change A w + c • (B t w - B a w) = (1 - c) • A w + c • B t w
      rw [e, smul_sub, sub_smul, one_smul]
      abel
    have h₃ : ‖w‖ ≤ K * ‖B t - B a‖ * ‖w‖ := by
      calc ‖w‖ = ‖(A.symm : E →L[ℝ] E) (A w)‖ := by
            rw [ContinuousLinearEquiv.coe_coe, A.symm_apply_apply]
        _ ≤ K * ‖A w‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ K * (‖B t - B a‖ * ‖w‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            rw [h₂, norm_neg, norm_smul, Real.norm_of_nonneg hc.1]
            exact (mul_le_of_le_one_left (norm_nonneg _) hc.2).trans
              (ContinuousLinearMap.le_opNorm _ _)
        _ = K * ‖B t - B a‖ * ‖w‖ := (mul_assoc _ _ _).symm
    by_contra h
    have h₄ := norm_pos_iff.2 h
    exact absurd h₃ (not_le.2 (mul_lt_of_lt_one_left h₄ ht))
  have hDtc : ∀ᶠ t in 𝓝 a, 0 < (Dt t).2 := by
    have h₂ : ContinuousAt Dt a := hDF.clm_apply continuousAt_const
    exact h₂.snd.eventually_const_lt hDta
  have hbox : ∀ᶠ p : E × ℝ in 𝓝 ((0 : E), a), p ∈ O := hO.mem_nhds ha
  rw [nhds_prod_eq] at hbox
  obtain ⟨p, hp, q, hq, hpq⟩ := Filter.eventually_prod_iff.1 hbox
  obtain ⟨r, hr, hrp⟩ := Metric.eventually_nhds_iff_ball.1 hp
  have hsa : σ a = ε := congrArg Prod.snd h0
  have haa : α a = 0 := congrArg Prod.fst h0
  have hFd : ∀ v ∈ ball (0 : E) r, ∀ t, q t → (v, t) ∈ O := fun v hv t ht => hpq (hrp v hv) ht
  have hcore : ∀ t, q t → ContDiffAt ℝ ∞ (fun s : ℝ => F (0, s)) t := fun t ht =>
    (hF.contDiffAt (hO.mem_nhds (hFd 0 (mem_ball_self hr) t ht))).comp t
      (contDiffAt_const.prodMk contDiffAt_id)
  have hαc : ContinuousAt α a := (hcore a hq.self_of_nhds).continuousAt.fst
  have hσc : ContinuousAt σ a := (hcore a hq.self_of_nhds).continuousAt.snd
  obtain ⟨e, he, heN⟩ := Metric.mem_nhds_iff.1 hN
  have hαN : ∀ᶠ t in 𝓝 a, α t ∈ ball (0 : E) e :=
    hαc.preimage_mem_nhds (by rw [haa]; exact ball_mem_nhds _ he)
  have hσh : ∀ᶠ t in 𝓝 a, ε / 2 < σ t := hσc.eventually_const_lt (by rw [hsa]; linarith)
  have hall := hq.and (hinv.and (hDtc.and (hαN.and hσh)))
  obtain ⟨d, hd0, hd'⟩ := Metric.eventually_nhds_iff_ball.1 hall
  set η : ℝ := d / 8 with hη
  have hη0 : 0 < η := by positivity
  set t₀ : ℝ := a - 6 * η with ht₀
  set m : ℝ := ε / (10 * η) with hm
  have hm0 : 0 < m := by positivity
  have hnear : ∀ t ∈ Ioo (a - 7 * η) (a + η), t ∈ ball a d := fun t ht => by
    rw [mem_ball, Real.dist_eq, abs_lt]
    have : d = 8 * η := by rw [hη]; ring
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  set χ : ℝ → ℝ := fun t => Real.smoothTransition ((t - (a - 2 * η)) / η) with hχ
  set ψ : ℝ → ℝ := fun t => Real.smoothTransition ((t - (a - 3 * η)) / (η / 2)) with hψ
  have hχs : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hψs : ContDiff ℝ ∞ ψ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hχ0 : ∀ t ≤ a - 2 * η, χ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hη0.le)
  have hχ1 : ∀ t, a - η ≤ t → χ t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le ((one_le_div hη0).2 (by linarith))
  have hψ0 : ∀ t ≤ a - 3 * η, ψ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hψ1 : ∀ t, a - 5 / 2 * η ≤ t → ψ t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).2 (by linarith))
  have hχI : ∀ t, χ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  set ρ : ℝ → ℝ := fun t => (1 - ψ t) * (m * (t - t₀)) + ψ t * σ t with hρ
  set β : ℝ → E := fun t => ψ t • α t with hβ
  set H : E × ℝ → E × ℝ := fun z =>
    (β z.2 + (1 - χ z.2) • A z.1 + χ z.2 • ((F z).1 - α z.2),
      ρ z.2 + χ z.2 * ((F z).2 - σ z.2)) with hH
  have hearly : ∀ (v : E) (t : ℝ), t ≤ a - 3 * η → H (v, t) = (A v, m * (t - t₀)) := by
    intro v t ht
    have h₁ := hχ0 t (by linarith)
    have h₂ := hψ0 t ht
    refine Prod.ext ?_ ?_
    · change ψ t • α t + (1 - χ t) • A v + χ t • ((F (v, t)).1 - α t) = A v
      rw [h₁, h₂, zero_smul, zero_smul, sub_zero, one_smul, zero_add, add_zero]
    · change (1 - ψ t) * (m * (t - t₀)) + ψ t * σ t + χ t * ((F (v, t)).2 - σ t) = m * (t - t₀)
      rw [h₁, h₂, sub_zero, one_mul, zero_mul, zero_mul, add_zero, add_zero]
  have hcore0 : ∀ t, H (0, t) = (β t, ρ t) := fun t => by
    refine Prod.ext ?_ ?_
    · change β t + (1 - χ t) • A 0 + χ t • (α t - α t) = β t
      rw [map_zero, smul_zero, sub_self, smul_zero, add_zero, add_zero]
    · change ρ t + χ t * (σ t - σ t) = ρ t
      rw [sub_self, mul_zero, add_zero]
  have hcs : ∀ t, a - 7 * η < t → t < a + η →
      ContDiffAt ℝ ∞ α t ∧ ContDiffAt ℝ ∞ σ t ∧ ContDiffAt ℝ ∞ β t ∧ ContDiffAt ℝ ∞ ρ t := by
    intro t h₁ h₂
    have h := hcore t (hd' t (hnear t ⟨h₁, h₂⟩)).1
    have hα' : ContDiffAt ℝ ∞ α t := h.fst
    have hσ' : ContDiffAt ℝ ∞ σ t := h.snd
    refine ⟨hα', hσ', hψs.contDiffAt.smul hα', ?_⟩
    exact ((contDiffAt_const.sub hψs.contDiffAt).mul
      (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const))).add (hψs.contDiffAt.mul hσ')
  have hHs : ∀ (v : E), v ∈ ball (0 : E) r → ∀ t < a + η, ContDiffAt ℝ ∞ H (v, t) := by
    intro v hv t ht
    by_cases h : a - 4 * η < t
    · have h₁ : a - 7 * η < t := by linarith
      obtain ⟨hα', hσ', hβ', hρ'⟩ := hcs t h₁ ht
      have hFz : ContDiffAt ℝ ∞ F (v, t) :=
        hF.contDiffAt (hO.mem_nhds (hFd v hv t (hd' t (hnear t ⟨h₁, ht⟩)).1))
      have s₂ : ContDiffAt ℝ ∞ (fun z : E × ℝ => z.2) (v, t) := contDiffAt_snd
      have cχ : ContDiffAt ℝ ∞ (fun z : E × ℝ => χ z.2) (v, t) := hχs.contDiffAt.comp (v, t) s₂
      have cβ : ContDiffAt ℝ ∞ (fun z : E × ℝ => β z.2) (v, t) :=
        ContDiffAt.comp (g := β) (f := fun z : E × ℝ => z.2) (v, t) hβ' s₂
      have cρ : ContDiffAt ℝ ∞ (fun z : E × ℝ => ρ z.2) (v, t) :=
        ContDiffAt.comp (g := ρ) (f := fun z : E × ℝ => z.2) (v, t) hρ' s₂
      have cα : ContDiffAt ℝ ∞ (fun z : E × ℝ => α z.2) (v, t) :=
        ContDiffAt.comp (g := α) (f := fun z : E × ℝ => z.2) (v, t) hα' s₂
      have cσ : ContDiffAt ℝ ∞ (fun z : E × ℝ => σ z.2) (v, t) :=
        ContDiffAt.comp (g := σ) (f := fun z : E × ℝ => z.2) (v, t) hσ' s₂
      have cA : ContDiffAt ℝ ∞ (fun z : E × ℝ => A z.1) (v, t) :=
        A.contDiff.contDiffAt.comp (v, t) contDiffAt_fst
      exact ((cβ.add ((contDiffAt_const.sub cχ).smul cA)).add (cχ.smul (hFz.fst.sub cα))).prodMk
        (cρ.add (cχ.mul (hFz.snd.sub cσ)))
    · have h₁ : t < a - 3 * η := by linarith [not_lt.1 h]
      have e : H =ᶠ[𝓝 (v, t)] fun z => (A z.1, m * (z.2 - t₀)) := by
        filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (Iio_mem_nhds h₁)]
          with z hz
        exact hearly z.1 z.2 (le_of_lt hz)
      refine ContDiffAt.congr_of_eventuallyEq ?_ e
      exact (A.contDiff.contDiffAt.comp (v, t) contDiffAt_fst).prodMk
        (contDiffAt_const.mul (contDiffAt_snd.sub contDiffAt_const))
  have hρd : ∀ t ∈ Ioo (a - 7 * η) (a + η), ∃ c, 0 < c ∧ HasDerivAt ρ c t := by
    intro t ht
    have h := hd' t (hnear t ht)
    have hσ' : HasDerivAt σ (Dt t).2 t := by
      have h₁ : HasFDerivAt F (fderiv ℝ F (0, t)) (0, t) :=
        ((hF.contDiffAt (hO.mem_nhds (hFd 0 (mem_ball_self hr) t h.1))).differentiableAt
          (by simp)).hasFDerivAt
      have h₂ := h₁.comp_hasDerivAt t ((hasDerivAt_const t (0 : E)).prodMk (hasDerivAt_id t))
      exact (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.comp_hasDerivAt t h₂
    have hψ' : HasDerivAt ψ (deriv ψ t) t := (hψs.differentiable (by simp) t).hasDerivAt
    have hψmono : Monotone ψ := fun x y hxy =>
      Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by positivity))
    have hψd : 0 ≤ deriv ψ t := hψmono.deriv_nonneg
    have hlin : HasDerivAt (fun s => m * (s - t₀)) m t := by
      simpa using ((hasDerivAt_id t).sub_const t₀).const_mul m
    have htot := ((hψ'.const_sub 1).mul hlin).add (hψ'.mul hσ')
    refine ⟨_, ?_, htot⟩
    have h₁ : 0 < (1 - ψ t) * m + ψ t * (Dt t).2 := by
      have p₀ : 0 ≤ ψ t := Real.smoothTransition.nonneg _
      have p₁ : ψ t ≤ 1 := Real.smoothTransition.le_one _
      rcases p₀.lt_or_eq with h₂ | h₂
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hm0.le) (mul_pos h₂ h.2.2.1)
      · rw [← h₂, sub_zero, one_mul, zero_mul, add_zero]
        exact hm0
    have h₂ : 0 ≤ deriv ψ t * (σ t - m * (t - t₀)) := by
      rcases le_or_gt t (a - 5 / 2 * η) with h₃ | h₃
      · refine mul_nonneg hψd (sub_nonneg.2 ?_)
        have h₄ : m * (t - t₀) ≤ m * (7 / 2 * η) :=
          mul_le_mul_of_nonneg_left (by linarith) hm0.le
        have h₅ : m * (7 / 2 * η) = 7 / 20 * ε := by
          rw [hm]
          field_simp
          ring
        have h₆ := h.2.2.2.2
        linarith
      · have e : ψ =ᶠ[𝓝 t] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds h₃] with s hs
          exact hψ1 s (le_of_lt hs)
        rw [e.deriv_eq, deriv_const, zero_mul]
    have e : -deriv ψ t * (m * (t - t₀)) + (1 - ψ t) * m +
        (deriv ψ t * σ t + ψ t * (Dt t).2) =
        ((1 - ψ t) * m + ψ t * (Dt t).2) + deriv ψ t * (σ t - m * (t - t₀)) := by ring
    rw [e]
    exact add_pos_of_pos_of_nonneg h₁ h₂
  have hinjH : ∀ t < a + η, Injective (fderiv ℝ H (0, t)) := by
    intro t ht
    by_cases h : t ≤ a - 4 * η
    · have h₁ : t < a - 3 * η := by linarith
      have e : H =ᶠ[𝓝 ((0 : E), t)] fun z => (A z.1, m * (z.2 - t₀)) := by
        filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (Iio_mem_nhds h₁)]
          with z hz
        exact hearly z.1 z.2 (le_of_lt hz)
      have hl : HasFDerivAt (fun z : E × ℝ => (A z.1, m * (z.2 - t₀)))
          (((A : E →L[ℝ] E).comp (ContinuousLinearMap.fst ℝ E ℝ)).prod
            (m • ContinuousLinearMap.snd ℝ E ℝ)) (0, t) :=
        (A.hasFDerivAt.comp ((0 : E), t) hasFDerivAt_fst).prodMk
          ((hasFDerivAt_snd.sub_const t₀).const_mul m)
      rw [e.fderiv_eq, hl.fderiv]
      intro x y hxy
      have h₂ : A x.1 = A y.1 := congrArg Prod.fst hxy
      have h₃ : m * x.2 = m * y.2 := congrArg Prod.snd hxy
      exact Prod.ext (A.injective h₂) (mul_left_cancel₀ hm0.ne' h₃)
    have h₁ : a - 7 * η < t := by linarith [not_le.1 h]
    have hq' := (hd' t (hnear t ⟨h₁, ht⟩))
    obtain ⟨hα', hσ', hβ', hρ'⟩ := hcs t h₁ ht
    obtain ⟨c, hc, hρc⟩ := hρd t ⟨h₁, ht⟩
    have hFd' : HasFDerivAt F (fderiv ℝ F (0, t)) (0, t) :=
      ((hF.contDiffAt (hO.mem_nhds (hFd 0 (mem_ball_self hr) t hq'.1))).differentiableAt
        (by simp)).hasFDerivAt
    have hHd : HasFDerivAt H (fderiv ℝ H (0, t)) (0, t) :=
      ((hHs 0 (mem_ball_self hr) t ht).differentiableAt (by simp)).hasFDerivAt
    have htime : fderiv ℝ H (0, t) (0, 1) = (deriv β t, c) := by
      have h₂ := hHd.comp_hasDerivAt t ((hasDerivAt_const t (0 : E)).prodMk (hasDerivAt_id t))
      have h₃ : HasDerivAt (fun s => H (0, s)) (deriv β t, c) t := by
        have e : (fun s => H (0, s)) = fun s => (β s, ρ s) := funext hcore0
        rw [e]
        exact (hβ'.differentiableAt (by simp)).hasDerivAt.prodMk hρc
      exact h₂.unique h₃
    have hspace : ∀ w : E, fderiv ℝ H (0, t) (w, 0) =
        ((1 - χ t) • A w + χ t • (Dv t w).1, χ t * (Dv t w).2) := by
      intro w
      have i : HasFDerivAt (fun v : E => ((v, t) : E × ℝ)) (ContinuousLinearMap.inl ℝ E ℝ) 0 :=
        hasFDerivAt_prodMk_left (0 : E) t
      have h₂ := HasFDerivAt.comp (g := H) (f := fun v : E => ((v, t) : E × ℝ)) (0 : E) hHd i
      have hG := HasFDerivAt.comp (g := F) (f := fun v : E => ((v, t) : E × ℝ)) (0 : E) hFd' i
      have h₃ : HasFDerivAt (fun v : E => H (v, t))
          (((1 - χ t) • (A : E →L[ℝ] E) + χ t • (ContinuousLinearMap.fst ℝ E ℝ).comp (Dv t)).prod
            (χ t • (ContinuousLinearMap.snd ℝ E ℝ).comp (Dv t))) 0 := by
        have k₁ := (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.comp (0 : E) hG
        have k₂ := (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.comp (0 : E) hG
        have j₁ := ((A.hasFDerivAt (x := (0 : E))).const_smul (1 - χ t)).const_add (β t)
        have j₂ := (k₁.sub_const (α t)).const_smul (χ t)
        have j₃ := ((k₂.sub_const (σ t)).const_mul (χ t)).const_add (ρ t)
        exact (j₁.add j₂).prodMk j₃
      exact DFunLike.congr_fun (h₂.unique h₃) w
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    obtain ⟨w, τ⟩ := z
    have e : ((w, τ) : E × ℝ) = (w, 0) + τ • ((0 : E), (1 : ℝ)) := by simp
    rw [e, map_add, map_smul, htime, hspace] at hz
    have z₁ : (1 - χ t) • A w + χ t • (Dv t w).1 + τ • deriv β t = 0 := congrArg Prod.fst hz
    have z₂ : χ t * (Dv t w).2 + τ * c = 0 := congrArg Prod.snd hz
    rcases le_or_gt t (a - 2 * η) with h₂ | h₂
    · have hχt := hχ0 t h₂
      rw [hχt, zero_mul, zero_add] at z₂
      have hτ : τ = 0 := (mul_eq_zero.1 z₂).resolve_right hc.ne'
      rw [hχt, hτ, sub_zero, one_smul, zero_smul, zero_smul, add_zero, add_zero] at z₁
      have hw : w = 0 := A.injective (z₁.trans (map_zero A).symm)
      rw [hw, hτ]
      rfl
    · have h₃ : ∀ᶠ s in 𝓝 t, ψ s = 1 := by
        filter_upwards [Ioi_mem_nhds (show a - 5 / 2 * η < t by linarith)] with s hs
        exact hψ1 s (le_of_lt hs)
      have hσd : HasDerivAt σ (Dt t).2 t := by
        have k := hFd'.comp_hasDerivAt t ((hasDerivAt_const t (0 : E)).prodMk (hasDerivAt_id t))
        exact (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.comp_hasDerivAt t k
      have hαd : HasDerivAt α (Dt t).1 t := by
        have k := hFd'.comp_hasDerivAt t ((hasDerivAt_const t (0 : E)).prodMk (hasDerivAt_id t))
        exact (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.comp_hasDerivAt t k
      have hc' : c = (Dt t).2 := by
        have k : ρ =ᶠ[𝓝 t] σ := by
          filter_upwards [h₃] with s hs
          change (1 - ψ s) * (m * (s - t₀)) + ψ s * σ s = σ s
          rw [hs, sub_self, zero_mul, one_mul, zero_add]
        exact hρc.unique (hσd.congr_of_eventuallyEq k)
      have hβ'' : deriv β t = (Dt t).1 := by
        have k : β =ᶠ[𝓝 t] α := by
          filter_upwards [h₃] with s hs
          change ψ s • α s = α s
          rw [hs, one_smul]
        exact (hαd.congr_of_eventuallyEq k).deriv
      rw [hc'] at z₂ hc
      rw [hβ''] at z₁
      have hτ : τ = -(χ t * (Dv t w).2) * (Dt t).2⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq₀ hc.ne']
        linear_combination z₂
      have hw : w = 0 := by
        refine (injective_iff_map_eq_zero _).1 (hq'.2.1 (χ t) (hχI t)) w ?_
        refine Eq.trans ?_ z₁
        change (1 - χ t) • A w +
          χ t • ((Dv t w).1 - (Dv t w).2 • ((Dt t).2⁻¹ • (Dt t).1)) = _
        rw [hτ, smul_sub, ← add_sub_assoc, sub_eq_add_neg, smul_smul, smul_smul, ← neg_smul]
        congr 2
        ring
      rw [hw, map_zero, Prod.snd_zero, mul_zero, neg_zero, zero_mul] at hτ
      rw [hw, hτ]
      rfl
  refine ⟨H, A, r, t₀, m, η, hr, hη0, hm0, by linarith, ?_, ?_, ?_, hinjH, ?_, ?_, ?_⟩
  · rintro ⟨v, t⟩ ⟨hv, ht⟩
    exact (hHs v hv t ht).contDiffWithinAt
  · intro v _ t ht
    exact hearly v t (by linarith)
  · intro v hv t ht
    have h₁ : a - 7 * η < t := by linarith [ht.1]
    refine ⟨hFd v hv t (hd' t (hnear t ⟨h₁, ht.2⟩)).1, ?_⟩
    have c₁ := hχ1 t (le_of_lt ht.1)
    have c₂ := hψ1 t (by linarith [ht.1])
    refine Prod.ext ?_ ?_
    · change ψ t • α t + (1 - χ t) • A v + χ t • ((F (v, t)).1 - α t) = (F (v, t)).1
      rw [c₁, c₂, one_smul, sub_self, zero_smul, add_zero, one_smul, add_sub_cancel]
    · change (1 - ψ t) * (m * (t - t₀)) + ψ t * σ t + χ t * ((F (v, t)).2 - σ t) = (F (v, t)).2
      rw [c₁, c₂, sub_self, zero_mul, zero_add, one_mul, one_mul, add_sub_cancel]
  · intro t ht
    rw [hcore0]
    change ψ t • α t ∈ N
    rcases le_or_gt t (a - 3 * η) with h | h
    · rw [hψ0 t h, zero_smul]
      exact mem_of_mem_nhds hN
    · have h₁ : a - 7 * η < t := by linarith
      have h₂ := mem_ball_zero_iff.1 (hd' t (hnear t ⟨h₁, ht.2⟩)).2.2.2.1
      refine heN (mem_ball_zero_iff.2 (lt_of_le_of_lt ?_ h₂))
      rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  · have e : (fun t => (H (0, t)).2) = ρ := funext fun t => congrArg Prod.snd (hcore0 t)
    rw [e]
    have key : ∀ t ∈ Icc t₀ a, ∃ c, 0 < c ∧ HasDerivAt ρ c t := fun t ht =>
      hρd t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht => ?_) fun t ht => ?_
    · obtain ⟨c, -, h⟩ := key t ht
      exact h.continuousAt.continuousWithinAt
    · obtain ⟨c, hc, h⟩ := key t (interior_subset ht)
      rw [h.deriv]
      exact hc
  · rw [hcore0]
    change (1 - ψ a) * (m * (a - t₀)) + ψ a * σ a = ε
    rw [hψ1 a (by linarith), sub_self, zero_mul, one_mul, zero_add, hsa]

end Novikov.HomotopySphere
