module

public import Novikov.StableHomeomorphism.PuncturedTorus
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.MetricSpace.Contracting

public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace Novikov

theorem exists_periodic_rescaling {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ (t : ℝ) (k : ℤ), φ (t + k) = φ t + k) ∧
      (∀ t : ℝ, |t| ≤ 3 / 8 → φ t = s * t) ∧ ∀ t, 0 < deriv φ t := by
  set w : ℝ → ℝ := fun t => expNegInvGlue (-Real.cos (2 * Real.pi * t) - 3 / 4) with hw
  have hws : ContDiff ℝ ∞ w :=
    expNegInvGlue.contDiff.comp
      ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).neg.sub contDiff_const)
  have hwc : Continuous w := hws.continuous
  have hw0 : ∀ t, 0 ≤ w t := fun t => expNegInvGlue.nonneg _
  have hwp : Function.Periodic w 1 := fun t => by
    simp only [hw, mul_add, mul_one, Real.cos_add_two_pi]
  have hwz : ∀ t : ℝ, |t| ≤ 3 / 8 → w t = 0 := by
    intro t ht
    refine expNegInvGlue.zero_of_nonpos ?_
    have h1 : Real.cos (2 * Real.pi * t) = Real.cos (2 * Real.pi * |t|) := by
      rw [← Real.cos_abs, abs_mul, abs_of_pos Real.two_pi_pos]
    have h2 : Real.cos (Real.pi - Real.pi / 4) ≤ Real.cos (2 * Real.pi * |t|) := by
      refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
      · linarith [Real.pi_pos]
      · nlinarith [mul_le_mul_of_nonneg_left ht Real.two_pi_pos.le]
    rw [Real.cos_pi_sub, Real.cos_pi_div_four] at h2
    have h3 : Real.sqrt 2 ≤ 3 / 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith
  set I : ℝ := ∫ t in (0 : ℝ)..1, w t
  have hI0 : 0 < I := by
    refine intervalIntegral.integral_pos zero_lt_one hwc.continuousOn (fun t _ => hw0 t)
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, expNegInvGlue.pos_of_pos ?_⟩
    have h : 2 * Real.pi * (1 / 2) = Real.pi := by ring
    rw [h, Real.cos_pi]
    norm_num
  set φ : ℝ → ℝ := fun t => s * t + (1 - s) / I * ∫ u in (0 : ℝ)..t, w u with hφ
  have hd : ∀ t, HasDerivAt φ (s + (1 - s) / I * w t) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => s * t) s t := by
      simpa using (hasDerivAt_id t).const_mul s
    exact h1.add ((hwc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul _)
  have hde : deriv φ = fun t => s + (1 - s) / I * w t := funext fun t => (hd t).deriv
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · refine contDiff_infty_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, ?_⟩
    rw [hde]
    exact contDiff_const.add (contDiff_const.mul hws)
  · intro t k
    have hint : ∀ a b : ℝ, IntervalIntegrable w MeasureTheory.volume a b :=
      fun a b => hwc.intervalIntegrable a b
    have h1 : (∫ u in t..t + (k : ℝ), w u) = k * I := by
      have h2 := hwp.intervalIntegral_add_zsmul_eq k t hint
      rw [zsmul_eq_mul, zsmul_eq_mul, mul_one] at h2
      rw [h2, hwp.intervalIntegral_add_eq t 0, zero_add]
    have h3 := intervalIntegral.integral_add_adjacent_intervals (hint 0 t) (hint t (t + k))
    simp only [hφ]
    rw [← h3, h1]
    field_simp
    ring
  · intro t ht
    have h : (∫ u in (0 : ℝ)..t, w u) = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_).trans
        intervalIntegral.integral_zero
      refine hwz u ?_
      have h1 := abs_sub_left_of_mem_uIcc hu
      rw [sub_zero, sub_zero] at h1
      exact h1.trans ht
    simp only [hφ, h, mul_zero, add_zero]
  · intro t
    rw [hde]
    exact add_pos_of_pos_of_nonneg hs0 (mul_nonneg (div_nonneg (sub_nonneg.mpr hs1) hI0.le) (hw0 t))

theorem exists_diffeomorph_of_fderiv_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {R : E → E} (hR : ContDiff ℝ ∞ R)
    (hR0 : R 0 = 0) (hdR0 : fderiv ℝ R 0 = 0) :
    ∃ δ > 0, ∀ s : ℝ, 0 < s → s ≤ δ → ∃ h : E → E, ContDiff ℝ ∞ h ∧
      (∀ z, Function.Injective (fderiv ℝ h z)) ∧
      ∀ x : E, ‖x‖ ≤ 1 / 4 → h (x + s⁻¹ • R (s • x)) = x := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let χ : ContDiffBump (0 : E) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hχs : ContDiff ℝ ∞ χ := χ.contDiff
  obtain ⟨C, hC⟩ := (χ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hχs.continuous_fderiv (by simp))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set ε : ℝ := (2 * (1 + C))⁻¹ with hε
  have hε0 : 0 < ε := by positivity
  have hdR : Continuous (fderiv ℝ R) := hR.continuous_fderiv (by simp)
  obtain ⟨δ, hδ, hδR⟩ := Metric.continuousAt_iff.mp (hdR.continuousAt (x := 0)) ε hε0
  refine ⟨δ, hδ, fun s hs0 hsδ => ?_⟩
  have hdRb : ∀ y ∈ ball (0 : E) δ, ‖fderiv ℝ R y‖ ≤ ε := by
    intro y hy
    have h := hδR (mem_ball.mp hy)
    rw [hdR0, dist_zero_right] at h
    exact h.le
  have hRb : ∀ y ∈ ball (0 : E) δ, ‖R y‖ ≤ ε * ‖y‖ := by
    intro y hy
    have h := (convex_ball (0 : E) δ).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hR.differentiable (by simp)) z) hdRb (mem_ball_self hδ) hy
    rwa [hR0, sub_zero, sub_zero] at h
  set u : E → E := fun x => χ x • (s⁻¹ • R (s • x)) with hu
  have hus : ContDiff ℝ ∞ u :=
    hχs.smul ((hR.comp (contDiff_id.const_smul s)).const_smul s⁻¹)
  have hdu : ∀ x, ‖fderiv ℝ u x‖ ≤ 1 / 2 := by
    intro x
    by_cases hx : ‖x‖ ≤ 1 / 2
    · have hsx : s • x ∈ ball (0 : E) δ := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs0.le]
        have h1 := mul_le_mul hsδ hx (norm_nonneg x) hδ.le
        linarith
      have h1 : HasFDerivAt (fun x : E => s • x) (s • ContinuousLinearMap.id ℝ E) x :=
        (hasFDerivAt_id x).const_smul s
      have h2 : HasFDerivAt (fun x => s⁻¹ • R (s • x)) (fderiv ℝ R (s • x)) x := by
        have h3 := (((hR.differentiable (by simp)) (s • x)).hasFDerivAt.comp x h1).const_smul s⁻¹
        refine h3.congr_fderiv ?_
        rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, smul_smul,
          inv_mul_cancel₀ hs0.ne', one_smul]
      have h4 : HasFDerivAt χ (fderiv ℝ χ x) x :=
        ((hχs.differentiable (by simp)) x).hasFDerivAt
      have h5 : HasFDerivAt u
          (χ x • fderiv ℝ R (s • x) + (fderiv ℝ χ x).smulRight (s⁻¹ • R (s • x))) x := h4.smul h2
      rw [h5.fderiv]
      have h6 : ‖χ x • fderiv ℝ R (s • x)‖ ≤ ε := by
        rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
        exact (mul_le_mul χ.le_one (hdRb _ hsx) (norm_nonneg _) zero_le_one).trans
          (one_mul ε).le
      have h7 : ‖s⁻¹ • R (s • x)‖ ≤ ε * ‖x‖ := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hs0.le, inv_mul_le_iff₀ hs0]
        refine (hRb _ hsx).trans (le_of_eq ?_)
        rw [norm_smul, Real.norm_of_nonneg hs0.le]
        ring
      have h8 : ‖(fderiv ℝ χ x).smulRight (s⁻¹ • R (s • x))‖ ≤ C * ε := by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        refine mul_le_mul (hC x) (h7.trans ?_) (norm_nonneg _) hC0
        exact (mul_le_mul_of_nonneg_left (hx.trans (by norm_num)) hε0.le).trans (mul_one ε).le
      refine (norm_add_le _ _).trans ((add_le_add h6 h8).trans (le_of_eq ?_))
      rw [hε]
      field_simp
    · have h1 : u =ᶠ[𝓝 x] fun _ => 0 := by
        have h2 : ∀ᶠ y : E in 𝓝 x, 1 / 2 < ‖y‖ :=
          continuous_norm.continuousAt.eventually_const_lt (not_le.mp hx)
        filter_upwards [h2] with y hy
        have h3 : χ y = 0 := χ.zero_of_le_dist (by rw [dist_zero_right]; exact hy.le)
        simp only [hu, h3, zero_smul]
      rw [h1.fderiv_eq, fderiv_fun_const]
      simp
  have hul : LipschitzWith (1 / 2) u := by
    refine lipschitzWith_of_nnnorm_fderiv_le (hus.differentiable (by simp)) fun x => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    exact (hdu x).trans_eq (by norm_num)
  set k : E → E := fun x => x + u x with hk
  have hks : ContDiff ℝ ∞ k := contDiff_id.add hus
  have hanti : ∀ x y, dist x y ≤ 2 * dist (k x) (k y) := by
    intro x y
    have h1 := hul.dist_le_mul x y
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h1
    have h2 : dist x y ≤ dist (k x) (k y) + dist (u x) (u y) := by
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
      have h3 : x - y = (k x - k y) - (u x - u y) := by
        simp only [hk]
        abel
      rw [h3]
      exact norm_sub_le _ _
    linarith
  have hinj : Function.Injective k := by
    intro x y hxy
    have h := hanti x y
    rw [hxy, dist_self, mul_zero] at h
    exact dist_le_zero.mp h
  have hsurj : Function.Surjective k := by
    intro y
    have hc : ContractingWith (1 / 2) fun x => y - u x := by
      refine ⟨?_, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
      · rw [← NNReal.coe_lt_coe]
        norm_num
      · rw [dist_sub_left]
        exact hul.dist_le_mul a b
    refine ⟨hc.fixedPoint _, ?_⟩
    have h : y - u (hc.fixedPoint _) = hc.fixedPoint _ := hc.fixedPoint_isFixedPt
    simp only [hk]
    conv_lhs => arg 1; rw [← h]
    exact sub_add_cancel _ _
  set e : E ≃ E := Equiv.ofBijective k ⟨hinj, hsurj⟩
  have hsymm : Continuous e.symm := by
    refine (LipschitzWith.of_dist_le_mul (K := 2) fun a b => ?_).continuous
    have h := hanti (e.symm a) (e.symm b)
    have h1 : ∀ c, k (e.symm c) = c := fun c => e.apply_symm_apply c
    rwa [h1, h1] at h
  set K : E ≃ₜ E := { e with
    continuous_toFun := hks.continuous
    continuous_invFun := hsymm }
  have hDk : ∀ x, HasFDerivAt k (ContinuousLinearMap.id ℝ E + fderiv ℝ u x) x := fun x =>
    (hasFDerivAt_id x).add ((hus.differentiable (by simp)) x).hasFDerivAt
  have hDkinj : ∀ x, Function.Injective (ContinuousLinearMap.id ℝ E + fderiv ℝ u x) := by
    intro x
    refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
    rw [add_apply, ContinuousLinearMap.id_apply] at hz
    have h1 : ‖z‖ ≤ 1 / 2 * ‖z‖ := by
      conv_lhs => rw [eq_neg_of_add_eq_zero_left hz, norm_neg]
      exact ((fderiv ℝ u x).le_opNorm z).trans
        (mul_le_mul_of_nonneg_right (hdu x) (norm_nonneg _))
    exact norm_le_zero_iff.mp (by linarith)
  let D : E → E ≃L[ℝ] E := fun x =>
    (LinearEquiv.ofInjectiveEndo
      (ContinuousLinearMap.id ℝ E + fderiv ℝ u x : E →L[ℝ] E).toLinearMap
      (hDkinj x)).toContinuousLinearEquiv
  have hKs : ContDiff ℝ ∞ K.symm :=
    K.contDiff_symm (f₀' := D) (fun x => (hDk x).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl))
      hks
  refine ⟨K.symm, hKs, fun z => ?_, fun x hx => ?_⟩
  · have h1 := ((hks.differentiable (by simp)) (K.symm z)).hasFDerivAt.comp z
      ((hKs.differentiable (by simp)) z).hasFDerivAt
    have h2 : k ∘ K.symm = id := funext fun c => K.apply_symm_apply c
    rw [h2] at h1
    have h3 := h1.unique (hasFDerivAt_id z)
    intro a b hab
    have h4 := DFunLike.congr_fun h3 a
    have h5 := DFunLike.congr_fun h3 b
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h4 h5
    rw [← h4, ← h5, hab]
  · have h1 : χ x = 1 := χ.one_of_mem_closedBall (by rwa [mem_closedBall_zero_iff])
    have h2 : k x = x + s⁻¹ • R (s • x) := by simp only [hk, hu, h1, one_smul]
    rw [← h2]
    exact K.symm_apply_apply x

theorem exists_handle_immersion (n : ℕ) (hn : 0 < n) :
    ∃ α : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContDiff ℝ ∞ α ∧
      (∀ (y : EuclideanSpace ℝ (Fin n)) (v : Fin n → ℤ),
        α (y + WithLp.toLp 2 (fun i => 8 * (v i : ℝ))) = α y) ∧
      (∀ y : EuclideanSpace ℝ (Fin n), (∃ i, |y i - 8 * (round (y i / 8) : ℝ)| ≤ 3) →
        Function.Injective (fderiv ℝ α y)) ∧
      (∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ ≤ 2 → α y = y) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨η, hη, α₀, hα₀, hper, himm⟩ := exists_puncturedTorus_immersion m
  set c : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] (Fin (m + 1) → ℝ) :=
    EuclideanSpace.equiv (Fin (m + 1)) ℝ
  set f : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun z => c.symm (α₀ (c z)) with hf
  have hfs : ContDiff ℝ ∞ f := c.symm.contDiff.comp (hα₀.comp c.contDiff)
  have hDf : ∀ z, HasFDerivAt f
      ((c.symm : (Fin (m + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))).comp
        ((fderiv ℝ α₀ (c z)).comp
          (c : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] (Fin (m + 1) → ℝ)))) z := fun z =>
    c.symm.hasFDerivAt.comp z
      (((hα₀.differentiable (by simp)) (c z)).hasFDerivAt.comp z c.hasFDerivAt)
  have hfinj : ∀ z, NearInteger η (c z) → Function.Injective (fderiv ℝ f z) := by
    intro z hz
    rw [(hDf z).fderiv]
    exact c.symm.injective.comp ((himm _ hz).comp c.injective)
  have h0 : NearInteger η (c 0) := ⟨0, by simpa using hη.le⟩
  set L : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ f 0).toLinearMap
      (hfinj 0 h0)).toContinuousLinearEquiv
  have hLf : (L : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) =
      fderiv ℝ f 0 := ContinuousLinearMap.ext fun _ => rfl
  set R : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun z => L.symm (f z - f 0) - z with hR
  have hRs : ContDiff ℝ ∞ R :=
    (L.symm.contDiff.comp (hfs.sub contDiff_const)).sub contDiff_id
  have hR0 : R 0 = 0 := by simp only [hR, sub_self, map_zero]
  have hdR0 : fderiv ℝ R 0 = 0 := by
    have h1 : HasFDerivAt R
        ((L.symm : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))).comp
          (fderiv ℝ f 0) - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 1)))) 0 :=
      (L.symm.hasFDerivAt.comp 0
        (((hfs.differentiable (by simp)) 0).hasFDerivAt.sub_const (f 0))).sub (hasFDerivAt_id 0)
    rw [h1.fderiv, ← hLf, ContinuousLinearEquiv.coe_symm_comp_coe, sub_self]
  obtain ⟨δ, hδ, hdiff⟩ := exists_diffeomorph_of_fderiv_zero hRs hR0 hdR0
  set s : ℝ := min (min δ η) 1
  have hs0 : 0 < s := lt_min (lt_min hδ hη) one_pos
  have hsδ : s ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hsη : s ≤ η := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨h, hhs, hhinj, hhx⟩ := hdiff s hs0 hsδ
  obtain ⟨φ, hφs, hφp, hφl, hφd⟩ := exists_periodic_rescaling hs0 (min_le_right _ _)
  set Ψ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun x => WithLp.toLp 2 fun i => φ (x i)
  have hΨs : ContDiff ℝ ∞ Ψ :=
    contDiff_euclidean.mpr fun i => hφs.comp (contDiff_piLp_apply 2)
  have hΨinj : ∀ x, Function.Injective (fderiv ℝ Ψ x) := by
    intro x
    refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
    ext i
    have h1 : HasFDerivAt (fun x => Ψ x i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ Ψ x)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
        ((hΨs.differentiable (by simp)) x).hasFDerivAt
    have h2 : HasFDerivAt (fun x => Ψ x i)
        (deriv φ (x i) • EuclideanSpace.proj (𝕜 := ℝ) i) x :=
      ((hφs.differentiable (by simp)) (x i)).hasDerivAt.comp_hasFDerivAt x
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    have h3 := DFunLike.congr_fun (h1.unique h2) z
    rw [ContinuousLinearMap.comp_apply, hz, map_zero, smul_apply,
      smul_eq_mul] at h3
    exact (mul_eq_zero.mp h3.symm).resolve_left (hφd _).ne'
  set α : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun y => (8 : ℝ) • h (s⁻¹ • L.symm (f (Ψ ((8 : ℝ)⁻¹ • y)) - f 0)) with hα
  have hin : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin (m + 1)) =>
      s⁻¹ • L.symm (f (Ψ ((8 : ℝ)⁻¹ • y)) - f 0) :=
    (L.symm.contDiff.comp
      ((hfs.comp (hΨs.comp (contDiff_id.const_smul (8 : ℝ)⁻¹))).sub
        contDiff_const)).const_smul s⁻¹
  refine ⟨α, (hhs.comp hin).const_smul (8 : ℝ), ?_, ?_, ?_⟩
  · intro y v
    have h1 : f (Ψ ((8 : ℝ)⁻¹ • (y + WithLp.toLp 2 fun i => 8 * (v i : ℝ)))) =
        f (Ψ ((8 : ℝ)⁻¹ • y)) := by
      have h2 : c (Ψ ((8 : ℝ)⁻¹ • (y + WithLp.toLp 2 fun i => 8 * (v i : ℝ)))) =
          c (Ψ ((8 : ℝ)⁻¹ • y)) + fun i => (v i : ℝ) := by
        funext i
        change φ ((8 : ℝ)⁻¹ * (y i + 8 * (v i : ℝ))) = φ ((8 : ℝ)⁻¹ * y i) + v i
        rw [mul_add, inv_mul_cancel_left₀ (by norm_num : (8 : ℝ) ≠ 0), hφp]
      simp only [hf]
      rw [h2, hper]
    simp only [hα, h1]
  · rintro y ⟨i, hi⟩
    set x : EuclideanSpace ℝ (Fin (m + 1)) := (8 : ℝ)⁻¹ • y
    have hnear : NearInteger η (c (Ψ x)) := by
      refine ⟨i, ?_⟩
      change |φ (x i) - round (φ (x i))| ≤ η
      set k : ℤ := round (y i / 8)
      set t : ℝ := x i - k with ht
      have hxi : x i = y i / 8 := by
        change (8 : ℝ)⁻¹ * y i = y i / 8
        ring
      have ht8 : |t| ≤ 3 / 8 := by
        have h1 : t = (y i - 8 * (k : ℝ)) / 8 := by
          rw [ht, hxi]
          ring
        rw [h1, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        exact div_le_div_of_nonneg_right hi (by norm_num)
      have h2 : φ (x i) = s * t + k := by
        have h3 : x i = t + k := by rw [ht, sub_add_cancel]
        rw [h3, hφp, hφl t ht8]
      refine (round_le (φ (x i)) k).trans ?_
      rw [h2, add_sub_cancel_right, abs_mul, abs_of_pos hs0]
      exact (mul_le_mul_of_nonneg_left (ht8.trans (by norm_num)) hs0.le).trans
        ((mul_one s).le.trans hsη)
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (m + 1)) => (8 : ℝ)⁻¹ • y)
        ((8 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 1)))) y :=
      (hasFDerivAt_id y).const_smul (8 : ℝ)⁻¹
    have h2 := ((hfs.differentiable (by simp)) (Ψ x)).hasFDerivAt.comp y
      (((hΨs.differentiable (by simp)) x).hasFDerivAt.comp y h1)
    have h3 := (L.symm.hasFDerivAt.comp y (h2.sub_const (f 0))).const_smul s⁻¹
    have h4 := (((hhs.differentiable (by simp)) _).hasFDerivAt.comp y h3).const_smul (8 : ℝ)
    have h5 : HasFDerivAt α _ y := h4
    rw [h5.fderiv]
    intro a b hab
    have h6 := smul_right_injective (EuclideanSpace ℝ (Fin (m + 1)))
      (by norm_num : (8 : ℝ) ≠ 0) hab
    have h7 := hhinj _ h6
    have h8 := smul_right_injective (EuclideanSpace ℝ (Fin (m + 1))) (inv_ne_zero hs0.ne') h7
    have h9 := hΨinj x (hfinj _ hnear (L.symm.injective h8))
    exact smul_right_injective (EuclideanSpace ℝ (Fin (m + 1)))
      (inv_ne_zero (by norm_num : (8 : ℝ) ≠ 0)) h9
  · intro y hy
    set x : EuclideanSpace ℝ (Fin (m + 1)) := (8 : ℝ)⁻¹ • y with hx
    have hxn : ‖x‖ ≤ 1 / 4 := by
      rw [hx, norm_smul, norm_inv, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
      linarith
    have h1 : Ψ x = s • x := by
      ext i
      change φ (x i) = s * x i
      refine hφl _ ?_
      have h2 : |x i| ≤ ‖x‖ := by
        rw [← Real.norm_eq_abs]
        exact PiLp.norm_apply_le x i
      exact h2.trans (hxn.trans (by norm_num))
    have h3 : s⁻¹ • L.symm (f (Ψ x) - f 0) = x + s⁻¹ • R (s • x) := by
      simp only [hR, h1]
      rw [smul_sub, inv_smul_smul₀ hs0.ne', add_sub_cancel]
    simp only [hα, ← hx]
    rw [h3, hhx x hxn, hx, smul_inv_smul₀ (by norm_num : (8 : ℝ) ≠ 0)]

end Novikov
