module

public import Novikov.SmoothCobordism.Basic
public import Novikov.Fibering.ChapterVI.Flows
public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Bundle
open Novikov.SmoothCobordism
open scoped Manifold ContDiff

namespace Novikov.EndGlue

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {W : Type u} [TopologicalSpace W] [ChartedSpace E W] [IsManifold 𝓘(ℝ, E) ∞ W]

theorem exists_localFlow {v : Π x : W, TangentSpace 𝓘(ℝ, E) x}
    (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E) W))
    (p : W) : ∃ U ∈ 𝓝 p, ∃ ε > (0 : ℝ), ∃ Θ : W → ℝ → W,
      ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ (fun z : W × ℝ => Θ z.1 z.2) (U ×ˢ Ioo (-ε) ε) ∧
        ∀ x ∈ U, Θ x 0 = x ∧ IsMIntegralCurveOn (Θ x) v (Ioo (-ε) ε) := by
  set z₀ := extChartAt 𝓘(ℝ, E) p p with hz₀
  have htm : (extChartAt 𝓘(ℝ, E) p).target ∈ 𝓝 z₀ := by
    have h := extChartAt_target_mem_nhdsWithin (I := 𝓘(ℝ, E)) p
    rwa [modelWithCornersSelf_coe, range_id, nhdsWithin_univ] at h
  obtain ⟨r, hr, hgood⟩ := Metric.mem_nhds_iff.1 htm
  set χ : ContDiffBump z₀ := ⟨r / 4, r / 2, by linarith, by linarith⟩ with hχ
  set G : E → E := fun w => χ w • Fibering.ChapterVI.chartField v p w with hG
  have hout : ∀ w ∉ closedBall z₀ (r / 2), G w = 0 := by
    intro w hw
    have : χ w = 0 := χ.zero_of_le_dist (le_of_lt (not_le.1 hw))
    simp [hG, this]
  have hGs : ContDiff ℝ ∞ G := by
    refine contDiff_iff_contDiffAt.2 fun w => ?_
    by_cases hw : w ∈ ball z₀ r
    · exact χ.contDiffAt.smul ((Fibering.ChapterVI.contDiffOn_chartField hv p).contDiffAt
        (mem_of_superset (isOpen_ball.mem_nhds hw) hgood))
    · have hw' : w ∉ closedBall z₀ (r / 2) := fun hc =>
        hw (closedBall_subset_ball (by linarith) hc)
      have he : G =ᶠ[𝓝 w] fun _ => 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hw'] with y hy using hout y hy
      exact contDiffAt_const.congr_of_eventuallyEq he
  refine Fibering.ChapterVI.exists_localFlow_of_extension p (r := r / 4) (by linarith)
    (fun w hw => hgood (ball_subset_ball (by linarith) hw.1)) hGs
    (HasCompactSupport.intro (isCompact_closedBall z₀ (r / 2)) hout) (fun w hw => ?_)
    (fun _ _ _ t => by simp)
  change χ w • Fibering.ChapterVI.chartField v p w = Fibering.ChapterVI.chartField v p w
  rw [χ.one_of_mem_closedBall (ball_subset_closedBall hw.1), one_smul]

variable [T2Space W]

theorem exists_vectorField_mfderiv_eq_one {F : W → ℝ} (hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ F)
    [SigmaCompactSpace W] (hsub : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) F x ≠ 0) :
    ∃ v : Π x : W, TangentSpace 𝓘(ℝ, E) x,
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
          (fun x => (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E) W)) ∧
        ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) F x (v x) = (1 : ℝ) := by
  let t : Π x : W, Set (TangentSpace 𝓘(ℝ, E) x) := fun x =>
    {w | mfderiv 𝓘(ℝ, E) 𝓘(ℝ) F x w = (1 : ℝ)}
  have ht : ∀ x, Convex ℝ (t x) := by
    intro x w₁ h₁ w₂ h₂ a b _ _ hab
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ) F x (a • w₁ + b • w₂) = (1 : ℝ)
    have e : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) F x (a • w₁ + b • w₂) =
        a • mfderiv 𝓘(ℝ, E) 𝓘(ℝ) F x w₁ + b • mfderiv 𝓘(ℝ, E) 𝓘(ℝ) F x w₂ := by
      rw [map_add, map_smul, map_smul]
    rw [e, show mfderiv 𝓘(ℝ, E) 𝓘(ℝ) F x w₁ = (1 : ℝ) from h₁,
      show mfderiv 𝓘(ℝ, E) 𝓘(ℝ) F x w₂ = (1 : ℝ) from h₂]
    change a * 1 + b * 1 = (1 : ℝ)
    rw [mul_one, mul_one, hab]
  have hloc : ∀ x₀ : W, ∃ U ∈ 𝓝 x₀, ∃ s : (x : W) → TangentSpace 𝓘(ℝ, E) x,
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
          (fun x => (⟨x, s x⟩ : TangentBundle 𝓘(ℝ, E) W)) U ∧ ∀ y ∈ U, s y ∈ t y := by
    intro x₀
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : TangentSpace 𝓘(ℝ, E) x₀,
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ) F x₀ v₀ ≠ (0 : ℝ) := by
      by_contra h
      push Not at h
      exact hsub x₀ (ContinuousLinearMap.ext fun w => h w)
    set e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ with he
    have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
    obtain ⟨w, hw⟩ : ∃ w : E, e.symm x₀ w = v₀ := ⟨_, e.symm_apply_apply_mk hx₀ v₀⟩
    set V : (x : W) → TangentSpace 𝓘(ℝ, E) x := fun y => e.symm y w with hV
    have hVs : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        (fun x => (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) W)) e.baseSet := by
      refine (e.contMDiffOn_section_baseSet_iff (IB := 𝓘(ℝ, E))).2 ?_
      refine (contMDiffOn_const (c := w)).congr fun y hy => ?_
      exact congrArg Prod.snd (e.apply_mk_symm hy w)
    set h : W → ℝ := fun y => (tangentMap 𝓘(ℝ, E) 𝓘(ℝ) F ⟨y, V y⟩).2 with hh
    have hhs : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ h e.baseSet :=
      (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ)).comp_contMDiffOn
        ((hF.contMDiff_tangentMap (m := ∞) (by simp)).comp_contMDiffOn hVs)
    have h₀ : h x₀ ≠ 0 := by
      change mfderiv 𝓘(ℝ, E) 𝓘(ℝ) F x₀ (V x₀) ≠ (0 : ℝ)
      rw [show V x₀ = v₀ from hw]
      exact hv₀
    set U := e.baseSet ∩ h ⁻¹' {0}ᶜ with hU
    have hUo : IsOpen U := hhs.continuousOn.isOpen_inter_preimage e.open_baseSet
      isClosed_singleton.isOpen_compl
    refine ⟨U, hUo.mem_nhds ⟨hx₀, h₀⟩, fun y => (h y)⁻¹ • V y, ?_, fun y hy => ?_⟩
    · exact ContMDiffOn.smul_section (I := 𝓘(ℝ, E))
        ((hhs.mono inter_subset_left).inv₀ fun y hy => hy.2) (hVs.mono inter_subset_left)
    · change mfderiv 𝓘(ℝ, E) 𝓘(ℝ) F y ((h y)⁻¹ • V y) = (1 : ℝ)
      have e1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) F y ((h y)⁻¹ • V y) =
          (h y)⁻¹ • mfderiv 𝓘(ℝ, E) 𝓘(ℝ) F y (V y) := map_smul _ _ _
      rw [e1]
      change (h y)⁻¹ * h y = 1
      exact inv_mul_cancel₀ hy.2
  obtain ⟨v, hv⟩ := exists_contMDiffSection_forall_mem_convex_of_local (I := 𝓘(ℝ, E))
    (n := (⊤ : ℕ∞)) (F_fiber := E) (TangentSpace 𝓘(ℝ, E)) t ht hloc
  exact ⟨v, v.contMDiff, hv⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ W] [T2Space W] in
theorem hasDerivAt_comp_integralCurve {v : Π x : W, TangentSpace 𝓘(ℝ, E) x} {F : W → ℝ}
    (hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ F) {γ : ℝ → W} {s : ℝ}
    (hγ : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, E) γ s ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ s)))) {c : ℝ}
    (hc : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) F (γ s) (v (γ s)) = c) : HasDerivAt (F ∘ γ) c s := by
  let A : ℝ →L[ℝ] ℝ := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ) F (γ s)).comp
    ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ s)))
  have h1 : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (F ∘ γ) s A :=
    ((hF (γ s)).mdifferentiableAt (by simp)).hasMFDerivAt.comp s hγ
  have h2 : HasFDerivAt (F ∘ γ) A s := hasMFDerivAt_iff_hasFDerivAt.1 h1
  refine h2.hasDerivAt.congr_deriv ?_
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ) F (γ s) ((1 : ℝ) • v (γ s)) = c
  rw [one_smul]
  exact hc

theorem exists_integralCurve_of_proper {F : W → ℝ} (hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ F)
    [SigmaCompactSpace W] (hproper : ∀ a b, IsCompact (F ⁻¹' Icc a b))
    {v : Π x : W, TangentSpace 𝓘(ℝ, E) x}
    (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E) W))
    (h1 : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) F x (v x) = (1 : ℝ)) (x : W) :
    ∃ γ : ℝ → W, γ 0 = x ∧ IsMIntegralCurve γ v := by
  have : LocallyCompactSpace W := ChartedSpace.locallyCompactSpace E W
  have hv1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      fun x => (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E) W) := hv.of_le (by simp)
  refine (exists_isMIntegralCurve_iff_exists_isMIntegralCurveOn_Ioo hv1 x).2 fun a => ?_
  set N : ℝ := |F x| + |a| with hN
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset (hproper (-N) N)
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_of_isClosed (I := 𝓘(ℝ, E))
    (n := (⊤ : ℕ∞)) isOpen_interior.isClosed_compl (hproper (-N) N).isClosed
    (disjoint_compl_left_iff_subset.2 hKL)
  set w : Π x : W, TangentSpace 𝓘(ℝ, E) x := fun y => χ y • v y with hw
  have hws : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      fun x => (⟨x, w x⟩ : TangentBundle 𝓘(ℝ, E) W) :=
    χ.contMDiff.smul_section hv
  have hloc := exists_localFlow hws
  choose U hU ε hε Θ _ hΘ using hloc
  obtain ⟨t, -, ht⟩ := hL.elim_nhds_subcover U fun p _ => hU p
  obtain ⟨e, he, hle⟩ : ∃ e > (0 : ℝ), ∀ p ∈ t, e ≤ ε p := by
    have aux : ∀ s : Finset W, ∃ e > (0 : ℝ), ∀ p ∈ s, e ≤ ε p := by
      classical
      intro s
      induction s using Finset.induction with
      | empty => exact ⟨1, one_pos, by simp⟩
      | insert a s _ ih =>
        obtain ⟨e, he, h⟩ := ih
        refine ⟨min e (ε a), lt_min he (hε a), fun p hp => ?_⟩
        rcases Finset.mem_insert.1 hp with rfl | hp
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (h p hp)
    exact aux t
  have hcurve : ∀ y : W, ∃ γ : ℝ → W, γ 0 = y ∧ IsMIntegralCurveOn γ w (Ioo (-e) e) := by
    intro y
    by_cases hy : y ∈ L
    · have := ht hy
      simp only [mem_iUnion, exists_prop] at this
      obtain ⟨p, hp, hyp⟩ := this
      exact ⟨Θ p y, (hΘ p y hyp).1,
        (hΘ p y hyp).2.mono (Ioo_subset_Ioo (neg_le_neg (hle p hp)) (hle p hp))⟩
    · have h0 : w y = 0 := by
        have : χ y = 0 := hχ0 fun h => hy (interior_subset h)
        change χ y • v y = 0
        rw [this, zero_smul]
      exact ⟨fun _ => y, rfl, (isMIntegralCurve_const h0).isMIntegralCurveOn _⟩
  obtain ⟨γ, hγ0, hγ⟩ := exists_isMIntegralCurve_of_isMIntegralCurveOn
    (hws.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)) he hcurve x
  refine ⟨γ, hγ0, ?_⟩
  have hder : ∀ s, HasDerivAt (F ∘ γ) (χ (γ s)) s := fun s => by
    refine hasDerivAt_comp_integralCurve (v := w) hF (hγ s) ?_
    have e1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) F (γ s) (w (γ s)) =
        χ (γ s) • mfderiv 𝓘(ℝ, E) 𝓘(ℝ) F (γ s) (v (γ s)) := map_smul _ _ _
    rw [e1, h1]
    change χ (γ s) * 1 = χ (γ s)
    rw [mul_one]
  intro s hs
  have hsa : |s| ≤ |a| := (abs_lt.2 hs).le.trans (le_abs_self a)
  have hbound : ‖(F ∘ γ) s - (F ∘ γ) 0‖ ≤ 1 * ‖s - 0‖ := by
    refine convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ => (hder r).hasDerivWithinAt) (fun r _ => ?_) (mem_univ _) (mem_univ _)
    rw [Real.norm_of_nonneg (hχ _).1]
    exact (hχ _).2
  rw [sub_zero, one_mul, Real.norm_eq_abs, Real.norm_eq_abs, comp_apply, comp_apply,
    hγ0] at hbound
  have hmem : γ s ∈ F ⁻¹' Icc (-N) N := by
    have h2 : |F (γ s)| ≤ N := by
      have h3 := abs_sub_abs_le_abs_sub (F (γ s)) (F x)
      linarith
    exact abs_le.1 h2
  have h3 : w (γ s) = v (γ s) := by
    change χ (γ s) • v (γ s) = v (γ s)
    rw [show χ (γ s) = 1 from hχ1 hmem, one_smul]
  have h4 := hγ s
  rw [h3] at h4
  exact h4.hasMFDerivWithinAt

theorem exists_flow_of_proper {F : W → ℝ} (hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ F)
    [SigmaCompactSpace W] (hproper : ∀ a b, IsCompact (F ⁻¹' Icc a b))
    (hsub : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) F x ≠ 0) :
    ∃ Ψ : W → ℝ → W, ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ (fun z : W × ℝ => Ψ z.1 z.2) ∧
      (∀ x, Ψ x 0 = x) ∧ (∀ x s t, Ψ (Ψ x s) t = Ψ x (s + t)) ∧ ∀ x t, F (Ψ x t) = F x + t := by
  obtain ⟨v, hv, h1⟩ := exists_vectorField_mfderiv_eq_one hF hsub
  choose Ψ h0 hΨ using exists_integralCurve_of_proper hF hproper hv h1
  have hv1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      fun x => (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E) W) := hv.of_le (by simp)
  have huniq : ∀ γ₁ γ₂ : ℝ → W, IsMIntegralCurve γ₁ v → IsMIntegralCurve γ₂ v →
      γ₁ 0 = γ₂ 0 → γ₁ = γ₂ := fun γ₁ γ₂ h₁ h₂ h =>
    isMIntegralCurve_eq_of_contMDiff (fun _ => BoundarylessManifold.isInteriorPoint) hv1 h₁ h₂ h
  have hgroup : ∀ x s r, Ψ (Ψ x s) r = Ψ x (s + r) := fun x s r => by
    have h := huniq (Ψ (Ψ x s)) (Ψ x ∘ (· + s)) (hΨ _) ((hΨ x).comp_add s) (by
      rw [h0, comp_apply, zero_add])
    rw [h, comp_apply, add_comm]
  have hF' : ∀ x t, F (Ψ x t) = F x + t := fun x t => by
    have hd : ∀ s, HasDerivAt (fun r => F (Ψ x r) - r) 0 s := fun s => by
      have h := (hasDerivAt_comp_integralCurve hF (hΨ x s) (h1 _)).sub (hasDerivAt_id s)
      rwa [sub_self] at h
    have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
    rw [h0, sub_zero] at h
    linarith
  have hcont : ∀ x, Continuous (Ψ x) := fun x =>
    continuous_iff_continuousAt.2 fun s => (hΨ x s).continuousAt
  have hsmall : ∀ p : W, ∃ U ∈ 𝓝 p, ∃ ε > (0 : ℝ), ∀ q ∈ U, ∀ s ∈ Ioo (-ε) ε,
      ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ (fun z : W × ℝ => Ψ z.1 z.2) (q, s) := by
    intro p
    obtain ⟨U, hU, ε, hε, Θ, hΘs, hΘ⟩ := exists_localFlow hv p
    refine ⟨interior U, interior_mem_nhds.2 hU, ε, hε, fun q hq s hs => ?_⟩
    have hn : interior U ×ˢ Ioo (-ε) ε ∈ 𝓝 (q, s) :=
      prod_mem_nhds (isOpen_interior.mem_nhds hq) (Ioo_mem_nhds hs.1 hs.2)
    refine (hΘs.contMDiffAt (mem_of_superset hn (prod_mono interior_subset Subset.rfl))
      ).congr_of_eventuallyEq ?_
    filter_upwards [hn] with z hz
    have hz1 := interior_subset hz.1
    exact (isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0)
      ⟨neg_neg_of_pos hε, hε⟩ hv1 ((hΨ z.1).isMIntegralCurveOn _) (hΘ z.1 hz1).2
      (by rw [h0, (hΘ z.1 hz1).1])) hz.2
  have htime : ∀ x₀ t, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x => Ψ x t) x₀ ∧
      ∃ U ∈ 𝓝 (Ψ x₀ t), ∃ ε > (0 : ℝ), ∀ q ∈ U, ∀ s ∈ Ioo (-ε) ε,
        ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ (fun z : W × ℝ => Ψ z.1 z.2) (q, s) := by
    intro x₀ t
    refine ⟨?_, hsmall _⟩
    choose U hU ε hε hs using hsmall
    have hK : IsCompact (Ψ x₀ '' uIcc 0 t) := isCompact_uIcc.image (hcont x₀)
    obtain ⟨c, -, hc⟩ := hK.elim_nhds_subcover U fun p _ => hU p
    obtain ⟨e, he, hle⟩ : ∃ e > (0 : ℝ), ∀ p ∈ c, e ≤ ε p := by
      have aux : ∀ s : Finset W, ∃ e > (0 : ℝ), ∀ p ∈ s, e ≤ ε p := by
        classical
        intro s
        induction s using Finset.induction with
        | empty => exact ⟨1, one_pos, by simp⟩
        | insert a s _ ih =>
          obtain ⟨e, he, h⟩ := ih
          refine ⟨min e (ε a), lt_min he (hε a), fun p hp => ?_⟩
          rcases Finset.mem_insert.1 hp with rfl | hp
          · exact min_le_right _ _
          · exact (min_le_left _ _).trans (h p hp)
      exact aux c
    obtain ⟨n, hn⟩ := exists_nat_gt (|t| / e)
    have hn0 : (0 : ℝ) < n := (div_nonneg (abs_nonneg _) he.le).trans_lt hn
    set δ := t / n with hδ
    have hδe : δ ∈ Ioo (-e) e := by
      refine abs_lt.1 ?_
      rw [hδ, abs_div, abs_of_pos hn0, div_lt_iff₀ hn0, mul_comm]
      exact (div_lt_iff₀ he).1 hn
    have hnδ : (n : ℝ) * δ = t := mul_div_cancel₀ t hn0.ne'
    have hmem : ∀ k : ℕ, k ≤ n → (k : ℝ) * δ ∈ uIcc 0 t := fun k hk => by
      have hk' : (k : ℝ) / n ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hn0).2 (by exact_mod_cast hk)⟩
      have e1 : (k : ℝ) * δ = (k : ℝ) / n * t := by
        rw [hδ]
        ring
      rw [e1, mem_uIcc]
      rcases le_total 0 t with h | h
      · exact Or.inl ⟨mul_nonneg hk'.1 h, mul_le_of_le_one_left h hk'.2⟩
      · refine Or.inr ⟨?_, mul_nonpos_of_nonneg_of_nonpos hk'.1 h⟩
        nlinarith [hk'.2]
    have hit : ∀ k : ℕ, k ≤ n →
        ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x => Ψ x (k * δ)) x₀ := by
      intro k
      induction k with
      | zero =>
        intro _
        refine contMDiffAt_id.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
        change Ψ x ((0 : ℕ) * δ) = x
        rw [Nat.cast_zero, zero_mul, h0]
      | succ k ih =>
        intro hk
        have hkn : k ≤ n := (Nat.le_succ k).trans hk
        have := hc (mem_image_of_mem (Ψ x₀) (hmem k hkn))
        simp only [mem_iUnion, exists_prop] at this
        obtain ⟨p, hp, hpU⟩ := this
        have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun y => Ψ y δ) (Ψ x₀ (k * δ)) :=
          (hs p _ hpU δ (Ioo_subset_Ioo (neg_le_neg (hle p hp)) (hle p hp) hδe)).comp
            (Ψ x₀ (k * δ)) (contMDiffAt_id.prodMk contMDiffAt_const)
        refine (h2.comp x₀ (ih hkn)).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
        change Ψ x ((k + 1 : ℕ) * δ) = Ψ (Ψ x (k * δ)) δ
        rw [hgroup]
        congr 1
        push_cast
        ring
    have := hit n le_rfl
    rwa [hnδ] at this
  refine ⟨Ψ, fun ⟨x₀, t⟩ => ?_, h0, hgroup, hF'⟩
  obtain ⟨hx, U, hU, ε, hε, hs⟩ := htime x₀ t
  have h2 : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ)) ∞
      (fun z : W × ℝ => (Ψ z.1 t, z.2 - t)) (x₀, t) := by
    have hsub' : ContDiff ℝ ∞ fun r : ℝ => r - t := contDiff_id.sub contDiff_const
    exact (hx.comp (x₀, t) contMDiffAt_fst).prodMk
      (hsub'.contMDiff.contMDiffAt.comp _ contMDiffAt_snd)
  have h3 := hs (Ψ x₀ t) (mem_of_mem_nhds hU) (t - t)
    (by rw [sub_self]; exact ⟨neg_neg_of_pos hε, hε⟩)
  refine (h3.comp (x₀, t) h2).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  change Ψ z.1 z.2 = Ψ (Ψ z.1 t) (z.2 - t)
  rw [hgroup, add_sub_cancel]

theorem contMDiffOn_symm_of_isSmoothOpenEmbedding {N : Type*} [TopologicalSpace N] [Nonempty N]
    {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H]
    {J : ModelWithCorners ℝ G H} [ChartedSpace H N] {F' H' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] [TopologicalSpace H'] {J' : ModelWithCorners ℝ F' H'} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H' M] {f : N → M} (hf : IsSmoothOpenEmbedding J J' f) :
    ContMDiffOn J' J ∞ (hf.isOpenEmbedding.toOpenPartialHomeomorph f).symm (range f) := by
  rintro _ ⟨p, rfl⟩
  have hp := hf.isLocalDiffeomorph p
  refine (hp.contMDiffAt_localInverse.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hp.localInverse_eventuallyEq_right] with y hy
  change f (hp.localInverse y) = y at hy
  conv_lhs => rw [← hy]
  exact hf.isOpenEmbedding.toOpenPartialHomeomorph_left_inv f

theorem exists_diffeomorph_of_proper_submersion [SecondCountableTopology W] {F : W → ℝ}
    (hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ F) (hproper : ∀ a b, IsCompact (F ⁻¹' Icc a b))
    (hsub : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) F x ≠ 0) {G H : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [TopologicalSpace H] {J : ModelWithCorners ℝ G H} {S : Type*}
    [TopologicalSpace S] [ChartedSpace H S] {β : S × ℝ → W}
    (hβ : IsSmoothOpenEmbedding (J.prod 𝓘(ℝ)) 𝓘(ℝ, E) β)
    (h0 : (range fun s => β (s, 0)) = F ⁻¹' {0}) :
    ∃ Φ : W ≃ₘ^∞⟮𝓘(ℝ, E), J.prod 𝓘(ℝ)⟯ S × ℝ, ∀ x, (Φ x).2 = F x := by
  have : LocallyCompactSpace W := ChartedSpace.locallyCompactSpace E W
  obtain ⟨Ψ, hΨ, hΨ0, hgroup, hFΨ⟩ := exists_flow_of_proper hF hproper hsub
  have hzero : ∀ x, ∃ s, β (s, 0) = Ψ x (-F x) := fun x => by
    have : Ψ x (-F x) ∈ F ⁻¹' {0} := by
      change F (Ψ x (-F x)) = 0
      rw [hFΨ, add_neg_cancel]
    rwa [← h0] at this
  have hF0 : ∀ s, F (β (s, 0)) = 0 := fun s => by
    have : β (s, 0) ∈ F ⁻¹' {0} := h0 ▸ mem_range_self s
    exact this
  choose ρ hρ using hzero
  have hΛF : ∀ p : S × ℝ, F (Ψ (β (p.1, 0)) p.2) = p.2 := fun p => by
    rw [hFΨ, hF0, zero_add]
  have hρΛ : ∀ p : S × ℝ, ρ (Ψ (β (p.1, 0)) p.2) = p.1 := fun p => by
    have h := hρ (Ψ (β (p.1, 0)) p.2)
    rw [hΛF, hgroup, add_neg_cancel, hΨ0] at h
    exact congrArg Prod.fst (hβ.isOpenEmbedding.injective h)
  have hΛρ : ∀ x, Ψ (β (ρ x, 0)) (F x) = x := fun x => by
    rw [hρ, hgroup, neg_add_cancel, hΨ0]
  have hΛs : ContMDiff (J.prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ fun p : S × ℝ => Ψ (β (p.1, 0)) p.2 := by
    have h1 : ContMDiff (J.prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ fun p : S × ℝ => β (p.1, 0) :=
      hβ.isLocalDiffeomorph.contMDiff.comp (contMDiff_fst.prodMk contMDiff_const)
    exact hΨ.comp (h1.prodMk contMDiff_snd)
  have hρs : ContMDiff 𝓘(ℝ, E) J ∞ ρ := fun x => by
    have : Nonempty (S × ℝ) := ⟨(ρ x, 0)⟩
    set e := hβ.isOpenEmbedding.toOpenPartialHomeomorph β with he
    have hy : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun x => Ψ x (-F x) :=
      hΨ.comp (contMDiff_id.prodMk hF.neg)
    have hr : Ψ x (-F x) ∈ range β := ⟨(ρ x, 0), hρ x⟩
    have h1 : ContMDiffAt 𝓘(ℝ, E) (J.prod 𝓘(ℝ)) ∞ e.symm (Ψ x (-F x)) :=
      (contMDiffOn_symm_of_isSmoothOpenEmbedding hβ).contMDiffAt
        (hβ.isOpenEmbedding.isOpen_range.mem_nhds hr)
    have h2 := contMDiffAt_fst.comp x (h1.comp x (hy x))
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    change ρ z = (e.symm (Ψ z (-F z))).1
    rw [← hρ z]
    have h3 : e.symm (β (ρ z, 0)) = (ρ z, 0) :=
      hβ.isOpenEmbedding.toOpenPartialHomeomorph_left_inv β
    rw [h3]
  refine ⟨⟨⟨fun x => (ρ x, F x), fun p => Ψ (β (p.1, 0)) p.2, hΛρ,
    fun p => Prod.ext (hρΛ p) (hΛF p)⟩, hρs.prodMk hF, hΛs⟩, fun _ => rfl⟩

end Novikov.EndGlue
