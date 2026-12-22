module

public import Novikov.WallSurgery.Odd.LevelFlowCurves
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric MeasureTheory
open scoped Manifold ContDiff NNReal

namespace Novikov.WallSurgery.Odd

open Novikov.SmoothCobordism Novikov.SmoothCobordism.Rearrange
  Novikov.SmoothCobordism.RelativeCobordism.MorseFunction.GradientLikeField

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {g : c.MorseFunction}
  {N : ℕ} {e : c.total → EuclideanSpace ℝ (Fin N)} {η : g.GradientLikeField}

structure IsAmbient (e : c.total → EuclideanSpace ℝ (Fin N)) : Prop where
  smooth : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e
  isClosedEmbedding : IsClosedEmbedding e
  injective_mfderiv : ∀ x, Injective (mfderiv (cobordismModel (k + 1))
    𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e x)

theorem exists_inverse_curve {h h' : ℝ → ℝ} {r₁ r₂ : ℝ} (h12 : r₁ ≤ r₂)
    (hd : ∀ r ∈ Icc r₁ r₂, HasDerivWithinAt h (h' r) (Icc r₁ r₂) r)
    (hpos : ∀ r ∈ Icc r₁ r₂, 0 < h' r) :
    StrictMonoOn h (Icc r₁ r₂) ∧ ∃ σ : ℝ → ℝ, (∀ r ∈ Icc r₁ r₂, σ (h r) = r) ∧
      ∀ τ ∈ Icc (h r₁) (h r₂), σ τ ∈ Icc r₁ r₂ ∧ h (σ τ) = τ ∧
        HasDerivWithinAt σ (h' (σ τ))⁻¹ (Icc (h r₁) (h r₂)) τ := by
  have hc : ContinuousOn h (Icc r₁ r₂) := fun r hr => (hd r hr).continuousWithinAt
  have hm : StrictMonoOn h (Icc r₁ r₂) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hc
      (fun r hr => (hd r (interior_subset hr)).mono interior_subset)
      fun r hr => hpos r (interior_subset hr)
  have hl : ∀ r ∈ Icc r₁ r₂, invFunOn h (Icc r₁ r₂) (h r) = r := fun r hr =>
    hm.injOn.leftInvOn_invFunOn hr
  have hr : ∀ τ ∈ Icc (h r₁) (h r₂), invFunOn h (Icc r₁ r₂) τ ∈ Icc r₁ r₂ ∧
      h (invFunOn h (Icc r₁ r₂) τ) = τ := fun τ hτ => by
    have h1 : ∃ r ∈ Icc r₁ r₂, h r = τ := intermediate_value_Icc h12 hc hτ
    exact ⟨invFunOn_mem h1, invFunOn_eq h1⟩
  have hsc : ContinuousOn (invFunOn h (Icc r₁ r₂)) (Icc (h r₁) (h r₂)) := by
    refine continuousOn_iff_isClosed.2 fun t ht => ⟨h '' (t ∩ Icc r₁ r₂), ?_, ?_⟩
    · exact ((isCompact_Icc.inter_left ht).image_of_continuousOn
        (hc.mono inter_subset_right)).isClosed
    · ext τ
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨_, ⟨h1, (hr τ h2).1⟩, (hr τ h2).2⟩, h2⟩
      · rintro ⟨⟨r, ⟨h1, h2⟩, h3⟩, h4⟩
        refine ⟨?_, h4⟩
        change invFunOn h (Icc r₁ r₂) τ ∈ t
        rw [← h3, hl r h2]
        exact h1
  refine ⟨hm, invFunOn h (Icc r₁ r₂), hl, fun τ hτ => ⟨(hr τ hτ).1, (hr τ hτ).2, ?_⟩⟩
  set σ := invFunOn h (Icc r₁ r₂) with hσ
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hsl := hasDerivWithinAt_iff_tendsto_slope.1 (hd (σ τ) (hr τ hτ).1)
  have ht : Tendsto σ (𝓝[Icc (h r₁) (h r₂) \ {τ}] τ) (𝓝[Icc r₁ r₂ \ {σ τ}] σ τ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(hsc τ hτ).mono_left (nhdsWithin_mono _ sdiff_subset), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine ⟨(hr t ht.1).1, fun hc : σ t = σ τ => ht.2 ?_⟩
    change t = τ
    rw [← (hr t ht.1).2, ← (hr τ hτ).2, hc]
  refine ((hsl.comp ht).inv₀ (hpos _ (hr τ hτ).1).ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change (slope h (σ τ) (σ t))⁻¹ = slope σ τ t
  rw [slope_def_field, slope_def_field, (hr t ht.1).2, (hr τ hτ).2, inv_div]

theorem hasMFDerivWithinAt_of_ambient (ha : IsAmbient e) {γ : ℝ → c.total} {S : Set ℝ} {r : ℝ}
    {v : TangentSpace (cobordismModel (k + 1)) (γ r)} (hc : ContinuousWithinAt γ S r)
    (hd : HasDerivWithinAt (fun t => e (γ t)) (show EuclideanSpace ℝ (Fin N) from
      mfderiv (cobordismModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e (γ r) v) S r) :
    HasMFDerivWithinAt 𝓘(ℝ) (cobordismModel (k + 1)) γ S r ((1 : ℝ →L[ℝ] ℝ).smulRight v) := by
  set I := cobordismModel (k + 1) with hI
  let y := γ r
  obtain ⟨ρ, O, hO, hyO, hρ, hρe⟩ := exists_chart_retraction ha.smooth ha.injective_mfderiv y
  set φ := extChartAt I y with hφ
  set z₀ := φ y with hz₀
  have hz₀r : z₀ ∈ range I := extChartAt_target_subset_range y (mem_extChartAt_target y)
  have hmd : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e y :=
    ha.smooth.mdifferentiableAt (by simp)
  set d : cobordismSpace (k + 1) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    fderivWithin ℝ (e ∘ φ.symm) (range I) z₀ with hdd
  have hdm : (show cobordismSpace (k + 1) →L[ℝ] EuclideanSpace ℝ (Fin N) from
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e y) = d := hmd.mfderiv
  have hdf : HasFDerivWithinAt (e ∘ φ.symm) d (range I) z₀ :=
    hmd.differentiableWithinAt_writtenInExtChartAt.hasFDerivWithinAt
  have hρd : HasFDerivAt ρ (fderiv ℝ ρ (e y)) (e y) :=
    ((hρ.contDiffAt (hO.mem_nhds hyO)).differentiableAt (by simp)).hasFDerivAt
  have hz : (e ∘ φ.symm) z₀ = e y := by
    change e (φ.symm (φ y)) = e y
    rw [extChartAt_to_inv]
  have hid : (fderiv ℝ ρ (e y)).comp d = ContinuousLinearMap.id ℝ (cobordismSpace (k + 1)) := by
    have h1 : HasFDerivWithinAt (ρ ∘ (e ∘ φ.symm)) ((fderiv ℝ ρ (e y)).comp d) (range I) z₀ := by
      refine HasFDerivAt.comp_hasFDerivWithinAt z₀ ?_ hdf
      rw [hz]
      exact hρd
    have hev : ∀ᶠ z in 𝓝[range I] z₀, (ρ ∘ (e ∘ φ.symm)) z = z := by
      have h3 : Tendsto φ.symm (𝓝[range I] z₀) (𝓝 y) := by
        have h4 : ContinuousWithinAt φ.symm (range I) z₀ :=
          (continuousOn_extChartAt_symm (I := I) y z₀
            (mem_extChartAt_target y)).mono_of_mem_nhdsWithin
            (extChartAt_target_mem_nhdsWithin y)
        have h5 := h4.tendsto
        rwa [show φ.symm z₀ = y from extChartAt_to_inv y] at h5
      have h6 : ∀ᶠ z in 𝓝[range I] z₀, z ∈ φ.target := extChartAt_target_mem_nhdsWithin y
      filter_upwards [h3.eventually hρe, h6] with z hz1 hz2
      change ρ (e (φ.symm z)) = z
      rw [hz1, φ.right_inv hz2]
    have h2 : HasFDerivWithinAt (ρ ∘ (e ∘ φ.symm))
        (ContinuousLinearMap.id ℝ (cobordismSpace (k + 1))) (range I) z₀ :=
      (hasFDerivWithinAt_id z₀ (range I)).congr_of_eventuallyEq hev
        (hev.self_of_nhdsWithin hz₀r)
    exact (I.uniqueDiffOn z₀ hz₀r).eq h1 h2
  have hcomp : HasDerivWithinAt (fun t => ρ (e (γ t))) (show cobordismSpace (k + 1) from v)
      S r := by
    have h1 := hρd.comp_hasDerivWithinAt r hd
    refine h1.congr_deriv ?_
    exact (congrArg (fun L : cobordismSpace (k + 1) →L[ℝ] EuclideanSpace ℝ (Fin N) =>
      fderiv ℝ ρ (e y) (L v)) hdm).trans (DFunLike.congr_fun hid v)
  have hchart : HasDerivWithinAt (fun t => φ (γ t)) (show cobordismSpace (k + 1) from v) S r := by
    have hev := hc.tendsto.eventually hρe
    exact hcomp.congr_of_eventuallyEq (hev.mono fun t ht => ht.symm) (mem_of_mem_nhds hρe).symm
  refine ⟨hc, ?_⟩
  exact (hchart.hasFDerivWithinAt.mono fun t ht => ht.1).congr_fderiv
    (ContinuousLinearMap.ext_ring rfl)

theorem exists_field_extension (ha : IsAmbient e) (η : g.GradientLikeField) :
    ∃ F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), ∃ K : ℝ≥0, LipschitzWith K F ∧
      ∀ x, F (e x) = mfderiv (cobordismModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e x
        (η.toFun x) := by
  have hsm : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞
      fun x => (show EuclideanSpace ℝ (Fin N) from mfderiv (cobordismModel (k + 1))
        𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e x (η.toFun x)) := by
    have h1 := ha.smooth.contMDiff_tangentMap (m := ∞) (by simp)
    exact contMDiff_snd_tangentBundle_modelSpace (EuclideanSpace ℝ (Fin N))
      𝓘(ℝ, EuclideanSpace ℝ (Fin N)) |>.comp (h1.comp η.contMDiff)
  obtain ⟨F, hF, hFc, hFe⟩ := exists_ambient_extension ha.smooth ha.isClosedEmbedding
    ha.injective_mfderiv _ hsm
  obtain ⟨K, hK⟩ := (hF.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).lipschitzWith_of_hasCompactSupport
    hFc one_ne_zero
  exact ⟨F, K, hK, hFe⟩

theorem ambient_eqOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E}
    {K : ℝ≥0} (hF : LipschitzWith K F) {α β : ℝ → E} {a b t₀ : ℝ}
    (hα : ∀ t ∈ Icc a b, HasDerivWithinAt α (F (α t)) (Icc a b) t)
    (hβ : ∀ t ∈ Icc a b, HasDerivWithinAt β (F (β t)) (Icc a b) t) (h0 : t₀ ∈ Icc a b)
    (h : α t₀ = β t₀) : EqOn α β (Icc a b) := by
  have hr : EqOn α β (Icc t₀ b) := by
    have hs : Icc t₀ b ⊆ Icc a b := Icc_subset_Icc_left h0.1
    exact ambient_solution_unique hF (fun t ht => (hα t (hs ht)).mono hs)
      (fun t ht => (hβ t (hs ht)).mono hs) h
  have hl : EqOn α β (Icc a t₀) := by
    have hs : Icc a t₀ ⊆ Icc a b := Icc_subset_Icc_right h0.2
    have left : ∀ γ : ℝ → E, (∀ t ∈ Icc a b, HasDerivWithinAt γ (F (γ t)) (Icc a b) t) →
        ∀ t ∈ Ioc a t₀, HasDerivWithinAt γ (F (γ t)) (Iic t) t := fun γ hγ t ht =>
      (hγ t (hs (Ioc_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsLE_of_mem ht) hs)
    exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => F) (s := fun _ => univ) (K := K)
      (fun _ _ => hF.lipschitzOnWith)
      (fun t ht => ((hα t (hs ht)).mono hs).continuousWithinAt) (left α hα)
      (fun _ _ => mem_univ _)
      (fun t ht => ((hβ t (hs ht)).mono hs).continuousWithinAt) (left β hβ)
      (fun _ _ => mem_univ _) h
  intro t ht
  rcases le_total t t₀ with h1 | h1
  · exact hl ⟨ht.1, h1⟩
  · exact hr ⟨h1, ht.2⟩

theorem isMIntegralCurveOn_iff_ambient (ha : IsAmbient e)
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hF : ∀ x, F (e x) = mfderiv (cobordismModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e x
      (η.toFun x)) {α : ℝ → c.total} {S : Set ℝ} :
    IsMIntegralCurveOn α η.toFun S ↔
      ∀ t ∈ S, HasDerivWithinAt (fun r => e (α r)) (F (e (α t))) S t := by
  constructor
  · intro h t ht
    have h1 := hasDerivWithinAt_comp_ambient ha.smooth (h t ht)
    rwa [← hF] at h1
  · intro h t ht
    refine hasMFDerivWithinAt_of_ambient ha
      (ha.isClosedEmbedding.isEmbedding.continuousWithinAt_iff.2 (h t ht).continuousWithinAt) ?_
    have h1 := h t ht
    rwa [hF] at h1

theorem notMem_criticalPoints_of_curve (ha : IsAmbient e) {α : ℝ → c.total} {a b t₀ t₁ : ℝ}
    (hα : IsMIntegralCurveOn α η.toFun (Icc a b)) (h0 : t₀ ∈ Icc a b) (h1 : t₁ ∈ Icc a b)
    (hr : α t₀ ∉ g.criticalPoints) : α t₁ ∉ g.criticalPoints := by
  intro hc
  obtain ⟨F, K, hK, hF⟩ := exists_field_extension ha η
  have h0' : F (e (α t₁)) = 0 := by
    rw [hF]
    change (mfderiv (cobordismModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e (α t₁))
      (η.toFun (α t₁)) = 0
    rw [η.field_eq_zero_of_mem_criticalPoints hc]
    exact map_zero _
  have h := ambient_eqOn hK ((isMIntegralCurveOn_iff_ambient ha hF).1 hα)
    (β := fun _ => e (α t₁)) (fun t _ => by rw [h0']; exact hasDerivWithinAt_const t _ _)
    h1 rfl h0
  exact hr (ha.isClosedEmbedding.injective h ▸ hc)

theorem isLevelCurve_reparam (ha : IsAmbient e) {γ : ℝ → c.total} {κ : ℝ → ℝ} {r₁ r₂ : ℝ}
    (h1 : r₁ ≤ 0) (h2 : 0 ≤ r₂)
    (hγ : ∀ r ∈ Icc r₁ r₂, HasMFDerivWithinAt 𝓘(ℝ) (cobordismModel (k + 1)) γ (Icc r₁ r₂) r
      ((1 : ℝ →L[ℝ] ℝ).smulRight (κ r • η.toFun (γ r))))
    (hκ : ∀ r ∈ Icc r₁ r₂, 0 < κ r) (hreg : ∀ r ∈ Icc r₁ r₂, γ r ∉ g.criticalPoints) :
    ∃ δ, IsLevelCurve η e (γ 0) (g (γ r₁) - g (γ 0)) (g (γ r₂) - g (γ 0)) δ ∧
      ∀ r ∈ Icc r₁ r₂, δ (g (γ r) - g (γ 0)) = γ r := by
  set h : ℝ → ℝ := fun r => g (γ r) - g (γ 0) with hh
  have hd : ∀ r ∈ Icc r₁ r₂, HasDerivWithinAt h (κ r * rate η (γ r)) (Icc r₁ r₂) r := by
    intro r hr
    have hf : MDifferentiableAt (cobordismModel (k + 1)) 𝓘(ℝ) g (γ r) :=
      g.contMDiff.mdifferentiableAt (by simp)
    have h3 := hf.hasMFDerivAt.comp_hasMFDerivWithinAt r (hγ r hr)
    have h4 : HasFDerivWithinAt (𝕜 := ℝ) (fun r : ℝ => (show ℝ from g (γ r)))
        (show ℝ →L[ℝ] ℝ from (mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) g (γ r)).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (κ r • η.toFun (γ r)))) (Icc r₁ r₂) r :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h3
    refine (h4.hasDerivWithinAt.sub_const (g (γ 0))).congr_deriv ?_
    change (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) g (γ r)
      ((1 : ℝ) • κ r • η.toFun (γ r))) = κ r * rate η (γ r)
    rw [one_smul, map_smul]
    rfl
  have hpos : ∀ r ∈ Icc r₁ r₂, 0 < κ r * rate η (γ r) := fun r hr =>
    mul_pos (hκ r hr) (rate_pos η (hreg r hr))
  obtain ⟨hm, σ, hσ, hτ⟩ := exists_inverse_curve (h1.trans h2) hd hpos
  have h0 : (0 : ℝ) ∈ Icc r₁ r₂ := ⟨h1, h2⟩
  have hh0 : h 0 = 0 := sub_self _
  refine ⟨γ ∘ σ, ⟨?_, ?_, ?_, fun τ ht => hreg _ (hτ τ ht).1, fun τ ht => ?_, fun τ ht => ?_⟩,
    fun r hr => ?_⟩
  · have := hm.monotoneOn (left_mem_Icc.2 (h1.trans h2)) h0 h1
    rwa [hh0] at this
  · have := hm.monotoneOn h0 (right_mem_Icc.2 (h1.trans h2)) h2
    rwa [hh0] at this
  · exact congrArg γ ((congrArg σ hh0.symm).trans (hσ 0 h0))
  · have h5 : g (γ (σ τ)) - g (γ 0) = τ := (hτ τ ht).2.1
    change g (γ (σ τ)) = g (γ 0) + τ
    linarith
  · have hs := hτ τ ht
    have h6 := (hasDerivWithinAt_comp_ambient ha.smooth (hγ _ hs.1)).scomp τ hs.2.2
      (fun t ht => (hτ t ht).1)
    refine h6.congr_deriv ?_
    change (κ (σ τ) * rate η (γ (σ τ)))⁻¹ • (show EuclideanSpace ℝ (Fin N) from
        mfderiv (cobordismModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e (γ (σ τ))
          (κ (σ τ) • η.toFun (γ (σ τ)))) = velocity η e (γ (σ τ))
    rw [map_smul]
    change (κ (σ τ) * rate η (γ (σ τ)))⁻¹ • κ (σ τ) • (show EuclideanSpace ℝ (Fin N) from
        mfderiv (cobordismModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e (γ (σ τ))
          (η.toFun (γ (σ τ)))) = velocity η e (γ (σ τ))
    rw [smul_smul, mul_inv_rev, inv_mul_cancel_right₀ (hκ _ hs.1).ne']
    rfl
  · change γ (σ (h r)) = γ r
    rw [hσ r hr]

theorem exists_integralCurve_of_isLevelCurve (ha : IsAmbient e) {x : c.total} {m M : ℝ}
    {δ : ℝ → c.total} (hδ : IsLevelCurve η e x m M δ) {τ₁ τ₂ : ℝ} (h1 : τ₁ ∈ Icc m M)
    (h2 : τ₂ ∈ Icc m M) (h12 : τ₁ ≤ τ₂) :
    ∃ γ : ℝ → c.total, ∃ R : ℝ, 0 ≤ R ∧ IsMIntegralCurveOn γ η.toFun (Icc 0 R) ∧
      γ 0 = δ τ₁ ∧ γ R = δ τ₂ := by
  have hs : Icc τ₁ τ₂ ⊆ Icc m M := Icc_subset_Icc h1.1 h2.2
  set κ : ℝ → ℝ := fun s => (rate η (δ (projIcc τ₁ τ₂ h12 s)))⁻¹ with hκ
  have hpos : ∀ s, 0 < rate η (δ (projIcc τ₁ τ₂ h12 s)) := fun s =>
    rate_pos η (hδ.regular _ (hs (projIcc τ₁ τ₂ h12 s).2))
  have hδc := hδ.continuousOn ha.isClosedEmbedding
  have hκc : Continuous κ := by
    have h3 : Continuous fun s => δ (projIcc τ₁ τ₂ h12 s) :=
      (hδc.mono hs).comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun s => (projIcc τ₁ τ₂ h12 s).2
    exact ((contMDiff_rate η).continuous.comp h3).inv₀ fun s => (hpos s).ne'
  set h : ℝ → ℝ := fun r => ∫ s in τ₁..r, κ s with hh
  have hhd : ∀ r, HasDerivAt h (κ r) r := fun r =>
    intervalIntegral.integral_hasDerivAt_right (hκc.intervalIntegrable _ _)
      (hκc.stronglyMeasurableAtFilter volume (𝓝 r)) hκc.continuousAt
  obtain ⟨hm, σ, hσ, hτ⟩ := exists_inverse_curve h12 (fun r _ => (hhd r).hasDerivWithinAt)
    fun r _ => inv_pos.2 (hpos r)
  have h0 : h τ₁ = 0 := intervalIntegral.integral_same
  have hR : 0 ≤ h τ₂ := by
    have := hm.monotoneOn (left_mem_Icc.2 h12) (right_mem_Icc.2 h12) h12
    rwa [h0] at this
  rw [h0] at hτ
  obtain ⟨F, K, hK, hF⟩ := exists_field_extension ha η
  refine ⟨δ ∘ σ, h τ₂, hR, (isMIntegralCurveOn_iff_ambient ha hF).2 fun t ht => ?_, ?_, ?_⟩
  · have ht' := hτ t ht
    have h4 := (hδ.deriv _ (hs ht'.1)).scomp t ht'.2.2 (fun u hu => hs (hτ u hu).1)
    refine h4.congr_deriv ?_
    change (κ (σ t))⁻¹ • velocity η e (δ (σ t)) = F (e (δ (σ t)))
    have h5 : κ (σ t) = (rate η (δ (σ t)))⁻¹ := by
      rw [hκ]
      change (rate η (δ (projIcc τ₁ τ₂ h12 (σ t))))⁻¹ = _
      rw [projIcc_of_mem h12 ht'.1]
    rw [h5, inv_inv, velocity, smul_inv_smul₀ (rate_pos η (hδ.regular _ (hs ht'.1))).ne', hF]
  · exact congrArg δ ((congrArg σ h0.symm).trans (hσ τ₁ (left_mem_Icc.2 h12)))
  · change δ (σ (h τ₂)) = δ τ₂
    rw [hσ τ₂ (right_mem_Icc.2 h12)]

theorem hasDerivWithinAt_glue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ f₂ : ℝ → E} {F : E → E} {S : Set ℝ} {c₀ : ℝ}
    (h1 : ∀ t ∈ S ∩ Iic c₀, HasDerivWithinAt f₁ (F (f₁ t)) (S ∩ Iic c₀) t)
    (h2 : ∀ t ∈ S ∩ Ici c₀, HasDerivWithinAt f₂ (F (f₂ t)) (S ∩ Ici c₀) t)
    (heq : f₁ c₀ = f₂ c₀) {t : ℝ} (ht : t ∈ S) :
    HasDerivWithinAt (fun t => if t ≤ c₀ then f₁ t else f₂ t)
      (F (if t ≤ c₀ then f₁ t else f₂ t)) S t := by
  set f : ℝ → E := fun t => if t ≤ c₀ then f₁ t else f₂ t with hf
  have e1 : EqOn f f₁ (S ∩ Iic c₀) := fun u hu => ite_eq_left hu.2
  have e2 : EqOn f f₂ (S ∩ Ici c₀) := fun u hu => by
    rcases eq_or_lt_of_le (show c₀ ≤ u from hu.2) with h | h
    · change (if u ≤ c₀ then f₁ u else f₂ u) = f₂ u
      rw [ite_eq_left h.ge, ← h, heq]
    · exact ite_eq_right (not_le.2 h)
  change HasDerivWithinAt f (F (f t)) S t
  rcases lt_trichotomy t c₀ with h | h | h
  · have hm : t ∈ S ∩ Iic c₀ := ⟨ht, h.le⟩
    rw [e1 hm]
    exact ((h1 t hm).congr e1 (e1 hm)).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin S (Iic_mem_nhds h))
  · have hm1 : t ∈ S ∩ Iic c₀ := ⟨ht, h.le⟩
    have hm2 : t ∈ S ∩ Ici c₀ := ⟨ht, h.ge⟩
    have d1 := (h1 t hm1).congr e1 (e1 hm1)
    have d2 := (h2 t hm2).congr e2 (e2 hm2)
    rw [← e1 hm1] at d1
    rw [← e2 hm2] at d2
    refine (d1.union d2).mono fun u hu => ?_
    rcases le_total u c₀ with h' | h'
    · exact Or.inl ⟨hu, h'⟩
    · exact Or.inr ⟨hu, h'⟩
  · have hm : t ∈ S ∩ Ici c₀ := ⟨ht, h.le⟩
    rw [e2 hm]
    exact ((h2 t hm).congr e2 (e2 hm)).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin S (Ici_mem_nhds h))

theorem isMIntegralCurveOn_glue (ha : IsAmbient e) {α β : ℝ → c.total} {S : Set ℝ} {c₀ : ℝ}
    (hα : IsMIntegralCurveOn α η.toFun (S ∩ Iic c₀))
    (hβ : IsMIntegralCurveOn β η.toFun (S ∩ Ici c₀)) (heq : α c₀ = β c₀) :
    IsMIntegralCurveOn (fun t => if t ≤ c₀ then α t else β t) η.toFun S := by
  obtain ⟨F, K, hK, hF⟩ := exists_field_extension ha η
  refine (isMIntegralCurveOn_iff_ambient ha hF).2 fun t ht => ?_
  have h := hasDerivWithinAt_glue ((isMIntegralCurveOn_iff_ambient ha hF).1 hα)
    ((isMIntegralCurveOn_iff_ambient ha hF).1 hβ) (congrArg e heq) ht
  simpa only [apply_ite e] using h

theorem handSet_iff_of_curve (ha : IsAmbient e) {γ : ℝ → c.total} {R : ℝ} (hR : 0 ≤ R)
    (hγ : IsMIntegralCurveOn γ η.toFun (Icc 0 R)) (p : c.total) :
    (γ 0 ∈ η.leftHandSet p ↔ γ R ∈ η.leftHandSet p) ∧
      (γ 0 ∈ η.rightHandSet p ↔ γ R ∈ η.rightHandSet p) := by
  obtain ⟨F, K, hK, hF⟩ := exists_field_extension ha η
  have uniq : ∀ {α β : ℝ → c.total} {a b t₀ : ℝ}, IsMIntegralCurveOn α η.toFun (Icc a b) →
      IsMIntegralCurveOn β η.toFun (Icc a b) → t₀ ∈ Icc a b → α t₀ = β t₀ →
      EqOn α β (Icc a b) := by
    intro α β a b t₀ hα hβ h0 h t ht
    exact ha.isClosedEmbedding.injective (ambient_eqOn hK
      ((isMIntegralCurveOn_iff_ambient ha hF).1 hα)
      ((isMIntegralCurveOn_iff_ambient ha hF).1 hβ) h0 (congrArg e h) ht)
  have hR0 : (0 : ℝ) ∈ Icc 0 R := left_mem_Icc.2 hR
  have hRR : R ∈ Icc 0 R := right_mem_Icc.2 hR
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨α, h0, hα, ht⟩
    have heq : EqOn α γ (Icc 0 R) := uniq (hα.mono Icc_subset_Ici_self) hγ hR0 h0
    refine ⟨α ∘ (· + R), ?_, (hα.comp_add R).mono fun t ht => ?_, ?_⟩
    · change α (0 + R) = γ R
      rw [zero_add, heq hRR]
    · exact add_nonneg ht hR
    · exact ht.comp (tendsto_atTop_add_const_right _ R tendsto_id)
  · rintro ⟨α, h0, hα, ht⟩
    refine ⟨fun t => if t ≤ R then γ t else α (t - R), ite_eq_left hR, ?_, ?_⟩
    · refine isMIntegralCurveOn_glue ha (β := α ∘ (· + -R)) (hγ.mono fun t ht => ⟨ht.1, ht.2⟩)
        ((hα.comp_add (-R)).mono fun t ht => ?_) ?_
      · change 0 ≤ t + -R
        linarith [show R ≤ t from ht.2]
      · change γ R = α (R + -R)
        rw [add_neg_cancel, h0]
    · refine (ht.comp (tendsto_atTop_add_const_right _ (-R) tendsto_id)).congr' ?_
      filter_upwards [eventually_gt_atTop R] with t ht
      exact (ite_eq_right (not_le.2 ht)).symm
  · rintro ⟨α, h0, hα, ht⟩
    refine ⟨fun t => if t ≤ -R then α (t + R) else γ (t + R), ?_, ?_, ?_⟩
    · change (if (0 : ℝ) ≤ -R then α (0 + R) else γ (0 + R)) = γ R
      split_ifs with h
      · have : R = 0 := by linarith
        rw [this, add_zero, h0]
      · rw [zero_add]
    · refine isMIntegralCurveOn_glue ha (α := α ∘ (· + R)) (β := γ ∘ (· + R))
        ((hα.comp_add R).mono fun t ht => ?_) ((hγ.comp_add R).mono fun t ht => ?_) ?_
      · change t + R ≤ 0
        linarith [show t ≤ -R from ht.2]
      · exact ⟨by linarith [show -R ≤ t from ht.2], by linarith [show t ≤ 0 from ht.1]⟩
      · change α (-R + R) = γ (-R + R)
        rw [neg_add_cancel, h0]
    · refine (ht.comp (tendsto_atBot_add_const_right _ R tendsto_id)).congr' ?_
      filter_upwards [eventually_le_atBot (-R)] with t ht
      exact (ite_eq_left ht).symm
  · rintro ⟨α, h0, hα, ht⟩
    have hsub : Icc (-R) 0 ⊆ Iic (0 : ℝ) := fun t ht => ht.2
    have heq : EqOn α (γ ∘ (· + R)) (Icc (-R) 0) := by
      refine uniq (hα.mono hsub) ((hγ.comp_add R).mono fun t ht => ?_)
        (right_mem_Icc.2 (neg_nonpos.2 hR)) ?_
      · exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · change α 0 = γ (0 + R)
        rw [zero_add, h0]
    refine ⟨α ∘ (· + -R), ?_, (hα.comp_add (-R)).mono fun t ht => ?_, ?_⟩
    · change α (0 + -R) = γ 0
      rw [zero_add, heq (left_mem_Icc.2 (neg_nonpos.2 hR))]
      change γ (-R + R) = γ 0
      rw [neg_add_cancel]
    · change t + -R ≤ 0
      linarith [show t ≤ 0 from ht]
    · exact ht.comp (tendsto_atBot_add_const_right _ (-R) tendsto_id)

theorem IsLevelCurve.handSet_iff (ha : IsAmbient e) {x : c.total} {m M : ℝ} {δ : ℝ → c.total}
    (hδ : IsLevelCurve η e x m M δ) {τ₁ τ₂ : ℝ} (h1 : τ₁ ∈ Icc m M) (h2 : τ₂ ∈ Icc m M)
    (p : c.total) :
    (δ τ₁ ∈ η.leftHandSet p ↔ δ τ₂ ∈ η.leftHandSet p) ∧
      (δ τ₁ ∈ η.rightHandSet p ↔ δ τ₂ ∈ η.rightHandSet p) := by
  have key : ∀ {τ₁ τ₂ : ℝ}, τ₁ ∈ Icc m M → τ₂ ∈ Icc m M → τ₁ ≤ τ₂ →
      (δ τ₁ ∈ η.leftHandSet p ↔ δ τ₂ ∈ η.leftHandSet p) ∧
        (δ τ₁ ∈ η.rightHandSet p ↔ δ τ₂ ∈ η.rightHandSet p) := by
    intro τ₁ τ₂ h1 h2 h12
    obtain ⟨γ, R, hR, hγ, e0, eR⟩ := exists_integralCurve_of_isLevelCurve ha hδ h1 h2 h12
    rw [← e0, ← eR]
    exact handSet_iff_of_curve ha hR hγ p
  rcases le_total τ₁ τ₂ with h | h
  · exact key h1 h2 h
  · exact ⟨(key h2 h1 h).1.symm, (key h2 h1 h).2.symm⟩

end Novikov.WallSurgery.Odd
