module

public import Novikov.SmoothCobordism.Slide.LevelDiffeomorph
import Novikov.SmoothCobordism.Uniqueness

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}
  {g : c.MorseFunction} {η : g.GradientLikeField}

theorem exists_flow_eq_of_integralCurve {α : ℝ → c.total} {t : ℝ}
    (hα : ∀ τ : ℝ, |τ| ≤ |t| → 0 ≤ τ * t →
      HasMFDerivAt 𝓘(ℝ) (cobordismModel (k + 1)) α τ
        ((1 : ℝ →L[ℝ] ℝ).smulRight (η.toFun (α τ))))
    (hg : ∀ τ : ℝ, |τ| ≤ |t| → 0 ≤ τ * t → g (α τ) ∈ Ioo (0 : ℝ) 1) :
    ∃ s, α t = flow η s (α 0) := by
  set σ : ℝ := if 0 ≤ t then 1 else -1 with hσ
  have hσt : σ * |t| = t := by
    rw [hσ]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.mp h), neg_one_mul, neg_neg]
  have hσabs : |σ| = 1 := by
    rw [hσ]
    split_ifs <;> simp
  have hmem : ∀ τ ∈ Icc (0 : ℝ) |t|, |σ * τ| ≤ |t| ∧ 0 ≤ σ * τ * t := by
    intro τ hτ
    refine ⟨?_, ?_⟩
    · rw [abs_mul, hσabs, one_mul, abs_of_nonneg hτ.1]
      exact hτ.2
    · have h : 0 ≤ σ * t := by
        rw [hσ]
        split_ifs with h
        · rwa [one_mul]
        · rw [neg_one_mul]
          exact neg_nonneg.mpr (not_le.mp h).le
      rw [mul_right_comm]
      exact mul_nonneg h hτ.1
  set β : ℝ → c.total := fun τ => α (σ * τ) with hβ
  have hβc : ContinuousOn β (Icc 0 |t|) := fun τ hτ =>
    ((hα _ (hmem τ hτ).1 (hmem τ hτ).2).1.comp (f := fun τ => σ * τ)
      (continuous_const.mul continuous_id).continuousAt).continuousWithinAt
  set h : ℝ → ℝ := fun τ => σ / speed (g (β (max 0 (min τ |t|)))) with hh
  have hclamp : ∀ τ, max 0 (min τ |t|) ∈ Icc (0 : ℝ) |t| := fun τ =>
    ⟨le_max_left _ _, max_le (abs_nonneg t) (min_le_right _ _)⟩
  have hspeed : ∀ τ ∈ Icc (0 : ℝ) |t|, 0 < speed (g (β τ)) := fun τ hτ =>
    speed_pos (hg _ (hmem τ hτ).1 (hmem τ hτ).2)
  have hhc : Continuous h := by
    refine continuous_const.div (continuous_speed.comp (g.contMDiff.continuous.comp
      (hβc.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
        hclamp))) fun τ => ?_
    exact (hspeed _ (hclamp τ)).ne'
  have hderiv : ∀ τ ∈ Icc (0 : ℝ) |t|, HasMFDerivWithinAt 𝓘(ℝ) (cobordismModel (k + 1)) β
      (Icc 0 |t|) τ ((1 : ℝ →L[ℝ] ℝ).smulRight (h τ • field η (β τ))) := by
    intro τ hτ
    have hcl : max 0 (min τ |t|) = τ := by rw [min_eq_left hτ.2, max_eq_right hτ.1]
    have e : h τ • field η (β τ) = σ • η.toFun (β τ) := by
      change (σ / speed (g (β (max 0 (min τ |t|))))) • (speed (g (β τ)) • η.toFun (β τ)) = _
      rw [hcl, smul_smul, div_mul_cancel₀ _ (hspeed τ hτ).ne']
    rw [e]
    have h₁ := hα (σ * τ) (hmem τ hτ).1 (hmem τ hτ).2
    have h₂ : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun τ : ℝ => σ * τ) τ
        ((1 : ℝ →L[ℝ] ℝ).smulRight σ) := by
      refine hasMFDerivAt_iff_hasFDerivAt.mpr ?_
      have h := ((hasDerivAt_id' τ).const_mul σ).hasFDerivAt
      rw [mul_one] at h
      exact h
    refine ((h₁.comp τ h₂).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)).hasMFDerivWithinAt
    change ((1 : ℝ) • σ) • η.toFun (β τ) = (1 : ℝ) • (σ • η.toFun (β τ))
    rw [one_smul, one_smul]
  have hres := flow_eq_of_isMIntegralCurveOn_smul η hhc (abs_nonneg t) hderiv
  refine ⟨∫ τ in (0 : ℝ)..|t|, h τ, ?_⟩
  have e₀ : β 0 = α 0 := by
    change α (σ * 0) = α 0
    rw [mul_zero]
  have e₁ : β |t| = α t := by
    change α (σ * |t|) = α t
    rw [hσt]
  rw [e₀, e₁] at hres
  exact hres

theorem mem_rightHandSet_of_mem_closure {b : ℝ} {j w : c.total}
    (hj : j ∈ g.criticalPoints) (hK : IsClosed {x | g x = b ∧ x ∈ η.rightHandSet j})
    (hw : w ∈ hitSet η b) (hcl : w ∈ closure (η.rightHandSet j)) : w ∈ η.rightHandSet j := by
  have hcont : ContinuousAt (hitPoint η b) w :=
    ((contMDiffOn_hitPoint η b).continuousOn.continuousAt
      ((isOpen_hitSet η b).mem_nhds hw))
  have hfreq : ∃ᶠ z in 𝓝 w, hitPoint η b z ∈ {x | g x = b ∧ x ∈ η.rightHandSet j} := by
    have h₁ := mem_closure_iff_frequently.mp hcl
    refine (h₁.and_eventually ((isOpen_hitSet η b).mem_nhds hw)).mono fun z hz => ?_
    exact ⟨value_hitPoint hz.2, (flow_mem_rightHandSet_iff hz.2.1 hj _).mpr hz.1⟩
  have hmem := hK.mem_of_frequently_of_tendsto hfreq hcont
  exact (flow_mem_rightHandSet_iff hw.1 hj _).mp hmem.2

theorem mem_hitSet_of_regular {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1)
    (hreg : ∀ r ∈ g.criticalPoints, g r ≠ b) {w : c.total} (hw : g w ∈ Ioo (0 : ℝ) 1)
    (hc : w ∉ g.criticalPoints)
    (hlow : ∀ r ∈ g.criticalPoints, g r < b → w ∉ η.leftHandSet r)
    (hhigh : ∀ r ∈ g.criticalPoints, b < g r → w ∉ η.rightHandSet r) : w ∈ hitSet η b := by
  rcases mem_levelDomain_or (ξ := η) hreg hb hw with h | ⟨r, hr, hlt, h⟩ | ⟨r, hr, hlt, h⟩
  · exact ⟨hw, hc, h.2⟩
  · exact absurd h (hlow r hr hlt)
  · exact absurd h (hhigh r hr hlt)

theorem apply_toFun_mem_Ioo {p : c.total} {l : ℕ} (D : ModelDisc η p l)
    {z : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin (k + 2 - l))} (hz : z ∈ D.domain) :
    g (D.toFun z) ∈ Ioo (0 : ℝ) 1 := by
  have hloc : IsLocalDiffeomorphAt
      𝓘(ℝ, EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin (k + 2 - l)))
      (cobordismModel (k + 1)) ∞ D.toFun z := by
    refine PartialDiffeomorph.isLocalDiffeomorphAt _ _ _
      { toFun := D.toFun
        invFun := D.inv
        source := D.domain
        target := D.toFun '' D.domain
        map_source' := fun y hy => mem_image_of_mem _ hy
        map_target' := fun y hy => (D.apply_inv y hy).1
        left_inv' := fun y hy => D.inv_apply y hy
        right_inv' := fun y hy => (D.apply_inv y hy).2
        open_source := D.isOpen_domain
        open_target := D.isOpen_image
        contMDiffOn_toFun := D.contMDiffOn
        contMDiffOn_invFun := D.contMDiffOn_inv } hz
  have hint : (cobordismModel (k + 1)).IsInteriorPoint (D.toFun z) :=
    (hloc.isInteriorPoint_iff (by simp)).mp BoundarylessManifold.isInteriorPoint
  have hnb : D.toFun z ∉ (cobordismModel (k + 1)).boundary c.total := fun h =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).mp hint h
  rw [c.boundary_total] at hnb
  refine ⟨lt_of_le_of_ne (g.mem_Icc _).1 fun h => hnb ?_,
    lt_of_le_of_ne (g.mem_Icc _).2 fun h => hnb ?_⟩
  · exact Or.inl (Or.inl ((g.eq_zero_iff _).mp h.symm))
  · exact Or.inr ((g.eq_one_iff _).mp h)

theorem toFun_mem_rightHandSet {p : c.total} {l : ℕ} (D : ModelDisc η p l)
    {y : EuclideanSpace ℝ (Fin (k + 2 - l))} (hy : ‖y‖ ≤ 2 * D.radius) :
    D.toFun (0, y) ∈ η.rightHandSet p := by
  have hdom : ∀ t : ℝ, t ≤ 0 → (Real.exp (-1 * t) • (0 : EuclideanSpace ℝ (Fin l)),
      Real.exp (1 * t) • y) ∈ D.domain := by
    intro t ht
    refine D.mem_domain _ ?_ ?_
    · simp [D.radius_pos.le]
    · change ‖Real.exp (1 * t) • y‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine le_trans (mul_le_of_le_one_left (norm_nonneg _) ?_) hy
      exact Real.exp_le_one_iff.mpr (by linarith)
  refine ⟨fun t => D.toFun (Real.exp (-1 * t) • 0, Real.exp (1 * t) • y), by simp, ?_, ?_⟩
  · intro t ht
    have h := D.hasMFDerivAt_curve (σ := 1) (hdom t ht)
    rw [one_smul] at h
    exact h.hasMFDerivWithinAt
  · have h0 : (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin (k + 2 - l))) ∈ D.domain :=
      D.mem_domain 0 (by simp [D.radius_pos.le]) (by simp [D.radius_pos.le])
    have hc : ContinuousAt D.toFun 0 :=
      (D.contMDiffOn.continuousOn).continuousAt (D.isOpen_domain.mem_nhds h0)
    have he : Tendsto (fun t : ℝ => Real.exp (1 * t) • y) atBot (𝓝 0) := by
      have h := Real.tendsto_exp_atBot.smul_const y
      rw [zero_smul] at h
      simpa using h
    have hg : Tendsto (fun t : ℝ => (Real.exp (-1 * t) • (0 : EuclideanSpace ℝ (Fin l)),
        Real.exp (1 * t) • y)) atBot (𝓝 0) := by
      refine Tendsto.prodMk_nhds ?_ he
      simp
    have h := hc.tendsto.comp hg
    rwa [D.apply_zero] at h

theorem notMem_closure_rightHandSet_low {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1)
    (hreg : ∀ r ∈ g.criticalPoints, g r ≠ b) {j p : c.total} (hj : j ∈ g.criticalPoints)
    (hK : IsClosed {x | g x = b ∧ x ∈ η.rightHandSet j}) {l : ℕ} (hp : p ∈ η.criticalOfIndex l)
    (h₁ : Disjoint (η.leftHandSet p) (η.rightHandSet j))
    (h₂ : Disjoint (η.rightHandSet p) (η.rightHandSet j))
    (hlow : ∀ r ∈ g.criticalPoints, g r < b → ∀ w ∉ g.criticalPoints,
      w ∈ η.rightHandSet p → w ∉ η.leftHandSet r)
    (hhigh : ∀ r ∈ g.criticalPoints, b < g r → ∀ w ∉ g.criticalPoints,
      w ∈ η.rightHandSet p → w ∉ η.rightHandSet r) :
    p ∉ closure (η.rightHandSet j) := by
  intro hcl
  have hpc : p ∈ g.criticalPoints := hp.1
  obtain ⟨D⟩ := nonempty_modelDisc η hp
  set r := D.radius with hr
  have hr0 : 0 < r := D.radius_pos
  have h0 : (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin (k + 2 - l))) ∈ D.domain :=
    D.mem_domain 0 (by simp [D.radius_pos.le]) (by simp [D.radius_pos.le])
  have hpim : p ∈ D.toFun '' D.domain := ⟨0, h0, D.apply_zero⟩
  have hinvp : D.inv p = 0 := by
    have h := D.inv_apply 0 h0
    rwa [D.apply_zero] at h
  have hne : (𝓝[η.rightHandSet j] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  set F := Ultrafilter.of (𝓝[η.rightHandSet j] p) with hF
  have hFle : (F : Filter c.total) ≤ 𝓝[η.rightHandSet j] p := Ultrafilter.of_le _
  have hFp : (F : Filter c.total) ≤ 𝓝 p := hFle.trans nhdsWithin_le_nhds
  have hinv : Tendsto D.inv F (𝓝 0) := by
    have h := (D.contMDiffOn_inv.continuousOn.continuousAt
      (D.isOpen_image.mem_nhds hpim)).tendsto
    rw [hinvp] at h
    exact h.mono_left hFp
  have hev : ∀ᶠ z in (F : Filter c.total), z ∈ η.rightHandSet j ∧ z ∈ D.toFun '' D.domain ∧
      ‖(D.inv z).1‖ < r ∧ ‖(D.inv z).2‖ < r ∧ g z ∈ Ioo (0 : ℝ) 1 := by
    have hA : ∀ᶠ z in (F : Filter c.total), z ∈ η.rightHandSet j :=
      hFle self_mem_nhdsWithin
    have hB : ∀ᶠ z in (F : Filter c.total), z ∈ D.toFun '' D.domain :=
      hFp (D.isOpen_image.mem_nhds hpim)
    have hC : ∀ᶠ z in (F : Filter c.total), ‖(D.inv z).1‖ < r :=
      (hinv.fst_nhds.norm).eventually (gt_mem_nhds (by simpa using hr0))
    have hD : ∀ᶠ z in (F : Filter c.total), ‖(D.inv z).2‖ < r :=
      (hinv.snd_nhds.norm).eventually (gt_mem_nhds (by simpa using hr0))
    have hE : ∀ᶠ z in (F : Filter c.total), g z ∈ Ioo (0 : ℝ) 1 :=
      hFp (g.contMDiff.continuous.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds (mem_Ioo_of_mem_criticalPoints hpc)))
    filter_upwards [hA, hB, hC, hD, hE] with z a b c d e using ⟨a, b, c, d, e⟩
  have hv : ∀ z, z ∈ η.rightHandSet j → z ∈ D.toFun '' D.domain → ‖(D.inv z).1‖ < r →
      (D.inv z).2 ≠ 0 := by
    intro z hz hzim hz1 h2
    have he : D.toFun ((D.inv z).1, 0) = z := by
      rw [← h2]
      exact (D.apply_inv z hzim).2
    have hL := D.mem_leftHandSet (x := (D.inv z).1) (by linarith)
    rw [he] at hL
    exact h₁.le_bot ⟨hL, hz⟩
  set w : c.total → c.total := fun z => D.toFun ((‖(D.inv z).2‖ / r) • (D.inv z).1,
    (r / ‖(D.inv z).2‖) • (D.inv z).2) with hw
  have hwR : ∀ᶠ z in (F : Filter c.total), w z ∈ η.rightHandSet j := by
    filter_upwards [hev] with z ⟨hzR, hzim, hz1, hz2, hzg⟩
    have hv0 := hv z hzR hzim hz1
    have hvn : 0 < ‖(D.inv z).2‖ := norm_pos_iff.mpr hv0
    set u := (D.inv z).1 with hu
    set v := (D.inv z).2 with hv'
    set t : ℝ := Real.log (r / ‖v‖) with ht
    have ht0 : 0 ≤ t := Real.log_nonneg ((one_le_div hvn).mpr hz2.le)
    have hexp : Real.exp t = r / ‖v‖ := Real.exp_log (div_pos hr0 hvn)
    have hexp' : Real.exp (-t) = ‖v‖ / r := by rw [Real.exp_neg, hexp, inv_div]
    set α : ℝ → c.total := fun s => D.toFun (Real.exp (-1 * s) • u, Real.exp (1 * s) • v) with hα
    have hbound : ∀ s, 0 ≤ s → s ≤ t → ‖Real.exp (-1 * s) • u‖ ≤ 2 * r ∧
        ‖Real.exp (1 * s) • v‖ ≤ 2 * r := by
      intro s hs0 hst
      refine ⟨?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        refine le_trans (mul_le_of_le_one_left (norm_nonneg _) ?_) (by linarith)
        exact Real.exp_le_one_iff.mpr (by linarith)
      · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
        have h : Real.exp s ≤ r / ‖v‖ := hexp ▸ Real.exp_le_exp.mpr hst
        have h' := mul_le_mul_of_nonneg_right h (norm_nonneg v)
        rw [div_mul_cancel₀ _ hvn.ne'] at h'
        linarith
    have hdom : ∀ s, 0 ≤ s → s ≤ t → (Real.exp (-1 * s) • u, Real.exp (1 * s) • v) ∈ D.domain :=
      fun s hs0 hst => D.mem_domain _ (hbound s hs0 hst).1 (hbound s hs0 hst).2
    have hα0 : α 0 = z := by
      change D.toFun (Real.exp (-1 * 0) • u, Real.exp (1 * 0) • v) = z
      rw [mul_zero, mul_zero, Real.exp_zero, one_smul, one_smul]
      exact (D.apply_inv z hzim).2
    have hαt : α t = w z := by
      change D.toFun (Real.exp (-1 * t) • u, Real.exp (1 * t) • v) = _
      rw [neg_one_mul, one_mul, hexp, hexp']
    have hint : ∀ s, |s| ≤ |t| → 0 ≤ s * t → 0 ≤ s ∧ s ≤ t ∨ s = 0 := by
      intro s hs hst
      rw [abs_of_nonneg ht0] at hs
      rcases ht0.lt_or_eq with htpos | hteq
      · exact Or.inl ⟨nonneg_of_mul_nonneg_left hst htpos, (le_abs_self s).trans hs⟩
      · rw [← hteq] at hs
        exact Or.inr (abs_nonpos_iff.mp hs)
    have hsmem : ∀ s, |s| ≤ |t| → 0 ≤ s * t → 0 ≤ s ∧ s ≤ t := fun s hs hst => by
      rcases hint s hs hst with h | h
      · exact h
      · exact ⟨h.ge, h.le.trans ht0⟩
    have hcurve : ∀ s, 0 ≤ s → s ≤ t → HasMFDerivAt 𝓘(ℝ) (cobordismModel (k + 1)) α s
        ((1 : ℝ →L[ℝ] ℝ).smulRight (η.toFun (α s))) := fun s hs0 hst => by
      have h := D.hasMFDerivAt_curve (σ := 1) (hdom s hs0 hst)
      rw [one_smul] at h
      exact h
    obtain ⟨s, hs⟩ := exists_flow_eq_of_integralCurve (η := η) (α := α) (t := t)
      (fun τ h1 h2 => hcurve τ (hsmem τ h1 h2).1 (hsmem τ h1 h2).2)
      (fun τ h1 h2 => apply_toFun_mem_Ioo D (hdom τ (hsmem τ h1 h2).1 (hsmem τ h1 h2).2))
    rw [hαt, hα0] at hs
    rw [hs]
    exact (flow_mem_rightHandSet_iff hzg hj s).mpr hzR
  have hsphere : ∀ᶠ z in (F : Filter c.total),
      (r / ‖(D.inv z).2‖) • (D.inv z).2 ∈ sphere (0 : EuclideanSpace ℝ (Fin (k + 2 - l))) r := by
    filter_upwards [hev] with z ⟨hzR, hzim, hz1, hz2, hzg⟩
    have hvn : 0 < ‖(D.inv z).2‖ := norm_pos_iff.mpr (hv z hzR hzim hz1)
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (div_nonneg hr0.le hvn.le),
      div_mul_cancel₀ _ hvn.ne']
  obtain ⟨v', hv', hlimv⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (k + 2 - l)))
    r).ultrafilter_le_nhds (F.map fun z => (r / ‖(D.inv z).2‖) • (D.inv z).2)
    (le_principal_iff.mpr hsphere)
  have hvnorm : ‖v'‖ = r := mem_sphere_zero_iff_norm.mp hv'
  have hdom' : ((0 : EuclideanSpace ℝ (Fin l)), v') ∈ D.domain :=
    D.mem_domain _ (by simp [D.radius_pos.le]) (by
      change ‖v'‖ ≤ 2 * r
      linarith)
  have hwlim : Tendsto w F (𝓝 (D.toFun (0, v'))) := by
    have hu : Tendsto (fun z => (‖(D.inv z).2‖ / r) • (D.inv z).1) F (𝓝 0) := by
      have h := (hinv.snd_nhds.norm.div_const r).smul hinv.fst_nhds
      simpa using h
    exact ((D.contMDiffOn.continuousOn.continuousAt
      (D.isOpen_domain.mem_nhds hdom')).tendsto).comp (hu.prodMk_nhds hlimv)
  set w' := D.toFun (0, v') with hw'
  have hclw : w' ∈ closure (η.rightHandSet j) :=
    mem_closure_of_tendsto hwlim hwR
  have hwp : w' ∈ η.rightHandSet p := toFun_mem_rightHandSet D (by
    rw [hvnorm]
    linarith)
  have hwg : g w' ∈ Ioo (0 : ℝ) 1 := apply_toFun_mem_Ioo D hdom'
  have hwc : w' ∉ g.criticalPoints := D.notMem_criticalPoints_apply hdom' fun h => by
    have h' : v' = 0 := (Prod.ext_iff.mp h).2
    rw [h', norm_zero] at hvnorm
    exact hr0.ne hvnorm
  have hwh : w' ∈ hitSet η b := by
    exact mem_hitSet_of_regular hb hreg hwg hwc (fun q hq hlt => hlow q hq hlt _ hwc hwp)
      fun q hq hlt => hhigh q hq hlt _ hwc hwp
  exact h₂.le_bot ⟨hwp, mem_rightHandSet_of_mem_closure hj hK hwh hclw⟩

theorem notMem_closure_rightHandSet_high {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1)
    (hreg : ∀ r ∈ g.criticalPoints, g r ≠ b) {j p : c.total} (hj : j ∈ g.criticalPoints)
    (hK : IsClosed {x | g x = b ∧ x ∈ η.rightHandSet j}) {l : ℕ} (hp : p ∈ η.criticalOfIndex l)
    (h₁ : Disjoint (η.leftHandSet p) (η.rightHandSet j))
    (h₂ : Disjoint (η.rightHandSet p) (η.rightHandSet j))
    (hlow : ∀ r ∈ g.criticalPoints, g r < b → ∀ w ∉ g.criticalPoints,
      w ∈ η.leftHandSet p → w ∉ η.leftHandSet r)
    (hhigh : ∀ r ∈ g.criticalPoints, b < g r → ∀ w ∉ g.criticalPoints,
      w ∈ η.leftHandSet p → w ∉ η.rightHandSet r) :
    p ∉ closure (η.rightHandSet j) := by
  intro hcl
  have hpc : p ∈ g.criticalPoints := hp.1
  obtain ⟨D⟩ := nonempty_modelDisc η hp
  set r := D.radius with hr
  have hr0 : 0 < r := D.radius_pos
  have h0 : (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin (k + 2 - l))) ∈ D.domain :=
    D.mem_domain 0 (by simp [D.radius_pos.le]) (by simp [D.radius_pos.le])
  have hpim : p ∈ D.toFun '' D.domain := ⟨0, h0, D.apply_zero⟩
  have hinvp : D.inv p = 0 := by
    have h := D.inv_apply 0 h0
    rwa [D.apply_zero] at h
  have hne : (𝓝[η.rightHandSet j] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  set F := Ultrafilter.of (𝓝[η.rightHandSet j] p) with hF
  have hFle : (F : Filter c.total) ≤ 𝓝[η.rightHandSet j] p := Ultrafilter.of_le _
  have hFp : (F : Filter c.total) ≤ 𝓝 p := hFle.trans nhdsWithin_le_nhds
  have hinv : Tendsto D.inv F (𝓝 0) := by
    have h := (D.contMDiffOn_inv.continuousOn.continuousAt
      (D.isOpen_image.mem_nhds hpim)).tendsto
    rw [hinvp] at h
    exact h.mono_left hFp
  have hev : ∀ᶠ z in (F : Filter c.total), z ∈ η.rightHandSet j ∧ z ∈ D.toFun '' D.domain ∧
      ‖(D.inv z).1‖ < r ∧ ‖(D.inv z).2‖ < r ∧ g z ∈ Ioo (0 : ℝ) 1 := by
    have hA : ∀ᶠ z in (F : Filter c.total), z ∈ η.rightHandSet j :=
      hFle self_mem_nhdsWithin
    have hB : ∀ᶠ z in (F : Filter c.total), z ∈ D.toFun '' D.domain :=
      hFp (D.isOpen_image.mem_nhds hpim)
    have hC : ∀ᶠ z in (F : Filter c.total), ‖(D.inv z).1‖ < r :=
      (hinv.fst_nhds.norm).eventually (gt_mem_nhds (by simpa using hr0))
    have hD : ∀ᶠ z in (F : Filter c.total), ‖(D.inv z).2‖ < r :=
      (hinv.snd_nhds.norm).eventually (gt_mem_nhds (by simpa using hr0))
    have hE : ∀ᶠ z in (F : Filter c.total), g z ∈ Ioo (0 : ℝ) 1 :=
      hFp (g.contMDiff.continuous.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds (mem_Ioo_of_mem_criticalPoints hpc)))
    filter_upwards [hA, hB, hC, hD, hE] with z a b c d e using ⟨a, b, c, d, e⟩
  have hv : ∀ z, z ∈ η.rightHandSet j → z ∈ D.toFun '' D.domain → ‖(D.inv z).2‖ < r →
      (D.inv z).1 ≠ 0 := by
    intro z hz hzim hz2 h1
    have he : D.toFun (0, (D.inv z).2) = z := by
      rw [← h1]
      exact (D.apply_inv z hzim).2
    have hR := toFun_mem_rightHandSet D (y := (D.inv z).2) (by linarith)
    rw [he] at hR
    exact h₂.le_bot ⟨hR, hz⟩
  set w : c.total → c.total := fun z => D.toFun ((r / ‖(D.inv z).1‖) • (D.inv z).1,
    (‖(D.inv z).1‖ / r) • (D.inv z).2) with hw
  have hwR : ∀ᶠ z in (F : Filter c.total), w z ∈ η.rightHandSet j := by
    filter_upwards [hev] with z ⟨hzR, hzim, hz1, hz2, hzg⟩
    have hu0 := hv z hzR hzim hz2
    have hun : 0 < ‖(D.inv z).1‖ := norm_pos_iff.mpr hu0
    set u := (D.inv z).1 with hu
    set v := (D.inv z).2 with hv'
    set t : ℝ := Real.log (‖u‖ / r) with ht
    have ht0 : t ≤ 0 := Real.log_nonpos (div_nonneg hun.le hr0.le)
      ((div_le_one hr0).mpr hz1.le)
    have hexp : Real.exp t = ‖u‖ / r := Real.exp_log (div_pos hun hr0)
    have hexp' : Real.exp (-t) = r / ‖u‖ := by rw [Real.exp_neg, hexp, inv_div]
    set α : ℝ → c.total := fun s => D.toFun (Real.exp (-1 * s) • u, Real.exp (1 * s) • v) with hα
    have hbound : ∀ s, t ≤ s → s ≤ 0 → ‖Real.exp (-1 * s) • u‖ ≤ 2 * r ∧
        ‖Real.exp (1 * s) • v‖ ≤ 2 * r := by
      intro s hts hs0
      refine ⟨?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, neg_one_mul]
        have h : Real.exp (-s) ≤ r / ‖u‖ := hexp' ▸ Real.exp_le_exp.mpr (by linarith)
        have h' := mul_le_mul_of_nonneg_right h (norm_nonneg u)
        rw [div_mul_cancel₀ _ hun.ne'] at h'
        linarith
      · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        refine le_trans (mul_le_of_le_one_left (norm_nonneg _) ?_) (by linarith)
        exact Real.exp_le_one_iff.mpr (by linarith)
    have hdom : ∀ s, t ≤ s → s ≤ 0 → (Real.exp (-1 * s) • u, Real.exp (1 * s) • v) ∈ D.domain :=
      fun s hts hs0 => D.mem_domain _ (hbound s hts hs0).1 (hbound s hts hs0).2
    have hα0 : α 0 = z := by
      change D.toFun (Real.exp (-1 * 0) • u, Real.exp (1 * 0) • v) = z
      rw [mul_zero, mul_zero, Real.exp_zero, one_smul, one_smul]
      exact (D.apply_inv z hzim).2
    have hαt : α t = w z := by
      change D.toFun (Real.exp (-1 * t) • u, Real.exp (1 * t) • v) = _
      rw [neg_one_mul, one_mul, hexp, hexp']
    have hsmem : ∀ s, |s| ≤ |t| → 0 ≤ s * t → t ≤ s ∧ s ≤ 0 := by
      intro s hs hst
      rw [abs_of_nonpos ht0] at hs
      rcases ht0.lt_or_eq with htneg | hteq
      · have hs0 : s ≤ 0 := by
          by_contra h
          exact absurd hst (not_le.mpr (mul_neg_of_pos_of_neg (not_le.mp h) htneg))
        exact ⟨by linarith [neg_le_abs s], hs0⟩
      · rw [hteq, neg_zero] at hs
        have h := abs_nonpos_iff.mp hs
        exact ⟨by rw [h, hteq], h.le⟩
    have hcurve : ∀ s, t ≤ s → s ≤ 0 → HasMFDerivAt 𝓘(ℝ) (cobordismModel (k + 1)) α s
        ((1 : ℝ →L[ℝ] ℝ).smulRight (η.toFun (α s))) := fun s hts hs0 => by
      have h := D.hasMFDerivAt_curve (σ := 1) (hdom s hts hs0)
      rw [one_smul] at h
      exact h
    obtain ⟨s, hs⟩ := exists_flow_eq_of_integralCurve (η := η) (α := α) (t := t)
      (fun τ h1 h2 => hcurve τ (hsmem τ h1 h2).1 (hsmem τ h1 h2).2)
      (fun τ h1 h2 => apply_toFun_mem_Ioo D (hdom τ (hsmem τ h1 h2).1 (hsmem τ h1 h2).2))
    rw [hαt, hα0] at hs
    rw [hs]
    exact (flow_mem_rightHandSet_iff hzg hj s).mpr hzR
  have hsphere : ∀ᶠ z in (F : Filter c.total),
      (r / ‖(D.inv z).1‖) • (D.inv z).1 ∈ sphere (0 : EuclideanSpace ℝ (Fin l)) r := by
    filter_upwards [hev] with z ⟨hzR, hzim, hz1, hz2, hzg⟩
    have hun : 0 < ‖(D.inv z).1‖ := norm_pos_iff.mpr (hv z hzR hzim hz2)
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (div_nonneg hr0.le hun.le),
      div_mul_cancel₀ _ hun.ne']
  obtain ⟨u', hu', hlimu⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin l))
    r).ultrafilter_le_nhds (F.map fun z => (r / ‖(D.inv z).1‖) • (D.inv z).1)
    (le_principal_iff.mpr hsphere)
  have hunorm : ‖u'‖ = r := mem_sphere_zero_iff_norm.mp hu'
  have hdom' : (u', (0 : EuclideanSpace ℝ (Fin (k + 2 - l)))) ∈ D.domain :=
    D.mem_domain _ (by
      change ‖u'‖ ≤ 2 * r
      linarith) (by simp [D.radius_pos.le])
  have hwlim : Tendsto w F (𝓝 (D.toFun (u', 0))) := by
    have hv0 : Tendsto (fun z => (‖(D.inv z).1‖ / r) • (D.inv z).2) F (𝓝 0) := by
      have h := (hinv.fst_nhds.norm.div_const r).smul hinv.snd_nhds
      simpa using h
    exact ((D.contMDiffOn.continuousOn.continuousAt
      (D.isOpen_domain.mem_nhds hdom')).tendsto).comp ((show Tendsto (fun z => (r / ‖(D.inv z).1‖) • (D.inv z).1) F (𝓝 u') from hlimu).prodMk_nhds hv0)
  set w' := D.toFun (u', 0) with hw'
  have hclw : w' ∈ closure (η.rightHandSet j) :=
    mem_closure_of_tendsto hwlim hwR
  have hwp : w' ∈ η.leftHandSet p := D.mem_leftHandSet (by
    rw [hunorm]
    linarith)
  have hwg : g w' ∈ Ioo (0 : ℝ) 1 := apply_toFun_mem_Ioo D hdom'
  have hwc : w' ∉ g.criticalPoints := D.notMem_criticalPoints_apply hdom' fun h => by
    have h' : u' = 0 := (Prod.ext_iff.mp h).1
    rw [h', norm_zero] at hunorm
    exact hr0.ne hunorm
  have hwh : w' ∈ hitSet η b := by
    exact mem_hitSet_of_regular hb hreg hwg hwc (fun q hq hlt => hlow q hq hlt _ hwc hwp)
      fun q hq hlt => hhigh q hq hlt _ hwc hwp
  exact h₁.le_bot ⟨hwp, mem_rightHandSet_of_mem_closure hj hK hwh hclw⟩

end Novikov.SmoothCobordism.Slide
