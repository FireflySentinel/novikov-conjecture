module

public import Novikov.SmoothCobordism.Level.Sphere
public import Novikov.SmoothCobordism.Slide.FlowLevel
public import Novikov.SmoothCobordism.Slide.Separation

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.HandleSlide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level Slide

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}
  {ξ : f.GradientLikeField} {p : c.total} {l : ℕ} (D : ModelDisc ξ p l)

def pushOffPoint (u : EuclideanSpace ℝ (Fin l)) (y : EuclideanSpace ℝ (Fin (k + 2 - l))) :
    c.total :=
  D.toFun (√(D.radius ^ 2 + ‖y‖ ^ 2) • u, y)

def coreDiskPoint (e : EuclideanSpace ℝ (Fin (k + 2 - l))) (x : EuclideanSpace ℝ (Fin l)) :
    c.total :=
  D.toFun (x, √(D.radius ^ 2 + ‖x‖ ^ 2) • e)

theorem sqrt_radius_le {t : ℝ} (ht : 0 ≤ t) (h : t ≤ D.radius) :
    √(D.radius ^ 2 + t ^ 2) ≤ 2 * D.radius := by
  have hr := D.radius_pos
  refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
  nlinarith

theorem pushOff_mem_domain {u : EuclideanSpace ℝ (Fin l)}
    {y : EuclideanSpace ℝ (Fin (k + 2 - l))} (hu : ‖u‖ = 1) (hy : ‖y‖ ≤ D.radius) :
    (√(D.radius ^ 2 + ‖y‖ ^ 2) • u, y) ∈ D.domain := by
  refine D.mem_domain _ ?_ ?_
  · change ‖√(D.radius ^ 2 + ‖y‖ ^ 2) • u‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hu, mul_one]
    exact sqrt_radius_le D (norm_nonneg _) hy
  · change ‖y‖ ≤ _
    linarith [D.radius_pos]

theorem coreDisk_mem_domain {e : EuclideanSpace ℝ (Fin (k + 2 - l))}
    {x : EuclideanSpace ℝ (Fin l)} (he : ‖e‖ = 1) (hx : ‖x‖ ≤ D.radius) :
    (x, √(D.radius ^ 2 + ‖x‖ ^ 2) • e) ∈ D.domain := by
  refine D.mem_domain _ ?_ ?_
  · change ‖x‖ ≤ _
    linarith [D.radius_pos]
  · change ‖√(D.radius ^ 2 + ‖x‖ ^ 2) • e‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), he, mul_one]
    exact sqrt_radius_le D (norm_nonneg _) hx

theorem value_pushOffPoint {u : EuclideanSpace ℝ (Fin l)}
    {y : EuclideanSpace ℝ (Fin (k + 2 - l))} (hu : ‖u‖ = 1) (hy : ‖y‖ ≤ D.radius) :
    f (pushOffPoint D u y) = f p - D.radius ^ 2 := by
  rw [pushOffPoint, D.value _ (pushOff_mem_domain D hu hy)]
  change f p - ‖√(D.radius ^ 2 + ‖y‖ ^ 2) • u‖ ^ 2 + ‖y‖ ^ 2 = _
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hu, mul_one,
    Real.sq_sqrt (by positivity)]
  ring

theorem value_coreDiskPoint {e : EuclideanSpace ℝ (Fin (k + 2 - l))}
    {x : EuclideanSpace ℝ (Fin l)} (he : ‖e‖ = 1) (hx : ‖x‖ ≤ D.radius) :
    f (coreDiskPoint D e x) = f p + D.radius ^ 2 := by
  rw [coreDiskPoint, D.value _ (coreDisk_mem_domain D he hx)]
  change f p - ‖x‖ ^ 2 + ‖√(D.radius ^ 2 + ‖x‖ ^ 2) • e‖ ^ 2 = _
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), he, mul_one,
    Real.sq_sqrt (by positivity)]
  ring

theorem levelPush_pushOffPoint {u : EuclideanSpace ℝ (Fin l)}
    {e : EuclideanSpace ℝ (Fin (k + 2 - l))} {μ : ℝ} (hu : ‖u‖ = 1) (he : ‖e‖ = 1)
    (hμ : 0 < μ) (hμr : μ ≤ D.radius) (hlow : 0 < f p - D.radius ^ 2)
    (hhigh : f p + D.radius ^ 2 < 1)
    (hreg : ∀ q ∈ f.criticalPoints, f q ≠ f p + D.radius ^ 2) :
    levelPush ξ (f p + D.radius ^ 2) (pushOffPoint D u (μ • e)) =
      coreDiskPoint D e (μ • u) := by
  set r := D.radius with hr
  have hr0 : 0 < r := D.radius_pos
  set ρ := √(r ^ 2 + μ ^ 2) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
  have hρsq : ρ ^ 2 = r ^ 2 + μ ^ 2 := Real.sq_sqrt (by positivity)
  have hρ2 : ρ ≤ 2 * r := sqrt_radius_le D hμ.le hμr
  have hμρ : μ ≤ ρ := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  set T := Real.log (ρ / μ) with hT
  have hT0 : 0 ≤ T := Real.log_nonneg ((one_le_div hμ).mpr hμρ)
  have heT : Real.exp T = ρ / μ := Real.exp_log (div_pos hρ0 hμ)
  set x : EuclideanSpace ℝ (Fin l) := ρ • u with hx
  set y : EuclideanSpace ℝ (Fin (k + 2 - l)) := μ • e with hy
  have hxn : ‖x‖ = ρ := by rw [hx, norm_smul, Real.norm_of_nonneg hρ0.le, hu, mul_one]
  have hyn : ‖y‖ = μ := by rw [hy, norm_smul, Real.norm_of_nonneg hμ.le, he, mul_one]
  set α : ℝ → c.total := fun t => D.toFun (Real.exp (-1 * t) • x, Real.exp (1 * t) • y) with hα
  have hxt : ∀ t, ‖Real.exp (-1 * t) • x‖ = Real.exp (-t) * ρ := fun t => by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hxn, neg_one_mul]
  have hyt : ∀ t, ‖Real.exp (1 * t) • y‖ = Real.exp t * μ := fun t => by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hyn, one_mul]
  have hyT : Real.exp T * μ = ρ := by rw [heT, div_mul_cancel₀ _ hμ.ne']
  have hxT : Real.exp (-T) * ρ = μ := by
    rw [Real.exp_neg, heT, inv_div, div_mul_cancel₀ _ hρ0.ne']
  have hbound : ∀ t, 0 ≤ t → t ≤ T →
      Real.exp (-t) * ρ ≤ ρ ∧ Real.exp t * μ ≤ ρ ∧ μ ≤ Real.exp (-t) * ρ ∧
        μ ≤ Real.exp t * μ := by
    intro t h0 h1
    refine ⟨mul_le_of_le_one_left hρ0.le (Real.exp_le_one_iff.mpr (by linarith)), ?_, ?_,
      le_mul_of_one_le_left hμ.le (Real.one_le_exp h0)⟩
    · rw [← hyT]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h1) hμ.le
    · conv_lhs => rw [← hxT]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hρ0.le
  have hdom : ∀ t, 0 ≤ t → t ≤ T →
      (Real.exp (-1 * t) • x, Real.exp (1 * t) • y) ∈ D.domain := by
    intro t h0 h1
    obtain ⟨h₁, h₂, -, -⟩ := hbound t h0 h1
    refine D.mem_domain _ ?_ ?_
    · change ‖Real.exp (-1 * t) • x‖ ≤ _
      rw [hxt]
      exact h₁.trans hρ2
    · change ‖Real.exp (1 * t) • y‖ ≤ _
      rw [hyt]
      exact h₂.trans hρ2
  have hval : ∀ t, 0 ≤ t → t ≤ T →
      f (α t) = f p - (Real.exp (-t) * ρ) ^ 2 + (Real.exp t * μ) ^ 2 := by
    intro t h0 h1
    change f (D.toFun _) = _
    rw [D.value _ (hdom t h0 h1)]
    change f p - ‖Real.exp (-1 * t) • x‖ ^ 2 + ‖Real.exp (1 * t) • y‖ ^ 2 = _
    rw [hxt, hyt]
  have habs : ∀ τ : ℝ, |τ| ≤ |T| → 0 ≤ τ * T → 0 ≤ τ ∧ τ ≤ T := by
    intro τ h1 h2
    rw [abs_of_nonneg hT0] at h1
    refine ⟨?_, (le_abs_self τ).trans h1⟩
    rcases hT0.eq_or_lt with h | h
    · rw [← h] at h1
      rw [abs_nonpos_iff.mp h1]
    · exact nonneg_of_mul_nonneg_left h2 h
  have hrange : ∀ t, 0 ≤ t → t ≤ T → f (α t) ∈ Ioo (0 : ℝ) 1 := by
    intro t h0 h1
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hbound t h0 h1
    have e₁ := pow_le_pow_left₀ (mul_nonneg (Real.exp_pos (-t)).le hρ0.le) h₁ 2
    have e₂ := pow_le_pow_left₀ (mul_nonneg (Real.exp_pos t).le hμ.le) h₂ 2
    have e₃ := pow_le_pow_left₀ hμ.le h₃ 2
    have e₄ := pow_le_pow_left₀ hμ.le h₄ 2
    rw [hval t h0 h1]
    constructor <;> linarith
  obtain ⟨s, hs⟩ := exists_flow_eq_of_integralCurve (η := ξ) (α := α) (t := T)
    (fun τ h1 h2 => by
      obtain ⟨h0, h1⟩ := habs τ h1 h2
      have h := D.hasMFDerivAt_curve (hdom τ h0 h1)
      rwa [one_smul] at h)
    (fun τ h1 h2 => by
      obtain ⟨h0, h1⟩ := habs τ h1 h2
      exact hrange τ h0 h1)
  have h0 : α 0 = pushOffPoint D u y := by
    change D.toFun _ = D.toFun _
    rw [mul_zero, mul_zero, Real.exp_zero, one_smul, one_smul, hyn]
  have hTv : α T = coreDiskPoint D e (μ • u) := by
    change D.toFun _ = D.toFun _
    have hn : ‖μ • u‖ = μ := by rw [norm_smul, Real.norm_of_nonneg hμ.le, hu, mul_one]
    rw [hn, neg_one_mul, one_mul, hx, hy, smul_smul, smul_smul, hxT, hyT]
  have hv : f (α T) = f p + r ^ 2 := by
    rw [hval T hT0 le_rfl, hxT, hyT, hρsq]
    ring
  have h00 : f (α 0) ∈ Ioo (0 : ℝ) 1 := hrange 0 le_rfl hT0
  rw [← h0, ← hTv, levelPush, levelTime_eq hreg h00 (hs ▸ hv), hs]

theorem pushOffPoint_zero_mem_leftHandSet {u : EuclideanSpace ℝ (Fin l)} (hu : ‖u‖ = 1) :
    pushOffPoint D u 0 ∈ ξ.leftHandSet p := by
  refine D.mem_leftHandSet ?_
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hu, mul_one]
  exact sqrt_radius_le D (norm_nonneg _) (by rw [norm_zero]; exact D.radius_pos.le)

theorem coreDiskPoint_zero_mem_rightHandSet {e : EuclideanSpace ℝ (Fin (k + 2 - l))}
    (he : ‖e‖ = 1) : coreDiskPoint D e 0 ∈ ξ.rightHandSet p := by
  set y : EuclideanSpace ℝ (Fin (k + 2 - l)) := √(D.radius ^ 2 + 0 ^ 2) • e with hy
  have hyn : ‖y‖ ≤ 2 * D.radius := by
    rw [hy, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), he, mul_one]
    exact sqrt_radius_le D le_rfl D.radius_pos.le
  have hdom : ∀ t : ℝ, t ≤ 0 → (Real.exp (-1 * t) • (0 : EuclideanSpace ℝ (Fin l)),
      Real.exp (1 * t) • y) ∈ D.domain := by
    intro t ht
    refine D.mem_domain _ (by simp [D.radius_pos.le]) ?_
    change ‖Real.exp (1 * t) • y‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (by linarith))).trans hyn
  refine ⟨fun t => D.toFun (Real.exp (-1 * t) • 0, Real.exp (1 * t) • y), ?_, ?_, ?_⟩
  · change D.toFun _ = D.toFun _
    rw [mul_zero, mul_zero, Real.exp_zero, one_smul, one_smul, norm_zero]
  · intro t ht
    have h := D.hasMFDerivAt_curve (hdom t ht)
    rw [one_smul] at h
    exact h.hasMFDerivWithinAt
  · have h0 : (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin (k + 2 - l))) ∈ D.domain :=
      D.mem_domain 0 (by simp [D.radius_pos.le]) (by simp [D.radius_pos.le])
    have hc : ContinuousAt D.toFun 0 :=
      (D.contMDiffOn.continuousOn).continuousAt (D.isOpen_domain.mem_nhds h0)
    have he' : Tendsto (fun t : ℝ => Real.exp (1 * t) • y) atBot (𝓝 0) := by
      have h := Real.tendsto_exp_atBot.smul_const y
      rw [zero_smul] at h
      simpa only [one_mul] using h
    have hg : Tendsto (fun t : ℝ => (Real.exp (-1 * t) • (0 : EuclideanSpace ℝ (Fin l)),
        Real.exp (1 * t) • y)) atBot (𝓝 0) := by
      refine Tendsto.prodMk_nhds ?_ he'
      simp
    have h := hc.tendsto.comp hg
    rwa [D.apply_zero] at h

theorem exists_pushOff_notMem {K : Set c.total} (hK : IsClosed K)
    (h : ∀ u : EuclideanSpace ℝ (Fin l), ‖u‖ = 1 → pushOffPoint D u 0 ∉ K) :
    ∃ η : ℝ, 0 < η ∧ η ≤ D.radius ∧
      ∀ (u : EuclideanSpace ℝ (Fin l)) (y : EuclideanSpace ℝ (Fin (k + 2 - l))), ‖u‖ = 1 →
        ‖y‖ ≤ η → pushOffPoint D u y ∉ K := by
  have hr := D.radius_pos
  have hQc : Continuous fun z : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin (k + 2 - l)) =>
      (√(D.radius ^ 2 + ‖z.2‖ ^ 2) • z.1, z.2) :=
    ((Real.continuous_sqrt.comp (continuous_const.add (continuous_snd.norm.pow 2))).smul
      continuous_fst).prodMk continuous_snd
  have hW : IsOpen (D.domain ∩ D.toFun ⁻¹' Kᶜ) :=
    D.contMDiffOn.continuousOn.isOpen_inter_preimage D.isOpen_domain hK.isOpen_compl
  have hsub : sphere (0 : EuclideanSpace ℝ (Fin l)) 1 ×ˢ
      {(0 : EuclideanSpace ℝ (Fin (k + 2 - l)))} ⊆
      (fun z : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin (k + 2 - l)) =>
        (√(D.radius ^ 2 + ‖z.2‖ ^ 2) • z.1, z.2)) ⁻¹' (D.domain ∩ D.toFun ⁻¹' Kᶜ) := by
    rintro ⟨u, y⟩ ⟨hu, hy⟩
    obtain rfl : y = 0 := hy
    have hu' : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    exact ⟨pushOff_mem_domain D hu' (norm_zero.trans_le hr.le), h u hu'⟩
  obtain ⟨U, W, -, hWo, hUs, hWs, hUW⟩ := generalized_tube_lemma
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin l)) 1) isCompact_singleton (hW.preimage hQc) hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hWo 0 (hWs rfl)
  refine ⟨min (δ / 2) D.radius, lt_min (half_pos hδ) hr, min_le_right _ _, fun u y hu hy => ?_⟩
  have hy' : y ∈ W := hball (mem_ball_zero_iff.mpr
    (hy.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))))
  exact (hUW (mk_mem_prod (hUs (mem_sphere_zero_iff_norm.mpr hu)) hy')).2

end Novikov.SmoothCobordism.HandleSlide
