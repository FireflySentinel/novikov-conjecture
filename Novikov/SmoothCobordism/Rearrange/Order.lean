module

public import Novikov.SmoothCobordism.Rearrange.Isotopy
public import Novikov.SmoothCobordism.Rearrange.Values
import Novikov.SmoothCobordism.Level.Sphere
import Novikov.SmoothCobordism.Slide.Transversality
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric TopologicalSpace Module
open scoped Manifold ContDiff ENNReal

namespace Novikov.SmoothCobordism.Rearrange

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}
  {ξ : f.GradientLikeField} {p : c.total}

namespace Box

variable (b : Box ξ p)

theorem eq_zero_of_tendsto_atBot {x : b.Stable} {y : b.Unstable} (hx : ‖x‖ ≤ b.radius)
    (hy : ‖y‖ < b.radius)
    (h : Tendsto (fun t => flow ξ t (b.point (x, y))) atBot (𝓝 p)) : x = 0 := by
  by_contra hx0
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hr := b.radius_pos
  set S := Real.log (b.radius / ‖x‖)
  have hS : 0 ≤ S := Real.log_nonneg ((one_le_div hn).mpr hx)
  have he : Real.exp S = b.radius / ‖x‖ := Real.exp_log (div_pos hr hn)
  have hx' : ‖Real.exp S • x‖ = b.radius := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, he, div_mul_cancel₀ _ hn.ne']
  have hcancel : Real.exp S * ‖Real.exp (-S) • y‖ = ‖y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, one_mul]
  obtain ⟨t, -, e, -⟩ := b.exists_flow_eq (x := Real.exp S • x) (y := Real.exp (-S) • y) (S := S)
    hx'.le hS (by rw [hcancel]; exact hy.le)
  have e₁ : Real.exp (-S) • Real.exp S • x = x := by
    rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  have e₂ : Real.exp S • Real.exp (-S) • y = y := by
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  rw [e₁, e₂] at e
  have hy' : ‖Real.exp (-S) • y‖ ≤ ‖y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hS))
  have hlow := le_value_of_tendsto_atBot h (-t)
  rw [← e, flow_neg_flow, b.value_point (b.mem (Real.exp S • x, Real.exp (-S) • y) hx'.le
    (hy'.trans hy.le))] at hlow
  change f p ≤ f p - ‖Real.exp S • x‖ ^ 2 + ‖Real.exp (-S) • y‖ ^ 2 at hlow
  rw [hx'] at hlow
  have := pow_lt_pow_left₀ (hy'.trans_lt hy) (norm_nonneg _) two_ne_zero
  linarith

theorem exists_of_tendsto_atBot (hp : p ∈ f.criticalPoints) {w : c.total} {e : ℝ} (he : 0 < e)
    (her : e < b.radius) (hw : f w = f p + e ^ 2)
    (h : Tendsto (fun t => flow ξ t w) atBot (𝓝 p)) :
    ∃ s : b.Unstable, ‖s‖ = e ∧ w = b.point (0, s) := by
  have hr := b.radius_pos
  obtain ⟨T, hT, hT0⟩ : ∃ T, flow ξ (-T) w ∈ b.inner ∧ 0 ≤ T :=
    (((h.comp tendsto_neg_atTop_atBot).eventually (b.isOpen_inner.mem_nhds b.mem_inner)).and
      (eventually_ge_atTop 0)).exists
  obtain ⟨⟨x, y⟩, hz, e₀⟩ := hT
  have hx : ‖x‖ < b.radius := mem_ball_zero_iff.mp hz.1
  have hy : ‖y‖ < b.radius := mem_ball_zero_iff.mp hz.2
  have hx0 : x = 0 := by
    refine b.eq_zero_of_tendsto_atBot hx.le hy ?_
    rw [e₀]
    exact tendsto_atBot_flow h _
  subst hx0
  have hwT : w = flow ξ T (b.point (0, y)) := by rw [e₀, flow_flow_neg]
  have hy0 : y ≠ 0 := by
    intro h0
    have : b.point (0, y) = p := by
      rw [h0]
      exact b.point_zero
    rw [this, flow_criticalPoint ξ hp] at hwT
    rw [hwT] at hw
    have := pow_pos he 2
    linarith
  obtain ⟨T', -, e', hpath⟩ := b.exists_exit (x := 0) (y := y)
    (by rw [norm_zero]; exact hr.le) hy.le hy0
  have hle : T ≤ T' := by
    by_contra hlt
    have hmono := monotone_value_flow ξ (b.point (0, y)) (not_le.mp hlt).le
    simp only at hmono
    rw [e', ← hwT, hw, smul_zero] at hmono
    have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have h₁ : ‖(b.radius / ‖y‖) • y‖ = b.radius := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hn.le), div_mul_cancel₀ _ hn.ne']
    rw [b.value_point (b.mem (0, (b.radius / ‖y‖) • y) (by rw [norm_zero]; exact hr.le) h₁.le)]
      at hmono
    change f p - ‖(0 : b.Stable)‖ ^ 2 + ‖(b.radius / ‖y‖) • y‖ ^ 2 ≤ f p + e ^ 2 at hmono
    rw [norm_zero, h₁] at hmono
    have := pow_lt_pow_left₀ her he.le two_ne_zero
    linarith
  obtain ⟨S, -, hS, e''⟩ := hpath T ⟨hT0, hle⟩
  rw [smul_zero, ← hwT] at e''
  have h₁ : ‖Real.exp S • y‖ ≤ b.radius := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hS
  refine ⟨Real.exp S • y, ?_, e''⟩
  rw [e'', b.value_point (b.mem (0, Real.exp S • y) (by rw [norm_zero]; exact hr.le) h₁)] at hw
  change f p - ‖(0 : b.Stable)‖ ^ 2 + ‖Real.exp S • y‖ ^ 2 = f p + e ^ 2 at hw
  rw [norm_zero] at hw
  exact (sq_eq_sq₀ (norm_nonneg _) he.le).mp (by linarith)

theorem exists_sphere_of_tendsto (hp : p ∈ f.criticalPoints) {w : c.total}
    (hw : w ∉ f.criticalPoints) (h : Tendsto (fun t => flow ξ t w) atTop (𝓝 p)) :
    ∃ u : b.Stable, ‖u‖ = b.radius / 2 ∧ ∃ t, w = flow ξ t (b.point (u, 0)) := by
  have hr := b.radius_pos
  obtain ⟨T, hT⟩ : ∃ T, flow ξ T w ∈ b.inner :=
    (h.eventually (b.isOpen_inner.mem_nhds b.mem_inner)).exists
  obtain ⟨⟨x, y⟩, hz, e₀⟩ := hT
  have hx : ‖x‖ < b.radius := mem_ball_zero_iff.mp hz.1
  have hy : ‖y‖ < b.radius := mem_ball_zero_iff.mp hz.2
  have hy0 : y = 0 := by
    refine b.eq_zero_of_tendsto hx hy.le ?_
    rw [e₀]
    exact tendsto_atTop_flow h _
  subst hy0
  have hwT : w = flow ξ (-T) (b.point (x, 0)) := by rw [e₀, flow_neg_flow]
  have hx0 : x ≠ 0 := by
    intro h0
    have : b.point (x, 0) = p := by
      rw [h0]
      exact b.point_zero
    rw [this, flow_criticalPoint ξ hp] at hwT
    exact hw (hwT ▸ hp)
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  set u : b.Stable := (b.radius / 2 / ‖x‖) • x
  have hu : ‖u‖ = b.radius / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (half_pos hr).le hn.le),
      div_mul_cancel₀ _ hn.ne']
  have step : ∀ x₁ x₂ : b.Stable, ‖x₁‖ ≤ b.radius → ∀ S : ℝ, 0 ≤ S →
      Real.exp (-S) • x₁ = x₂ → ∃ t, flow ξ t (b.point (x₁, 0)) = b.point (x₂, 0) := by
    intro x₁ x₂ h₁ S hS e
    obtain ⟨t, -, e', -⟩ := b.exists_flow_eq (x := x₁) (y := 0) h₁ hS
      (by rw [norm_zero, mul_zero]; exact hr.le)
    rw [smul_zero, e] at e'
    exact ⟨t, e'⟩
  refine ⟨u, hu, ?_⟩
  rcases le_total ‖x‖ (b.radius / 2) with hle | hle
  · have hS : 0 ≤ Real.log (b.radius / 2 / ‖x‖) := Real.log_nonneg ((one_le_div hn).mpr hle)
    obtain ⟨t, e⟩ := step u x (by rw [hu]; linarith) _ hS (by
      rw [Real.exp_neg, Real.exp_log (div_pos (half_pos hr) hn), smul_smul,
        inv_mul_cancel₀ (div_pos (half_pos hr) hn).ne', one_smul])
    exact ⟨-T + t, by rw [hwT, ← e, flow_flow]⟩
  · have hS : 0 ≤ Real.log (‖x‖ / (b.radius / 2)) :=
      Real.log_nonneg ((one_le_div (half_pos hr)).mpr hle)
    obtain ⟨t, e⟩ := step x u hx.le _ hS (by
      rw [Real.exp_neg, Real.exp_log (div_pos hn (half_pos hr)), inv_div])
    exact ⟨-T + -t, by rw [hwT, ← e, ← flow_flow ξ (-T) (-t), flow_neg_flow]⟩

theorem point_isInteriorPoint {z : b.Stable × b.Unstable} (hz : z ∈ b.chart.domain) :
    (cobordismModel (k + 1)).IsInteriorPoint (b.point z) := by
  rw [b.point_of_mem hz]
  exact ((b.chart.isSmoothOpenEmbedding.isLocalDiffeomorph ⟨z, hz⟩).isInteriorPoint_iff
    (by simp)).mp BoundarylessManifold.isInteriorPoint

theorem exists_inverse : ∃ κ : c.total → b.Stable × b.Unstable,
    IsOpen (range b.chart.toFun) ∧
    ContMDiffOn (cobordismModel (k + 1)) 𝓘(ℝ, b.Stable × b.Unstable) ∞ κ (range b.chart.toFun) ∧
      ∀ z ∈ b.chart.domain, κ (b.point z) = z := by
  have ho := b.chart.isSmoothOpenEmbedding.isOpenEmbedding
  have : Nonempty b.chart.domain := ⟨⟨0, b.chart.zero_mem⟩⟩
  refine ⟨fun w => (invFun b.chart.toFun w : b.chart.domain), ho.isOpen_range, ?_, fun z hz => ?_⟩
  · rintro _ ⟨w, rfl⟩
    have hloc := b.chart.isSmoothOpenEmbedding.isLocalDiffeomorph w
    have h₁ : ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ, b.Stable × b.Unstable) ∞
        hloc.localInverse (b.chart.toFun w) :=
      hloc.contMDiffOn_localInverse.contMDiffAt
        (hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source)
    have h₂ : ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ, b.Stable × b.Unstable) ∞
        (fun y => (hloc.localInverse y : b.Stable × b.Unstable)) (b.chart.toFun w) :=
      contMDiff_subtype_val.contMDiffAt.comp _ h₁
    refine (h₂.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hloc.localInverse_eventuallyEq_right,
      hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source] with y hy _
    change b.chart.toFun (hloc.localInverse y) = y at hy
    conv_lhs => rw [← hy]
    rw [leftInverse_invFun ho.injective]
  · change ((invFun b.chart.toFun (b.point z) : b.chart.domain) : b.Stable × b.Unstable) = z
    rw [b.point_of_mem hz, leftInverse_invFun ho.injective]

end Box

theorem exists_box_subset (hp : p ∈ f.criticalPoints) {U : Set c.total} (hU : IsOpen U)
    (hpU : p ∈ U) : ∃ b : Box ξ p,
      b.point '' (closedBall 0 b.radius ×ˢ closedBall 0 b.radius) ⊆ U := by
  obtain ⟨b₀, -⟩ := exists_box (ξ := ξ) hp one_pos
  have h₁ : b₀.point ⁻¹' U ∈ 𝓝 (0 : b₀.Stable × b₀.Unstable) := by
    refine (b₀.continuousAt_point b₀.chart.zero_mem).preimage_mem_nhds (hU.mem_nhds ?_)
    rw [b₀.point_zero]
    exact hpU
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp h₁
  set t := min b₀.radius (δ / 2) with ht
  have ht0 : 0 < t := lt_min b₀.radius_pos (half_pos hδ)
  have htr : t ≤ b₀.radius := min_le_left _ _
  have ht2 : t ^ 2 ≤ b₀.radius ^ 2 := pow_le_pow_left₀ ht0.le htr 2
  refine ⟨⟨b₀.chart, t, ht0, fun z h₁ h₂ => b₀.mem z (h₁.trans htr) (h₂.trans htr),
    by linarith [b₀.lower], by linarith [b₀.upper]⟩, ?_⟩
  rintro _ ⟨z, ⟨h₁, h₂⟩, rfl⟩
  refine hsub ?_
  have htδ : t < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
  rw [mem_ball_zero_iff, Prod.norm_def]
  exact lt_of_le_of_lt (max_le (mem_closedBall_zero_iff.mp h₁) (mem_closedBall_zero_iff.mp h₂)) htδ

theorem exists_avoid {lam : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (hF : finrank ℝ F = lam) {ι : Type*} [Countable ι] (μ : ι → ℕ)
    (O : ∀ i, Set (Fin (μ i) → ℝ)) (g : ∀ i, (Fin (μ i) → ℝ) → F)
    (hg : ∀ i, DifferentiableOn ℝ (g i) (O i)) (hμ : ∀ i, (O i).Nonempty → μ i < lam)
    {ε : ℝ} (hε : 0 < ε) : ∃ x : F, ‖x‖ < ε ∧ ∀ i, x ∉ g i '' O i := by
  by_cases hempty : ∀ i, O i = ∅
  · exact ⟨0, by rwa [norm_zero], fun i => by simp [hempty i]⟩
  push Not at hempty
  obtain ⟨i₀, hi₀⟩ := hempty
  have hlam : 1 ≤ lam := Nat.one_le_of_lt (hμ i₀ hi₀)
  have hd : dimH (⋃ i, g i '' O i) < finrank ℝ F := by
    rw [hF, dimH_iUnion]
    have hle : ∀ i, dimH (g i '' O i) ≤ ((lam - 1 : ℕ) : ℝ≥0∞) := by
      intro i
      rcases (O i).eq_empty_or_nonempty with h | h
      · rw [h, image_empty, dimH_empty]
        exact zero_le
      refine ((hg i).dimH_image_le.trans (dimH_mono (subset_univ _))).trans ?_
      rw [Real.dimH_univ_pi_fin]
      exact Nat.cast_le.mpr (Nat.le_sub_one_of_lt (hμ i h))
    refine lt_of_le_of_lt (iSup_le hle) ?_
    exact Nat.cast_lt.mpr (Nat.sub_lt hlam one_pos)
  obtain ⟨x, hx, hxb⟩ := (dense_compl_of_dimH_lt_finrank hd).exists_mem_open
    (isOpen_ball (x := (0 : F)) (ε := ε)) ⟨0, mem_ball_self hε⟩
  refine ⟨x, mem_ball_zero_iff.mp hxb, fun i h => hx (mem_iUnion.mpr ⟨i, h⟩)⟩

def cubeFace {μ : ℕ} (i : Fin μ) (σ : ℝ) (w : Fin (μ - 1) → ℝ) : EuclideanSpace ℝ (Fin μ) :=
  WithLp.toLp 2 fun j => if h : j = i then σ else
    w ⟨if (j : ℕ) < i then (j : ℕ) else j - 1, by
      have := Fin.val_ne_of_ne h
      split_ifs <;> omega⟩

theorem contDiff_cubeFace {μ : ℕ} (i : Fin μ) (σ : ℝ) : ContDiff ℝ ∞ (cubeFace i σ) := by
  refine (PiLp.contDiff_toLp (𝕜 := ℝ) (p := 2)).comp (contDiff_pi.mpr fun j => ?_)
  by_cases h : j = i
  · simp only [h, dite_true]
    exact contDiff_const
  · simp only [h, dite_false]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (μ - 1) => ℝ) _).contDiff

theorem cubeFace_ne_zero {μ : ℕ} (i : Fin μ) {σ : ℝ} (hσ : σ ≠ 0) (w : Fin (μ - 1) → ℝ) :
    cubeFace i σ w ≠ 0 := by
  intro h
  refine hσ ?_
  have := congrArg (fun v : EuclideanSpace ℝ (Fin μ) => v i) h
  simpa [cubeFace] using this

theorem exists_cubeFace {μ : ℕ} {u : EuclideanSpace ℝ (Fin μ)} (hu : u ≠ 0) :
    ∃ i : Fin μ, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ w : Fin (μ - 1) → ℝ, ∃ a > (0 : ℝ),
      u = a • cubeFace i σ w := by
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (PiLp.ext h)
  have ha : 0 < |u i| := abs_pos.mpr hi
  have hbound : ∀ j : Fin (μ - 1), (if (j : ℕ) < i then (j : ℕ) else j + 1) < μ := fun j => by
    have := j.2
    split_ifs <;> omega
  refine ⟨i, u i / |u i|, ?_, fun j => u ⟨_, hbound j⟩ / |u i|, |u i|, ha, ?_⟩
  · rcases lt_or_gt_of_ne hi with h | h
    · right
      rw [abs_of_neg h, div_neg, div_self hi]
    · left
      rw [abs_of_pos h, div_self hi]
  · refine PiLp.ext fun j => ?_
    change u j = |u i| * if h : j = i then u i / |u i| else _
    by_cases h : j = i
    · rw [dite_eq_left h, h, mul_div_cancel₀ _ ha.ne']
    · rw [dite_eq_right h]
      beta_reduce
      rw [mul_div_cancel₀ _ ha.ne']
      refine congrArg (fun t : Fin μ => u t) (Fin.ext ?_)
      change (j : ℕ) = if (if (j : ℕ) < i then (j : ℕ) else j - 1) < i then
        (if (j : ℕ) < i then (j : ℕ) else j - 1) else (if (j : ℕ) < i then (j : ℕ) else j - 1) + 1
      have := Fin.val_ne_of_ne h
      split_ifs <;> omega

theorem link_of_eqOn_above {ξ η : f.GradientLikeField} {a b : ℝ}
    (h : EqOn (fun x => (η.toFun x : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)))
      (fun x => ξ.toFun x) (f ⁻¹' Ioo a b)ᶜ) {p q : c.total} (hp : b ≤ f p)
    (hl : Link η p q) : Link ξ p q := by
  obtain ⟨hpc, hqc, hne, x, hx, hb, ht⟩ := hl
  have hval : ∀ t, b ≤ f (flow η t x) := fun t => hp.trans (le_value_of_tendsto_atBot hb t)
  have hfield : ∀ t, field η (flow η t x) = field ξ (flow η t x) := by
    intro t
    have e : η.toFun (flow η t x) = ξ.toFun (flow η t x) :=
      h fun hm => (not_lt.mpr (hval t)) hm.2
    change speed _ • η.toFun _ = speed _ • ξ.toFun _
    rw [e]
  have hc : IsMIntegralCurve (fun t => flow η t x) (field ξ) := fun t => by
    have := isMIntegralCurve_flow η x t
    rwa [hfield t] at this
  have e : (fun t => flow η t x) = fun t => flow ξ t x :=
    eq_of_isMIntegralCurve (isSmoothField_field ξ) hc (isMIntegralCurve_flow ξ x) (by simp)
  rw [e] at hb ht
  exact ⟨hpc, hqc, hne, x, hx, hb, ht⟩

theorem exists_push_step (ξ : f.GradientLikeField) {p : c.total} (hp : p ∈ f.criticalPoints) :
    ∃ η : f.GradientLikeField, (∀ l, η.criticalOfIndex l = ξ.criticalOfIndex l) ∧
      (∀ p' q, f p < f p' → Link η p' q → Link ξ p' q) ∧
      (∀ p' q, f p' = f p → p' ≠ p → Link η p' q → Link ξ p' q) ∧
      ∀ q (hq : q ∈ f.criticalPoints), Link η p q → ξ.index p hp < ξ.index q hq := by
  classical
  set I := cobordismModel (k + 1) with hI
  set v := f p with hv
  have hfp := mem_Ioo_of_mem_criticalPoints hp
  have hfin : f.criticalPoints.Finite := ξ.finite_criticalPoints
  have hfc : Continuous f := f.contMDiff.continuous
  set level : Set c.total := {p' ∈ f.criticalPoints | f p' = v} with hlevel
  have hlfin : level.Finite := hfin.subset fun p' h => h.1
  obtain ⟨U, hU, hUd⟩ := hlfin.t2_separation
  have hbox : ∀ p' (h : p' ∈ level), ∃ b : Box ξ p',
      b.point '' (closedBall 0 b.radius ×ˢ closedBall 0 b.radius) ⊆ U p' := fun p' h =>
    exists_box_subset h.1 (hU p').2 (hU p').1
  choose bx hbx using hbox
  have hpl : p ∈ level := ⟨hp, rfl⟩
  set b := bx p hpl with hbdef'
  have hr := b.radius_pos
  set r := b.radius with hrdef
  set ρ := r / 2 with hρdef
  have hρ : 0 < ρ := half_pos hr
  obtain ⟨e, he, her, hev, hreg, hebx⟩ : ∃ e > (0 : ℝ), e < ρ ∧ v + 2 * e ^ 2 < 1 ∧
      (∀ q ∈ f.criticalPoints, v < f q → v + 2 * e ^ 2 < f q) ∧
      ∀ p' (h : p' ∈ level), e < (bx p' h).radius := by
    have hc : Tendsto (fun e : ℝ => v + 2 * e ^ 2) (𝓝[>] 0) (𝓝 v) := by
      have h : Continuous fun e : ℝ => v + 2 * e ^ 2 :=
        continuous_const.add (continuous_const.mul (continuous_pow 2))
      have h' := (h.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using h'
    have hbxe : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ p' (h : p' ∈ level), e < (bx p' h).radius := by
      have : Finite level := hlfin
      have h' : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ x : level, e < (bx x.1 x.2).radius :=
        eventually_all.mpr fun x => nhdsWithin_le_nhds (Iio_mem_nhds (bx x.1 x.2).radius_pos)
      filter_upwards [h'] with e he p' hp'
      exact he ⟨p', hp'⟩
    have h : ∀ᶠ e in 𝓝[>] (0 : ℝ), e < ρ ∧ v + 2 * e ^ 2 < 1 ∧
        (∀ q ∈ f.criticalPoints, v < f q → v + 2 * e ^ 2 < f q) ∧
        ∀ p' (h : p' ∈ level), e < (bx p' h).radius := by
      refine Eventually.and (nhdsWithin_le_nhds (Iio_mem_nhds hρ))
        (Eventually.and (hc.eventually_lt_const hfp.2) (Eventually.and ?_ hbxe))
      refine (eventually_all_finite hfin).mpr fun q _ => ?_
      by_cases hq : v < f q
      · filter_upwards [hc.eventually_lt_const hq] with e he _ using he
      · exact Eventually.of_forall fun _ h => (hq h).elim
    obtain ⟨e, ⟨h₁, h₂, h₃, h₄⟩, h₅⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨e, h₅, h₁, h₂, h₃, h₄⟩
  set a := v + e ^ 2 with hadef
  set bb := v + 2 * e ^ 2 with hbdef
  have he2 : 0 < e ^ 2 := pow_pos he 2
  have ha : 0 < a := add_pos hfp.1 he2
  have hab : a < bb := by rw [hadef, hbdef]; linarith
  have hb1 : bb < 1 := hev
  have haI : a ∈ Ioo (0 : ℝ) 1 := ⟨ha, hab.trans hb1⟩
  have hregab : ∀ q ∈ f.criticalPoints, f q ∉ Icc a bb := by
    intro q hq h
    have : v < f q := lt_of_lt_of_le (by rw [hadef]; linarith) h.1
    exact absurd (hreg q hq this) (not_lt.mpr h.2)
  have hsq : ∀ x : b.Stable, ‖x‖ < ρ → Real.sqrt (e ^ 2 + ‖x‖ ^ 2) < r := by
    intro x hx
    rw [Real.sqrt_lt' hr]
    have h₁ : e ^ 2 < ρ ^ 2 := pow_lt_pow_left₀ her he.le two_ne_zero
    have h₂ : ‖x‖ ^ 2 < ρ ^ 2 := pow_lt_pow_left₀ hx (norm_nonneg _) two_ne_zero
    have h₃ : ρ ^ 2 + ρ ^ 2 < r ^ 2 := by
      have e : ρ ^ 2 + ρ ^ 2 = r ^ 2 / 2 := by rw [hρdef]; ring
      have := pow_pos hr 2
      linarith
    linarith
  have hsqpos : ∀ x : b.Stable, 0 < Real.sqrt (e ^ 2 + ‖x‖ ^ 2) := fun x =>
    Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg he2 (sq_nonneg _))
  set W : Set c.total := b.point '' (ball 0 ρ ×ˢ ball 0 r) with hW
  have hρr : ρ ≤ r := by rw [hρdef]; linarith
  have hWdom : ∀ z ∈ ball (0 : b.Stable) ρ ×ˢ ball (0 : b.Unstable) r, z ∈ b.chart.domain :=
    fun z hz => b.mem z ((mem_ball_zero_iff.mp hz.1).le.trans hρr) (mem_ball_zero_iff.mp hz.2).le
  obtain ⟨κ, hro, hκs, hκ⟩ := b.exists_inverse
  have hWr : W ⊆ range b.chart.toFun := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨z, hWdom z hz⟩, (b.point_of_mem _).symm⟩
  have hWκ : ∀ w ∈ W, κ w ∈ ball (0 : b.Stable) ρ ×ˢ ball (0 : b.Unstable) r ∧
      b.point (κ w) = w := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hκ z (hWdom z hz)]
    exact ⟨hz, rfl⟩
  have hWo : IsOpen W := by
    have e' : W = range b.chart.toFun ∩ κ ⁻¹' (ball (0 : b.Stable) ρ ×ˢ ball (0 : b.Unstable) r) := by
      ext w
      constructor
      · intro hw
        exact ⟨hWr hw, (hWκ w hw).1⟩
      · rintro ⟨⟨z, rfl⟩, hz⟩
        have e₀ : κ (b.chart.toFun z) = z := by
          rw [← b.point_val z, hκ z z.2]
        rw [mem_preimage, e₀] at hz
        exact ⟨z, hz, b.point_val z⟩
    rw [e']
    exact hκs.continuousOn.isOpen_inter_preimage hro (isOpen_ball.prod isOpen_ball)
  have hlevW : ∀ w ∈ W, f w = a → ‖(κ w).2‖ = Real.sqrt (e ^ 2 + ‖(κ w).1‖ ^ 2) := by
    intro w hw hwa
    obtain ⟨hz, hpt⟩ := hWκ w hw
    have h := b.value_point (hWdom _ hz)
    rw [hpt, hwa, hadef] at h
    have e₁ : ‖(κ w).2‖ ^ 2 = e ^ 2 + ‖(κ w).1‖ ^ 2 := by linarith
    rw [← e₁, Real.sqrt_sq (norm_nonneg _)]
  have hptv : ∀ (x : b.Stable) (s : b.Unstable), ‖x‖ < ρ → ‖s‖ = Real.sqrt (e ^ 2 + ‖x‖ ^ 2) →
      b.point (x, s) ∈ W ∧ κ (b.point (x, s)) = (x, s) ∧ f (b.point (x, s)) = a := by
    intro x s hx hs
    have hz : (x, s) ∈ ball (0 : b.Stable) ρ ×ˢ ball (0 : b.Unstable) r :=
      ⟨mem_ball_zero_iff.mpr hx, mem_ball_zero_iff.mpr (hs ▸ hsq x hx)⟩
    refine ⟨⟨_, hz, rfl⟩, hκ _ (hWdom _ hz), ?_⟩
    rw [b.value_point (hWdom _ hz)]
    change v - ‖x‖ ^ 2 + ‖s‖ ^ 2 = a
    rw [hs, Real.sq_sqrt (add_nonneg he2.le (sq_nonneg _)), hadef]
    ring
  set level' : Set c.total := {q ∈ f.criticalPoints | v < f q ∧
    ∃ hq : q ∈ f.criticalPoints, ξ.index q hq ≤ ξ.index p hp} with hlev'
  have hlam : b.chart.index = ξ.index p hp := CriticalChart.index_eq_index ξ b.chart hp
  have himg : ∃ x₀ : b.Stable, ‖x₀‖ < ρ / 4 ∧ ∀ w ∈ W, f w = a → ∀ q ∈ level',
      Tendsto (fun t => flow ξ t w) atTop (𝓝 q) → (κ w).1 ≠ x₀ := by
    have : Finite level' := hfin.subset fun q h => h.1
    have hq : ∀ q : level', ∃ bq : Box ξ q.1, True := fun q => by
      obtain ⟨bq, -⟩ := exists_box (ξ := ξ) q.2.1 one_pos
      exact ⟨bq, trivial⟩
    choose bq _ using hq
    let ι := Σ q : level', Fin (bq q).chart.index × ({1, -1} : Set ℝ)
    set D : ∀ q : level', Set (bq q).Stable := fun q =>
      {u | ((u, 0) : (bq q).Stable × (bq q).Unstable) ∈ (bq q).chart.domain ∧
        (bq q).point (u, 0) ∈ Level.hitSet ξ a ∧
        Level.hitPoint ξ a ((bq q).point (u, 0)) ∈ range b.chart.toFun} with hD
    set θ : ∀ q : level', (bq q).Stable → b.Stable := fun q u =>
      (κ (Level.hitPoint ξ a ((bq q).point (u, 0)))).1 with hθ
    have hpt : ∀ q : level', ∀ u ∈ D q,
        ContMDiffAt 𝓘(ℝ, (bq q).Stable) I ∞ (fun u => (bq q).point (u, 0)) u := by
      intro q u hu
      exact ((bq q).contMDiffAt_point hu.1).comp u
        ((contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt)
    have hθs : ∀ q : level', ∀ u ∈ D q, DifferentiableAt ℝ (θ q) u := by
      intro q u hu
      have h₁ := (Level.contMDiffOn_hitPoint ξ a).contMDiffAt
        ((Level.isOpen_hitSet ξ a).mem_nhds hu.2.1)
      have h₂ := h₁.comp u (hpt q u hu)
      have h₃ := (hκs.contMDiffAt (hro.mem_nhds hu.2.2)).comp u h₂
      exact ((contMDiffAt_iff_contDiffAt.mp h₃).fst).differentiableAt (by simp)
    let ψ : ∀ i : ι, (Fin ((bq i.1).chart.index - 1) → ℝ) → (bq i.1).Stable := fun i w =>
      ((bq i.1).radius / 2) • ‖cubeFace i.2.1 (i.2.2 : ℝ) w‖⁻¹ • cubeFace i.2.1 (i.2.2 : ℝ) w
    have hne : ∀ σ : ({1, -1} : Set ℝ), (σ : ℝ) ≠ 0 := by
      rintro ⟨σ, hσ⟩
      rcases hσ with h | h
      · change σ ≠ 0
        rw [h]
        exact one_ne_zero
      · change σ ≠ 0
        rw [h]
        exact neg_ne_zero.mpr one_ne_zero
    have hψ : ∀ i, Differentiable ℝ (ψ i) := by
      intro i w
      have h₁ := ((contDiff_cubeFace i.2.1 (i.2.2 : ℝ)).differentiable (by simp)) w
      have h₂ := cubeFace_ne_zero i.2.1 (hne i.2.2) w
      have h₃ : DifferentiableAt ℝ (fun w => ‖cubeFace i.2.1 (i.2.2 : ℝ) w‖⁻¹ •
          cubeFace i.2.1 (i.2.2 : ℝ) w) w :=
        ((h₁.norm ℝ h₂).inv (norm_ne_zero_iff.mpr h₂)).smul h₁
      exact h₃.const_smul ((bq i.1).radius / 2)
    obtain ⟨x₀, hx₀, hx₀N⟩ := exists_avoid (F := b.Stable) (lam := b.chart.index)
      finrank_euclideanSpace_fin (ι := ι) (fun i => (bq i.1).chart.index - 1)
      (fun i => ψ i ⁻¹' D i.1) (fun i => θ i.1 ∘ ψ i)
      (fun i w hw => ((hθs i.1 _ hw).comp w (hψ i w)).differentiableWithinAt)
      (fun i _ => by
        obtain ⟨_, hq', hle⟩ := i.1.2.2
        have h₁ : (bq i.1).chart.index = ξ.index i.1.1 hq' :=
          CriticalChart.index_eq_index ξ (bq i.1).chart hq'
        have h₂ := i.2.1.pos
        omega) (div_pos hρ four_pos)
    refine ⟨x₀, hx₀, fun w hw hwa q hq hlim hκw => ?_⟩
    set q' : level' := ⟨q, hq⟩
    have hwc : w ∉ f.criticalPoints := fun hc => hregab w hc ⟨hwa.ge, hwa.le.trans hab.le⟩
    obtain ⟨u, hu, t, hut⟩ := (bq q').exists_sphere_of_tendsto hq.1 hwc hlim
    have hrq := (bq q').radius_pos
    have hu0 : u ≠ 0 := norm_pos_iff.mp (hu.symm ▸ half_pos hrq)
    obtain ⟨i, σ, hσ, w', s, hs, hus⟩ := exists_cubeFace hu0
    have hσm : σ ∈ ({1, -1} : Set ℝ) := hσ
    set j : ι := ⟨q', i, ⟨σ, hσm⟩⟩
    have hψu : ψ j w' = u := by
      have hn : 0 < ‖cubeFace i σ w'‖ := norm_pos_iff.mpr (cubeFace_ne_zero i (hne ⟨σ, hσm⟩) w')
      have hs' : s * ‖cubeFace i σ w'‖ = (bq q').radius / 2 := by
        rw [← hu, hus, norm_smul, Real.norm_of_nonneg hs.le]
      change ((bq q').radius / 2) • ‖cubeFace i σ w'‖⁻¹ • cubeFace i σ w' = u
      rw [← hs', smul_smul, mul_assoc, mul_inv_cancel₀ hn.ne', mul_one, ← hus]
    have hudom : ((u, 0) : (bq q').Stable × (bq q').Unstable) ∈ (bq q').chart.domain :=
      (bq q').mem _ (show ‖u‖ ≤ (bq q').radius by rw [hu]; linarith)
        (show ‖(0 : (bq q').Unstable)‖ ≤ (bq q').radius by rw [norm_zero]; exact hrq.le)
    set z := (bq q').point (u, 0) with hz
    have hzi : f z ∈ Ioo (0 : ℝ) 1 := by
      have h := (bq q').value_mem_Ioo (x := u) (y := 0) (by rw [hu]; linarith)
        (by rw [norm_zero]; exact hrq.le)
      exact ⟨(bq q').lower.trans_le h.1, h.2.trans_lt (bq q').upper⟩
    have hzc : z ∉ f.criticalPoints := fun hc => by
      rw [flow_criticalPoint ξ hc] at hut
      exact hwc (hut ▸ hc)
    have htz : f (flow ξ t z) = a := by rw [← hut]; exact hwa
    have hzh : z ∈ Level.hitSet ξ a := ⟨hzi, hzc, t, htz⟩
    have hhit : Level.hitPoint ξ a z = w := by
      change flow ξ (Level.hitTime ξ a z) z = w
      rw [Level.hitTime_eq hzh htz, ← hut]
    refine hx₀N j ⟨w', ?_, ?_⟩
    · change ψ j w' ∈ D q'
      rw [hψu]
      exact ⟨hudom, hzh, hhit.symm ▸ hWr hw⟩
    · change (κ (Level.hitPoint ξ a ((bq q').point (ψ j w', 0)))).1 = x₀
      rw [hψu, ← hz, hhit]
      exact hκw
  obtain ⟨x₀, hx₀, hx₀N⟩ := himg
  obtain ⟨Φ, hΦ, hΦ0, hΦadd, hΦfix, hΦ1⟩ := Slide.exists_push_flow hρ x₀ hx₀
  have hstay : ∀ x t, ‖x‖ < ρ → ‖Φ x t‖ < ρ := by
    intro x t hx
    by_contra h
    push Not at h
    have h₁ := hΦfix (Φ x t) (-t) (by linarith)
    rw [hΦadd, add_neg_cancel, hΦ0] at h₁
    rw [← h₁] at h
    exact absurd hx (not_lt.mpr h)
  set Γ : ℝ → b.Stable × b.Unstable → b.Stable × b.Unstable := fun t z =>
    (Φ z.1 t, Real.sqrt (e ^ 2 + ‖Φ z.1 t‖ ^ 2) • ‖z.2‖⁻¹ • z.2) with hΓ
  set h : ℝ → c.total → c.total := fun t w => if w ∈ W then b.point (Γ t (κ w)) else w with hh
  have hhW : ∀ t w, w ∈ W → h t w = b.point (Γ t (κ w)) := fun t w hw => ite_eq_left hw
  have hhout : ∀ t w, w ∉ W → h t w = w := fun t w hw => ite_eq_right hw
  have hdata : ∀ t w, w ∈ W → f w = a →
      h t w ∈ W ∧ κ (h t w) = Γ t (κ w) ∧ f (h t w) = a := by
    intro t w hw hwa
    have hz := (hWκ w hw).1
    have hx : ‖(κ w).1‖ < ρ := mem_ball_zero_iff.mp hz.1
    have hx' := hstay _ t hx
    have hyn : 0 < ‖(κ w).2‖ := by
      rw [hlevW w hw hwa]
      exact hsqpos _
    have hs : ‖(Γ t (κ w)).2‖ = Real.sqrt (e ^ 2 + ‖(Γ t (κ w)).1‖ ^ 2) := by
      change ‖Real.sqrt (e ^ 2 + ‖Φ (κ w).1 t‖ ^ 2) • ‖(κ w).2‖⁻¹ • (κ w).2‖ =
        Real.sqrt (e ^ 2 + ‖Φ (κ w).1 t‖ ^ 2)
      rw [norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hyn.ne', mul_one,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [hhW t w hw]
    exact hptv _ _ hx' hs
  have hrecover : ∀ w ∈ W, f w = a → ∀ x', x' = (κ w).1 →
      b.point (x', Real.sqrt (e ^ 2 + ‖x'‖ ^ 2) • ‖(κ w).2‖⁻¹ • (κ w).2) = w := by
    intro w hw hwa x' hx'
    have hyn : 0 < ‖(κ w).2‖ := by
      rw [hlevW w hw hwa]
      exact hsqpos _
    rw [hx', ← hlevW w hw hwa, smul_smul, mul_inv_cancel₀ hyn.ne', one_smul]
    exact (hWκ w hw).2
  set K : Set c.total := b.point '' (closedBall 0 (ρ / 2) ×ˢ closedBall 0 r) with hK
  have hKdom : ∀ z ∈ closedBall (0 : b.Stable) (ρ / 2) ×ˢ closedBall (0 : b.Unstable) r,
      z ∈ b.chart.domain := fun z hz =>
    b.mem z ((mem_closedBall_zero_iff.mp hz.1).trans ((half_le_self hρ.le).trans hρr))
      (mem_closedBall_zero_iff.mp hz.2)
  have hKc : IsCompact K :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image_of_continuousOn
      fun z hz => (b.continuousAt_point (hKdom z hz)).continuousWithinAt
  have hfixK : ∀ t w, f w = a → w ∉ K → h t w = w := by
    intro t w hwa hwK
    by_cases hw : w ∈ W
    swap
    · exact hhout t w hw
    have hz := (hWκ w hw).1
    have hx : ρ / 2 ≤ ‖(κ w).1‖ := by
      by_contra hlt
      refine hwK ⟨κ w, ⟨mem_closedBall_zero_iff.mpr (not_le.mp hlt).le,
        mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hz.2).le⟩, (hWκ w hw).2⟩
    rw [hhW t w hw]
    have e' : Φ (κ w).1 t = (κ w).1 := hΦfix _ t hx
    change b.point (Φ (κ w).1 t, Real.sqrt (e ^ 2 + ‖Φ (κ w).1 t‖ ^ 2) •
      ‖(κ w).2‖⁻¹ • (κ w).2) = w
    exact e'.symm ▸ hrecover w hw hwa _ rfl
  have hKW : ∀ w ∈ K, f w = a → w ∈ W := by
    rintro _ ⟨z, hz, rfl⟩ hwa
    have hx : ‖z.1‖ < ρ := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz.1) (half_lt_self hρ)
    have hval := b.value_point (hKdom z hz)
    rw [hwa, hadef] at hval
    have e₁ : ‖z.2‖ ^ 2 = e ^ 2 + ‖z.1‖ ^ 2 := by linarith
    have hs : ‖z.2‖ = Real.sqrt (e ^ 2 + ‖z.1‖ ^ 2) := by
      rw [← e₁, Real.sqrt_sq (norm_nonneg _)]
    exact (hptv z.1 z.2 hx hs).1
  have hinv : ∀ t w, f w = a → h (-t) (h t w) = w ∧ f (h t w) = a := by
    intro t w hwa
    by_cases hw : w ∈ W
    swap
    · rw [hhout t w hw, hhout (-t) w hw]
      exact ⟨rfl, hwa⟩
    obtain ⟨h₁, h₂, h₃⟩ := hdata t w hw hwa
    refine ⟨?_, h₃⟩
    rw [hhW (-t) _ h₁, h₂]
    have hyn : 0 < ‖(κ w).2‖ := by
      rw [hlevW w hw hwa]
      exact hsqpos _
    have e₁ : Φ (Φ (κ w).1 t) (-t) = (κ w).1 := by rw [hΦadd, add_neg_cancel, hΦ0]
    have e₂ : ‖(Γ t (κ w)).2‖⁻¹ • (Γ t (κ w)).2 = ‖(κ w).2‖⁻¹ • (κ w).2 := by
      set s := Real.sqrt (e ^ 2 + ‖Φ (κ w).1 t‖ ^ 2) with hs
      have hsp : 0 < s := hsqpos _
      change ‖s • ‖(κ w).2‖⁻¹ • (κ w).2‖⁻¹ • (s • ‖(κ w).2‖⁻¹ • (κ w).2) =
        ‖(κ w).2‖⁻¹ • (κ w).2
      have hn : ‖s • ‖(κ w).2‖⁻¹ • (κ w).2‖ = s := by
        rw [norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hyn.ne', mul_one,
          Real.norm_of_nonneg hsp.le]
      rw [hn, smul_smul, inv_mul_cancel₀ hsp.ne', one_smul]
    change b.point (Φ (Φ (κ w).1 t) (-t), Real.sqrt (e ^ 2 + ‖Φ (Φ (κ w).1 t) (-t)‖ ^ 2) •
      ‖(Γ t (κ w)).2‖⁻¹ • (Γ t (κ w)).2) = w
    rw [e₂]
    exact e₁.symm ▸ hrecover w hw hwa _ rfl
  have h0 : ∀ w, f w = a → h 0 w = w := by
    intro w hwa
    by_cases hw : w ∈ W
    swap
    · exact hhout 0 w hw
    rw [hhW 0 w hw]
    change b.point (Φ (κ w).1 0, Real.sqrt (e ^ 2 + ‖Φ (κ w).1 0‖ ^ 2) •
      ‖(κ w).2‖⁻¹ • (κ w).2) = w
    exact (hΦ0 (κ w).1).symm ▸ hrecover w hw hwa _ rfl
  have hsm : ∀ σ : ℝ → ℝ, ContDiff ℝ ∞ σ → ∀ (π : c.total → c.total) (O : Set c.total),
      IsOpen O → ContMDiffOn I I ∞ π O → (∀ x ∈ O, f (π x) = a) →
      ContMDiffOn (𝓘(ℝ).prod I) I ∞ (fun z => h (σ z.1) (π z.2)) (univ ×ˢ O) := by
    intro σ hσ π O hO hπ hπv
    rintro ⟨t₀, x₀'⟩ ⟨-, hx₀'⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hπat : ContMDiffAt I I ∞ π x₀' := hπ.contMDiffAt (hO.mem_nhds hx₀')
    have hπ2 : ContMDiffAt (𝓘(ℝ).prod I) I ∞ (fun z : ℝ × c.total => π z.2) (t₀, x₀') :=
      hπat.comp (t₀, x₀') contMDiffAt_snd
    have hevO : ∀ᶠ z : ℝ × c.total in 𝓝 (t₀, x₀'), z.2 ∈ O :=
      continuous_snd.continuousAt.preimage_mem_nhds (hO.mem_nhds hx₀')
    by_cases hw : π x₀' ∈ W
    · have hz := (hWκ _ hw).1
      have hx : ‖(κ (π x₀')).1‖ < ρ := mem_ball_zero_iff.mp hz.1
      have hyn : (κ (π x₀')).2 ≠ 0 := by
        have : 0 < ‖(κ (π x₀')).2‖ := by
          rw [hlevW _ hw (hπv _ hx₀')]
          exact hsqpos _
        exact norm_pos_iff.mp this
      have hκπ : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ, b.Stable × b.Unstable) ∞
          (fun z : ℝ × c.total => κ (π z.2)) (t₀, x₀') :=
        (hκs.contMDiffAt (hro.mem_nhds (hWr hw))).comp (t₀, x₀') hπ2
      have hσ' : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun z : ℝ × c.total => σ z.1) (t₀, x₀') :=
        hσ.contMDiff.contMDiffAt.comp (t₀, x₀') contMDiffAt_fst
      have hΓs : ContDiffAt ℝ ∞ (fun q : (b.Stable × b.Unstable) × ℝ => Γ q.2 q.1)
          (κ (π x₀'), σ t₀) := by
        have h₁ : ContDiffAt ℝ ∞ (fun q : (b.Stable × b.Unstable) × ℝ => Φ q.1.1 q.2)
            (κ (π x₀'), σ t₀) := by
          have := hΦ.comp (contDiff_fst.fst.prodMk contDiff_snd :
            ContDiff ℝ ∞ fun q : (b.Stable × b.Unstable) × ℝ => (q.1.1, q.2))
          exact this.contDiffAt
        have h₃ : ContDiffAt ℝ ∞ (fun q : (b.Stable × b.Unstable) × ℝ =>
            Real.sqrt (e ^ 2 + ‖Φ q.1.1 q.2‖ ^ 2)) (κ (π x₀'), σ t₀) :=
          (contDiffAt_const.add (h₁.norm_sq ℝ)).sqrt
            (add_pos_of_pos_of_nonneg he2 (sq_nonneg _)).ne'
        have h₂ : ContDiffAt ℝ ∞ (fun q : (b.Stable × b.Unstable) × ℝ => q.1.2)
            (κ (π x₀'), σ t₀) := contDiffAt_fst.snd
        have h₄ : ContDiffAt ℝ ∞ (fun q : (b.Stable × b.Unstable) × ℝ => ‖q.1.2‖⁻¹ • q.1.2)
            (κ (π x₀'), σ t₀) := ((h₂.norm ℝ hyn).inv (norm_ne_zero_iff.mpr hyn)).smul h₂
        exact h₁.prodMk (h₃.smul h₄)
      have hpair : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ, (b.Stable × b.Unstable) × ℝ) ∞
          (fun z : ℝ × c.total => (κ (π z.2), σ z.1)) (t₀, x₀') := hκπ.prodMk_space hσ'
      have hΓc := hΓs.contMDiffAt.comp (t₀, x₀') hpair
      have hdom : Γ (σ t₀) (κ (π x₀')) ∈ b.chart.domain := by
        have h₁ := (hdata (σ t₀) _ hw (hπv _ hx₀')).2.1
        have h₂ := (hWκ _ (hdata (σ t₀) _ hw (hπv _ hx₀')).1).1
        rw [h₁] at h₂
        exact hWdom _ h₂
      have htot := (b.contMDiffAt_point hdom).comp (t₀, x₀') hΓc
      refine htot.congr_of_eventuallyEq ?_
      have hevW : ∀ᶠ z : ℝ × c.total in 𝓝 (t₀, x₀'), π z.2 ∈ W :=
        hπ2.continuousAt.preimage_mem_nhds (hWo.mem_nhds hw)
      filter_upwards [hevW] with z hz
      exact hhW _ _ hz
    · have hwK : π x₀' ∉ K := fun hc => hw (hKW _ hc (hπv _ hx₀'))
      refine hπ2.congr_of_eventuallyEq ?_
      have hevK : ∀ᶠ z : ℝ × c.total in 𝓝 (t₀, x₀'), π z.2 ∉ K :=
        hπ2.continuousAt.preimage_mem_nhds (hKc.isClosed.isOpen_compl.mem_nhds hwK)
      filter_upwards [hevK, hevO] with z hz hzO
      exact hfixK _ _ (hπv _ hzO) hz
  have hside : ∀ x ∈ range c.side, f x = a →
      ∀ᶠ z in 𝓝 x, f z = a → ∀ t, h (-t) z = z ∧ h t z = z := by
    intro x hx _
    have hxK : x ∉ K := by
      rintro ⟨z, hz, rfl⟩
      have hi := b.point_isInteriorPoint (hKdom z hz)
      have hbd : b.point z ∈ I.boundary c.total := by
        rw [c.boundary_total]
        exact Or.inl (Or.inr hx)
      exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).mp hi hbd
    filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hxK] with z hz hza t
    exact ⟨hfixK _ _ hza hz, hfixK _ _ hza hz⟩
  obtain ⟨η, hout, hidx, hleft, hright⟩ := exists_field_of_family ξ ha hab hb1 hregab
    (fun t => h (-t)) h
    (fun π O hO hπ hπv => hsm Neg.neg contDiff_neg π O hO hπ hπv)
    (fun π O hO hπ hπv => hsm id contDiff_id π O hO hπ hπv)
    (fun t z hz => (hinv (-t) z hz).2) (fun t z hz => (hinv t z hz).2)
    (fun t z hz => (hinv t z hz).1)
    (fun t z hz => by
      have := (hinv (-t) z hz).1
      rwa [neg_neg] at this)
    (fun z hz => ⟨by rw [neg_zero]; exact h0 z hz, h0 z hz⟩) hside
  have cross : ∀ p' q, f p' = v → Link η p' q → q ∈ f.criticalPoints ∧ v < f q ∧ p' ≠ q ∧
      ∃ y, f y = a ∧ y ∈ η.rightHandSet p' ∧ y ∈ η.leftHandSet q := by
    intro p' q hp' hl
    have hlt := hl.value_lt
    obtain ⟨hpc, hqc, hne, x, hx, hback, htop⟩ := hl
    have hvq : v < f q := hp' ▸ hlt
    have haq : a < f q := lt_trans hab (hreg q hqc hvq)
    have hpa : f p' < a := by
      rw [hp', hadef]
      linarith
    have h₁ : Tendsto (fun t => f (flow η t x)) atBot (𝓝 (f p')) := (hfc.tendsto _).comp hback
    have h₂ : Tendsto (fun t => f (flow η t x)) atTop (𝓝 (f q)) := (hfc.tendsto _).comp htop
    obtain ⟨t₁, ht₁, ht₁0⟩ :=
      ((h₁.eventually_lt_const hpa).and (eventually_le_atBot 0)).exists
    obtain ⟨t₂, ht₂, ht₂0⟩ :=
      ((h₂.eventually_const_lt haq).and (eventually_ge_atTop 0)).exists
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (ht₁0.trans ht₂0)
      (hfc.comp (continuous_flow_time η x)).continuousOn
      (show a ∈ Icc (f (flow η t₁ x)) (f (flow η t₂ x)) from ⟨ht₁.le, ht₂.le⟩)
    change f (flow η t x) = a at ht
    have hi : f (flow η t x) ∈ Ioo (0 : ℝ) 1 := ht.symm ▸ haI
    exact ⟨hqc, hvq, hne, _, ht, (mem_rightHandSet_iff η hi hpc).mpr (tendsto_atBot_flow hback t),
      (mem_leftHandSet_iff η hi hqc).mpr (tendsto_atTop_flow htop t)⟩
  have back : ∀ p' q y, p' ∈ f.criticalPoints → q ∈ f.criticalPoints → p' ≠ q → f y = a →
      y ∈ ξ.rightHandSet p' → y ∈ ξ.leftHandSet q → Link ξ p' q := fun p' q y hp' hq hne _ h₁ h₂ =>
    link_of_nonempty ξ hp' hq hne ⟨y, h₁, h₂⟩
  refine ⟨η, hidx, fun p' q hp' hl => ?_, fun p' q hp' hne hl => ?_, fun q hq hl => ?_⟩
  · refine link_of_eqOn_above hout (le_of_lt ?_) hl
    exact hreg p' hl.1 hp'
  · have hp'c : p' ∈ f.criticalPoints := hl.1
    obtain ⟨hq, -, hpq, y, hya, hyR, hyL⟩ := cross p' q hp' hl
    have hyR' := (hright p' hp'c y hya).mp hyR
    have hyL' := (hleft q hq y hya).mp hyL
    have hp'l : p' ∈ level := ⟨hp'c, hp'⟩
    have hyi : f y ∈ Ioo (0 : ℝ) 1 := hya.symm ▸ haI
    have hyW : y ∉ W := by
      intro hyW
      have hyU : y ∈ U p := by
        refine hbx p hpl (image_mono (Set.prod_mono
          (ball_subset_closedBall.trans (closedBall_subset_closedBall hρr))
          ball_subset_closedBall) hyW)
      have hyU' : y ∈ U p' := by
        obtain ⟨s, hs, hys⟩ := (bx p' hp'l).exists_of_tendsto_atBot hp'c he (hebx p' hp'l)
          (show f y = f p' + e ^ 2 by rw [hya, hp']) ((mem_rightHandSet_iff ξ hyi hp'c).mp hyR')
        refine hbx p' hp'l ⟨(0, s), ⟨mem_closedBall_self (bx p' hp'l).radius_pos.le,
          mem_closedBall_zero_iff.mpr (hs ▸ (hebx p' hp'l).le)⟩, hys.symm⟩
      exact (hUd hp'l hpl hne).le_bot ⟨hyU', hyU⟩
    have : h 1 y = y := hhout 1 y hyW
    rw [this] at hyL'
    exact back p' q y hp'c hq hpq hya hyR' hyL'
  · obtain ⟨-, hvq, hpq, y, hya, hyR, hyL⟩ := cross p q rfl hl
    have hyR' := (hright p hp y hya).mp hyR
    have hyL' := (hleft q hq y hya).mp hyL
    by_contra hlt
    have hql : q ∈ level' := ⟨hq, hvq, hq, not_lt.mp hlt⟩
    have hyi : f y ∈ Ioo (0 : ℝ) 1 := hya.symm ▸ haI
    obtain ⟨s, hs, hys⟩ := b.exists_of_tendsto_atBot hp he (her.trans_le hρr) hya
      ((mem_rightHandSet_iff ξ hyi hp).mp hyR')
    have h0ρ : ‖(0 : b.Stable)‖ < ρ := by rwa [norm_zero]
    have hs' : ‖s‖ = Real.sqrt (e ^ 2 + ‖(0 : b.Stable)‖ ^ 2) := by
      rw [norm_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq he.le, hs]
    obtain ⟨hyW, hyκ, -⟩ := hptv 0 s h0ρ hs'
    rw [← hys] at hyW hyκ
    obtain ⟨hzW, hzκ, hza⟩ := hdata 1 y hyW hya
    refine hx₀N (h 1 y) hzW hza q hql ?_ ?_
    · exact (mem_leftHandSet_iff ξ (hza.symm ▸ haI) hq).mp hyL'
    · rw [hzκ, hyκ]
      exact hΦ1

end Novikov.SmoothCobordism.Rearrange

namespace Novikov.SmoothCobordism.RelativeCobordism.MorseFunction.GradientLikeField

open Rearrange

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

theorem index_eq_of_criticalOfIndex {ξ η : f.GradientLikeField}
    (h : ∀ l, η.criticalOfIndex l = ξ.criticalOfIndex l) (p : c.total)
    (hp : p ∈ f.criticalPoints) : η.index p hp = ξ.index p hp := by
  have : p ∈ η.criticalOfIndex (η.index p hp) := ⟨hp, rfl⟩
  rw [h] at this
  obtain ⟨_, e⟩ := this
  exact e.symm

theorem exists_field_transverse_order (ξ : f.GradientLikeField) :
    ∃ η : f.GradientLikeField, (∀ l, η.criticalOfIndex l = ξ.criticalOfIndex l) ∧
      ∀ l m p q, p ∈ η.criticalOfIndex l → q ∈ η.criticalOfIndex m → p ≠ q →
        (η.rightHandSet p ∩ η.leftHandSet q).Nonempty → l < m := by
  classical
  have hfin : f.criticalPoints.Finite := ξ.finite_criticalPoints
  set Good : f.GradientLikeField → c.total → Prop := fun ζ p =>
    ∀ q, Link ζ p q → ∀ hp : p ∈ f.criticalPoints, ∀ hq : q ∈ f.criticalPoints,
      ξ.index p hp < ξ.index q hq with hGood
  have step : ∀ m : ℝ, ∃ ζ : f.GradientLikeField,
      (∀ l, ζ.criticalOfIndex l = ξ.criticalOfIndex l) ∧
      ∀ p ∈ f.criticalPoints, m < f p → Good ζ p := by
    intro m
    induction hn : {p ∈ f.criticalPoints | m < f p}.ncard using Nat.strong_induction_on
      generalizing m with
    | _ n ih =>
      rcases {p ∈ f.criticalPoints | m < f p}.eq_empty_or_nonempty with he | hne
      · refine ⟨ξ, fun _ => rfl, fun p hp hm => ?_⟩
        have : p ∈ {p ∈ f.criticalPoints | m < f p} := ⟨hp, hm⟩
        rw [he] at this
        exact this.elim
      have hsfin : {p ∈ f.criticalPoints | m < f p}.Finite := hfin.subset fun p h => h.1
      obtain ⟨p₀, ⟨hp₀, hm₀⟩, hmin⟩ := Set.exists_min_image _ f.toFun hsfin hne
      set v := f p₀ with hv
      have hcard : {p ∈ f.criticalPoints | v < f p}.ncard < n := by
        rw [← hn]
        refine ncard_lt_ncard ?_ hsfin
        refine (ssubset_iff_of_subset fun p h => ?_).mpr ⟨p₀, ⟨hp₀, hm₀⟩, fun h => ?_⟩
        · exact ⟨h.1, hm₀.trans h.2⟩
        · exact lt_irrefl _ h.2
      obtain ⟨ζ, hζ, hgood⟩ := ih _ hcard v rfl
      have inner : ∀ T : Finset c.total, (∀ p ∈ T, p ∈ f.criticalPoints ∧ f p = v) →
          ∃ ζ : f.GradientLikeField, (∀ l, ζ.criticalOfIndex l = ξ.criticalOfIndex l) ∧
            (∀ p ∈ f.criticalPoints, v < f p → Good ζ p) ∧ ∀ p ∈ T, Good ζ p := by
        intro T
        induction T using Finset.induction with
        | empty => exact fun _ => ⟨ζ, hζ, hgood, by simp⟩
        | insert p T hpT ihT =>
          intro hT
          obtain ⟨ζ₁, h₁, habove, hdone⟩ := ihT fun x hx => hT x (Finset.mem_insert_of_mem hx)
          obtain ⟨hp, hpv⟩ := hT p (Finset.mem_insert_self _ _)
          obtain ⟨η, hidx, hup, hsame, hnew⟩ := exists_push_step ζ₁ hp
          refine ⟨η, fun l => (hidx l).trans (h₁ l), fun p' hp' hv' q hl hp'' hq => ?_,
            fun p' hp' q hl hp'' hq => ?_⟩
          · exact habove p' hp' hv' q (hup p' q (hpv ▸ hv') hl) hp'' hq
          · by_cases e : p' = p
            · subst e
              have := hnew q hq hl
              rwa [index_eq_of_criticalOfIndex h₁, index_eq_of_criticalOfIndex h₁] at this
            have hp'T : p' ∈ T := (Finset.mem_insert.mp hp').resolve_left e
            have hp'v := (hT p' hp').2
            exact hdone p' hp'T q (hsame p' q (hp'v.trans hpv.symm) e hl) hp'' hq
      have hlfin : {p ∈ f.criticalPoints | f p = v}.Finite := hfin.subset fun p h => h.1
      obtain ⟨η, hidx, habove, hlev⟩ := inner hlfin.toFinset fun p hp => hlfin.mem_toFinset.mp hp
      refine ⟨η, hidx, fun p hp hm => ?_⟩
      rcases (hmin p ⟨hp, hm⟩).eq_or_lt with h | h
      · exact hlev p (hlfin.mem_toFinset.mpr ⟨hp, h.symm⟩)
      · exact habove p hp h
  obtain ⟨η, hidx, hgood⟩ := step 0
  refine ⟨η, hidx, fun l m p q hp hq hne htraj => ?_⟩
  rw [hidx] at hp hq
  obtain ⟨hpc, rfl⟩ := hp
  obtain ⟨hqc, rfl⟩ := hq
  exact hgood p hpc (mem_Ioo_of_mem_criticalPoints hpc).1 q
    (η.link_of_nonempty hpc hqc hne htraj) hpc hqc

end Novikov.SmoothCobordism.RelativeCobordism.MorseFunction.GradientLikeField
