module

public import Novikov.SmoothCobordism.Rearrange.Orbits
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Topology.Sequences

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Rearrange

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

theorem isLocalDiffeomorph_inclusion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D C : Opens E} (h : D ≤ C) :
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Opens.inclusion h) := by
  intro z
  have : Nonempty D := ⟨z⟩
  have ho : IsOpenEmbedding (Opens.inclusion h) := Opens.isOpenEmbedding_of_le h
  set e := ho.toOpenPartialHomeomorph (Opens.inclusion h) with he
  have h₁ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm e.target := by
    intro y hy
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hc : ContinuousAt e.symm y := e.continuousAt_symm hy
    refine contMDiffAt_iff_target.mpr ⟨hc, ?_⟩
    have hev : (Subtype.val ∘ e.symm : C → E) =ᶠ[𝓝 y] Subtype.val := by
      filter_upwards [e.open_target.mem_nhds hy] with w hw
      exact congrArg Subtype.val (e.right_inv hw)
    exact contMDiff_subtype_val.contMDiffAt.congr_of_eventuallyEq hev
  let Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) D C ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := (contMDiff_inclusion h).contMDiffOn
      contMDiffOn_invFun := h₁ }
  exact Φ.isLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (mem_univ z)

theorem exists_chart_of_eqOn {f g : c.MorseFunction}
    {X X' : Π x : c.total, TangentSpace (cobordismModel (k + 1)) x} {p : c.total}
    (C : f.CriticalChart X p) {O : Set c.total} (hO : IsOpen O) (hp : p ∈ O) {a : ℝ}
    (hg : ∀ x ∈ O, g x = f x + a) (hX : ∀ x ∈ O, X' x = X x) :
    ∃ D : g.CriticalChart X' p, D.index = C.index := by
  set W : Set (EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (k + 2 - C.index))) :=
    Subtype.val '' (C.toFun ⁻¹' O) with hW
  have hWo : IsOpen W := C.domain.isOpen.isOpenMap_subtype_val _
    (hO.preimage C.isSmoothOpenEmbedding.isOpenEmbedding.continuous)
  have hle : (⟨W, hWo⟩ : Opens _) ≤ C.domain := by
    rintro _ ⟨z, -, rfl⟩
    exact z.2
  set D : Opens (EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (k + 2 - C.index))) :=
    ⟨W, hWo⟩ with hD
  set i : D → C.domain := Opens.inclusion hle
  have hmem : ∀ z : D, C.toFun (i z) ∈ O := by
    rintro ⟨_, z, hz, rfl⟩
    exact hz
  have hi := isLocalDiffeomorph_inclusion (E := EuclideanSpace ℝ (Fin C.index) ×
    EuclideanSpace ℝ (Fin (k + 2 - C.index))) hle
  have h0 : (0 : EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (k + 2 - C.index))) ∈
      D := ⟨⟨0, C.zero_mem⟩, by
    change C.toFun ⟨0, C.zero_mem⟩ ∈ O
    rwa [C.apply_zero], rfl⟩
  refine ⟨{
    index := C.index
    index_le := C.index_le
    domain := D
    zero_mem := h0
    toFun := C.toFun ∘ i
    isSmoothOpenEmbedding := {
      isOpenEmbedding := C.isSmoothOpenEmbedding.isOpenEmbedding.comp
        (Opens.isOpenEmbedding_of_le hle)
      isLocalDiffeomorph := fun z =>
        IsLocalDiffeomorphAt.comp (hf := hi z)
          (hg := C.isSmoothOpenEmbedding.isLocalDiffeomorph (i z)) }
    apply_zero := by
      change C.toFun ⟨0, _⟩ = p
      exact C.apply_zero
    value := fun z => by
      change g (C.toFun (i z)) = g p - ‖z.1.1‖ ^ 2 + ‖z.1.2‖ ^ 2
      rw [hg _ (hmem z), hg p hp, C.value (i z)]
      change f p - ‖z.1.1‖ ^ 2 + ‖z.1.2‖ ^ 2 + a = f p + a - ‖z.1.1‖ ^ 2 + ‖z.1.2‖ ^ 2
      ring
    field := fun z => by
      have h₁ := (C.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff (i z)).mdifferentiableAt
        (by simp : (∞ : ℕ∞ω) ≠ 0)
      have h₂ := (hi.contMDiff z).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
      have h₃ := mfderiv_comp z h₁ h₂
      have h₄ : HasMFDerivAt
          𝓘(ℝ, EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (k + 2 - C.index)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (k + 2 - C.index)))
          (Subtype.val ∘ i) z (ContinuousLinearMap.id ℝ _) :=
        hasMFDerivAt_opens_val D z
      have h₅ := (hasMFDerivAt_opens_val C.domain (i z)).comp z h₂.hasMFDerivAt
      have h₆ := hasMFDerivAt_unique h₅ h₄
      rw [h₃]
      refine Eq.trans ?_ ((C.field (i z)).trans (hX _ (hmem z)).symm)
      exact congrArg _ (DFunLike.congr_fun h₆ _) }, rfl⟩

structure Box (ξ : f.GradientLikeField) (p : c.total) where
  chart : f.CriticalChart ξ.toFun p
  radius : ℝ
  radius_pos : 0 < radius
  mem : ∀ z : EuclideanSpace ℝ (Fin chart.index) × EuclideanSpace ℝ (Fin (k + 2 - chart.index)),
    ‖z.1‖ ≤ radius → ‖z.2‖ ≤ radius → z ∈ chart.domain
  lower : 0 < f p - radius ^ 2
  upper : f p + radius ^ 2 < 1

variable {ξ : f.GradientLikeField} {p : c.total}

theorem exists_box (hp : p ∈ f.criticalPoints) {δ : ℝ} (hδ : 0 < δ) :
    ∃ b : Box ξ p, b.radius < δ := by
  obtain ⟨C⟩ := ξ.criticalChart p hp
  have hfp := mem_Ioo_of_mem_criticalPoints hp
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp C.domain.isOpen _ C.zero_mem
  have h : ∀ᶠ e in 𝓝[>] (0 : ℝ), e < r ∧ e < δ ∧ e ^ 2 < f p ∧ e ^ 2 < 1 - f p := by
    have hc : Tendsto (fun e : ℝ => e ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have := ((continuous_pow 2).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [zero_pow two_ne_zero] at this
    refine Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ ?_))
    · exact nhdsWithin_le_nhds (Iio_mem_nhds hr)
    · exact nhdsWithin_le_nhds (Iio_mem_nhds hδ)
    · exact hc.eventually_lt_const hfp.1
    · exact hc.eventually_lt_const (sub_pos.mpr hfp.2)
  obtain ⟨e, ⟨h₁, h₂, h₃, h₄⟩, he⟩ := (h.and self_mem_nhdsWithin).exists
  refine ⟨⟨C, e, he, fun z hz1 hz2 => hball ?_, by linarith, by linarith⟩, h₂⟩
  rw [mem_ball_zero_iff, Prod.norm_def]
  exact lt_of_le_of_lt (max_le hz1 hz2) h₁

namespace Box

variable (b : Box ξ p)

abbrev Stable := EuclideanSpace ℝ (Fin b.chart.index)

abbrev Unstable := EuclideanSpace ℝ (Fin (k + 2 - b.chart.index))

open Classical in
def point (z : b.Stable × b.Unstable) : c.total :=
  if h : z ∈ b.chart.domain then b.chart.toFun ⟨z, h⟩ else p

theorem point_of_mem {z : b.Stable × b.Unstable} (h : z ∈ b.chart.domain) :
    b.point z = b.chart.toFun ⟨z, h⟩ :=
  dite_eq_left h

theorem point_val (z : b.chart.domain) : b.point z = b.chart.toFun z :=
  b.point_of_mem z.2

theorem point_zero : b.point 0 = p := by
  rw [b.point_of_mem b.chart.zero_mem]
  exact b.chart.apply_zero

theorem value_point {z : b.Stable × b.Unstable} (h : z ∈ b.chart.domain) :
    f (b.point z) = f p - ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
  rw [b.point_of_mem h]
  exact b.chart.value ⟨z, h⟩

theorem contMDiffAt_point {z : b.Stable × b.Unstable} (h : z ∈ b.chart.domain) :
    ContMDiffAt 𝓘(ℝ, b.Stable × b.Unstable) (cobordismModel (k + 1)) ∞ b.point z := by
  have e : (fun w : b.chart.domain => b.point w) = b.chart.toFun :=
    funext fun w => b.point_val w
  have h₁ : ContMDiffAt 𝓘(ℝ, b.Stable × b.Unstable) (cobordismModel (k + 1)) ∞
      (fun w : b.chart.domain => b.point w) ⟨z, h⟩ := by
    rw [e]
    exact b.chart.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff _
  exact contMDiffAt_subtype_iff.mp h₁

theorem continuousAt_point {z : b.Stable × b.Unstable} (h : z ∈ b.chart.domain) :
    ContinuousAt b.point z :=
  (b.contMDiffAt_point h).continuousAt

theorem mfderiv_point_field {z : b.Stable × b.Unstable} (h : z ∈ b.chart.domain) :
    mfderiv 𝓘(ℝ, b.Stable × b.Unstable) (cobordismModel (k + 1)) b.point z
      (show TangentSpace 𝓘(ℝ, b.Stable × b.Unstable) z from
        ((-z.1, z.2) : b.Stable × b.Unstable)) =
      ξ.toFun (b.point z) := by
  have h₁ := ((b.contMDiffAt_point h).mdifferentiableAt (by simp)).hasMFDerivAt
  have h₂ := h₁.comp (⟨z, h⟩ : b.chart.domain)
    (hasMFDerivAt_opens_val b.chart.domain ⟨z, h⟩)
  have e : b.point ∘ (Subtype.val : b.chart.domain → _) = b.chart.toFun :=
    funext fun w => b.point_val w
  rw [e] at h₂
  have h₃ := b.chart.field ⟨z, h⟩
  rw [h₂.mfderiv] at h₃
  rw [b.point_of_mem h] at h₃ ⊢
  exact h₃

theorem inner_mem {z : b.Stable × b.Unstable} (hz : z ∈ ball 0 b.radius ×ˢ ball 0 b.radius) :
    z ∈ b.chart.domain :=
  b.mem z (mem_ball_zero_iff.mp hz.1).le (mem_ball_zero_iff.mp hz.2).le

def inner : Set c.total :=
  b.point '' (ball 0 b.radius ×ˢ ball 0 b.radius)

theorem isOpen_inner : IsOpen b.inner := by
  have e : b.inner = b.chart.toFun ''
      (Subtype.val ⁻¹' (ball (0 : b.Stable) b.radius ×ˢ ball (0 : b.Unstable) b.radius)) := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, b.inner_mem hz⟩, hz, (b.point_val _).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, b.point_val _⟩
  rw [e]
  exact b.chart.isSmoothOpenEmbedding.isOpenEmbedding.isOpenMap _
    ((isOpen_ball.prod isOpen_ball).preimage continuous_subtype_val)

theorem mem_inner : p ∈ b.inner :=
  ⟨0, ⟨mem_ball_self b.radius_pos, mem_ball_self b.radius_pos⟩, b.point_zero⟩

theorem value_mem_Ioo {x : b.Stable} {y : b.Unstable} (hx : ‖x‖ ≤ b.radius) (hy : ‖y‖ ≤ b.radius) :
    f (b.point (x, y)) ∈ Icc (f p - b.radius ^ 2) (f p + b.radius ^ 2) := by
  rw [b.value_point (b.mem (x, y) hx hy)]
  have h₁ : ‖x‖ ^ 2 ≤ b.radius ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have h₂ : ‖y‖ ^ 2 ≤ b.radius ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
  have h₃ := sq_nonneg ‖x‖
  have h₄ := sq_nonneg ‖y‖
  exact ⟨by linarith, by linarith⟩

def slowest : ℝ := (f p - b.radius ^ 2) * (1 - (f p + b.radius ^ 2))

theorem slowest_pos : 0 < b.slowest :=
  mul_pos b.lower (sub_pos.mpr b.upper)

theorem exists_flow_eq {x : b.Stable} {y : b.Unstable} {S : ℝ} (hx : ‖x‖ ≤ b.radius) (hS : 0 ≤ S)
    (hy : Real.exp S * ‖y‖ ≤ b.radius) :
    ∃ t, S ≤ t ∧ flow ξ t (b.point (x, y)) = b.point (Real.exp (-S) • x, Real.exp S • y) ∧
      ∀ s ∈ Icc 0 t, ∃ S' ∈ Icc 0 S, b.slowest * s ≤ S' ∧ b.slowest * (t - s) ≤ S - S' ∧
        flow ξ s (b.point (x, y)) = b.point (Real.exp (-S') • x, Real.exp S' • y) := by
  set Z : ℝ → b.Stable × b.Unstable := fun s => (Real.exp (-s) • x, Real.exp s • y) with hZ
  have hZb : ∀ s ∈ Icc 0 S, ‖(Z s).1‖ ≤ b.radius ∧ ‖(Z s).2‖ ≤ b.radius := by
    intro s hs
    refine ⟨?_, ?_⟩
    · change ‖Real.exp (-s) • x‖ ≤ b.radius
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans hx
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1)
    · change ‖Real.exp s • y‖ ≤ b.radius
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs.2) (norm_nonneg _)).trans hy
  have hZd : ∀ s ∈ Icc 0 S, Z s ∈ b.chart.domain := fun s hs =>
    b.mem _ (hZb s hs).1 (hZb s hs).2
  have hval : ∀ s ∈ Icc 0 S,
      f (b.point (Z s)) ∈ Icc (f p - b.radius ^ 2) (f p + b.radius ^ 2) := fun s hs =>
    b.value_mem_Ioo (hZb s hs).1 (hZb s hs).2
  have hsp : ∀ s ∈ Icc 0 S, b.slowest ≤ speed (f (b.point (Z s))) := by
    intro s hs
    have h := hval s hs
    exact mul_le_mul h.1 (by linarith [h.2]) (sub_nonneg.mpr b.upper.le) (b.lower.le.trans h.1)
  set cl : ℝ → ℝ := fun s => max 0 (min s S)
  have hcl : ∀ s, cl s ∈ Icc 0 S := fun s => ⟨le_max_left _ _, max_le hS (min_le_right _ _)⟩
  have hclid : ∀ s ∈ Icc 0 S, cl s = s := fun s hs => by
    change max 0 (min s S) = s
    rw [min_eq_left hs.2, max_eq_right hs.1]
  set h : ℝ → ℝ := fun s => (speed (f (b.point (Z (cl s)))))⁻¹ with hh
  have hZc : Continuous Z := by
    refine Continuous.prodMk ?_ ?_
    · exact (Real.continuous_exp.comp continuous_neg).smul continuous_const
    · exact Real.continuous_exp.smul continuous_const
  have hsp0 : ∀ s, 0 < speed (f (b.point (Z (cl s)))) := fun s =>
    b.slowest_pos.trans_le (hsp _ (hcl s))
  have hpc : Continuous fun s => b.point (Z (cl s)) := by
    refine continuous_iff_continuousAt.mpr fun s => ?_
    have hc : Continuous fun s => Z (cl s) :=
      hZc.comp (continuous_const.max (continuous_id.min continuous_const))
    exact ContinuousAt.comp (g := b.point) (b.continuousAt_point (hZd _ (hcl s))) hc.continuousAt
  have hhc : Continuous h :=
    (continuous_speed.comp (f.contMDiff.continuous.comp hpc)).inv₀ fun s => (hsp0 s).ne'
  set τ : ℝ → ℝ := fun T => ∫ s in (0 : ℝ)..T, h s with hτ
  have hflow : ∀ T ∈ Icc 0 S, b.point (Z T) = flow ξ (τ T) (b.point (x, y)) := by
    intro T hT
    have h0 : b.point (Z 0) = b.point (x, y) := by
      simp [hZ]
    rw [← h0]
    refine flow_eq_of_isMIntegralCurveOn_smul ξ hhc (α := fun s => b.point (Z s)) hT.1
      fun s hs => ?_
    have hsS : s ∈ Icc 0 S := ⟨hs.1, hs.2.trans hT.2⟩
    have e : h s • field ξ (b.point (Z s)) = ξ.toFun (b.point (Z s)) := by
      change (speed (f (b.point (Z (cl s)))))⁻¹ • (speed (f (b.point (Z s))) •
        ξ.toFun (b.point (Z s))) = _
      rw [hclid s hsS, smul_smul, inv_mul_cancel₀, one_smul]
      exact (b.slowest_pos.trans_le (hsp s hsS)).ne'
    rw [e]
    have hZder : HasDerivAt Z (-(Z s).1, (Z s).2) s := by
      have h₁ : HasDerivAt (fun r => Real.exp (-r) • x) (-(Real.exp (-s) • x)) s := by
        have := ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).smul_const x
        rwa [mul_neg_one, neg_smul] at this
      have h₂ : HasDerivAt (fun r => Real.exp r • y) (Real.exp s • y) s :=
        (Real.hasDerivAt_exp s).smul_const y
      exact h₁.prodMk h₂
    have hZm : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, b.Stable × b.Unstable) Z s
        (ContinuousLinearMap.toSpanSingleton ℝ (-(Z s).1, (Z s).2)) :=
      hasMFDerivAt_iff_hasFDerivAt.mpr hZder.hasFDerivAt
    have hpm := ((b.contMDiffAt_point (hZd s hsS)).mdifferentiableAt (by simp)).hasMFDerivAt
    refine ((hpm.comp s hZm).congr_mfderiv ?_).hasMFDerivWithinAt
    refine ContinuousLinearMap.ext_ring ?_
    change mfderiv 𝓘(ℝ, b.Stable × b.Unstable) (cobordismModel (k + 1)) b.point (Z s)
      ((1 : ℝ) • ((-(Z s).1, (Z s).2) : b.Stable × b.Unstable)) =
      (1 : ℝ) • ξ.toFun (b.point (Z s))
    rw [one_smul, one_smul]
    exact b.mfderiv_point_field (hZd s hsS)
  have h1 : ∀ s, 1 ≤ h s := by
    intro s
    have hv := hval _ (hcl s)
    refine (one_le_inv₀ (hsp0 s)).mpr (speed_le_one ⟨?_, ?_⟩)
    · exact b.lower.le.trans hv.1
    · exact hv.2.trans b.upper.le
  have h2 : ∀ s, h s ≤ b.slowest⁻¹ := fun s => inv_anti₀ b.slowest_pos (hsp _ (hcl s))
  have hτc : Continuous τ :=
    intervalIntegral.continuous_primitive (fun _ _ => hhc.intervalIntegrable _ _) 0
  have hτ1 : ∀ T, 0 ≤ T → T ≤ τ T := by
    intro T hT
    have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hT
      intervalIntegrable_const (hhc.intervalIntegrable 0 T) (fun s _ => h1 s)
    simpa using this
  have hτ2 : ∀ T, 0 ≤ T → b.slowest * τ T ≤ T := by
    intro T hT
    have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hT
      (hhc.intervalIntegrable 0 T) intervalIntegrable_const (fun s _ => h2 s)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at this
    calc b.slowest * τ T ≤ b.slowest * (T * b.slowest⁻¹) :=
          mul_le_mul_of_nonneg_left this b.slowest_pos.le
      _ = T := by
          rw [mul_comm T, ← mul_assoc, mul_inv_cancel₀ b.slowest_pos.ne', one_mul]
  refine ⟨τ S, hτ1 S hS, (hflow S ⟨hS, le_rfl⟩).symm, fun s hs => ?_⟩
  have hτ0 : τ 0 = 0 := intervalIntegral.integral_same
  obtain ⟨T, hT, rfl⟩ := intermediate_value_Icc hS hτc.continuousOn
    (show s ∈ Icc (τ 0) (τ S) by rwa [hτ0])
  have hrest : b.slowest * (τ S - τ T) ≤ S - T := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hhc.intervalIntegrable 0 T) (hhc.intervalIntegrable T S)
    have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hT.2
      (hhc.intervalIntegrable T S) intervalIntegrable_const (fun s _ => h2 s)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    have e : τ S - τ T = ∫ s in T..S, h s := by
      change τ T + _ = τ S at hadd
      linarith
    rw [e]
    calc b.slowest * ∫ s in T..S, h s ≤ b.slowest * ((S - T) * b.slowest⁻¹) :=
          mul_le_mul_of_nonneg_left this b.slowest_pos.le
      _ = S - T := by
          rw [mul_comm (S - T), ← mul_assoc, mul_inv_cancel₀ b.slowest_pos.ne', one_mul]
  exact ⟨T, hT, hτ2 T hT.1, hrest, (hflow T hT).symm⟩

theorem exists_stable {x : b.Stable} (hx : ‖x‖ ≤ b.radius) {s : ℝ} (hs : 0 ≤ s) :
    ∃ S, b.slowest * s ≤ S ∧ flow ξ s (b.point (x, 0)) = b.point (Real.exp (-S) • x, 0) := by
  obtain ⟨t, ht, -, h⟩ := b.exists_flow_eq (x := x) (y := 0) hx hs
    (by rw [norm_zero, mul_zero]; exact b.radius_pos.le)
  obtain ⟨S, -, hS, -, e⟩ := h s ⟨hs, ht⟩
  exact ⟨S, hS, by rw [e, smul_zero]⟩

theorem exists_unstable {y : b.Unstable} (hy : ‖y‖ ≤ b.radius) {r : ℝ} (hr : 0 ≤ r) :
    ∃ S, b.slowest * r ≤ S ∧ flow ξ (-r) (b.point (0, y)) = b.point (0, Real.exp (-S) • y) := by
  obtain ⟨t, ht, e, h⟩ := b.exists_flow_eq (x := 0) (y := Real.exp (-r) • y) (S := r)
    (by rw [norm_zero]; exact b.radius_pos.le) hr (by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, one_mul]
      exact hy)
  rw [smul_zero, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul] at e
  obtain ⟨S', -, -, hrest, e'⟩ := h (t - r) ⟨by linarith, by linarith⟩
  refine ⟨r - S', by rwa [sub_sub_cancel] at hrest, ?_⟩
  have h' : flow ξ (-r) (b.point (0, y)) =
      flow ξ (t - r) (b.point (0, Real.exp (-r) • y)) := by
    rw [← e, flow_flow]
    congr 1
    ring
  rw [h', e', smul_zero, smul_smul, ← Real.exp_add, neg_sub, ← sub_eq_add_neg]

theorem tendsto_unstable {y : b.Unstable} (hy : ‖y‖ ≤ b.radius) :
    Tendsto (fun t => flow ξ t (b.point (0, y))) atBot (𝓝 p) := by
  have h : ∀ r, ∃ S, 0 ≤ r → b.slowest * r ≤ S ∧
      flow ξ (-r) (b.point (0, y)) = b.point (0, Real.exp (-S) • y) := by
    intro r
    by_cases hr : 0 ≤ r
    · obtain ⟨S, hS⟩ := b.exists_unstable hy hr
      exact ⟨S, fun _ => hS⟩
    · exact ⟨0, fun h => (hr h).elim⟩
  choose S hS using h
  have hStop : Tendsto S atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop b.slowest_pos tendsto_id)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using (hS t ht).1
  have h0 : ((0 : b.Stable), (0 : b.Unstable)) ∈ b.chart.domain := b.chart.zero_mem
  have hlim : Tendsto (fun r => ((0, Real.exp (-S r) • y) : b.Stable × b.Unstable)) atTop
      (𝓝 (0, 0)) := by
    refine Tendsto.prodMk_nhds tendsto_const_nhds ?_
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hStop).smul_const y
    rwa [zero_smul] at this
  have h := (b.continuousAt_point h0).tendsto.comp hlim
  rw [show b.point ((0 : b.Stable), (0 : b.Unstable)) = p from b.point_zero] at h
  have h' : Tendsto (fun r => flow ξ (-r) (b.point (0, y))) atTop (𝓝 p) := by
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using (hS t ht).2.symm
  refine (h'.comp tendsto_neg_atBot_atTop).congr fun t => ?_
  rw [comp_apply, neg_neg]

theorem exists_exit {x : b.Stable} {y : b.Unstable} (hx : ‖x‖ ≤ b.radius)
    (hy : ‖y‖ ≤ b.radius) (hy0 : y ≠ 0) :
    ∃ T, Real.log (b.radius / ‖y‖) ≤ T ∧
      flow ξ T (b.point (x, y)) = b.point ((‖y‖ / b.radius) • x, (b.radius / ‖y‖) • y) ∧
      ∀ s ∈ Icc 0 T, ∃ S, b.slowest * s ≤ S ∧ Real.exp S * ‖y‖ ≤ b.radius ∧
        flow ξ s (b.point (x, y)) = b.point (Real.exp (-S) • x, Real.exp S • y) := by
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hr := b.radius_pos
  set S₀ := Real.log (b.radius / ‖y‖)
  have hS₀ : 0 ≤ S₀ := Real.log_nonneg ((one_le_div hn).mpr hy)
  have he : Real.exp S₀ = b.radius / ‖y‖ := Real.exp_log (div_pos hr hn)
  have hey : Real.exp S₀ * ‖y‖ = b.radius := by
    rw [he, div_mul_cancel₀ _ hn.ne']
  obtain ⟨T, hT, e, h⟩ := b.exists_flow_eq (x := x) (y := y) hx hS₀ hey.le
  have he' : Real.exp (-S₀) = ‖y‖ / b.radius := by
    rw [Real.exp_neg, he, inv_div]
  rw [he', he] at e
  refine ⟨T, hT, e, fun s hs => ?_⟩
  obtain ⟨S, hS, hm, -, e'⟩ := h s hs
  refine ⟨S, hm, ?_, e'⟩
  rw [← hey]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hS.2) hn.le

theorem eq_zero_of_tendsto {x : b.Stable} {y : b.Unstable}
    (hx : ‖x‖ < b.radius) (hy : ‖y‖ ≤ b.radius)
    (h : Tendsto (fun t => flow ξ t (b.point (x, y))) atTop (𝓝 p)) : y = 0 := by
  by_contra hy0
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hr := b.radius_pos
  obtain ⟨T, -, e, -⟩ := b.exists_exit hx.le hy hy0
  have hx' : ‖(‖y‖ / b.radius) • x‖ ≤ ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hn.le hr.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hr).mpr hy)
  have hy' : ‖(b.radius / ‖y‖) • y‖ = b.radius := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hn.le), div_mul_cancel₀ _ hn.ne']
  have hv : f (b.point ((‖y‖ / b.radius) • x, (b.radius / ‖y‖) • y)) =
      f p - ‖(‖y‖ / b.radius) • x‖ ^ 2 + ‖(b.radius / ‖y‖) • y‖ ^ 2 :=
    b.value_point (b.mem ((‖y‖ / b.radius) • x, (b.radius / ‖y‖) • y) (hx'.trans hx.le) hy'.le)
  have hsq : ‖(‖y‖ / b.radius) • x‖ ^ 2 < b.radius ^ 2 :=
    pow_lt_pow_left₀ (hx'.trans_lt hx) (norm_nonneg ((‖y‖ / b.radius) • x)) two_ne_zero
  have hval : f p < f (flow ξ T (b.point (x, y))) := by
    rw [e, hv, hy']
    linarith
  have hlim : Tendsto (fun t => f (flow ξ t (b.point (x, y)))) atTop (𝓝 (f p)) :=
    (f.contMDiff.continuous.tendsto p).comp h
  refine absurd (ge_of_tendsto hlim ?_) (not_le.mpr hval)
  filter_upwards [eventually_ge_atTop T] with t ht
  exact monotone_value_flow ξ _ ht

end Box

variable (ξ)

def Link (p q : c.total) : Prop :=
  p ∈ f.criticalPoints ∧ q ∈ f.criticalPoints ∧ p ≠ q ∧
    ∃ x, f x ∈ Ioo (0 : ℝ) 1 ∧ Tendsto (fun t => flow ξ t x) atBot (𝓝 p) ∧
      Tendsto (fun t => flow ξ t x) atTop (𝓝 q)

variable {ξ}

theorem value_le_of_tendsto_atTop {x p : c.total}
    (h : Tendsto (fun t => flow ξ t x) atTop (𝓝 p)) (t : ℝ) : f (flow ξ t x) ≤ f p := by
  refine ge_of_tendsto ((f.contMDiff.continuous.tendsto p).comp h) ?_
  filter_upwards [eventually_ge_atTop t] with s hs
  exact monotone_value_flow ξ x hs

theorem le_value_of_tendsto_atBot {x p : c.total}
    (h : Tendsto (fun t => flow ξ t x) atBot (𝓝 p)) (t : ℝ) : f p ≤ f (flow ξ t x) := by
  refine le_of_tendsto ((f.contMDiff.continuous.tendsto p).comp h) ?_
  filter_upwards [eventually_le_atBot t] with s hs
  exact monotone_value_flow ξ x hs

theorem value_lt_of_tendsto_atTop {x p : c.total} (hx : f x ∈ Ioo (0 : ℝ) 1)
    (hc : x ∉ f.criticalPoints) (h : Tendsto (fun t => flow ξ t x) atTop (𝓝 p)) : f x < f p := by
  have h₁ := strictMono_value_flow ξ hx hc zero_lt_one
  have h₂ := value_le_of_tendsto_atTop h 1
  simp only [flow_zero] at h₁
  exact h₁.trans_le h₂

theorem value_lt_of_tendsto_atBot {x p : c.total} (hx : f x ∈ Ioo (0 : ℝ) 1)
    (hc : x ∉ f.criticalPoints) (h : Tendsto (fun t => flow ξ t x) atBot (𝓝 p)) : f p < f x := by
  have h₁ := strictMono_value_flow ξ hx hc (neg_one_lt_zero (R := ℝ))
  have h₂ := le_value_of_tendsto_atBot h (-1)
  simp only [flow_zero] at h₁
  exact h₂.trans_lt h₁

theorem eq_of_tendsto_criticalPoint {p q : c.total} (hp : p ∈ f.criticalPoints) {l : Filter ℝ}
    [l.NeBot] (h : Tendsto (fun t => flow ξ t p) l (𝓝 q)) : p = q := by
  simp only [flow_criticalPoint ξ hp] at h
  exact tendsto_nhds_unique tendsto_const_nhds h

theorem Link.value_lt {p q : c.total} (h : Link ξ p q) : f p < f q := by
  obtain ⟨hp, hq, hne, x, hx, hb, ht⟩ := h
  have hc : x ∉ f.criticalPoints := fun hc =>
    hne ((eq_of_tendsto_criticalPoint hc hb).symm.trans (eq_of_tendsto_criticalPoint hc ht))
  exact (value_lt_of_tendsto_atBot hx hc hb).trans (value_lt_of_tendsto_atTop hx hc ht)

theorem value_le_of_reflTransGen {p q : c.total} (h : Relation.ReflTransGen (Link ξ) p q) :
    f p ≤ f q := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans h.value_lt.le

theorem tendsto_atBot_flow {x p : c.total} (h : Tendsto (fun t => flow ξ t x) atBot (𝓝 p))
    (s : ℝ) : Tendsto (fun t => flow ξ t (flow ξ s x)) atBot (𝓝 p) := by
  have h' := h.comp (tendsto_atBot_add_const_right atBot s tendsto_id)
  refine h'.congr fun t => ?_
  rw [comp_apply, flow_flow]
  rfl

theorem tendsto_atTop_flow {x p : c.total} (h : Tendsto (fun t => flow ξ t x) atTop (𝓝 p))
    (s : ℝ) : Tendsto (fun t => flow ξ t (flow ξ s x)) atTop (𝓝 p) := by
  have h' := h.comp (tendsto_atTop_add_const_right atTop s tendsto_id)
  refine h'.congr fun t => ?_
  rw [comp_apply, flow_flow]
  rfl

theorem exists_broken_trajectory {y z : c.total} (hy : f y ∈ Ioo (0 : ℝ) 1) (hz : f z < 1)
    {yn : ℕ → c.total} {tn : ℕ → ℝ} (ht : ∀ n, 0 ≤ tn n) (hyn : Tendsto yn atTop (𝓝 y))
    (hzn : Tendsto (fun n => flow ξ (tn n) (yn n)) atTop (𝓝 z)) :
    (∃ t, 0 ≤ t ∧ z = flow ξ t y) ∨
      ∃ p r, p ∈ f.criticalPoints ∧ Tendsto (fun t => flow ξ t y) atTop (𝓝 p) ∧
        Relation.ReflTransGen (Link ξ) p r ∧ r ∈ f.criticalPoints ∧
          Tendsto (fun t => flow ξ t z) atBot (𝓝 r) := by
  classical
  have hfin : f.criticalPoints.Finite := ξ.finite_criticalPoints
  set N : c.total → ℕ := fun y => {r ∈ f.criticalPoints | f y ≤ f r}.ncard with hN
  induction hn : N y using Nat.strong_induction_on generalizing y yn tn with
  | _ n ih =>
    by_cases hbdd : ∃ T, ∃ᶠ m in atTop, tn m ≤ T
    · obtain ⟨T, hT⟩ := hbdd
      obtain ⟨φ, hφ, hφT⟩ := extraction_of_frequently_atTop hT
      obtain ⟨t, htm, ψ, hψ, hlim⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).tendsto_subseq
        (x := fun m => tn (φ m)) fun m => ⟨ht _, hφT m⟩
      refine Or.inl ⟨t, htm.1, ?_⟩
      have h₁ : Tendsto (fun m => flow ξ (tn (φ (ψ m))) (yn (φ (ψ m)))) atTop
          (𝓝 (flow ξ t y)) :=
        ((continuous_flow ξ).tendsto (t, y)).comp (hlim.prodMk_nhds
          (hyn.comp (hφ.comp hψ).tendsto_atTop))
      exact tendsto_nhds_unique (hzn.comp (hφ.comp hψ).tendsto_atTop) h₁
    right
    have htop : Tendsto tn atTop atTop := by
      refine tendsto_atTop.mpr fun T => ?_
      have := not_exists.mp hbdd T
      rw [not_frequently] at this
      filter_upwards [this] with m hm using (not_le.mp hm).le
    have hfc : Continuous f := f.contMDiff.continuous
    have hbound : ∀ s, 0 ≤ s → f (flow ξ s y) ≤ f z := by
      intro s hs
      refine le_of_tendsto_of_tendsto
        ((hfc.comp (continuous_flow_point ξ s)).tendsto y |>.comp hyn)
        ((hfc.tendsto z).comp hzn) ?_
      filter_upwards [htop.eventually_ge_atTop s] with m hm
      have := monotone_value_flow ξ (yn m) hm
      exact this
    obtain ⟨p, hp, hyp⟩ : ∃ p ∈ f.criticalPoints, Tendsto (fun t => flow ξ t y) atTop (𝓝 p) := by
      rcases tendsto_criticalPoint_or_tendsto_one ξ hy with h | h
      · exact h
      refine absurd (le_of_tendsto h ?_) (not_le.mpr hz)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs using hbound s hs
    have hfp := mem_Ioo_of_mem_criticalPoints hp
    obtain ⟨b, -⟩ := exists_box (ξ := ξ) hp one_pos
    have hopen := b.isOpen_inner
    obtain ⟨T, hTmem, hT0⟩ : ∃ T, flow ξ T y ∈ b.inner ∧ 0 ≤ T :=
      ((hyp.eventually (hopen.mem_nhds b.mem_inner)).and (eventually_ge_atTop 0)).exists
    obtain ⟨⟨a₁, a₂⟩, ha, hTa⟩ := hTmem
    have ha₁ : ‖a₁‖ < b.radius := mem_ball_zero_iff.mp ha.1
    have ha₂ : ‖a₂‖ < b.radius := mem_ball_zero_iff.mp ha.2
    have hstable : a₂ = 0 := by
      refine b.eq_zero_of_tendsto ha₁ ha₂.le ?_
      rw [hTa]
      exact tendsto_atTop_flow hyp T
    set wn : ℕ → c.total := fun m => flow ξ T (yn m) with hwn
    have hwlim : Tendsto wn atTop (𝓝 (b.point (a₁, a₂))) := by
      rw [hTa]
      exact ((continuous_flow_point ξ T).tendsto y).comp hyn
    have hchart : ∀ᶠ m in atTop, ∃ q : b.Stable × b.Unstable,
        q ∈ ball 0 b.radius ×ˢ ball 0 b.radius ∧ b.point q = wn m := by
      have hmem : b.point (a₁, a₂) ∈ b.inner := ⟨_, ha, rfl⟩
      filter_upwards [hwlim.eventually (hopen.mem_nhds hmem)] with m hm
      exact hm
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hchart.and (htop.eventually_ge_atTop T))
    have hq : ∀ m, ∃ q : b.Stable × b.Unstable,
        q ∈ ball 0 b.radius ×ˢ ball 0 b.radius ∧ b.point q = wn (m + M) := fun m =>
      (hM (m + M) (Nat.le_add_left _ _)).1
    choose q hqb hqw using hq
    have hqlim : Tendsto q atTop (𝓝 (a₁, a₂)) := by
      have hopen' : IsOpenEmbedding b.chart.toFun :=
        b.chart.isSmoothOpenEmbedding.isOpenEmbedding
      have hdom : ∀ m, q m ∈ b.chart.domain := fun m => b.inner_mem (hqb m)
      have hadom : (a₁, a₂) ∈ b.chart.domain := b.inner_mem ha
      have h₁ : Tendsto (fun m => b.chart.toFun ⟨q m, hdom m⟩) atTop
          (𝓝 (b.chart.toFun ⟨(a₁, a₂), hadom⟩)) := by
        rw [← b.point_of_mem hadom]
        refine (hwlim.comp (tendsto_add_atTop_nat M)).congr fun m => ?_
        rw [comp_apply, ← hqw m, b.point_of_mem (hdom m)]
      have h₂ : Tendsto (fun m => (⟨q m, hdom m⟩ : b.chart.domain)) atTop
          (𝓝 ⟨(a₁, a₂), hadom⟩) := hopen'.isInducing.tendsto_nhds_iff.mpr h₁
      exact (continuous_subtype_val.tendsto _).comp h₂
    set sn : ℕ → ℝ := fun m => tn (m + M) - T with hsn
    have hsn0 : ∀ m, 0 ≤ sn m := fun m =>
      sub_nonneg.mpr (hM (m + M) (Nat.le_add_left _ _)).2
    have hsntop : Tendsto sn atTop atTop :=
      tendsto_atTop_add_const_right atTop (-T) (htop.comp (tendsto_add_atTop_nat M))
    have hsz : Tendsto (fun m => flow ξ (sn m) (b.point (q m))) atTop (𝓝 z) := by
      refine (hzn.comp (tendsto_add_atTop_nat M)).congr fun m => ?_
      rw [comp_apply, hqw m, hwn]
      change _ = flow ξ (sn m) (flow ξ T (yn (m + M)))
      rw [flow_flow, hsn]
      change flow ξ (tn (m + M)) (yn (m + M)) = flow ξ (tn (m + M) - T + T) (yn (m + M))
      rw [sub_add_cancel]
    have hq₁ : Tendsto (fun m => (q m).1) atTop (𝓝 a₁) := hqlim.fst_nhds
    have hq₂ : Tendsto (fun m => (q m).2) atTop (𝓝 0) := hstable ▸ hqlim.snd_nhds
    have hq₁b : ∀ m, ‖(q m).1‖ ≤ b.radius := fun m => (mem_ball_zero_iff.mp (hqb m).1).le
    have hq₂b : ∀ m, ‖(q m).2‖ ≤ b.radius := fun m => (mem_ball_zero_iff.mp (hqb m).2).le
    have hr := b.radius_pos
    have hlimpt : ∀ (φ : ℕ → ℕ) (u : ℕ → b.Stable × b.Unstable) (w : b.Stable × b.Unstable),
        StrictMono φ → ‖w.1‖ ≤ b.radius → ‖w.2‖ ≤ b.radius → Tendsto u atTop (𝓝 w) →
        (∀ m, flow ξ (sn (φ m)) (b.point (q (φ m))) = b.point (u m)) → z = b.point w := by
      intro φ u w hφ hw₁ hw₂ hu he
      refine tendsto_nhds_unique (hsz.comp hφ.tendsto_atTop) ?_
      refine ((b.continuousAt_point (b.mem w hw₁ hw₂)).tendsto.comp hu).congr fun m => ?_
      rw [comp_apply, comp_apply, he]
    by_cases hcase : ∃ᶠ m in atTop, ∃ S, b.slowest * sn m ≤ S ∧
        Real.exp S * ‖(q m).2‖ ≤ b.radius ∧
        flow ξ (sn m) (b.point (q m)) = b.point (Real.exp (-S) • (q m).1, Real.exp S • (q m).2)
    · obtain ⟨φ, hφ, hφS⟩ := extraction_of_frequently_atTop hcase
      choose S hS₁ hS₂ hS₃ using hφS
      have hStop : Tendsto S atTop atTop :=
        tendsto_atTop_mono hS₁ (Tendsto.const_mul_atTop b.slowest_pos
          (hsntop.comp hφ.tendsto_atTop))
      have hmem : ∀ m, Real.exp (S m) • (q (φ m)).2 ∈ closedBall (0 : b.Unstable) b.radius := by
        intro m
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact hS₂ m
      obtain ⟨β, hβ, ψ, hψ, hlim⟩ := (isCompact_closedBall _ _).tendsto_subseq hmem
      have hβ' : ‖β‖ ≤ b.radius := mem_closedBall_zero_iff.mp hβ
      have hzero : Tendsto (fun m => Real.exp (-S (ψ m)) • (q (φ (ψ m))).1) atTop (𝓝 0) := by
        have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hStop.comp hψ.tendsto_atTop)).smul
          (hq₁.comp (hφ.comp hψ).tendsto_atTop)
        rwa [zero_smul] at this
      have hzβ : z = b.point (0, β) := by
        refine hlimpt (φ ∘ ψ) (fun m => (Real.exp (-S (ψ m)) • (q (φ (ψ m))).1,
          Real.exp (S (ψ m)) • (q (φ (ψ m))).2)) (0, β) (hφ.comp hψ) ?_ hβ'
          (hzero.prodMk_nhds hlim) fun m => hS₃ (ψ m)
        rw [norm_zero]
        exact hr.le
      refine ⟨p, p, hp, hyp, .refl, hp, ?_⟩
      rw [hzβ]
      exact b.tendsto_unstable hβ'
    have hne : ∀ᶠ m in atTop, (q m).2 ≠ 0 := by
      rw [not_frequently] at hcase
      filter_upwards [hcase] with m hm h0
      obtain ⟨S, hS, e⟩ := b.exists_stable (hq₁b m) (hsn0 m)
      refine hm ⟨S, hS, ?_, ?_⟩
      · rw [h0, norm_zero, mul_zero]
        exact hr.le
      · have e' : q m = ((q m).1, 0) := Prod.ext rfl h0
        rw [h0, smul_zero]
        conv_lhs => rw [e']
        exact e
    have hex : ∀ᶠ m in atTop, ∃ E, 0 ≤ E ∧ E ≤ sn m ∧ flow ξ E (b.point (q m)) =
        b.point ((‖(q m).2‖ / b.radius) • (q m).1, (b.radius / ‖(q m).2‖) • (q m).2) := by
      rw [not_frequently] at hcase
      filter_upwards [hcase, hne] with m hm h0
      obtain ⟨E, hE, e, hpath⟩ := b.exists_exit (hq₁b m) (hq₂b m) h0
      have hE0 : 0 ≤ E := (Real.log_nonneg ((one_le_div (norm_pos_iff.mpr h0)).mpr (hq₂b m))).trans hE
      refine ⟨E, hE0, ?_, e⟩
      by_contra hlt
      exact hm (hpath (sn m) ⟨hsn0 m, (not_le.mp hlt).le⟩)
    obtain ⟨M', hM'⟩ := eventually_atTop.mp (hne.and hex)
    have hex' : ∀ m, ∃ E, 0 ≤ E ∧ E ≤ sn (m + M') ∧ flow ξ E (b.point (q (m + M'))) =
        b.point ((‖(q (m + M')).2‖ / b.radius) • (q (m + M')).1,
          (b.radius / ‖(q (m + M')).2‖) • (q (m + M')).2) := fun m =>
      (hM' (m + M') (Nat.le_add_left _ _)).2
    choose E hE0 hEs hEe using hex'
    have hne' : ∀ m, (q (m + M')).2 ≠ 0 := fun m => (hM' (m + M') (Nat.le_add_left _ _)).1
    have hmem : ∀ m, (b.radius / ‖(q (m + M')).2‖) • (q (m + M')).2 ∈
        sphere (0 : b.Unstable) b.radius := by
      intro m
      have hn := norm_pos_iff.mpr (hne' m)
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hn.le),
        div_mul_cancel₀ _ hn.ne']
    obtain ⟨β, hβ, ψ, hψ, hlim⟩ := (isCompact_sphere _ _).tendsto_subseq hmem
    have hβ' : ‖β‖ = b.radius := mem_sphere_zero_iff_norm.mp hβ
    set e := b.point (0, β) with he
    have hmono : StrictMono fun m => ψ m + M' := fun x y h => Nat.add_lt_add_right (hψ h) _
    have hzero : Tendsto (fun m => (‖(q (ψ m + M')).2‖ / b.radius) • (q (ψ m + M')).1) atTop
        (𝓝 0) := by
      have := ((hq₂.comp hmono.tendsto_atTop).norm.div_const b.radius).smul
        (hq₁.comp hmono.tendsto_atTop)
      rwa [norm_zero, zero_div, zero_smul] at this
    have h0norm : ‖(0 : b.Stable)‖ ≤ b.radius := by
      rw [norm_zero]
      exact hr.le
    have helim : Tendsto (fun m => flow ξ (E (ψ m)) (b.point (q (ψ m + M')))) atTop (𝓝 e) := by
      refine ((b.continuousAt_point (b.mem (0, β) h0norm hβ'.le)).tendsto.comp
        (hzero.prodMk_nhds hlim)).congr fun m => ?_
      rw [comp_apply]
      exact (hEe (ψ m)).symm
    have heval : f e = f p + b.radius ^ 2 := by
      rw [he, b.value_point (b.mem (0, β) h0norm hβ'.le)]
      change f p - ‖(0 : b.Stable)‖ ^ 2 + ‖β‖ ^ 2 = _
      rw [norm_zero, hβ', zero_pow two_ne_zero, sub_zero]
    have hr2 : 0 < b.radius ^ 2 := pow_pos hr 2
    have hei : f e ∈ Ioo (0 : ℝ) 1 := by
      rw [heval]
      exact ⟨by linarith [hfp.1], b.upper⟩
    have heback : Tendsto (fun t => flow ξ t e) atBot (𝓝 p) := b.tendsto_unstable hβ'.le
    have hyfp : f y ≤ f p := by
      have := value_le_of_tendsto_atTop hyp 0
      rwa [flow_zero] at this
    have hNlt : N e < n := by
      rw [← hn]
      refine ncard_lt_ncard ?_ (hfin.subset fun r hr => hr.1)
      refine ssubset_iff_of_subset (fun r hr => ?_) |>.mpr ⟨p, ⟨hp, hyfp⟩, fun h => ?_⟩
      · exact ⟨hr.1, by linarith [hr.2]⟩
      · have := h.2
        linarith
    have hrest : ∀ m, 0 ≤ sn (ψ m + M') - E (ψ m) := fun m => sub_nonneg.mpr (hEs _)
    have hrz : Tendsto (fun m => flow ξ (sn (ψ m + M') - E (ψ m))
        (flow ξ (E (ψ m)) (b.point (q (ψ m + M'))))) atTop (𝓝 z) := by
      refine (hsz.comp hmono.tendsto_atTop).congr fun m => ?_
      rw [comp_apply, flow_flow, sub_add_cancel]
    rcases ih (N e) hNlt hei hrest helim hrz rfl with ⟨t, -, hzt⟩ |
      ⟨p', r, hp', hep, hlink, hr', hzr⟩
    · refine ⟨p, p, hp, hyp, .refl, hp, ?_⟩
      rw [hzt]
      exact tendsto_atBot_flow heback t
    · have hpp' : p ≠ p' := by
        intro h
        have := value_le_of_tendsto_atTop hep 0
        rw [flow_zero, ← h, heval] at this
        linarith
      exact ⟨p, r, hp, hyp, .head ⟨hp, hp', hpp', e, hei, heback, hep⟩ hlink, hr', hzr⟩

end Novikov.SmoothCobordism.Rearrange
