module

public import Novikov.SmoothCobordism.HandleSlide.Model
public import Novikov.SmoothCobordism.Level.Manifold
public import Novikov.SmoothCobordism.Rearrange.Orbits
public import Novikov.SmoothCobordism.Slide.Critical
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.HandleSlide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level

universe u

variable {n : ℕ} {V V' : CompactManifold.{u} (manifoldModel (n + 1 + 1))}
  {B : CompactManifold.{u} (closedModel (n + 1))} {c : RelativeCobordism V V' B}
  {f : c.MorseFunction}

theorem exists_window (ξ : f.GradientLikeField) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hreg : ∀ p ∈ f.criticalPoints, f p ≠ a) :
    ∃ η : ℝ, 0 < η ∧ 2 * η < a ∧ a + 2 * η < 1 ∧
      ∀ p ∈ f.criticalPoints, 2 * η < |f p - a| := by
  have hfin : (f '' f.criticalPoints).Finite := (finite_criticalPoints ξ).image _
  have h₁ : ∀ᶠ η : ℝ in 𝓝 0, ∀ v ∈ f '' f.criticalPoints, 2 * η < |v - a| := by
    refine (hfin.eventually_all).2 fun v hv => ?_
    obtain ⟨p, hp, rfl⟩ := hv
    have h : 2 * (0 : ℝ) < |f p - a| := by
      rw [mul_zero]
      exact abs_pos.2 (sub_ne_zero.2 (hreg p hp))
    exact (continuous_const.mul continuous_id).continuousAt.eventually (eventually_lt_nhds h)
  have h₂ : ∀ᶠ η : ℝ in 𝓝 0, 2 * η < a ∧ a + 2 * η < 1 := by
    refine Eventually.and ?_ ?_
    · exact (continuous_const.mul continuous_id).continuousAt.eventually
        (eventually_lt_nhds (by simpa using ha.1))
    · exact (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually
        (eventually_lt_nhds (by simpa using ha.2))
  obtain ⟨η, h, h0⟩ := ((h₁.and h₂).filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  exact ⟨η, h0, h.2.1, h.2.2, fun p hp => h.1 _ (mem_image_of_mem _ hp)⟩

theorem exists_level_flow (ξ : f.GradientLikeField) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hreg : ∀ p ∈ f.criticalPoints, f p ≠ a) :
    ∃ η : ℝ, 0 < η ∧ ∃ Ψ : ℝ → c.total → c.total,
      ContMDiff (𝓘(ℝ).prod (cobordismModel (n + 1 + 1))) (cobordismModel (n + 1 + 1)) ∞
        (uncurry Ψ) ∧
      (∀ y, Ψ 0 y = y) ∧ (∀ s t y, Ψ s (Ψ t y) = Ψ (s + t) y) ∧
      (∀ y t, |f y - a| ≤ η → |f y + t - a| ≤ η → f (Ψ t y) = f y + t) ∧
      (∀ y t, |f y - a| ≤ η → |f y + t - a| ≤ η →
        HasMFDerivAt 𝓘(ℝ) (cobordismModel (n + 1 + 1)) (fun s => Ψ s y) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight ((rate ξ (Ψ t y))⁻¹ • ξ.toFun (Ψ t y)))) ∧
      (∀ y t, f y = a → |t| ≤ η → ∃ τ, Ψ t y = flow ξ τ y) := by
  obtain ⟨η, hη, h₁, h₂, hcrit⟩ := exists_window ξ ha hreg
  set ρ : ContDiffBump a := ⟨η, 2 * η, hη, by linarith⟩ with hρ
  set h : c.total → ℝ := fun y => ρ (f y) / rate ξ y with hh
  have hρ0 : ∀ v, 2 * η ≤ |v - a| → ρ v = 0 := fun v hv =>
    ρ.zero_of_le_dist (by rwa [Real.dist_eq])
  have hρc : ∀ y ∈ f.criticalPoints, ∀ᶠ z in 𝓝 y, ρ (f z) = 0 := by
    intro y hy
    have h' : ∀ᶠ z in 𝓝 y, 2 * η < |f z - a| :=
      (continuous_abs.comp (f.contMDiff.continuous.sub continuous_const)).continuousAt.eventually
        (eventually_gt_nhds (hcrit y hy))
    exact h'.mono fun z hz => hρ0 _ hz.le
  have hsmooth : ContMDiff (cobordismModel (n + 1 + 1)) 𝓘(ℝ) ∞ h := by
    intro y
    by_cases hy : y ∈ f.criticalPoints
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      exact (hρc y hy).mono fun z hz => by rw [hh]; simp [hz]
    · exact ((ρ.contDiff.contMDiff.comp f.contMDiff) y).div₀ (contMDiff_rate ξ y)
        (rate_pos ξ hy).ne'
  have h0 : ∀ y, f y = 0 ∨ f y = 1 → h y = 0 := by
    intro y hy
    have : ρ (f y) = 0 := by
      refine hρ0 _ ?_
      rcases hy with hy | hy
      · rw [hy, zero_sub, abs_neg, abs_of_pos ha.1]
        exact h₁.le
      · rw [hy, abs_of_pos (by linarith [ha.2])]
        linarith
    rw [hh]
    simp [this]
  obtain ⟨Ψ, hΨs, hΨ0, hΨg, hΨc⟩ := exists_flow (isSmoothField_scaled ξ hsmooth)
    (isBoundaryTangent_scaled ξ h0)
  have hd : ∀ y t, HasDerivAt (fun s => f (Ψ s y)) (ρ (f (Ψ t y))) t := by
    intro y t
    set I := cobordismModel (n + 1 + 1)
    have hf : MDifferentiableAt I 𝓘(ℝ) f (Ψ t y) :=
      (f.contMDiff _).mdifferentiableAt (by simp)
    have hc := hf.hasMFDerivAt.comp t (hΨc y t)
    have hc' : HasFDerivAt (𝕜 := ℝ) (fun s : ℝ => (show ℝ from f (Ψ s y)))
        (show ℝ →L[ℝ] ℝ from (mfderiv I 𝓘(ℝ) f (Ψ t y)).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (scaled ξ h (Ψ t y)))) t :=
      hasMFDerivAt_iff_hasFDerivAt.mp hc
    refine hc'.hasDerivAt.congr_deriv ?_
    change (show ℝ from mfderiv I 𝓘(ℝ) f (Ψ t y) ((1 : ℝ) • (h (Ψ t y) • ξ.toFun (Ψ t y)))) = _
    rw [one_smul, map_smul]
    change h (Ψ t y) * rate ξ (Ψ t y) = ρ (f (Ψ t y))
    by_cases hz : Ψ t y ∈ f.criticalPoints
    · rw [rate_eq_zero ξ hz, mul_zero, (hρc _ hz).self_of_nhds]
    · exact div_mul_cancel₀ _ (rate_pos ξ hz).ne'
  obtain ⟨K, hK⟩ := (ρ.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport ρ.hasCompactSupport
    one_ne_zero
  have hρ1 : ∀ v, |v - a| ≤ η → ρ v = 1 := fun v hv =>
    ρ.one_of_mem_closedBall (by rwa [mem_closedBall, Real.dist_eq])
  have hval : ∀ y t, |f y - a| ≤ η → |f y + t - a| ≤ η → f (Ψ t y) = f y + t := by
    intro y t hy hyt
    have hline : ∀ s ∈ uIcc 0 t, HasDerivAt (fun r => f y + r) (ρ (f y + s)) s := by
      intro s hs
      have hs' : |f y + s - a| ≤ η := by
        obtain ⟨h₃, h₄⟩ := abs_le.1 hy
        obtain ⟨h₅, h₆⟩ := abs_le.1 hyt
        rcases mem_uIcc.1 hs with h' | h'
        · exact abs_le.2 ⟨by linarith [h'.1], by linarith [h'.2]⟩
        · exact abs_le.2 ⟨by linarith [h'.1], by linarith [h'.2]⟩
      rw [hρ1 _ hs']
      exact (hasDerivAt_id s).const_add (f y)
    have hg : Continuous fun s => f (Ψ s y) :=
      continuous_iff_continuousAt.2 fun s => (hd y s).continuousAt
    have h0' : f (Ψ 0 y) = f y + 0 := by rw [hΨ0, add_zero]
    rcases le_total 0 t with ht | ht
    · have heq := ODE_solution_unique_of_mem_Icc_right (v := fun _ => ρ) (s := fun _ => univ)
        (K := K) (a := 0) (b := t) (fun _ _ => hK.lipschitzOnWith) hg.continuousOn
        (fun s _ => (hd y s).hasDerivWithinAt) (fun _ _ => mem_univ _)
        (continuous_const.add continuous_id).continuousOn
        (fun s hs => (hline s (Ico_subset_Icc_self.trans Icc_subset_uIcc hs)).hasDerivWithinAt)
        (fun _ _ => mem_univ _) h0'
      exact heq (right_mem_Icc.2 ht)
    · have heq := ODE_solution_unique_of_mem_Icc_left (v := fun _ => ρ) (s := fun _ => univ)
        (K := K) (a := t) (b := 0) (fun _ _ => hK.lipschitzOnWith) hg.continuousOn
        (fun s _ => (hd y s).hasDerivWithinAt) (fun _ _ => mem_univ _)
        (continuous_const.add continuous_id).continuousOn
        (fun s hs => (hline s (Ioc_subset_Icc_self.trans Icc_subset_uIcc' hs)).hasDerivWithinAt)
        (fun _ _ => mem_univ _) h0'
      exact heq (left_mem_Icc.2 ht)
  have hcurve : ∀ y t, |f y - a| ≤ η → |f y + t - a| ≤ η →
      HasMFDerivAt 𝓘(ℝ) (cobordismModel (n + 1 + 1)) (fun s => Ψ s y) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((rate ξ (Ψ t y))⁻¹ • ξ.toFun (Ψ t y))) := by
    intro y t hy hyt
    have he : h (Ψ t y) = (rate ξ (Ψ t y))⁻¹ := by
      rw [hh]
      change ρ (f (Ψ t y)) / rate ξ (Ψ t y) = _
      rw [hρ1 _ (by rw [hval y t hy hyt]; exact hyt), one_div]
    have h' := hΨc y t
    change HasMFDerivAt 𝓘(ℝ) (cobordismModel (n + 1 + 1)) (fun s => Ψ s y) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (h (Ψ t y) • ξ.toFun (Ψ t y))) at h'
    rwa [he] at h'
  have hfor : ∀ y t, |f y - a| ≤ η → |f y + t - a| ≤ η → 0 ≤ t → ∃ τ, Ψ t y = flow ξ τ y := by
    intro y t hy hyt ht
    set clamp : ℝ → ℝ := fun s => max 0 (min s t) with hclamp
    have hcl : ∀ s, clamp s ∈ Icc 0 t := fun s =>
      ⟨le_max_left _ _, max_le ht (min_le_right _ _)⟩
    have hwin : ∀ s ∈ Icc 0 t, |f y + s - a| ≤ η := by
      intro s hs
      obtain ⟨h₃, h₄⟩ := abs_le.1 hy
      obtain ⟨h₅, h₆⟩ := abs_le.1 hyt
      exact abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hv : ∀ s ∈ Icc 0 t, f (Ψ s y) ∈ Ioo (0 : ℝ) 1 ∧ Ψ s y ∉ f.criticalPoints := by
      intro s hs
      have h₃ := hwin s hs
      rw [← hval y s hy h₃] at h₃
      obtain ⟨h₄, h₅⟩ := abs_le.1 h₃
      refine ⟨⟨by linarith, by linarith⟩, fun hz => ?_⟩
      have := hcrit _ hz
      linarith
    set g : ℝ → ℝ := fun s => (rate ξ (Ψ (clamp s) y) * Rearrange.speed (f (Ψ (clamp s) y)))⁻¹ with hg
    have hΨy : Continuous fun s => Ψ s y := hΨs.continuous.comp
      (continuous_id.prodMk continuous_const)
    have hcc : Continuous fun s => Ψ (clamp s) y :=
      hΨy.comp (continuous_const.max (continuous_id.min continuous_const))
    have hgc : Continuous g := by
      refine Continuous.inv₀ (((contMDiff_rate ξ).continuous.comp hcc).mul
        (Rearrange.contDiff_speed.continuous.comp
          (f.contMDiff.continuous.comp hcc))) fun s => ?_
      exact (mul_pos (rate_pos ξ (hv _ (hcl s)).2) (Rearrange.speed_pos (hv _ (hcl s)).1)).ne'
    have key := flow_eq_of_isMIntegralCurveOn_smul ξ (α := fun s => Ψ s y) (h := g) hgc ht
      fun s hs => by
        have hsc : clamp s = s := by
          rw [hclamp]
          change max 0 (min s t) = s
          rw [min_eq_left hs.2, max_eq_right hs.1]
        have he : g s • Rearrange.field ξ (Ψ s y) = (rate ξ (Ψ s y))⁻¹ • ξ.toFun (Ψ s y) := by
          change (rate ξ (Ψ (clamp s) y) * Rearrange.speed (f (Ψ (clamp s) y)))⁻¹ •
            (Rearrange.speed (f (Ψ s y)) • ξ.toFun (Ψ s y)) = _
          rw [hsc, smul_smul, mul_inv, mul_assoc,
            inv_mul_cancel₀ (Rearrange.speed_pos (hv s hs).1).ne', mul_one]
        rw [he]
        exact (hcurve y s hy (hwin s hs)).hasMFDerivWithinAt
    exact ⟨_, by rw [hΨ0] at key; exact key⟩
  refine ⟨η, hη, Ψ, hΨs, hΨ0, hΨg, hval, hcurve, fun y t hy ht => ?_⟩
  have hy' : |f y - a| ≤ η := by rw [hy, sub_self, abs_zero]; exact hη.le
  have hyt : |f y + t - a| ≤ η := by rwa [hy, add_sub_cancel_left]
  rcases le_total 0 t with ht0 | ht0
  · exact hfor y t hy' hyt ht0
  have hz : f (Ψ t y) = a + t := by rw [hval y t hy' hyt, hy]
  obtain ⟨τ, hτ⟩ := hfor (Ψ t y) (-t) (by rwa [hz, add_sub_cancel_left])
    (by rw [hz, add_neg_cancel_right, sub_self, abs_zero]; exact hη.le) (neg_nonneg.2 ht0)
  rw [hΨg, neg_add_cancel, hΨ0] at hτ
  refine ⟨-τ, ?_⟩
  conv_rhs => rw [hτ]
  rw [flow_neg_flow]

structure FlowBox (ξ : f.GradientLikeField) (a : ℝ) (p m : ℕ) (R : ℝ) where
  scale : ℝ
  scale_pos : 0 < scale
  chart : PartialDiffeomorph 𝓘(ℝ, Model p m) (cobordismModel (n + 1 + 1)) (Model p m) c.total ∞
  source_eq : chart.source = {u | |u.1| < R ∧ ‖u.2‖ < R}
  value : ∀ u ∈ chart.source, f (chart u) = a + scale * u.1
  field : ∀ u ∈ chart.source,
    mfderiv 𝓘(ℝ, Model p m) (cobordismModel (n + 1 + 1)) chart u ((1, 0) : Model p m) =
      (scale / rate ξ (chart u)) • ξ.toFun (chart u)
  orbit : ∀ u ∈ chart.source, ∃ τ, chart u = flow ξ τ (chart (0, u.2))

theorem exists_flowBox (ξ : f.GradientLikeField) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hreg : ∀ p ∈ f.criticalPoints, f p ≠ a) {x₀ : c.total} (hx₀ : f x₀ = a)
    (hint : (cobordismModel (n + 1 + 1)).IsInteriorPoint x₀) {W : Set c.total} (hW : IsOpen W)
    (hx₀W : x₀ ∈ W) {R : ℝ} (hR : 0 < R) {p m : ℕ} (hpm : p + m = n + 1 + 1) :
    ∃ F : FlowBox ξ a p m R, F.chart 0 = x₀ ∧
      ∀ u ∈ F.chart.source, F.chart (0, u.2) ∈ W := by
  set I := cobordismModel (n + 1 + 1) with hI
  have hncrit : mfderiv I 𝓘(ℝ) f x₀ ≠ 0 := fun h => hreg x₀ h hx₀
  obtain ⟨ψ, hψ, hxs, i, hchart⟩ := exists_adaptedChart f (hx₀ ▸ ha) hncrit
  set N : ((Fin (n + 2) → ℝ) × ℝ) ≃L[ℝ] _ := (normalForm n i).toContinuousLinearEquiv with hN
  set u₀ : Fin (n + 2) → ℝ := (N.symm (ψ.extend I x₀)).1 with hu₀
  have hx₀N : N (u₀, 0) = ψ.extend I x₀ := by
    have h : (N.symm (ψ.extend I x₀)).2 = 0 := by
      have h' := (hchart x₀ hxs).1
      rwa [sub_self] at h'
    conv_rhs => rw [← N.apply_symm_apply (ψ.extend I x₀)]
    exact congrArg N (Prod.ext rfl h.symm)
  have hrange : ∀ (w : Fin (n + 2) → ℝ) (τ : ℝ), N (w, τ) ∈ range I ↔ 0 ≤ w 0 ∧ 0 ≤ w 1 :=
    fun w τ => mem_range_normalForm n i w τ
  have hu₀1 : 0 < u₀ 1 := (hchart x₀ hxs).2
  have hu₀0 : 0 < u₀ 0 := by
    have hmem : ψ.extend I x₀ ∈ interior (range I) :=
      (MorseExistence.isInteriorPoint_iff_of_maximalAtlas hψ hxs).1 hint
    have hu₀range : 0 ≤ u₀ 0 := by
      have h : N (u₀, 0) ∈ range I := hx₀N ▸ interior_subset hmem
      exact ((hrange _ _).1 h).1
    refine lt_of_le_of_ne hu₀range fun hc => ?_
    have hcont : Continuous fun t : ℝ => N (u₀ + Pi.single 0 t, 0) :=
      N.continuous.comp ((continuous_const.add (continuous_single (A := fun _ : Fin (n + 2) => ℝ) 0)).prodMk
        continuous_const)
    have h0 : N (u₀ + Pi.single 0 (0 : ℝ), 0) = ψ.extend I x₀ := by
      rw [Pi.single_zero, add_zero, hx₀N]
    have hev : ∀ᶠ t : ℝ in 𝓝 0, N (u₀ + Pi.single 0 t, 0) ∈ interior (range I) :=
      hcont.continuousAt.eventually (isOpen_interior.mem_nhds (by
        change N (u₀ + Pi.single 0 (0 : ℝ), 0) ∈ interior (range I)
        rw [h0]
        exact hmem))
    obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Iio 0))).exists
    have h := ((hrange _ _).1 (interior_subset ht)).1
    rw [Pi.add_apply, Pi.single_eq_same, ← hc, zero_add] at h
    exact h.not_gt ht0
  set e : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ] (Fin (n + 2) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
        Module.finrank_fin_fun, hpm]) with he
  set σ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m) → c.total :=
    fun w => (ψ.extend I).symm (N (u₀ + e w, 0)) with hσ
  have hσ0 : σ 0 = x₀ := by
    change (ψ.extend I).symm (N (u₀ + e 0, 0)) = x₀
    rw [map_zero, add_zero, hx₀N]
    exact (ψ.extend I).left_inv (by rwa [ψ.extend_source])
  have hNc : Continuous fun w => N (u₀ + e w, 0) :=
    N.continuous.comp ((continuous_const.add e.continuous).prodMk continuous_const)
  have hNc0 : N (u₀ + e 0, 0) = ψ.extend I x₀ := by rw [map_zero, add_zero, hx₀N]
  have hpos : ∀ᶠ w in 𝓝 0, 0 < (u₀ + e w) 0 ∧ 0 < (u₀ + e w) 1 := by
    refine Eventually.and ?_ ?_
    · have h : Continuous fun w => (u₀ + e w) 0 :=
        (continuous_apply 0).comp (continuous_const.add e.continuous)
      exact h.continuousAt.eventually (eventually_gt_nhds (by simpa using hu₀0))
    · have h : Continuous fun w => (u₀ + e w) 1 :=
        (continuous_apply 1).comp (continuous_const.add e.continuous)
      exact h.continuousAt.eventually (eventually_gt_nhds (by simpa using hu₀1))
  have htgt : ∀ᶠ w in 𝓝 0, N (u₀ + e w, 0) ∈ (ψ.extend I).target := by
    have h₁ : ∀ᶠ z in 𝓝[range I] (ψ.extend I x₀), z ∈ (ψ.extend I).target :=
      ψ.extend_target_mem_nhdsWithin hxs
    have h₂ : Tendsto (fun w => N (u₀ + e w, 0)) (𝓝 0) (𝓝[range I] (ψ.extend I x₀)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hNc0 ▸ hNc.tendsto 0, hpos.mono fun w hw => ?_⟩
      exact (hrange _ _).2 ⟨hw.1.le, hw.2.le⟩
    exact h₂.eventually h₁
  have hσc : ContinuousAt σ 0 := by
    have h : ContinuousAt (ψ.extend I).symm (N (u₀ + e 0, 0)) := by
      rw [hNc0]
      exact ψ.continuousAt_extend_symm hxs
    exact h.comp (f := fun w => N (u₀ + e w, 0)) hNc.continuousAt
  have hWev : ∀ᶠ w in 𝓝 0, σ w ∈ W := hσc.eventually (hW.mem_nhds (hσ0 ▸ hx₀W))
  obtain ⟨δ₀, hδ₀, hδ⟩ := Metric.eventually_nhds_iff_ball.1 ((hpos.and htgt).and hWev)
  obtain ⟨η, hη, Ψ, hΨs, hΨ0, hΨg, hΨv, hΨc, hΨo⟩ := exists_level_flow ξ ha hreg
  set ε : ℝ := η / (2 * R) with hε
  set δ : ℝ := δ₀ / R with hδd
  have hε0 : 0 < ε := div_pos hη (by linarith)
  have hδ0 : 0 < δ := div_pos hδ₀ hR
  have hεR : ε * R = η / 2 := by
    rw [hε]
    field_simp
  have hδR : δ * R = δ₀ := by rw [hδd, div_mul_cancel₀ _ hR.ne']
  have hsmall : ∀ w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m), ‖w‖ < R →
      δ • w ∈ ball (0 : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)) δ₀ := by
    intro w hw
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hδ0.le, ← hδR]
    exact mul_lt_mul_of_pos_left hw hδ0
  have htime : ∀ t : ℝ, |t| < R → |ε * t| < η / 2 := by
    intro t ht
    rw [abs_mul, abs_of_pos hε0, ← hεR]
    exact mul_lt_mul_of_pos_left ht hε0
  have hσψ : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)) δ₀,
      σ w ∈ ψ.source ∧ ψ.extend I (σ w) = N (u₀ + e w, 0) ∧ f (σ w) = a := by
    intro w hw
    have ht := (hδ w hw).1.2
    have hs : σ w ∈ ψ.source := by
      rw [← ψ.extend_source (I := I)]
      exact (ψ.extend I).map_target ht
    have hr : ψ.extend I (σ w) = N (u₀ + e w, 0) := (ψ.extend I).right_inv ht
    refine ⟨hs, hr, ?_⟩
    have h := (hchart _ hs).1
    change (N.symm (ψ.extend I (σ w))).2 = f (σ w) - f x₀ at h
    rw [hr, N.symm_apply_apply, hx₀] at h
    exact (sub_eq_zero.1 h.symm)
  have hwin : ∀ y : c.total, f y = a → |f y - a| ≤ η := fun y hy => by
    rw [hy, sub_self, abs_zero]
    exact hη.le
  set S : Set (Model p m) := {u | |u.1| < R ∧ ‖u.2‖ < R} with hS
  have hSo : IsOpen S := (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)
  set Φ : Model p m → c.total := fun u => Ψ (ε * u.1) (σ (δ • u.2)) with hΦ
  set coords : c.total → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m) :=
    fun z => e.symm ((N.symm (ψ.extend I z)).1 - u₀) with hcoords
  set back : c.total → c.total := fun y => Ψ (a - f y) y with hback
  set Φi : c.total → Model p m := fun y => (ε⁻¹ * (f y - a), δ⁻¹ • coords (back y)) with hΦi
  set T : Set c.total := {y | |f y - a| < η / 2 ∧ back y ∈ ψ.source ∧ ‖coords (back y)‖ < δ₀}
    with hT
  have hbackc : Continuous back := hΨs.continuous.comp
    ((continuous_const.sub f.contMDiff.continuous).prodMk continuous_id)
  have hcoordsc : ContinuousOn coords ψ.source := by
    refine e.symm.continuous.comp_continuousOn (ContinuousOn.sub ?_ continuousOn_const)
    refine (continuous_fst.comp N.symm.continuous).comp_continuousOn ?_
    exact (ψ.continuousOn_extend (I := I)).mono (by rw [ψ.extend_source])
  have hTo : IsOpen T := by
    have h₁ : IsOpen {y : c.total | |f y - a| < η / 2} :=
      isOpen_lt (continuous_abs.comp (f.contMDiff.continuous.sub continuous_const))
        continuous_const
    have h₂ : IsOpen (ψ.source ∩ (fun z => ‖coords z‖) ⁻¹' Iio δ₀) :=
      hcoordsc.norm.isOpen_inter_preimage ψ.open_source isOpen_Iio
    exact h₁.inter (h₂.preimage hbackc)
  have hfΦ : ∀ u ∈ S, f (Φ u) = a + ε * u.1 := by
    intro u hu
    have hfσ := (hσψ _ (hsmall _ hu.2)).2.2
    have ht := htime _ hu.1
    have h := hΨv (σ (δ • u.2)) (ε * u.1) (hwin _ hfσ) (by
      rw [hfσ, add_sub_cancel_left]
      linarith)
    rw [hfσ] at h
    exact h
  have hbackΦ : ∀ u ∈ S, back (Φ u) = σ (δ • u.2) := by
    intro u hu
    change Ψ (a - f (Φ u)) (Ψ (ε * u.1) (σ (δ • u.2))) = _
    have h : a - (a + ε * u.1) + ε * u.1 = 0 := by ring
    rw [hfΦ u hu, hΨg, h, hΨ0]
  have hcoordsσ : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)) δ₀,
      coords (σ w) = w := by
    intro w hw
    change e.symm ((N.symm (ψ.extend I (σ w))).1 - u₀) = w
    rw [(hσψ w hw).2.1, N.symm_apply_apply]
    change e.symm (u₀ + e w - u₀) = w
    rw [add_sub_cancel_left, e.symm_apply_apply]
  have hmaps : ∀ u ∈ S, Φ u ∈ T := by
    intro u hu
    have hw := hsmall _ hu.2
    refine ⟨?_, ?_, ?_⟩
    · rw [hfΦ u hu, add_sub_cancel_left]
      exact htime _ hu.1
    · rw [hbackΦ u hu]
      exact (hσψ _ hw).1
    · rw [hbackΦ u hu, hcoordsσ _ hw]
      exact mem_ball_zero_iff.1 hw
  have hleft : ∀ u ∈ S, Φi (Φ u) = u := by
    intro u hu
    refine Prod.ext ?_ ?_
    · change ε⁻¹ * (f (Φ u) - a) = u.1
      rw [hfΦ u hu, add_sub_cancel_left, inv_mul_cancel_left₀ hε0.ne']
    · change δ⁻¹ • coords (back (Φ u)) = u.2
      rw [hbackΦ u hu, hcoordsσ _ (hsmall _ hu.2), inv_smul_smul₀ hδ0.ne']
  have hΦiS : ∀ y ∈ T, Φi y ∈ S := by
    intro y hy
    constructor
    · change |ε⁻¹ * (f y - a)| < R
      rw [abs_mul, abs_inv, abs_of_pos hε0, inv_mul_lt_iff₀ hε0, hεR]
      exact hy.1
    · change ‖δ⁻¹ • coords (back y)‖ < R
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hδ0.le, inv_mul_lt_iff₀ hδ0, hδR]
      exact hy.2.2
  have hright : ∀ y ∈ T, Φ (Φi y) = y := by
    intro y hy
    have hfy : |f y - a| ≤ η := by linarith [hy.1]
    have hfb : f (back y) = a := by
      have h := hΨv y (a - f y) hfy (by
        rw [add_sub_cancel, sub_self, abs_zero]
        exact hη.le)
      rw [add_sub_cancel] at h
      exact h
    have hb : σ (coords (back y)) = back y := by
      have h₂ : (N.symm (ψ.extend I (back y))).2 = 0 := by
        have h := (hchart _ hy.2.1).1
        change (N.symm (ψ.extend I (back y))).2 = f (back y) - f x₀ at h
        rwa [hfb, hx₀, sub_self] at h
      have h₃ : N (u₀ + e (coords (back y)), 0) = ψ.extend I (back y) := by
        conv_rhs => rw [← N.apply_symm_apply (ψ.extend I (back y))]
        refine congrArg N (Prod.ext ?_ h₂.symm)
        change u₀ + e (e.symm ((N.symm (ψ.extend I (back y))).1 - u₀)) = _
        rw [e.apply_symm_apply, add_sub_cancel]
      change (ψ.extend I).symm (N (u₀ + e (coords (back y)), 0)) = back y
      rw [h₃]
      exact (ψ.extend I).left_inv (by rw [ψ.extend_source]; exact hy.2.1)
    change Ψ (ε * (ε⁻¹ * (f y - a))) (σ (δ • δ⁻¹ • coords (back y))) = y
    have h : f y - a + (a - f y) = 0 := by ring
    rw [mul_inv_cancel_left₀ hε0.ne', smul_inv_smul₀ hδ0.ne', hb, hback]
    change Ψ (f y - a) (Ψ (a - f y) y) = y
    rw [hΨg, h, hΨ0]
  have hσs : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)) I ∞ σ
      (ball 0 δ₀) := by
    have h₁ : ContMDiffOn 𝓘(ℝ, (Fin (n + 2) → ℝ) × EuclideanSpace ℝ (Fin 1)) I ∞
        (ψ.extend I).symm (ψ.extend I).target := by
      rw [ψ.extend_target']
      exact contMDiffOn_extend_symm hψ
    have h₂ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m))
        𝓘(ℝ, (Fin (n + 2) → ℝ) × EuclideanSpace ℝ (Fin 1)) ∞ fun w => N (u₀ + e w, 0) :=
      (N.contDiff.comp ((contDiff_const.add e.contDiff).prodMk contDiff_const)).contMDiff
    exact h₁.comp h₂.contMDiffOn fun w hw => (hδ w hw).1.2
  have hΦs : ContMDiffOn 𝓘(ℝ, Model p m) I ∞ Φ S := by
    have h₁ : ContMDiff 𝓘(ℝ, Model p m) 𝓘(ℝ) ∞ fun u : Model p m => ε * u.1 :=
      (contDiff_const.mul contDiff_fst).contMDiff
    have h₂ : ContMDiffOn 𝓘(ℝ, Model p m) I ∞ (fun u : Model p m => σ (δ • u.2)) S := by
      have h : ContMDiff 𝓘(ℝ, Model p m)
          𝓘(ℝ, EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)) ∞
          fun u : Model p m => δ • u.2 := (contDiff_snd.const_smul δ).contMDiff
      exact hσs.comp h.contMDiffOn fun u hu => hsmall _ hu.2
    exact hΨs.comp_contMDiffOn (h₁.contMDiffOn.prodMk h₂)
  have hΦis : ContMDiffOn I 𝓘(ℝ, Model p m) ∞ Φi T := by
    have h₁ : ContMDiff I 𝓘(ℝ) ∞ fun y => ε⁻¹ * (f y - a) :=
      (contDiff_const.mul (contDiff_id.sub contDiff_const)).contMDiff.comp f.contMDiff
    have hbacks : ContMDiff I I ∞ back :=
      hΨs.comp (((contDiff_const.sub contDiff_id).contMDiff.comp f.contMDiff).prodMk
        contMDiff_id)
    have h₂ : ContMDiffOn I 𝓘(ℝ, (Fin (n + 2) → ℝ) × EuclideanSpace ℝ (Fin 1)) ∞
        (fun y => ψ.extend I (back y)) T :=
      (ψ.contMDiffOn_extend hψ).comp hbacks.contMDiffOn fun y hy => hy.2.1
    have h₃ : ContDiff ℝ ∞ fun z => δ⁻¹ • e.symm ((N.symm z).1 - u₀) :=
      (e.symm.contDiff.comp ((contDiff_fst.comp N.symm.contDiff).sub contDiff_const)).const_smul _
    have h := h₁.contMDiffOn.prodMk_space (h₃.contMDiff.comp_contMDiffOn h₂)
    exact h
  set P : PartialDiffeomorph 𝓘(ℝ, Model p m) I (Model p m) c.total ∞ :=
    { toFun := Φ
      invFun := Φi
      source := S
      target := T
      map_source' := hmaps
      map_target' := hΦiS
      left_inv' := hleft
      right_inv' := hright
      open_source := hSo
      open_target := hTo
      contMDiffOn_toFun := hΦs
      contMDiffOn_invFun := hΦis } with hP
  have hfield : ∀ u ∈ S, mfderiv 𝓘(ℝ, Model p m) I Φ u ((1, 0) : Model p m) =
      (ε / rate ξ (Φ u)) • ξ.toFun (Φ u) := by
    intro u hu
    have hfσ := (hσψ _ (hsmall _ hu.2)).2.2
    have ht := htime _ hu.1
    have hΦd : MDifferentiableAt 𝓘(ℝ, Model p m) I Φ u :=
      ((hΦs u hu).contMDiffAt (hSo.mem_nhds hu)).mdifferentiableAt (by simp)
    set line : ℝ → Model p m := fun s => u + (s - u.1) • ((1, 0) : Model p m) with hline
    have hlu : line u.1 = u := by
      change u + (u.1 - u.1) • ((1, 0) : Model p m) = u
      rw [sub_self, zero_smul, add_zero]
    have hld : HasFDerivAt line ((1 : ℝ →L[ℝ] ℝ).smulRight ((1, 0) : Model p m)) u.1 := by
      have h := (((hasDerivAt_id u.1).sub_const u.1).smul_const
        ((1, 0) : Model p m)).const_add u
      rw [one_smul] at h
      exact h.hasFDerivAt
    have hc₁ := (hlu.symm ▸ hΦd.hasMFDerivAt).comp u.1 hld.hasMFDerivAt
    have heq : Φ ∘ line = fun s => Ψ (ε * s) (σ (δ • u.2)) := by
      funext s
      have h₁ : (line s).1 = s := by
        change u.1 + (s - u.1) * 1 = s
        ring
      have h₂ : (line s).2 = u.2 := by
        change u.2 + (s - u.1) • (0 : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)) = u.2
        rw [smul_zero, add_zero]
      change Ψ (ε * (line s).1) (σ (δ • (line s).2)) = _
      rw [h₁, h₂]
    have hΨd := hΨc (σ (δ • u.2)) (ε * u.1) (hwin _ hfσ) (by
      rw [hfσ, add_sub_cancel_left]
      linarith)
    have hmul : HasFDerivAt (fun s : ℝ => ε * s) ((1 : ℝ →L[ℝ] ℝ).smulRight ε) u.1 := by
      have h := (hasDerivAt_id u.1).const_mul ε
      rw [mul_one] at h
      exact h.hasFDerivAt
    have hc₂ := hΨd.comp u.1 hmul.hasMFDerivAt
    rw [heq] at hc₁
    have h := DFunLike.congr_fun (hc₁.mfderiv.symm.trans hc₂.mfderiv) (1 : ℝ)
    change mfderiv 𝓘(ℝ, Model p m) I Φ (line u.1) ((1 : ℝ) • ((1, 0) : Model p m)) =
      ((1 : ℝ) * ε) • ((rate ξ (Φ u))⁻¹ • ξ.toFun (Φ u)) at h
    rw [one_smul, one_mul, smul_smul, ← div_eq_mul_inv, hlu] at h
    exact h
  have horbit : ∀ u ∈ S, ∃ τ, Φ u = flow ξ τ (Φ (0, u.2)) := by
    intro u hu
    have hfσ := (hσψ _ (hsmall _ hu.2)).2.2
    have ht := htime _ hu.1
    have h0 : Φ (0, u.2) = σ (δ • u.2) := by
      change Ψ (ε * 0) (σ (δ • u.2)) = _
      rw [mul_zero, hΨ0]
    rw [h0]
    exact hΨo _ _ hfσ (by linarith)
  refine ⟨{ scale := ε
            scale_pos := hε0
            chart := P
            source_eq := rfl
            value := hfΦ
            field := hfield
            orbit := horbit }, ?_, fun u hu => ?_⟩
  · change Ψ (ε * 0) (σ (δ • 0)) = x₀
    rw [mul_zero, smul_zero, hΨ0, hσ0]
  · change Ψ (ε * 0) (σ (δ • u.2)) ∈ W
    rw [mul_zero, hΨ0]
    exact (hδ _ (hsmall _ hu.2)).2

end Novikov.SmoothCobordism.HandleSlide
