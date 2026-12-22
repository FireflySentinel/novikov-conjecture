module

public import Novikov.SmoothCobordism.Cancel.StraightenTransition
import Novikov.SmoothCobordism.Cancel.Glue
import Novikov.SmoothCobordism.Slide.Critical
import Novikov.SmoothCobordism.Uniqueness
import Novikov.SmoothCobordism.Whitney.GlobalFlow
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.SeparatedMap

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric MeasureTheory Module
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Cancel

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

namespace Ends

variable {ξ : f.GradientLikeField} {p q : c.total} {l m : ℕ} {a : ℝ} {L : f.Level a}
  (En : Ends ξ p q l m L)

theorem chart_axis_p (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ En.md.ρ) : ((s, 0) : Model l m) ∈ En.Op := by
  refine En.mem_Op _ (lt_of_le_of_lt h1 En.md.ρ_lt) ?_ ?_
  · change ‖(0 : EuclideanSpace ℝ (Fin l))‖ ≤ En.d
    rw [norm_zero]
    exact En.d_pos.le
  · change s ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin m))‖ ^ 2 ≤ En.d ^ 2
    rw [norm_zero, zero_pow two_ne_zero, add_zero]
    exact pow_le_pow_left₀ h0 (h1.trans En.md.ρ_lt.le) 2

theorem chart_axis_q (s : ℝ) (h0 : 1 - En.md.ρ ≤ s) (h1 : s ≤ 1) : ((s, 0) : Model l m) ∈ En.Oq := by
  have hρd : En.md.ρ < En.d := En.md.ρ_lt
  refine En.mem_Oq _ (show 1 - En.d < s by linarith) ?_ ?_
  · change (s - 1) ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin l))‖ ^ 2 ≤ En.d ^ 2
    rw [norm_zero, zero_pow two_ne_zero, add_zero, show (s - 1) ^ 2 = (1 - s) ^ 2 by ring]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  · change ‖(0 : EuclideanSpace ℝ (Fin m))‖ ≤ En.d
    rw [norm_zero]
    exact En.d_pos.le

theorem F_axis_low :
    ∀ s : ℝ, s ≤ En.d → En.md.F ((s, 0) : Model l m) = f p + s ^ 2 := by
  set d := En.d
  set v := En.v
  set F : Model l m → ℝ := En.md.F with hF
  have int0 : ∀ s, s ≤ d → ∫ t in (0 : ℝ)..s, v t = s ^ 2 / 2 := En.md.Iv_low
  set Iv : ℝ → ℝ := En.md.Iv
  have F0 : ∀ s, F (s, 0) = f p + 2 * Iv s := En.md.F_axis
  have Fp : ∀ s : ℝ, s ≤ d → F (s, 0) = f p + s ^ 2 := fun s hs => by
    rw [F0, show Iv s = s ^ 2 / 2 from int0 s hs]
    ring
  exact Fp

theorem F_axis_high :
    ∀ s : ℝ, 1 - En.d ≤ s → En.md.F ((s, 0) : Model l m) = f q - (1 - s) ^ 2 := by
  set d := En.d
  set A := (f q - f p) / 2 with hA
  set v := En.v
  set F : Model l m → ℝ := En.md.F with hF
  have int1 : ∀ s, 1 - d ≤ s → ∫ t in (0 : ℝ)..s, v t = A - (1 - s) ^ 2 / 2 := En.md.Iv_high
  set Iv : ℝ → ℝ := En.md.Iv
  have F0 : ∀ s, F (s, 0) = f p + 2 * Iv s := En.md.F_axis
  have Fq : ∀ s : ℝ, 1 - d ≤ s → F (s, 0) = f q - (1 - s) ^ 2 := fun s hs => by
    rw [F0, show Iv s = A - (1 - s) ^ 2 / 2 from int1 s hs, hA]
    ring
  exact Fq

theorem exists_flow_axis_p :
    ∀ ζ : f.GradientLikeField, (∀ x, f x ≤ En.md.c₁ → ζ.toFun x = ξ.toFun x) →
      ∀ s : ℝ, 0 < s → s ≤ En.md.ρ → ∃ σ, En.gp (s, 0) = Rearrange.flow ζ σ (En.gp (En.md.ρ, 0)) := by
  set I := cobordismModel (k + 1) with hIdef
  have hpq : f p < f q := En.hpq
  have hfp0 : 0 < f p := En.hfp0
  have hfq1 : f q < 1 := En.hfq1
  have hm : l + m = k + 1 := En.dim
  set x := En.x
  set d := En.d
  have hd0 : 0 < d := En.d_pos
  set ρ := En.md.ρ
  have hρ0 : 0 < ρ := En.md.ρ_pos
  have hρd : ρ < d := En.md.ρ_lt
  have hρsq : 0 < ρ ^ 2 := pow_pos hρ0 2
  set gp : Model l m → c.total := En.gp
  set Op : Set (Model l m) := En.Op
  set F : Model l m → ℝ := En.md.F with hF
  have hfgp : ∀ u ∈ Op, f (gp u) = F u := En.chart_p.value
  set c₁ := En.md.c₁
  have hc₁ : c₁ = f p + ρ ^ 2 := rfl
  set c₂ := En.md.c₂
  have hc1a : c₁ < a := En.c₁_lt
  have hac2 : a < c₂ := En.lt_c₂
  set τ := En.md.τ
  have hτ0 : 0 < τ := En.md.τ_pos
  set e0 := En.md.e0
  have he00 : 0 < e0 := En.md.e0_pos
  have c12 : c₁ + τ = c₂ := En.md.c₁_add_τ
  set rw₀ := En.boxRadius
  have hrw₀ : 0 < rw₀ := En.boxRadius_pos
  have gpcurve : ∀ v0 : Model l m, v0.2.1 = 0 → v0.1 < d → v0.1 ^ 2 + ‖v0.2.2‖ ^ 2 ≤ d ^ 2 → ∀ t ≤ (0 : ℝ),
      HasMFDerivAt 𝓘(ℝ) I (fun t => gp (Real.exp t * v0.1, 0, Real.exp t • v0.2.2)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (ξ.toFun (gp (Real.exp t * v0.1, 0, Real.exp t • v0.2.2)))) := En.gp_curve
  set y0 := gp (ρ, 0) with hy0def
  have cpn : ∀ s : ℝ, 0 ≤ s → s ≤ ρ →
      ((s, 0) : Model l m).1 ^ 2 + ‖((s, 0) : Model l m).2.2‖ ^ 2 ≤ d ^ 2 := by
    intro s h0 h1
    change s ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin m))‖ ^ 2 ≤ d ^ 2
    rw [norm_zero, zero_pow two_ne_zero, add_zero]
    exact pow_le_pow_left₀ h0 (h1.trans hρd.le) 2
  have axOp : ∀ s : ℝ, 0 ≤ s → s ≤ ρ → ((s, 0) : Model l m) ∈ Op := En.chart_axis_p
  have Fp : ∀ s : ℝ, s ≤ d → F (s, 0) = f p + s ^ 2 := En.F_axis_low
  have axisP : ∀ ζ : f.GradientLikeField, (∀ x, f x ≤ c₁ → ζ.toFun x = ξ.toFun x) →
      ∀ s : ℝ, 0 < s → s ≤ ρ → ∃ σ, gp (s, 0) = Rearrange.flow ζ σ y0 := by
    intro ζ hζ s hs hsρ
    set T := Real.log (s / ρ) with hT
    have hT0 : T ≤ 0 := Real.log_nonpos (div_nonneg hs.le hρ0.le) ((div_le_one hρ0).mpr hsρ)
    set γ : ℝ → c.total := fun t => gp (Real.exp t * ρ, 0, Real.exp t • (0 : EuclideanSpace ℝ (Fin m)))
      with hγ
    have hγ0 : γ 0 = y0 := by
      change gp (Real.exp 0 * ρ, 0, Real.exp 0 • (0 : EuclideanSpace ℝ (Fin m))) = gp (ρ, 0)
      rw [Real.exp_zero, one_mul, one_smul]
      rfl
    have hγT : γ T = gp (s, 0) := by
      change gp (Real.exp T * ρ, 0, Real.exp T • (0 : EuclideanSpace ℝ (Fin m))) = gp (s, 0)
      rw [hT, Real.exp_log (div_pos hs hρ0), div_mul_cancel₀ _ hρ0.ne', smul_zero]
      rfl
    have hγc : ∀ t ≤ (0 : ℝ), HasMFDerivAt 𝓘(ℝ) I γ t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (ξ.toFun (γ t))) := fun t ht =>
      gpcurve (ρ, 0) rfl hρd (cpn ρ hρ0.le le_rfl) t ht
    have hγf : ∀ t ≤ (0 : ℝ), f (γ t) = f p + (Real.exp t * ρ) ^ 2 := by
      intro t ht
      have h1 : Real.exp t * ρ ≤ ρ :=
        mul_le_of_le_one_left hρ0.le (Real.exp_le_one_iff.mpr ht)
      have h2 : γ t = gp (Real.exp t * ρ, 0) := by
        change gp (Real.exp t * ρ, 0, Real.exp t • (0 : EuclideanSpace ℝ (Fin m))) = _
        rw [smul_zero]
        rfl
      rw [h2, hfgp _ (axOp _ (by positivity) h1), Fp _ (h1.trans hρd.le)]
    have hγle : ∀ t ≤ (0 : ℝ), f (γ t) ≤ c₁ := by
      intro t ht
      rw [hγf t ht, hc₁]
      have h1 : Real.exp t * ρ ≤ ρ :=
        mul_le_of_le_one_left hρ0.le (Real.exp_le_one_iff.mpr ht)
      linarith [pow_le_pow_left₀ (show 0 ≤ Real.exp t * ρ by positivity) h1 2]
    have hsub : uIcc 0 T ⊆ Iic (0 : ℝ) := by
      rw [uIcc_of_ge hT0]
      exact fun t ht => ht.2
    have := exists_flow_eq_of_curve ζ (α := γ) (g := fun _ => (1 : ℝ)) continuous_const (t := T)
      (fun t ht => by
        have h1 := hγc t (hsub ht)
        have h2 : (fun z => (1 : ℝ) • ζ.toFun z) (γ t) = ξ.toFun (γ t) := by
          change (1 : ℝ) • ζ.toFun (γ t) = _
          rw [one_smul, hζ _ (hγle t (hsub ht))]
        exact (h1.congr_mfderiv (by rw [h2])).hasMFDerivWithinAt)
      (fun t ht => by
        refine ⟨one_pos, ?_, ?_⟩
        · rw [hγf t (hsub ht)]
          have := sq_nonneg (Real.exp t * ρ)
          linarith
        · exact lt_of_le_of_lt (hγle t (hsub ht)) (lt_trans hc1a (lt_trans hac2
            (lt_of_le_of_lt (sub_le_self _ (sq_nonneg ρ)) hfq1))))
    rw [hγ0, hγT] at this
    exact this
  exact axisP

theorem exists_flow_axis_q :
    ∀ ζ : f.GradientLikeField, (∀ x, En.md.c₂ ≤ f x → ζ.toFun x = ξ.toFun x) →
      ∀ s : ℝ, 1 - En.md.ρ ≤ s → s < 1 → ∃ σ, En.gq (s, 0) = Rearrange.flow ζ σ (En.gq (1 - En.md.ρ, 0)) := by
  set I := cobordismModel (k + 1) with hIdef
  have hpq : f p < f q := En.hpq
  have hfp0 : 0 < f p := En.hfp0
  have hfq1 : f q < 1 := En.hfq1
  have hm : l + m = k + 1 := En.dim
  set x := En.x
  set d := En.d
  have hd0 : 0 < d := En.d_pos
  set ρ := En.md.ρ
  have hρ0 : 0 < ρ := En.md.ρ_pos
  have hρd : ρ < d := En.md.ρ_lt
  have hρ2 : ρ ^ 2 ≤ d ^ 2 := En.md.ρ_sq_le
  have hρsq : 0 < ρ ^ 2 := pow_pos hρ0 2
  set gq : Model l m → c.total := En.gq
  set Oq : Set (Model l m) := En.Oq
  set F : Model l m → ℝ := En.md.F with hF
  have hfgq : ∀ u ∈ Oq, f (gq u) = F u := En.chart_q.value
  set c₁ := En.md.c₁
  have hc₁ : c₁ = f p + ρ ^ 2 := rfl
  set c₂ := En.md.c₂
  have hc₂ : c₂ = f q - ρ ^ 2 := rfl
  have hc1a : c₁ < a := En.c₁_lt
  have hac2 : a < c₂ := En.lt_c₂
  set τ := En.md.τ
  have hτ0 : 0 < τ := En.md.τ_pos
  set e0 := En.md.e0
  have he00 : 0 < e0 := En.md.e0_pos
  have c12 : c₁ + τ = c₂ := En.md.c₁_add_τ
  set rw₀ := En.boxRadius
  have hrw₀ : 0 < rw₀ := En.boxRadius_pos
  have gqcurve : ∀ (σ : ℝ) (y : EuclideanSpace ℝ (Fin l)), 0 ≤ σ → σ < d →
      σ ^ 2 + ‖y‖ ^ 2 ≤ d ^ 2 → ∀ t, 0 ≤ t →
      (1 - Real.exp (-t) * σ, Real.exp (-t) • y, (0 : EuclideanSpace ℝ (Fin m))) ∈ Oq ∧
      HasMFDerivAt 𝓘(ℝ) I (fun t => gq (1 - Real.exp (-t) * σ, Real.exp (-t) • y, 0)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (ξ.toFun (gq (1 - Real.exp (-t) * σ, Real.exp (-t) • y, 0)))) := En.gq_curve
  set z1 := gq (1 - ρ, 0) with hz1def
  have axOq : ∀ s : ℝ, 1 - ρ ≤ s → s ≤ 1 → ((s, 0) : Model l m) ∈ Oq := En.chart_axis_q
  have Fq : ∀ s : ℝ, 1 - d ≤ s → F (s, 0) = f q - (1 - s) ^ 2 := En.F_axis_high
  have axisQ : ∀ ζ : f.GradientLikeField, (∀ x, c₂ ≤ f x → ζ.toFun x = ξ.toFun x) →
      ∀ s : ℝ, 1 - ρ ≤ s → s < 1 → ∃ σ, gq (s, 0) = Rearrange.flow ζ σ z1 := by
    intro ζ hζ s hsρ hs
    have h1s : 0 < 1 - s := by linarith
    set T := Real.log (ρ / (1 - s)) with hT
    have hT0 : 0 ≤ T := Real.log_nonneg ((one_le_div h1s).mpr (by linarith))
    set γ : ℝ → c.total := fun t => gq (1 - Real.exp (-t) * ρ,
      Real.exp (-t) • (0 : EuclideanSpace ℝ (Fin l)), 0) with hγ
    have hγ0 : γ 0 = z1 := by
      change gq (1 - Real.exp (-0) * ρ, Real.exp (-0) • (0 : EuclideanSpace ℝ (Fin l)), 0) =
        gq (1 - ρ, 0)
      rw [neg_zero, Real.exp_zero, one_mul, one_smul]
      rfl
    have hγs : ∀ t : ℝ, γ t = gq (1 - Real.exp (-t) * ρ, 0) := by
      intro t
      change gq (1 - Real.exp (-t) * ρ, Real.exp (-t) • (0 : EuclideanSpace ℝ (Fin l)), 0) =
        gq (1 - Real.exp (-t) * ρ, 0)
      rw [smul_zero]
      rfl
    have hγT : γ T = gq (s, 0) := by
      rw [hγs, hT, Real.exp_neg, Real.exp_log (div_pos hρ0 h1s), inv_div,
        div_mul_cancel₀ _ hρ0.ne', sub_sub_cancel]
    have hn : ρ ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin l))‖ ^ 2 ≤ d ^ 2 := by
      rw [norm_zero, zero_pow two_ne_zero, add_zero]
      exact hρ2
    have hγc : ∀ t, (0 : ℝ) ≤ t → HasMFDerivAt 𝓘(ℝ) I γ t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (ξ.toFun (γ t))) := fun t ht =>
      (gqcurve ρ 0 hρ0.le hρd hn t ht).2
    have hγf : ∀ t, (0 : ℝ) ≤ t → f (γ t) = f q - (Real.exp (-t) * ρ) ^ 2 := by
      intro t ht
      have h1 : Real.exp (-t) * ρ ≤ ρ :=
        mul_le_of_le_one_left hρ0.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
      have h2 : 0 ≤ Real.exp (-t) * ρ := by positivity
      rw [hγs, hfgq _ (axOq _ (by linarith) (by linarith)), Fq _ (by linarith),
        sub_sub_cancel]
    have hγge : ∀ t, (0 : ℝ) ≤ t → c₂ ≤ f (γ t) := by
      intro t ht
      rw [hγf t ht, hc₂]
      have h1 : Real.exp (-t) * ρ ≤ ρ :=
        mul_le_of_le_one_left hρ0.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
      linarith [pow_le_pow_left₀ (show 0 ≤ Real.exp (-t) * ρ by positivity) h1 2]
    have hsub : uIcc 0 T ⊆ Ici (0 : ℝ) := by
      rw [uIcc_of_le hT0]
      exact fun t ht => ht.1
    have := exists_flow_eq_of_curve ζ (α := γ) (g := fun _ => (1 : ℝ)) continuous_const (t := T)
      (fun t ht => by
        have h1 := hγc t (hsub ht)
        have h2 : (fun z => (1 : ℝ) • ζ.toFun z) (γ t) = ξ.toFun (γ t) := by
          change (1 : ℝ) • ζ.toFun (γ t) = _
          rw [one_smul, hζ _ (hγge t (hsub ht))]
        exact (h1.congr_mfderiv (by rw [h2])).hasMFDerivWithinAt)
      (fun t ht => by
        refine ⟨one_pos, ?_, ?_⟩
        · exact lt_of_lt_of_le (lt_trans hfp0 (lt_trans (show f p < c₁ by rw [hc₁]; linarith)
            (hc1a.trans hac2))) (hγge t (hsub ht))
        · rw [hγf t (hsub ht)]
          have := sq_nonneg (Real.exp (-t) * ρ)
          linarith)
    rw [hγ0, hγT] at this
    exact this
  exact axisQ

theorem fst_eq_zero_of_mem_rightHandSet :
    ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ < En.md.ρ / 2 →
      En.gp (En.md.P w) ∈ ξ.rightHandSet p → w.1 = 0 := by
  set I := cobordismModel (k + 1) with hIdef
  have hfc : Continuous f := f.contMDiff.continuous
  have hpq : f p < f q := En.hpq
  have hfp0 : 0 < f p := En.hfp0
  have hfq1 : f q < 1 := En.hfq1
  have hm : l + m = k + 1 := En.dim
  set d := En.d
  have hd0 : 0 < d := En.d_pos
  set v := En.v
  have hv0 : ∀ s ≤ d, v s = s := En.v_low
  set ρ := En.md.ρ
  have hρ0 : 0 < ρ := En.md.ρ_pos
  have hρd : ρ < d := En.md.ρ_lt
  have hρsq : 0 < ρ ^ 2 := pow_pos hρ0 2
  set gp : Model l m → c.total := En.gp
  set Op : Set (Model l m) := En.Op
  have hOpo : IsOpen Op := En.chart_p.isOpen
  have hgps : ContMDiffOn 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) ∞ gp Op := En.chart_p.smooth
  set F : Model l m → ℝ := En.md.F with hF
  have hfgp : ∀ u ∈ Op, f (gp u) = F u := En.chart_p.value
  have gpη : ∀ u ∈ Op, mfderiv 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) gp u (modelField v u) = ξ.toFun (gp u) :=
    En.chart_p.field
  have int0 : ∀ s, s ≤ d → ∫ t in (0 : ℝ)..s, v t = s ^ 2 / 2 := En.md.Iv_low
  set c₁ := En.md.c₁
  set c₂ := En.md.c₂
  have hc1a : c₁ < a := En.c₁_lt
  have hac2 : a < c₂ := En.lt_c₂
  set τ := En.md.τ
  have hτ0 : 0 < τ := En.md.τ_pos
  set e0 := En.md.e0
  have he00 : 0 < e0 := En.md.e0_pos
  set Iv : ℝ → ℝ := En.md.Iv
  set hm' : Model l m → ℝ := En.md.hm
  have c12 : c₁ + τ = c₂ := En.md.c₁_add_τ
  set P : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.P
  have small : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ < ρ / 2 →
      ‖w.1‖ ^ 2 ≤ ρ ^ 2 / 4 ∧ ‖w.2‖ ^ 2 ≤ ρ ^ 2 / 4 := En.md.sq_norm_le_of_norm_lt
  have Pfacts : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ < ρ / 2 →
      P w ∈ Op ∧ F (P w) = c₁ ∧ ContDiffAt ℝ ∞ P w ∧ (P w).1 ^ 2 + ‖w.2‖ ^ 2 ≤ d ^ 2 := En.P_facts
  set rw₀ := En.boxRadius
  have hrw₀ : 0 < rw₀ := En.boxRadius_pos
  have gpsm : ∀ u ∈ Op, ContMDiffAt 𝓘(ℝ, Model l m) I ∞ gp u := fun u hu =>
    hgps.contMDiffAt (hOpo.mem_nhds hu)
  have noexitP : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ < ρ / 2 →
      gp (P w) ∈ ξ.rightHandSet p → w.1 = 0 := by
    intro w hwρ hR
    by_contra hw1
    have hn1 : 0 < ‖w.1‖ := norm_pos_iff.mpr hw1
    have hn1ρ : ‖w.1‖ ≤ ρ / 2 := ((norm_fst_le w).trans_lt hwρ).le
    set s := (P w).1 with hs
    have hsq : s ^ 2 = ρ ^ 2 + ‖w.1‖ ^ 2 - ‖w.2‖ ^ 2 := by
      refine Real.sq_sqrt ?_
      have h1 := (small w hwρ).2
      have h2 := sq_nonneg ‖w.1‖
      have h3 := sq_nonneg ρ
      linarith
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hsd : s < d := En.lt_of_mem_Op _ (Pfacts w hwρ).1
    have hcpn : s ^ 2 + ‖w.2‖ ^ 2 ≤ d ^ 2 := (Pfacts w hwρ).2.2.2
    set T := Real.log (ρ / ‖w.1‖) with hT
    have hT0 : 0 ≤ T := Real.log_nonneg ((one_le_div hn1).mpr (by linarith))
    have eT : Real.exp (-T) = ‖w.1‖ / ρ := by
      rw [Real.exp_neg, hT, Real.exp_log (div_pos hρ0 hn1), inv_div]
    set u : ℝ → Model l m := fun t =>
      (s * Real.exp t, Real.exp (-t) • w.1, Real.exp t • w.2) with hu
    have hu0 : u 0 = P w := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change s * Real.exp 0 = s
        rw [Real.exp_zero, mul_one]
      · change Real.exp (-0) • w.1 = w.1
        rw [neg_zero, Real.exp_zero, one_smul]
      · change Real.exp 0 • w.2 = w.2
        rw [Real.exp_zero, one_smul]
    have hus : ∀ t ≤ (0 : ℝ), s * Real.exp t ≤ s := fun t ht =>
      mul_le_of_le_one_right hs0 (Real.exp_le_one_iff.mpr ht)
    have huO : ∀ t ∈ Icc (-T) 0, u t ∈ Op := by
      intro t ht
      have h1 : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr ht.2
      have h2 : Real.exp (-t) * ‖w.1‖ ≤ ρ := by
        have h3 : Real.exp (-t) ≤ Real.exp T := Real.exp_le_exp.mpr (by linarith [ht.1])
        rw [hT, Real.exp_log (div_pos hρ0 hn1)] at h3
        exact (le_div_iff₀ hn1).mp h3
      refine En.mem_Op _ ((hus t ht.2).trans_lt hsd) ?_ ?_
      · change ‖Real.exp (-t) • w.1‖ ≤ d
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact h2.trans hρd.le
      · change (s * Real.exp t) ^ 2 + ‖Real.exp t • w.2‖ ^ 2 ≤ d ^ 2
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
          show (s * Real.exp t) ^ 2 + (Real.exp t * ‖w.2‖) ^ 2 =
            Real.exp t ^ 2 * (s ^ 2 + ‖w.2‖ ^ 2) by ring]
        exact (mul_le_of_le_one_left (by positivity)
          (pow_le_one₀ (Real.exp_pos _).le h1)).trans hcpn
    have hcur : ∀ t ∈ Icc (-T) 0, HasMFDerivAt 𝓘(ℝ) I (fun t => gp (u t)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (ξ.toFun (gp (u t)))) := by
      intro t ht
      have hm' := huO t ht
      have hex : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
        have := (hasDerivAt_id t).neg.exp
        simpa using this
      have hud : HasDerivAt u
          (s * Real.exp t, -Real.exp (-t) • w.1, Real.exp t • w.2) t :=
        ((Real.hasDerivAt_exp t).const_mul s).prodMk
          ((hex.smul_const w.1).prodMk ((Real.hasDerivAt_exp t).smul_const w.2))
      have hgd := ((gpsm _ hm').mdifferentiableAt (by simp)).hasMFDerivAt
      refine (hgd.comp t hud.hasFDerivAt.hasMFDerivAt).congr_mfderiv ?_
      refine ContinuousLinearMap.ext_ring ?_
      change mfderiv 𝓘(ℝ, Model l m) I gp (u t)
        ((1 : ℝ) • ((s * Real.exp t, -Real.exp (-t) • w.1, Real.exp t • w.2) : Model l m)) =
        (1 : ℝ) • ξ.toFun (gp (u t))
      rw [one_smul, one_smul]
      have e3 : ((s * Real.exp t, -Real.exp (-t) • w.1, Real.exp t • w.2) : Model l m) =
          modelField v (u t) := by
        refine Prod.ext ?_ (Prod.ext ?_ rfl)
        · change s * Real.exp t = v (u t).1
          rw [hv0 _ (En.lt_of_mem_Op _ hm').le]
        · change -Real.exp (-t) • w.1 = -(Real.exp (-t) • w.1)
          rw [neg_smul]
      exact (congrArg (mfderiv 𝓘(ℝ, Model l m) I gp (u t)) e3).trans (gpη _ hm')
    obtain ⟨δ, δ0, δc, δl⟩ := hR
    have c1' : IsMIntegralCurveOn (fun t => δ (-t)) (fun y => -ξ.toFun y) (Icc 0 T) := by
      have h1 := δc.comp_mul (-1)
      have a1 : (δ ∘ fun t => t * -1) = fun t => δ (-t) := by
        funext t
        simp
      have a2 : ((-1 : ℝ) • ξ.toFun) = fun y => -ξ.toFun y :=
        funext fun y => neg_one_smul ℝ (ξ.toFun y)
      rw [a1, a2] at h1
      refine h1.mono fun t ht => ?_
      change t * -1 ≤ 0
      linarith [ht.1]
    have c2' : IsMIntegralCurveOn (fun t => gp (u (-t))) (fun y => -ξ.toFun y) (Icc 0 T) := by
      have h1 : IsMIntegralCurveOn (fun t => gp (u t)) ξ.toFun (Icc (-T) 0) := fun t ht =>
        (hcur t ht).hasMFDerivWithinAt
      have h2 := h1.comp_mul (-1)
      have a1 : ((fun t => gp (u t)) ∘ fun t => t * -1) = fun t => gp (u (-t)) := by
        funext t
        simp
      have a2 : ((-1 : ℝ) • ξ.toFun) = fun y => -ξ.toFun y :=
        funext fun y => neg_one_smul ℝ (ξ.toFun y)
      rw [a1, a2] at h2
      refine h2.mono fun t ht => ?_
      change t * -1 ∈ Icc (-T) 0
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have eqT := eqOn_Icc_of_isMIntegralCurveOn (Rearrange.isSmoothField_neg ξ.contMDiff) c1' c2'
      (by
        change δ (-0) = gp (u (-0))
        rw [neg_zero, δ0, hu0]) (right_mem_Icc.mpr hT0)
    change δ (-T) = gp (u (-T)) at eqT
    have low1 : f p ≤ f (δ (-T)) := by
      refine le_of_tendsto ((hfc.tendsto p).comp δl) ?_
      filter_upwards [eventually_le_atBot (-T)] with t ht
      exact monotoneOn_value_curve ξ (convex_Iic 0) δc (show t ≤ 0 by linarith)
        (show -T ≤ 0 by linarith) ht
    have low2 : f (gp (u (-T))) < f p := by
      have hm' := huO (-T) ⟨le_rfl, neg_nonpos.mpr hT0⟩
      have h1 : (u (-T)).1 ≤ d := (En.lt_of_mem_Op _ hm').le
      rw [hfgp _ hm']
      change f p + 2 * Iv (u (-T)).1 - ‖(u (-T)).2.1‖ ^ 2 + ‖(u (-T)).2.2‖ ^ 2 < f p
      rw [show Iv (u (-T)).1 = (u (-T)).1 ^ 2 / 2 from int0 _ h1]
      have h2 : (u (-T)).2.1 = Real.exp T • w.1 := by
        change Real.exp (- -T) • w.1 = _
        rw [neg_neg]
      have h3 : Real.exp T = ρ / ‖w.1‖ := by rw [hT, Real.exp_log (div_pos hρ0 hn1)]
      have h4 : ‖(u (-T)).2.1‖ = ρ := by
        rw [h2, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, h3,
          div_mul_cancel₀ _ hn1.ne']
      have h5 : ‖(u (-T)).2.2‖ = ‖w.1‖ / ρ * ‖w.2‖ := by
        change ‖Real.exp (-T) • w.2‖ = _
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, eT]
      have h6 : (u (-T)).1 = s * (‖w.1‖ / ρ) := by
        change s * Real.exp (-T) = _
        rw [eT]
      rw [h4, h5, h6]
      have h7 : (‖w.1‖ / ρ) ^ 2 ≤ 1 / 4 := by
        have h8 : ‖w.1‖ / ρ ≤ 1 / 2 := by
          rw [div_le_iff₀ hρ0]
          linarith
        have h9 := pow_le_pow_left₀ (div_nonneg hn1.le hρ0.le) h8 2
        linarith [show ((1 : ℝ) / 2) ^ 2 = 1 / 4 by norm_num]
      have h10 : s ^ 2 + ‖w.2‖ ^ 2 ≤ 2 * ρ ^ 2 := by
        rw [hsq]
        have h11 := pow_le_pow_left₀ hn1.le hn1ρ 2
        have h12 := sq_nonneg ρ
        linarith [show (ρ / 2) ^ 2 = ρ ^ 2 / 4 by ring]
      have h13 : (s * (‖w.1‖ / ρ)) ^ 2 + (‖w.1‖ / ρ * ‖w.2‖) ^ 2 < ρ ^ 2 := by
        have h14 : (s * (‖w.1‖ / ρ)) ^ 2 + (‖w.1‖ / ρ * ‖w.2‖) ^ 2 =
            (‖w.1‖ / ρ) ^ 2 * (s ^ 2 + ‖w.2‖ ^ 2) := by ring
        rw [h14]
        have h15 := mul_le_mul h7 h10 (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 4)
        have h16 := pow_pos hρ0 2
        linarith
      linarith
    rw [eqT] at low1
    exact absurd low2 (not_lt.mpr low1)
  exact noexitP

theorem snd_eq_zero_of_mem_leftHandSet :
    ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ < En.md.ρ / 2 →
      En.gq (En.md.Q w) ∈ ξ.leftHandSet q → w.2 = 0 := by
  set I := cobordismModel (k + 1) with hIdef
  have hfc : Continuous f := f.contMDiff.continuous
  have hpq : f p < f q := En.hpq
  have hfp0 : 0 < f p := En.hfp0
  have hfq1 : f q < 1 := En.hfq1
  have hm : l + m = k + 1 := En.dim
  set d := En.d
  have hd0 : 0 < d := En.d_pos
  set A := (f q - f p) / 2 with hA
  set v := En.v
  have hv1 : ∀ s, 1 - d ≤ s → v s = 1 - s := En.v_high
  set ρ := En.md.ρ
  have hρ : ρ = d / 2 := rfl
  have hρ0 : 0 < ρ := En.md.ρ_pos
  have hρd : ρ < d := En.md.ρ_lt
  have hρsq : 0 < ρ ^ 2 := pow_pos hρ0 2
  set gq : Model l m → c.total := En.gq
  set Oq : Set (Model l m) := En.Oq
  have hOqo : IsOpen Oq := En.chart_q.isOpen
  have hgqs : ContMDiffOn 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) ∞ gq Oq := En.chart_q.smooth
  set F : Model l m → ℝ := En.md.F with hF
  have hfgq : ∀ u ∈ Oq, f (gq u) = F u := En.chart_q.value
  have gqη : ∀ u ∈ Oq, mfderiv 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) gq u (modelField v u) = ξ.toFun (gq u) :=
    En.chart_q.field
  have int1 : ∀ s, 1 - d ≤ s → ∫ t in (0 : ℝ)..s, v t = A - (1 - s) ^ 2 / 2 := En.md.Iv_high
  set c₁ := En.md.c₁
  set c₂ := En.md.c₂
  have hc1a : c₁ < a := En.c₁_lt
  have hac2 : a < c₂ := En.lt_c₂
  set τ := En.md.τ
  have hτ0 : 0 < τ := En.md.τ_pos
  set e0 := En.md.e0
  have he00 : 0 < e0 := En.md.e0_pos
  set Iv : ℝ → ℝ := En.md.Iv
  set hm' : Model l m → ℝ := En.md.hm
  have c12 : c₁ + τ = c₂ := En.md.c₁_add_τ
  set Q : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.Q
  have small : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ < ρ / 2 →
      ‖w.1‖ ^ 2 ≤ ρ ^ 2 / 4 ∧ ‖w.2‖ ^ 2 ≤ ρ ^ 2 / 4 := En.md.sq_norm_le_of_norm_lt
  have Qfacts : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ < ρ / 2 →
      Q w ∈ Oq ∧ F (Q w) = c₂ ∧ ContDiffAt ℝ ∞ Q w := En.Q_facts
  set rw₀ := En.boxRadius
  have hrw₀ : 0 < rw₀ := En.boxRadius_pos
  have gqsm : ∀ u ∈ Oq, ContMDiffAt 𝓘(ℝ, Model l m) I ∞ gq u := fun u hu =>
    hgqs.contMDiffAt (hOqo.mem_nhds hu)
  have noexitQ : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ < ρ / 2 →
      gq (Q w) ∈ ξ.leftHandSet q → w.2 = 0 := by
    intro w hwρ hL
    by_contra hw2
    have hn2 : 0 < ‖w.2‖ := norm_pos_iff.mpr hw2
    have hn2ρ : ‖w.2‖ ≤ ρ / 2 := ((norm_snd_le w).trans_lt hwρ).le
    set s := Real.sqrt (ρ ^ 2 - ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) with hs
    have hsq : s ^ 2 = ρ ^ 2 - ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 := by
      refine Real.sq_sqrt ?_
      have h1 := (small w hwρ).1
      have h2 := sq_nonneg ‖w.2‖
      have h3 := sq_nonneg ρ
      linarith
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hsd : s < d := by
      have h1 : 1 - d < 1 - s := En.lt_of_mem_Oq _ (Qfacts w hwρ).1
      linarith
    set T := Real.log (ρ / ‖w.2‖) with hT
    have hT0 : 0 ≤ T := Real.log_nonneg ((one_le_div hn2).mpr (by linarith))
    have eT : Real.exp (-T) = ‖w.2‖ / ρ := by
      rw [Real.exp_neg, hT, Real.exp_log (div_pos hρ0 hn2), inv_div]
    set u : ℝ → Model l m := fun t =>
      (1 - s * Real.exp (-t), Real.exp (-t) • w.1, Real.exp t • w.2) with hu
    have hu0 : u 0 = Q w := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change 1 - s * Real.exp (-0) = 1 - s
        rw [neg_zero, Real.exp_zero, mul_one]
      · change Real.exp (-0) • w.1 = w.1
        rw [neg_zero, Real.exp_zero, one_smul]
      · change Real.exp 0 • w.2 = w.2
        rw [Real.exp_zero, one_smul]
    have hus : ∀ t, (0 : ℝ) ≤ t → s * Real.exp (-t) ≤ s := fun t ht =>
      mul_le_of_le_one_right hs0 (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
    have huO : ∀ t ∈ Icc 0 T, u t ∈ Oq := by
      intro t ht
      have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)
      have h2 : Real.exp t * ‖w.2‖ ≤ ρ := by
        have h3 : Real.exp t ≤ Real.exp T := Real.exp_le_exp.mpr ht.2
        rw [hT, Real.exp_log (div_pos hρ0 hn2)] at h3
        exact (le_div_iff₀ hn2).mp h3
      refine En.mem_Oq _ (show 1 - d < 1 - s * Real.exp (-t) by linarith [hus t ht.1]) ?_ ?_
      · change (1 - s * Real.exp (-t) - 1) ^ 2 + ‖Real.exp (-t) • w.1‖ ^ 2 ≤ d ^ 2
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
          show (1 - s * Real.exp (-t) - 1) ^ 2 + (Real.exp (-t) * ‖w.1‖) ^ 2 =
            Real.exp (-t) ^ 2 * (s ^ 2 + ‖w.1‖ ^ 2) by ring]
        refine (mul_le_of_le_one_left (by positivity)
          (pow_le_one₀ (Real.exp_pos _).le h1)).trans ?_
        have h5 := pow_le_pow_left₀ hn2.le hn2ρ 2
        have h7 : d ^ 2 = 4 * ρ ^ 2 := by rw [hρ]; ring
        have h8 := sq_nonneg ρ
        linarith [show (ρ / 2) ^ 2 = ρ ^ 2 / 4 by ring]
      · change ‖Real.exp t • w.2‖ ≤ d
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact h2.trans hρd.le
    have hcur : ∀ t ∈ Icc 0 T, HasMFDerivAt 𝓘(ℝ) I (fun t => gq (u t)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (ξ.toFun (gq (u t)))) := by
      intro t ht
      have hm' := huO t ht
      have hex : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
        have := (hasDerivAt_id t).neg.exp
        simpa using this
      have hud : HasDerivAt u
          (-(s * -Real.exp (-t)), -Real.exp (-t) • w.1, Real.exp t • w.2) t :=
        ((hex.const_mul s).const_sub 1).prodMk
          ((hex.smul_const w.1).prodMk ((Real.hasDerivAt_exp t).smul_const w.2))
      have hgd := ((gqsm _ hm').mdifferentiableAt (by simp)).hasMFDerivAt
      refine (hgd.comp t hud.hasFDerivAt.hasMFDerivAt).congr_mfderiv ?_
      refine ContinuousLinearMap.ext_ring ?_
      change mfderiv 𝓘(ℝ, Model l m) I gq (u t)
        ((1 : ℝ) • ((-(s * -Real.exp (-t)), -Real.exp (-t) • w.1, Real.exp t • w.2) :
          Model l m)) = (1 : ℝ) • ξ.toFun (gq (u t))
      rw [one_smul, one_smul]
      have e3 : ((-(s * -Real.exp (-t)), -Real.exp (-t) • w.1, Real.exp t • w.2) : Model l m) =
          modelField v (u t) := by
        refine Prod.ext ?_ (Prod.ext ?_ rfl)
        · change -(s * -Real.exp (-t)) = v (u t).1
          rw [hv1 _ (En.lt_of_mem_Oq _ hm').le]
          change _ = 1 - (1 - s * Real.exp (-t))
          ring
        · change -Real.exp (-t) • w.1 = -(Real.exp (-t) • w.1)
          rw [neg_smul]
      exact (congrArg (mfderiv 𝓘(ℝ, Model l m) I gq (u t)) e3).trans (gqη _ hm')
    obtain ⟨δ, δ0, δc, δl⟩ := hL
    have c1' : IsMIntegralCurveOn δ ξ.toFun (Icc 0 T) := δc.mono fun t ht => ht.1
    have c2' : IsMIntegralCurveOn (fun t => gq (u t)) ξ.toFun (Icc 0 T) := fun t ht =>
      (hcur t ht).hasMFDerivWithinAt
    have eqT := eqOn_Icc_of_isMIntegralCurveOn ξ.contMDiff c1' c2'
      (by
        change δ 0 = gq (u 0)
        rw [δ0, hu0]) (right_mem_Icc.mpr hT0)
    change δ T = gq (u T) at eqT
    have up1 : f (δ T) ≤ f q := by
      refine ge_of_tendsto ((hfc.tendsto q).comp δl) ?_
      filter_upwards [eventually_ge_atTop T] with t ht
      exact monotoneOn_value_curve ξ (convex_Ici 0) δc (show 0 ≤ T from hT0)
        (show 0 ≤ t from hT0.trans ht) ht
    have up2 : f q < f (gq (u T)) := by
      have hm' := huO T ⟨hT0, le_rfl⟩
      have h1 : 1 - d ≤ (u T).1 := (En.lt_of_mem_Oq _ hm').le
      rw [hfgq _ hm']
      change f q < f p + 2 * Iv (u T).1 - ‖(u T).2.1‖ ^ 2 + ‖(u T).2.2‖ ^ 2
      rw [show Iv (u T).1 = A - (1 - (u T).1) ^ 2 / 2 from int1 _ h1]
      have h2 : 1 - (u T).1 = s * (‖w.2‖ / ρ) := by
        change 1 - (1 - s * Real.exp (-T)) = _
        rw [eT, sub_sub_cancel]
      have h3 : Real.exp T = ρ / ‖w.2‖ := by rw [hT, Real.exp_log (div_pos hρ0 hn2)]
      have h4 : ‖(u T).2.2‖ = ρ := by
        change ‖Real.exp T • w.2‖ = ρ
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, h3,
          div_mul_cancel₀ _ hn2.ne']
      have h5 : ‖(u T).2.1‖ = ‖w.2‖ / ρ * ‖w.1‖ := by
        change ‖Real.exp (-T) • w.1‖ = _
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, eT]
      rw [h2, h4, h5]
      have h7 : (‖w.2‖ / ρ) ^ 2 ≤ 1 / 4 := by
        have h8 : ‖w.2‖ / ρ ≤ 1 / 2 := by
          rw [div_le_iff₀ hρ0]
          linarith
        have h9 := pow_le_pow_left₀ (div_nonneg hn2.le hρ0.le) h8 2
        linarith [show ((1 : ℝ) / 2) ^ 2 = 1 / 4 by norm_num]
      have h10 : s ^ 2 + ‖w.1‖ ^ 2 ≤ 2 * ρ ^ 2 := by
        rw [hsq]
        have h11 := pow_le_pow_left₀ hn2.le hn2ρ 2
        have h12 := sq_nonneg ρ
        linarith [show (ρ / 2) ^ 2 = ρ ^ 2 / 4 by ring]
      have h13 : (s * (‖w.2‖ / ρ)) ^ 2 + (‖w.2‖ / ρ * ‖w.1‖) ^ 2 < ρ ^ 2 := by
        have h14 : (s * (‖w.2‖ / ρ)) ^ 2 + (‖w.2‖ / ρ * ‖w.1‖) ^ 2 =
            (‖w.2‖ / ρ) ^ 2 * (s ^ 2 + ‖w.1‖ ^ 2) := by ring
        rw [h14]
        have h15 := mul_le_mul h7 h10 (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 4)
        have h16 := pow_pos hρ0 2
        linarith
      rw [hA]
      linarith
    rw [eqT] at up1
    exact absurd up2 (not_lt.mpr up1)
  exact noexitQ

end Ends

end Novikov.SmoothCobordism.Cancel
