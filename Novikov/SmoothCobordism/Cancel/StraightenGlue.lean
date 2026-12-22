module

public import Novikov.SmoothCobordism.Cancel.StraightenBend
public import Novikov.SmoothCobordism.Cancel.StraightenAxis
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

theorem straightening_of_bend (Al : EuclideanSpace ℝ (Fin l) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin l))
    (Bm : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    {U : Set c.total} (hU : IsOpen U) (htraj : ξ.trajectory p q ⊆ U) (D : En.Bend Al Bm U) :
    ∃ ξ₁ : f.GradientLikeField, (∀ n, ξ₁.criticalOfIndex n = ξ.criticalOfIndex n) ∧
      (∀ x ∉ U, (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from ξ₁.toFun x) =
        ξ.toFun x) ∧ ∃ l' m' : ℕ, Nonempty (Straightening ξ₁ p q l' m' U) := by
  set I := cobordismModel (k + 1) with hIdef
  obtain ⟨hpc, hip⟩ := En.hp
  obtain ⟨hqc, hiq⟩ := En.hq
  have hfc : Continuous f := f.contMDiff.continuous
  set b₁ := En.b₁
  have hqa : a < f q ∧ f q < b₁ := En.hqa
  have hpq : f p < f q := En.hpq
  have hfp0 : 0 < f p := En.hfp0
  have hfq1 : f q < 1 := En.hfq1
  have nocrit : ∀ y, f p < f y → f y < f q → y ∉ f.criticalPoints := En.nocrit
  have hm : l + m = k + 1 := En.dim
  set x := En.x
  set x0 := L.incl x with hx0def
  have hx : L.incl ⁻¹' ξ.rightHandSet p ∩ L.incl ⁻¹' ξ.leftHandSet q = {x} := En.hx
  have hxS : x ∈ L.incl ⁻¹' ξ.rightHandSet p ∩ L.incl ⁻¹' ξ.leftHandSet q := by
    rw [hx]
    rfl
  have hx0R : x0 ∈ ξ.rightHandSet p := hxS.1
  have hx0L : x0 ∈ ξ.leftHandSet q := hxS.2
  have hfx0 : f x0 = a := En.value_x
  have hx0c : x0 ∉ f.criticalPoints := En.x_not_mem_criticalPoints
  set d := En.d
  have hd0 : 0 < d := En.d_pos
  have hd4 : d < 1 / 4 := En.d_lt
  set v := En.v
  have hvs : ContDiff ℝ ∞ v := En.v_smooth
  set ρ := En.md.ρ
  have hρ0 : 0 < ρ := En.md.ρ_pos
  have hρd : ρ < d := En.md.ρ_lt
  have hρ2 : ρ ^ 2 ≤ d ^ 2 := En.md.ρ_sq_le
  have hρsq : 0 < ρ ^ 2 := pow_pos hρ0 2
  have vneg : ∀ s, s < 0 ∨ 1 < s → v s < 0 := En.md.v_neg
  set gp : Model l m → c.total := En.gp
  set gq : Model l m → c.total := En.gq
  set Op : Set (Model l m) := En.Op
  set Oq : Set (Model l m) := En.Oq
  have hOpo : IsOpen Op := En.chart_p.isOpen
  have hgps : ContMDiffOn 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) ∞ gp Op := En.chart_p.smooth
  have hgpi : InjOn gp Op := En.chart_p.injOn
  have hgpinv : ∀ u ∈ Op, (show Model l m →L[ℝ] (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
      mfderiv 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) gp u).IsInvertible := En.chart_p.invertible
  set F : Model l m → ℝ := En.md.F with hF
  have hfgp : ∀ u ∈ Op, f (gp u) = F u := En.chart_p.value
  have hfgq : ∀ u ∈ Oq, f (gq u) = F u := En.chart_q.value
  have gpη : ∀ u ∈ Op, mfderiv 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) gp u (modelField v u) = ξ.toFun (gp u) :=
    En.chart_p.field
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
  set κ : ℝ → ℝ := En.md.κ
  have κ1 : ∀ t ∈ Icc (c₁ - e0) (c₂ + e0), κ t = 1 := En.md.κ_eq_one
  have κsupp : ∀ t, κ t ≠ 0 → f p < t ∧ t < f q := En.md.mem_Ioo_of_κ_ne_zero
  have rate_pos' : ∀ y, κ (f y) ≠ 0 → 0 < Rearrange.rate ξ y := En.rate_pos_of_κ_ne_zero
  set h : c.total → ℝ := En.levelRate with hh
  have hsm : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ h := En.contMDiff_levelRate
  have hmul : ∀ y, h y * Rearrange.rate ξ y = κ (f y) := En.levelRate_mul_rate
  set Y : Π y : c.total, TangentSpace (cobordismModel (k + 1)) y := Rearrange.scaled ξ h
  set Θ : ℝ → c.total → c.total := En.levelFlow
  have Θs : ContMDiff (𝓘(ℝ).prod (cobordismModel (k + 1))) (cobordismModel (k + 1)) ∞ (uncurry Θ) :=
    En.contMDiff_levelFlow
  have Θ0 : ∀ y, Θ 0 y = y := En.levelFlow_zero
  have Θg : ∀ s t y, Θ s (Θ t y) = Θ (s + t) y := En.levelFlow_levelFlow
  have Θi : ∀ y, IsMIntegralCurve (fun t => Θ t y) Y := En.isMIntegralCurve_levelFlow
  have Θinv : ∀ t y, Θ (-t) (Θ t y) = y := En.levelFlow_neg_levelFlow
  have Θd : ∀ y t, HasDerivAt (fun t => f (Θ t y)) (κ (f (Θ t y))) t := En.hasDerivAt_value_levelFlow
  have level_ode : ∀ (φ : ℝ → ℝ) (s0 lo hi : ℝ), lo ≤ 0 → 0 ≤ hi → c₁ - e0 ≤ s0 + lo →
      s0 + hi ≤ c₂ + e0 → (∀ t ∈ Icc lo hi, HasDerivAt φ (κ (φ t)) t) → φ 0 = s0 →
      ∀ t ∈ Icc lo hi, φ t = s0 + t := En.md.eq_add_of_hasDerivAt_κ
  have Θlevel : ∀ y t, f y ∈ Icc (c₁ - e0) (c₂ + e0) → f y + t ∈ Icc (c₁ - e0) (c₂ + e0) →
      f (Θ t y) = f y + t := En.value_levelFlow
  set Φ := Rearrange.flow ξ
  have band : ∀ y, f y ∈ Icc c₁ c₂ → f y ∈ Ioo (0 : ℝ) 1 ∧ f y ∈ Icc (c₁ - e0) (c₂ + e0) ∧
      κ (f y) = 1 := En.band
  have band_pos : ∀ y, f y ∈ Icc c₁ c₂ → 0 < h y := En.levelRate_pos
  have Θorbit : ∀ y t, f y ∈ Icc c₁ c₂ → f y + t ∈ Icc c₁ c₂ → ∃ s, Θ t y = Φ s y :=
    En.exists_levelFlow_eq_flow
  have flowR : ∀ y t, f y ∈ Ioo (0 : ℝ) 1 → y ∈ ξ.rightHandSet p → Φ t y ∈ ξ.rightHandSet p :=
    fun y t hy hr => mem_rightHandSet_flow ξ En.hpc hy hr t
  have flowL : ∀ y t, f y ∈ Ioo (0 : ℝ) 1 → y ∈ ξ.leftHandSet q → Φ t y ∈ ξ.leftHandSet q :=
    fun y t hy hl => mem_leftHandSet_flow ξ En.hqc hy hl t
  have uniqueness : ∀ y ∈ ξ.rightHandSet p, y ∈ ξ.leftHandSet q → ∃ s, y = Φ s x0 :=
    En.exists_eq_flow_x
  have hx0band : f x0 ∈ Icc c₁ c₂ := En.value_x_mem
  set Dm : Model l m → ℝ := En.md.Dm
  set Iv : ℝ → ℝ := En.md.Iv
  have Fs : ContDiff ℝ ∞ F := En.md.contDiff_F
  have F0 : ∀ s, F (s, 0) = f p + 2 * Iv s := En.md.F_axis
  have F00 : F (0, 0) = f p := En.md.F_zero_zero
  have F10 : F (1, 0) = f q := En.md.F_one_zero
  have Dpos : ∀ u, F u ∈ Ioo (f p) (f q) → 0 < Dm u := En.md.Dm_pos
  set χm : ContDiffBump (0 : Model l m) := cancelBump l m
  have χ1 : ∀ u : Model l m, ‖u‖ ≤ 10 → χm u = 1 := fun u hu =>
    χm.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hu)
  set cf : Model l m → ℝ := En.md.cf
  have cfs : ContDiff ℝ ∞ cf := En.md.contDiff_cf
  set Yh : Model l m → Model l m := En.md.Yh
  set Θm : Model l m → ℝ → Model l m := En.md.flow
  have Θms : ContDiff ℝ ∞ (uncurry Θm) := En.md.contDiff_flow
  have Θm0 : ∀ u, Θm u 0 = u := En.md.flow_zero
  have Θmd : ∀ u t, HasDerivAt (Θm u) (Yh (Θm u t)) t := En.md.hasDerivAt_flow
  have Θmc : Continuous (uncurry Θm) := En.md.continuous_flow
  have Θmg : ∀ u s t, Θm (Θm u s) t = Θm u (s + t) := En.md.flow_flow
  have yz : ∀ u t, (Θm u t).2.1 = Real.exp (-∫ s in (0 : ℝ)..t, cf (Θm u s)) • u.2.1 ∧
      (Θm u t).2.2 = Real.exp (∫ s in (0 : ℝ)..t, cf (Θm u s)) • u.2.2 := En.md.flow_snd
  have hρI : ρ ∈ Ioo (0 : ℝ) 1 := En.md.ρ_mem_Ioo
  have h1ρI : 1 - ρ ∈ Ioo (0 : ℝ) 1 := En.md.one_sub_ρ_mem_Ioo
  have Fρ : F (ρ, 0) = c₁ := En.md.F_start
  have F1ρ : F (1 - ρ, 0) = c₂ := En.md.F_end
  have c1band : c₁ ∈ Icc (c₁ - e0) (c₂ + e0) := En.md.c₁_mem_band
  have c12 : c₁ + τ = c₂ := En.md.c₁_add_τ
  have axis_τ : Θm (ρ, 0) τ = (1 - ρ, 0) := En.md.flow_start_τ
  set P : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.P
  set Q : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.Q
  have Pc : Continuous P := En.md.continuous_P
  have P0 : P 0 = (ρ, 0) := En.md.P_zero
  have Q0' : Q 0 = (1 - ρ, 0) := En.md.Q_zero
  have Pfacts : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ < ρ / 2 →
      P w ∈ Op ∧ F (P w) = c₁ ∧ ContDiffAt ℝ ∞ P w ∧ (P w).1 ^ 2 + ‖w.2‖ ^ 2 ≤ d ^ 2 := En.P_facts
  have Qfacts : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ < ρ / 2 →
      Q w ∈ Oq ∧ F (Q w) = c₂ ∧ ContDiffAt ℝ ∞ Q w := En.Q_facts
  have push : ∀ (g : Model l m → c.total) (O : Set (Model l m)), IsOpen O →
      ContMDiffOn 𝓘(ℝ, Model l m) I ∞ g O → (∀ u ∈ O, f (g u) = F u) →
      (∀ u ∈ O, mfderiv 𝓘(ℝ, Model l m) I g u (modelField v u) = ξ.toFun (g u)) →
      ∀ v0 ∈ O, ‖v0‖ < 10 → ∃ e1 > (0 : ℝ), ∀ᶠ z in 𝓝 v0, ∀ t ∈ Icc (-e1) e1,
        Θ t (g z) = g (Θm z t) := En.push
  set E : ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → c.total := En.box with hE
  have hn0 : ‖(0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))‖ < ρ / 2 := by
    rw [norm_zero]
    linarith
  have hy0O : (ρ, 0) ∈ Op := P0 ▸ (Pfacts 0 hn0).1
  have hz1O : (1 - ρ, 0) ∈ Oq := Q0' ▸ (Qfacts 0 hn0).1
  have fy0 : f (gp (ρ, 0)) = c₁ := (hfgp _ hy0O).trans Fρ
  have fz1 : f (gq (1 - ρ, 0)) = c₂ := (hfgq _ hz1O).trans F1ρ
  have y0Θ : gp (ρ, 0) = Θ (c₁ - a) x0 := En.gp_eq_levelFlow
  have z1Θ : gq (1 - ρ, 0) = Θ (c₂ - a) x0 := En.gq_eq_levelFlow
  have Eτ0 : E (τ, 0) = gq (1 - ρ, 0) := En.box_τ
  set rw₀ := En.boxRadius
  have hrw₀ : 0 < rw₀ := En.boxRadius_pos
  have hbox : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) rw₀, ‖w‖ < ρ / 2 ∧
      (∀ t ∈ Icc (-(τ + e0)) (τ + e0), ‖Θm (P w) t‖ < 10) ∧ (Θm (P w) τ).1 < 1 ∧
      1 - d < (Θm (P w) τ).1 ∧ ‖(Θm (P w) τ).2‖ < ρ / 2 := En.boxRadius_spec
  have model_t : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) rw₀,
      ∀ t ∈ Icc (-e0) (τ + e0), F (Θm (P w) t) = c₁ + t := En.model_t
  have model_end : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) rw₀,
      Θm (P w) τ = Q ((Θm (P w) τ).2) := En.model_end
  have nhds0 : ∀ r : ℝ, 0 < r → ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)), w ∈ ball (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) r := fun _ hr =>
    Metric.ball_mem_nhds _ hr
  set hh₀ : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) := En.hh
  set kk₀ : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) := En.kk
  have bwd : ∀ᶠ w in 𝓝 (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))), Θ (-τ) (gq (Q w)) = gp (P (kk₀ w)) ∧ P (kk₀ w) ∈ Op := En.kk_bwd
  have hk : ∀ᶠ w in 𝓝 (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))), hh₀ (kk₀ w) = w := En.hh_kk
  have gpR' : ∀ v0 : Model l m, v0.2.1 = 0 → v0.1 < d → v0.1 ^ 2 + ‖v0.2.2‖ ^ 2 ≤ d ^ 2 →
      gp v0 ∈ ξ.rightHandSet p := En.gp_mem_rightHandSet
  have gqL : ∀ (σ : ℝ) (y : EuclideanSpace ℝ (Fin l)), 0 ≤ σ → σ < d →
      σ ^ 2 + ‖y‖ ^ 2 ≤ d ^ 2 → gq (1 - σ, y, 0) ∈ ξ.leftHandSet q := En.gq_mem_leftHandSet
  set Tm : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ] (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := turn Al Bm
  have Tv : ∀ w, Tm w = (Al w.1, Bm w.2) := fun _ => rfl
  have Tn : ∀ w, ‖Tm w‖ = ‖w‖ := fun w => by
    rw [Tv, Prod.norm_def, Prod.norm_def, Al.norm_map, Bm.norm_map]
  set S : Model l m ≃L[ℝ] Model l m := turnModel Al Bm
  have Sv : ∀ u : Model l m, S u = (u.1, Tm u.2) := fun _ => rfl
  set gr : Model l m → c.total := En.gr Al Bm
  set Or' : Set (Model l m) := En.Or' Al Bm
  have hOro : IsOpen Or' := En.isOpen_Or Al Bm
  have hgrs : ContMDiffOn 𝓘(ℝ, Model l m) I ∞ gr Or' := En.contMDiffOn_gr Al Bm
  have hgri : InjOn gr Or' := En.injOn_gr Al Bm
  have hfgr : ∀ u ∈ Or', f (gr u) = F u := En.value_gr Al Bm
  have hgrinv : ∀ u ∈ Or', (show Model l m →L[ℝ] (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
      mfderiv 𝓘(ℝ, Model l m) I gr u).IsInvertible := En.isInvertible_gr Al Bm
  have grη : ∀ u ∈ Or', mfderiv 𝓘(ℝ, Model l m) I gr u (modelField v u) = ξ.toFun (gr u) := En.field_gr Al Bm
  set hh₁ : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := En.hh₁ Al Bm
  set kk₁ : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := En.kk₁ Al Bm
  have grQ : ∀ w, gr (Q (Tm.symm w)) = gq (Q w) := En.gr_Q Al Bm
  have kk10 : kk₁ 0 = 0 := En.kk₁_zero Al Bm
  set h' : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := En.h'
  set k' : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := En.k'
  have h'c : Continuous h' := En.continuous_h'
  have h'0 : h' 0 = 0 := En.h'_zero
  set jm : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := En.jm Al Bm
  set B0 : Set (ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) := En.B0
  have cpn : ∀ s : ℝ, 0 ≤ s → s ≤ ρ →
      ((s, 0) : Model l m).1 ^ 2 + ‖((s, 0) : Model l m).2.2‖ ^ 2 ≤ d ^ 2 := by
    intro s h0 h1
    change s ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin m))‖ ^ 2 ≤ d ^ 2
    rw [norm_zero, zero_pow two_ne_zero, add_zero]
    exact pow_le_pow_left₀ h0 (h1.trans hρd.le) 2
  have axOp : ∀ s : ℝ, 0 ≤ s → s ≤ ρ → ((s, 0) : Model l m) ∈ Op := En.chart_axis_p
  have axOq : ∀ s : ℝ, 1 - ρ ≤ s → s ≤ 1 → ((s, 0) : Model l m) ∈ Oq := En.chart_axis_q
  have axis : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t, (Θm (s, 0) t).2 = 0 ∧ (Θm (s, 0) t).1 ∈ Ioo (0 : ℝ) 1 :=
    En.md.flow_axis
  have axis_level : ∀ s ∈ Ioo (0 : ℝ) 1, F (s, 0) ∈ Icc (c₁ - e0) (c₂ + e0) → ∀ t,
      F (s, 0) + t ∈ Icc (c₁ - e0) (c₂ + e0) → F (Θm (s, 0) t) = F (s, 0) + t := En.md.F_flow_axis
  have F_inj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, F (s, 0) = F (s', 0) → s = s' :=
    En.md.F_axis_injective
  have Ivmono : StrictMonoOn Iv (Icc 0 1) := En.md.strictMonoOn_Iv
  have Fp : ∀ s : ℝ, s ≤ d → F (s, 0) = f p + s ^ 2 := En.F_axis_low
  have Fq : ∀ s : ℝ, 1 - d ≤ s → F (s, 0) = f q - (1 - s) ^ 2 := En.F_axis_high
  set R := D.R
  have hR : 0 < R := D.R_pos
  set ρs := D.ρs
  have hρs0 : 0 < ρs := D.ρs_pos
  have hρsr : ρs < rw₀ := D.ρs_lt
  set Jm : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := D.J
  set Im : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := D.I
  set ξ₁ : f.GradientLikeField := D.ξ₁
  set Θ₁ : ℝ → c.total → c.total := D.Θ₁
  have good : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ ≤ ρs →
      ‖w‖ < rw₀ ∧ ‖w‖ < ρ / 2 ∧ Θ τ (gp (P w)) = gr (Q (hh₁ w)) ∧ kk₁ (hh₁ w) = w ∧
      ‖k' (hh₁ w)‖ < R ∧ h' (k' (hh₁ w)) = hh₁ w ∧ ‖hh₁ w‖ < ρ / 2 ∧
      ∀ t ∈ Icc (0 : ℝ) τ, E (t, w) ∈ U := D.good
  have J0 : Jm 0 = 0 := D.J_zero
  have I0 : Im 0 = 0 := D.I_zero
  have hIJ : ∀ w, Im (Jm w) = w := D.I_J
  have Jj : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)), Jm w = jm w := D.J_eventually
  have hNoInt : ∀ x : EuclideanSpace ℝ (Fin l), ‖x‖ < R → (Im (jm (x, 0))).1 = 0 → x = 0 :=
    D.no_intersection
  have rate1 : ∀ x, Rearrange.rate ξ₁ x = Rearrange.rate ξ x := D.rate_eq
  set K : Set (ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) :=
    Icc (τ / 4) (3 * τ / 4) ×ˢ closedBall 0 ρs with hKd
  have ξoff : ∀ x ∉ E '' K, ξ₁.toFun x = ξ.toFun x := D.off
  obtain ⟨Es, Elev, Einj, Einv⟩ := En.boxemb Θ Θs Θ0 Θg Θd
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKB : K ⊆ B0 := prod_mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (closedBall_subset_ball hρsr)
  have EKf : ∀ x ∈ E '' K, c₁ + τ / 4 ≤ f x ∧ f x ≤ c₂ - τ / 4 := by
    rintro _ ⟨z, hz, rfl⟩
    have h := Elev z (hKB hz)
    change f (E z) = c₁ + z.1 at h
    rw [h]
    exact ⟨by linarith [hz.1.1], by linarith [hz.1.2, c12]⟩
  have EKU : E '' K ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact (good z.2 (mem_closedBall_zero_iff.mp hz.2)).2.2.2.2.2.2.2 z.1
      ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
  have EKc : IsClosed (E '' K) :=
    (hK.image_of_continuousOn (Es.continuousOn.mono hKB)).isClosed
  have EKcrit : ∀ x ∈ f.criticalPoints, x ∉ E '' K := by
    intro x hx h
    have := EKf x h
    exact nocrit x (lt_of_lt_of_le (by linarith [show f p < c₁ by rw [hc₁]; linarith]) this.1)
      (lt_of_le_of_lt this.2 (by linarith [show c₂ < f q by rw [hc₂]; linarith])) hx
  set Y₁ : Π y : c.total, TangentSpace (cobordismModel (k + 1)) y := Rearrange.scaled ξ₁ h
  have hY₁s : Rearrange.IsSmoothField Y₁ := Rearrange.isSmoothField_scaled ξ₁ hsm
  have Θ₁0 : ∀ y, Θ₁ 0 y = y := D.Θ₁_zero
  have Θ₁g : ∀ s t y, Θ₁ s (Θ₁ t y) = Θ₁ (s + t) y := D.Θ₁_add
  have Θ₁s : ContMDiff (𝓘(ℝ).prod (cobordismModel (k + 1))) (cobordismModel (k + 1)) ∞ (uncurry Θ₁) :=
    D.Θ₁_smooth
  have Θ₁i : ∀ y, IsMIntegralCurve (fun t => Θ₁ t y) Y₁ := D.Θ₁_curve
  have Θ₁d : ∀ y t, HasDerivAt (fun t => f (Θ₁ t y)) (κ (f (Θ₁ t y))) t := by
    intro y t
    refine (hasDerivAt_comp_curve f.contMDiff (Θ₁i y) t).congr_deriv ?_
    change (show ℝ from mfderiv I 𝓘(ℝ) f (Θ₁ t y) (h (Θ₁ t y) • ξ₁.toFun (Θ₁ t y))) = _
    rw [map_smul]
    exact (congrArg (h (Θ₁ t y) * ·) (rate1 _)).trans (hmul _)
  obtain ⟨H₁s, H₁lev, H₁inj, H₁inv⟩ := En.boxemb Θ₁ Θ₁s Θ₁0 Θ₁g Θ₁d
  have level_h : ∀ y, f y ∈ Icc (c₁ - e0) (c₂ + e0) →
      0 < h y ∧ h y * Rearrange.rate ξ y = 1 := by
    intro y hy
    have hk : κ (f y) = 1 := κ1 _ hy
    have hr : 0 < Rearrange.rate ξ y := rate_pos' y (by rw [hk]; exact one_ne_zero)
    refine ⟨?_, by rw [hmul, hk]⟩
    change 0 < κ (f y) / Rearrange.rate ξ y
    rw [hk]
    exact div_pos one_pos hr
  have Θ₁p : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ ≤ ρs → ∀ t ∈ Ioo (-e0) (τ + e0), t ≤ τ / 4 →
      Θ₁ t (gp (P w)) = E (t, w) := D.Θ₁_low
  have Θ₁q : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ ≤ ρs → ∀ t ∈ Ioo (-e0) (τ + e0), 3 * τ / 4 ≤ t →
      Θ₁ t (gp (P w)) = E (t, Jm w) := D.Θ₁_high
  have S0 : ∀ s : ℝ, S (s, 0) = (s, 0) := fun s => by
    rw [Sv]
    exact Prod.ext rfl (map_zero Tm)
  have hz1Or : (1 - ρ, 0) ∈ Or' := by
    change S (1 - ρ, 0) ∈ Oq
    rw [S0]
    exact hz1O
  have axisnorm' : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ‖((s, 0) : Model l m)‖ < 10 := by
    intro s h0 h1
    rw [Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_of_nonneg h0]
    exact max_lt (by linarith) (by norm_num)
  obtain ⟨e1, he1, hp1⟩ := push gp Op hOpo hgps hfgp gpη (ρ, 0) hy0O
    (axisnorm' ρ hρ0.le hρI.2.le)
  obtain ⟨e2, he2, hp2⟩ := push gr Or' hOro hgrs hfgr grη (1 - ρ, 0) hz1Or
    (axisnorm' (1 - ρ) h1ρI.1.le h1ρI.2.le)
  have nOp : ∀ᶠ x in 𝓝 ((0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)), (0 : ℝ)),
      Θm (P x.1) x.2 ∈ Op := by
    have hc : Continuous fun x : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) × ℝ =>
        Θm (P x.1) x.2 := Θmc.comp ((Pc.comp continuous_fst).prodMk continuous_snd)
    refine hc.continuousAt.preimage_mem_nhds (hOpo.mem_nhds ?_)
    change Θm (P 0) 0 ∈ Op
    rw [Θm0, P0]
    exact hy0O
  have nOr : ∀ᶠ x in 𝓝 ((0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)), τ),
      Θm (P x.1) x.2 ∈ Or' := by
    have hc : Continuous fun x : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) × ℝ =>
        Θm (P x.1) x.2 := Θmc.comp ((Pc.comp continuous_fst).prodMk continuous_snd)
    refine hc.continuousAt.preimage_mem_nhds (hOro.mem_nhds ?_)
    change Θm (P 0) τ ∈ Or'
    rw [P0, axis_τ]
    exact hz1Or
  obtain ⟨δ1, hδ1, nOp'⟩ := Metric.eventually_nhds_iff.mp nOp
  obtain ⟨δ2, hδ2, nOr'⟩ := Metric.eventually_nhds_iff.mp nOr
  have endq : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)),
      Θ τ (gp (P (Jm w))) = gr (Θm (P w) τ) := by
    have h'0t : Tendsto (fun w => Tm (h' w)) (𝓝 0) (𝓝 0) := by
      have hh := (Tm.continuous.comp h'c).tendsto 0
      rwa [comp_apply, h'0, map_zero] at hh
    filter_upwards [Jj, h'0t.eventually bwd, nhds0 _ hrw₀] with w a1 a2 a3
    have e3 : Θ τ (gp (P (Jm w))) = gq (Q (Tm (h' w))) := by
      rw [a1]
      change Θ τ (gp (P (kk₀ (Tm (h' w))))) = _
      rw [← a2.1, Θg, add_neg_cancel, Θ0]
    rw [e3, ← grQ, Tm.symm_apply_apply]
    exact congrArg gr (model_end w a3).symm
  have nr : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)),
      (∀ t ∈ Icc (-e1) e1, Θ t (gp (P w)) = gp (Θm (P w) t)) ∧
      (∀ s ∈ Icc (-e2) e2, Θ s (gr (Θm (P w) τ)) = gr (Θm (Θm (P w) τ) s)) ∧
      Θ τ (gp (P (Jm w))) = gr (Θm (P w) τ) := by
    have h1 : Tendsto P (𝓝 0) (𝓝 (ρ, 0)) := P0 ▸ Pc.tendsto 0
    have h2 : Tendsto (fun w => Θm (P w) τ) (𝓝 0) (𝓝 (1 - ρ, 0)) := by
      have h3 := (Θmc.comp (Pc.prodMk continuous_const)).tendsto
        (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))
        (f := fun w => Θm (P w) τ)
      rwa [show Θm (P 0) τ = (1 - ρ, 0) by rw [P0, axis_τ]] at h3
    filter_upwards [h1.eventually hp1, h2.eventually hp2, endq] with w a1 a2 a3
    exact ⟨a1, a2, a3⟩
  obtain ⟨r0, hr0, nr'⟩ := Metric.eventually_nhds_iff.mp nr
  obtain ⟨e, he, he1', he2', heδ1, heδ2, he0', heτ'⟩ : ∃ e > (0 : ℝ), e ≤ e1 ∧ e ≤ e2 ∧
      e < δ1 ∧ e < δ2 ∧ e < e0 ∧ e ≤ τ / 8 := by
    refine ⟨min (min e1 e2) (min (min (δ1 / 2) (δ2 / 2)) (min (e0 / 2) (τ / 8))), ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min (lt_min he1 he2) (lt_min (lt_min (half_pos hδ1) (half_pos hδ2))
        (lt_min (half_pos he00) (by positivity)))
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
        (half_lt_self hδ1)
    · exact lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
        (half_lt_self hδ2)
    · exact lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        (half_lt_self he00)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨r, hr, hr0', hrδ1, hrδ2, hrρs⟩ : ∃ r > (0 : ℝ), r ≤ r0 ∧ r ≤ δ1 ∧ r ≤ δ2 ∧
      r ≤ ρs := by
    refine ⟨min (min r0 δ1) (min δ2 ρs), lt_min (lt_min hr0 hδ1) (lt_min hδ2 hρs0), ?_, ?_, ?_, ?_⟩
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  set G : Model l m → Model l m := fun z => Θm (P z.2) z.1 with hGd'
  set Gi : Model l m → Model l m := fun u => (F u - c₁, (Θm u (c₁ - F u)).2) with hGi'
  have BB : ∀ z ∈ Ioo (-e) (τ + e) ×ˢ ball (0 : EuclideanSpace ℝ (Fin l) ×
      EuclideanSpace ℝ (Fin m)) r, z.1 ∈ Ioo (-e0) (τ + e0) ∧ ‖z.2‖ < r ∧ ‖z.2‖ ≤ ρs ∧
      z.2 ∈ ball (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) rw₀ ∧
      z ∈ B0 := by
    intro z hz
    have h1 : z.1 ∈ Ioo (-e0) (τ + e0) := ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
    have h2 : ‖z.2‖ < r := mem_ball_zero_iff.mp hz.2
    have h3 : ‖z.2‖ ≤ ρs := h2.le.trans hrρs
    have h4 : z.2 ∈ ball (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) rw₀ :=
      mem_ball_zero_iff.mpr (h3.trans_lt hρsr)
    exact ⟨h1, h2, h3, h4, h1, h4⟩
  have Gis : ContDiff ℝ ∞ Gi :=
    (Fs.sub contDiff_const).prodMk
      (contDiff_snd.comp (Θms.comp (contDiff_id.prodMk (contDiff_const.sub Fs))))
  have Gs : ContDiffOn ℝ ∞ G (Ioo (-e) (τ + e) ×ˢ ball (0 : EuclideanSpace ℝ (Fin l) ×
      EuclideanSpace ℝ (Fin m)) r) := by
    intro z hz
    refine ContDiffAt.contDiffWithinAt ?_
    have hn : ‖z.2‖ < ρ / 2 := (hbox z.2 (BB z hz).2.2.2.1).1
    have h1 : ContDiffAt ℝ ∞ (fun z : Model l m => P z.2) z :=
      ContDiffAt.comp (f := Prod.snd) z (Pfacts z.2 hn).2.2.1 contDiffAt_snd
    exact Θms.contDiffAt.comp z (h1.prodMk contDiffAt_fst)
  have FG : ∀ z ∈ Ioo (-e) (τ + e) ×ˢ ball (0 : EuclideanSpace ℝ (Fin l) ×
      EuclideanSpace ℝ (Fin m)) r, F (G z) = c₁ + z.1 := fun z hz =>
    model_t z.2 (BB z hz).2.2.2.1 z.1 (Ioo_subset_Icc_self (BB z hz).1)
  have GiG : ∀ z ∈ Ioo (-e) (τ + e) ×ˢ ball (0 : EuclideanSpace ℝ (Fin l) ×
      EuclideanSpace ℝ (Fin m)) r, Gi (G z) = z := by
    intro z hz
    have h1 := FG z hz
    refine Prod.ext ?_ ?_
    · change F (G z) - c₁ = z.1
      rw [h1, add_sub_cancel_left]
    · change (Θm (G z) (c₁ - F (G z))).2 = z.2
      rw [h1, show c₁ - (c₁ + z.1) = -z.1 by ring]
      change (Θm (Θm (P z.2) z.1) (-z.1)).2 = z.2
      rw [Θmg, add_neg_cancel, Θm0]
      rfl
  have cfG : ∀ z ∈ Ioo (-e) (τ + e) ×ˢ ball (0 : EuclideanSpace ℝ (Fin l) ×
      EuclideanSpace ℝ (Fin m)) r, 0 < cf (G z) := by
    intro z hz
    have h1 := FG z hz
    have h2 : ‖G z‖ ≤ 10 := by
      refine ((hbox z.2 (BB z hz).2.2.2.1).2.1 z.1 ?_).le
      exact ⟨by linarith [(BB z hz).1.1, hτ0], by linarith [(BB z hz).1.2]⟩
    have h3 : F (G z) ∈ Icc (c₁ - e0) (c₂ + e0) := by
      rw [h1]
      exact ⟨by linarith [(BB z hz).1.1], by linarith [(BB z hz).1.2, c12]⟩
    have h4 : κ (F (G z)) = 1 := κ1 _ h3
    have h5 := κsupp (F (G z)) (by rw [h4]; exact one_ne_zero)
    have h6 := Dpos (G z) h5
    change 0 < χm (G z) * (κ (F (G z)) / Dm (G z))
    rw [χ1 _ h2, h4, one_mul]
    exact div_pos one_pos h6
  have Gd : ∀ z ∈ Ioo (-e) (τ + e) ×ˢ ball (0 : EuclideanSpace ℝ (Fin l) ×
      EuclideanSpace ℝ (Fin m)) r,
      HasDerivAt (fun t => G (t, z.2)) (cf (G z) • modelField v (G z)) z.1 := fun z _ =>
    Θmd (P z.2) z.1
  set H : Model l m → c.total := fun z => Θ₁ z.1 (gp (P z.2)) with hHd'
  have Hsub : Ioo (-e) (τ + e) ×ˢ ball (0 : EuclideanSpace ℝ (Fin l) ×
      EuclideanSpace ℝ (Fin m)) r ⊆ B0 := fun z hz => (BB z hz).2.2.2.2
  have pG : ∀ z ∈ Ioo (-e) (τ + e) ×ˢ ball (0 : EuclideanSpace ℝ (Fin l) ×
      EuclideanSpace ℝ (Fin m)) r, z.1 < e → G z ∈ Op ∧ H z = gp (G z) := by
    intro z hz hlt
    have habs : |z.1| < e := abs_lt.mpr ⟨hz.1.1, hlt⟩
    have hw := (BB z hz).2.1
    refine ⟨?_, ?_⟩
    · refine nOp' (y := (z.2, z.1)) ?_
      rw [Prod.dist_eq]
      refine max_lt ?_ ?_
      · rw [dist_zero_right]
        exact hw.trans_le hrδ1
      · rw [Real.dist_eq, sub_zero]
        exact habs.trans heδ1
    · have h1 : z.1 ≤ τ / 4 := by linarith
      have h2 := (nr' (y := z.2) (by rw [dist_zero_right]; exact hw.trans_le hr0')).1 z.1
        ⟨by linarith [(abs_lt.mp habs).1], by linarith⟩
      change Θ₁ z.1 (gp (P z.2)) = gp (Θm (P z.2) z.1)
      rw [Θ₁p z.2 (BB z hz).2.2.1 z.1 (BB z hz).1 h1]
      exact h2
  have rG : ∀ z ∈ Ioo (-e) (τ + e) ×ˢ ball (0 : EuclideanSpace ℝ (Fin l) ×
      EuclideanSpace ℝ (Fin m)) r, τ - e < z.1 → G z ∈ Or' ∧ H z = gr (G z) := by
    intro z hz hlt
    have habs : |z.1 - τ| < e := abs_lt.mpr ⟨by linarith, by linarith [hz.1.2]⟩
    have hw := (BB z hz).2.1
    refine ⟨?_, ?_⟩
    · refine nOr' (y := (z.2, z.1)) ?_
      rw [Prod.dist_eq]
      refine max_lt ?_ ?_
      · rw [dist_zero_right]
        exact hw.trans_le hrδ2
      · rw [Real.dist_eq]
        exact habs.trans heδ2
    · have h1 : 3 * τ / 4 ≤ z.1 := by linarith
      have h2 := nr' (y := z.2) (by rw [dist_zero_right]; exact hw.trans_le hr0')
      have h3 := h2.2.1 (z.1 - τ) ⟨by linarith [(abs_lt.mp habs).1],
        by linarith [(abs_lt.mp habs).2]⟩
      change Θ₁ z.1 (gp (P z.2)) = gr (Θm (P z.2) z.1)
      rw [Θ₁q z.2 (BB z hz).2.2.1 z.1 (BB z hz).1 h1]
      change Θ z.1 (gp (P (Jm z.2))) = _
      have h4 : Θ z.1 (gp (P (Jm z.2))) =
          Θ (z.1 - τ) (Θ τ (gp (P (Jm z.2)))) := by
        rw [Θg, sub_add_cancel]
      rw [h4, h2.2.2, h3, Θmg, add_sub_cancel]
  have axOr : ∀ s : ℝ, 1 - ρ ≤ s → s ≤ 1 → ((s, 0) : Model l m) ∈ Or' := by
    intro s h0 h1
    change S (s, 0) ∈ Oq
    rw [S0]
    exact axOq s h0 h1
  have Fmono : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, s ≤ s' → F (s, 0) ≤ F (s', 0) := by
    intro s hs s' hs' hle
    rw [F0, F0]
    have := Ivmono.monotoneOn hs hs' hle
    linarith
  have Fsc : Continuous fun s : ℝ => F (s, 0) :=
    Fs.continuous.comp (continuous_id.prodMk continuous_const)
  have Gaxis : ∀ t ∈ Icc (0 : ℝ) τ, ∀ s ∈ Icc (0 : ℝ) 1, F (s, 0) = c₁ + t →
      G (t, 0) = (s, 0) := by
    intro t ht s hs hF
    have h1 := axis ρ hρI t
    have h2 := axis_level ρ hρI (Fρ ▸ c1band) t (by
      rw [Fρ]
      exact ⟨by linarith [ht.1], by linarith [ht.2, c12]⟩)
    rw [Fρ] at h2
    have e3 : Θm (ρ, 0) t = ((Θm (ρ, 0) t).1, 0) := Prod.ext rfl h1.1
    change Θm (P 0) t = (s, 0)
    rw [P0, e3]
    rw [e3] at h2
    exact Prod.ext (F_inj _ (Ioo_subset_Icc_self h1.2) s hs (h2.trans hF.symm)) rfl
  have mid : ∀ t ∈ Icc (0 : ℝ) τ, ∃ s ∈ Icc ρ (1 - ρ), F (s, 0) = c₁ + t := by
    intro t ht
    have hle : ρ ≤ 1 - ρ := by linarith
    have := intermediate_value_Icc hle Fsc.continuousOn
    refine this ⟨?_, ?_⟩
    · rw [Fρ]
      linarith [ht.1]
    · rw [F1ρ]
      linarith [ht.2, c12]
  have segc : ∀ s ∈ Icc (0 : ℝ) 1, (((s, 0) : Model l m) ∈ Op ∧ F (s, 0) ≤ c₁) ∨
      (((s, 0) : Model l m) ∈ Or' ∧ c₁ + τ ≤ F (s, 0)) ∨ ∃ t ∈ Icc 0 τ, G (t, 0) = (s, 0) := by
    intro s hs
    rcases le_or_gt s ρ with h1 | h1
    · refine Or.inl ⟨axOp s hs.1 h1, ?_⟩
      rw [Fp s (h1.trans hρd.le), hc₁]
      linarith [pow_le_pow_left₀ hs.1 h1 2]
    rcases le_or_gt (1 - ρ) s with h2 | h2
    · refine Or.inr (Or.inl ⟨axOr s h2 hs.2, ?_⟩)
      rw [c12, Fq s (by linarith), hc₂]
      linarith [pow_le_pow_left₀ (show 0 ≤ 1 - s by linarith [hs.2])
        (show 1 - s ≤ ρ by linarith) 2]
    · have a1 := Fmono ρ (Ioo_subset_Icc_self hρI) s hs h1.le
      have a2 := Fmono s hs (1 - ρ) (Ioo_subset_Icc_self h1ρI) h2.le
      rw [Fρ] at a1
      rw [F1ρ] at a2
      have ht : F (s, 0) - c₁ ∈ Icc 0 τ := ⟨by linarith, by linarith [c12]⟩
      exact Or.inr (Or.inr ⟨_, ht, Gaxis _ ht s hs (by ring)⟩)
  have Gseg : ∀ t ∈ Icc (0 : ℝ) τ, G (t, 0) ∈ segment l m := by
    intro t ht
    obtain ⟨s, hs, hF⟩ := mid t ht
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact ⟨s, hs', (Gaxis t ht s hs' hF).symm⟩
  set Φ₁ := Rearrange.flow ξ₁ with hΦ₁
  set y0 := gp (ρ, 0) with hy0def
  set z1 := gq (1 - ρ, 0) with hz1def
  have fy0' : f y0 = c₁ := fy0
  have fz1' : f z1 = c₂ := fz1
  have low : ∀ x, f x ≤ c₁ → ξ₁.toFun x = ξ.toFun x := fun x hx =>
    ξoff x fun h' => by linarith [(EKf x h').1]
  have high : ∀ x, c₂ ≤ f x → ξ₁.toFun x = ξ.toFun x := fun x hx =>
    ξoff x fun h' => by linarith [(EKf x h').2]
  set N : Set c.total := {x | f x ∈ Ioo (0 : ℝ) 1 ∧ x ∈ ξ₁.rightHandSet p ∧
    x ∈ ξ₁.leftHandSet q} with hN
  have Ninv : ∀ x ∈ N, ∀ t, Φ₁ t x ∈ N := fun x hx t =>
    ⟨Rearrange.value_flow_mem_Ioo ξ₁ hx.1 t, mem_rightHandSet_flow ξ₁ hpc hx.1 hx.2.1 t,
      mem_leftHandSet_flow ξ₁ hqc hx.1 hx.2.2 t⟩
  have Θ₁orbit : ∀ t ∈ Icc (0 : ℝ) τ, ∃ σ, Θ₁ t y0 = Φ₁ σ y0 := by
    intro t ht
    have hs : ∀ s ∈ uIcc 0 t, f (Θ₁ s y0) = c₁ + s := by
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      have h1 := H₁lev (s, 0) ⟨⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩,
        mem_ball_self hrw₀⟩
      change f (Θ₁ s (gp (P 0))) = c₁ + s at h1
      rwa [P0] at h1
    have := exists_flow_eq_of_curve ξ₁ (α := fun s => Θ₁ s y0) (g := h) hsm.continuous (t := t)
      ((Θ₁i y0).isMIntegralCurveOn _) (fun s hs' => by
        have h1 := hs s hs'
        rw [uIcc_of_le ht.1] at hs'
        have h2 : f (Θ₁ s y0) ∈ Icc c₁ c₂ := by
          rw [h1]
          exact ⟨by linarith [hs'.1], by linarith [hs'.2, ht.2, c12]⟩
        exact ⟨band_pos _ h2, (band _ h2).1⟩)
    simpa only [Θ₁0] using this
  have Θ₁τ : Θ₁ τ y0 = z1 := by
    have h1 := Θ₁q 0 (by rw [norm_zero]; exact hρs0.le) τ ⟨by linarith, by linarith⟩
      (by linarith)
    rw [P0] at h1
    rw [h1, J0]
    exact Eτ0
  have y0N : y0 ∈ N := by
    have y01' : f y0 ∈ Ioo (0 : ℝ) 1 :=
      (band y0 (by rw [fy0']; exact ⟨le_rfl, (hc1a.trans hac2).le⟩)).1
    have z11' : f z1 ∈ Ioo (0 : ℝ) 1 :=
      (band z1 (by rw [fz1']; exact ⟨(hc1a.trans hac2).le, le_rfl⟩)).1
    have hR : y0 ∈ ξ₁.rightHandSet p :=
      mem_rightHandSet_of_eq (ζ := ξ) (gpR' (ρ, 0) rfl hρd (cpn ρ hρ0.le le_rfl))
        fun x hx => low x (hx.trans fy0'.le)
    have hL : z1 ∈ ξ₁.leftHandSet q := by
      have h1 : z1 ∈ ξ.leftHandSet q := gqL ρ 0 hρ0.le hρd (by
        rw [norm_zero, zero_pow two_ne_zero, add_zero]
        exact hρ2)
      exact mem_leftHandSet_of_eq (ζ := ξ) h1 fun x hx => high x (fz1'.symm.le.trans hx)
    refine ⟨y01', hR, ?_⟩
    obtain ⟨σ, hσ⟩ := Θ₁orbit τ ⟨hτ0.le, le_rfl⟩
    rw [Θ₁τ] at hσ
    have h2 := mem_leftHandSet_flow ξ₁ hqc z11' hL (-σ)
    change Φ₁ (-σ) z1 ∈ _ at h2
    rwa [hσ, show Φ₁ (-σ) (Φ₁ σ y0) = y0 from Rearrange.flow_neg_flow ξ₁ σ y0] at h2
  have y0nc : y0 ∉ f.criticalPoints :=
    nocrit y0 (by rw [fy0', hc₁]; linarith) (by rw [fy0']; linarith [hc1a, hac2, hqa.1])
  have Φ₁mono : StrictMono fun t => f (Φ₁ t y0) := Rearrange.strictMono_value_flow ξ₁ y0N.1 y0nc
  have y01 : f y0 ∈ Ioo (0 : ℝ) 1 :=
    (band y0 (by rw [fy0']; exact ⟨le_rfl, (hc1a.trans hac2).le⟩)).1
  have z11 : f z1 ∈ Ioo (0 : ℝ) 1 :=
    (band z1 (by rw [fz1']; exact ⟨(hc1a.trans hac2).le, le_rfl⟩)).1
  have axisP : ∀ ζ : f.GradientLikeField, (∀ x, f x ≤ c₁ → ζ.toFun x = ξ.toFun x) →
      ∀ s : ℝ, 0 < s → s ≤ ρ → ∃ σ, gp (s, 0) = Rearrange.flow ζ σ y0 := En.exists_flow_axis_p
  have axisQ : ∀ ζ : f.GradientLikeField, (∀ x, c₂ ≤ f x → ζ.toFun x = ξ.toFun x) →
      ∀ s : ℝ, 1 - ρ ≤ s → s < 1 → ∃ σ, gr (s, 0) = Rearrange.flow ζ σ z1 := by
    intro ζ hζ s h1 h2
    have e : gr (s, 0) = gq (s, 0) := by
      change gq (S (s, 0)) = _
      rw [S0]
    rw [e]
    exact En.exists_flow_axis_q ζ hζ s h1 h2
  have noexitP : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ ≤ ρs →
      gp (P w) ∈ ξ.rightHandSet p → w.1 = 0 := fun w hw =>
    En.fst_eq_zero_of_mem_rightHandSet w (good w hw).2.1
  have noexitQ : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ < ρ / 2 →
      gq (Q w) ∈ ξ.leftHandSet q → w.2 = 0 := En.snd_eq_zero_of_mem_leftHandSet
  have k'v : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), w.2 = 0 →
      (k' w).2 = 0 := by
    intro w hw
    have h1 := (yz (Q w) (-τ)).2
    change (Θm (Q w) (-τ)).2.2 = 0
    rw [h1]
    change _ • w.2 = 0
    rw [hw, smul_zero]
  have meet : ∀ x, f x = c₁ → x ∈ ξ₁.rightHandSet p → Θ₁ τ x ∈ ξ₁.leftHandSet q → x = y0 := by
    intro x hfx hxR hxL
    have hxR' : x ∈ ξ.rightHandSet p :=
      mem_rightHandSet_of_eq (ζ := ξ₁) (ζ' := ξ) hxR fun y hy => (low y (hy.trans hfx.le)).symm
    have hxband : f x ∈ Icc (c₁ - e0) (c₂ + e0) := hfx ▸ c1band
    have hΘτ : f (Θ₁ τ x) = c₂ := by
      have h1 := level_ode (fun t => f (Θ₁ t x)) c₁ 0 τ le_rfl hτ0.le (by linarith)
        (by linarith [c12]) (fun s _ => Θ₁d x s) (by rw [Θ₁0, hfx]) τ ⟨hτ0.le, le_rfl⟩
      rw [h1, c12]
    have hxL' : Θ₁ τ x ∈ ξ.leftHandSet q :=
      mem_leftHandSet_of_eq (ζ := ξ₁) (ζ' := ξ) hxL fun y hy => (high y (hΘτ.symm.le.trans hy)).symm
    by_cases hw : ∃ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m),
        ‖w‖ ≤ ρs ∧ gp (P w) = x
    swap
    · have hΘlev : ∀ s ∈ Icc 0 τ, f (Θ s x) = c₁ + s := by
        intro s hs
        rw [Θlevel x s hxband (by
          rw [hfx]
          exact ⟨by linarith [hs.1], by linarith [hs.2, c12]⟩), hfx]
      have hoff : ∀ s ∈ Icc 0 τ, Θ s x ∉ E '' K := by
        rintro s hs ⟨z, hz, hzx⟩
        have h1 := Elev z (hKB hz)
        change f (E z) = c₁ + z.1 at h1
        rw [hzx, hΘlev s hs] at h1
        have h2 : s = z.1 := add_left_cancel h1
        refine hw ⟨z.2, mem_closedBall_zero_iff.mp hz.2, ?_⟩
        have h3 : Θ z.1 (gp (P z.2)) = Θ z.1 x := by
          have h5 : Θ z.1 (gp (P z.2)) = Θ s x := hzx
          rwa [h2] at h5
        have h4 := congrArg (Θ (-z.1)) h3
        rwa [Θg, Θg, neg_add_cancel, Θ0, Θ0] at h4
      have c1' : IsMIntegralCurveOn (fun s => Θ₁ s x) Y₁ (Icc 0 τ) := fun s _ =>
        (Θ₁i x s).hasMFDerivWithinAt
      have c2' : IsMIntegralCurveOn (fun s => Θ s x) Y₁ (Icc 0 τ) := by
        intro s hs
        have h1 := (Θi x s).hasMFDerivWithinAt (s := Icc 0 τ)
        have h2 : Y (Θ s x) = Y₁ (Θ s x) := by
          change h (Θ s x) • ξ.toFun (Θ s x) = h (Θ s x) • ξ₁.toFun (Θ s x)
          rw [show ξ₁.toFun (Θ s x) = ξ.toFun (Θ s x) from ξoff _ (hoff s hs)]
        exact h1.congr_mfderiv (by rw [h2])
      have heq := eqOn_Icc_of_isMIntegralCurveOn hY₁s c1' c2' (by rw [Θ₁0, Θ0])
        (right_mem_Icc.mpr hτ0.le)
      change Θ₁ τ x = Θ τ x at heq
      rw [heq] at hxL' hΘτ
      have hxL'' : x ∈ ξ.leftHandSet q := by
        have hb : f (Θ τ x) ∈ Icc c₁ c₂ := by
          rw [hΘτ]
          exact ⟨(hc1a.trans hac2).le, le_rfl⟩
        obtain ⟨σ, hσ⟩ := Θorbit (Θ τ x) (-τ) hb (by
          rw [hΘτ, show c₂ + -τ = c₁ by rw [← c12]; ring]
          exact ⟨le_rfl, (hc1a.trans hac2).le⟩)
        rw [Θinv] at hσ
        rw [hσ]
        exact flowL _ _ (band _ hb).1 hxL'
      obtain ⟨σ, hσ⟩ := uniqueness x hxR' hxL''
      obtain ⟨σ', hσ'⟩ := Θorbit x0 (c₁ - a) hx0band (by
        rw [hfx0, show a + (c₁ - a) = c₁ by ring]
        exact ⟨le_rfl, (hc1a.trans hac2).le⟩)
      have hy0σ : y0 = Φ σ' x0 := y0Θ.trans hσ'
      have hx01 : f x0 ∈ Ioo (0 : ℝ) 1 := (band x0 hx0band).1
      have hmono := Rearrange.strictMono_value_flow ξ hx01 hx0c
      have : σ = σ' := hmono.injective (by
        change f (Φ σ x0) = f (Φ σ' x0)
        rw [← hσ, ← hy0σ, hfx, fy0'])
      rw [hσ, this, hy0σ]
    · obtain ⟨w, hwn, hwx⟩ := hw
      have hw1 : w.1 = 0 := noexitP w hwn (hwx.symm ▸ hxR')
      set w' := Jm w with hw'
      have hw'n : ‖w'‖ ≤ ρs := D.norm_J w hwn
      have h1 := Θ₁q w hwn τ ⟨by linarith, by linarith⟩ (by linarith)
      rw [hwx] at h1
      obtain ⟨-, -, g3, g4, g5, g6, g7, -⟩ := good w' hw'n
      have h2 : Θ₁ τ x = gr (Q (hh₁ w')) := h1.trans g3
      set vv := hh₁ w' with hvv
      have h3 : gq (Q (Tm vv)) ∈ ξ.leftHandSet q := by
        have h4 : gr (Q vv) = gq (Q (Tm vv)) := by
          have := grQ (Tm vv)
          rwa [Tm.symm_apply_apply] at this
        rw [← h4, ← h2]
        exact hxL'
      have h5 : (Tm vv).2 = 0 := noexitQ _ (by rwa [Tn]) h3
      have h6 : vv.2 = 0 := by
        have h7 : Bm vv.2 = 0 := h5
        exact Bm.injective (h7.trans (map_zero Bm).symm)
      set x1 := (k' vv).1 with hx1
      have h8 : ((x1, 0) : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) = k' vv :=
        Prod.ext rfl (k'v vv h6).symm
      have h9 : jm (x1, 0) = w' := by
        change kk₁ (h' (x1, 0)) = w'
        rw [h8, g6, g4]
      have h10 : (Im (jm (x1, 0))).1 = 0 := by
        rw [h9, hw', hIJ]
        exact hw1
      have h11 : x1 = 0 := hNoInt x1 ((norm_fst_le (k' vv)).trans_lt g5) h10
      have h12 : vv = 0 := by
        rw [← g6, ← h8, h11]
        exact h'0
      have h13 : w' = 0 := by
        rw [← g4, h12]
        exact kk10
      have h14 : w = 0 := by
        rw [← hIJ w, ← hw', h13]
        exact I0
      rw [← hwx, h14]
      change gp (P 0) = gp (ρ, 0)
      rw [P0]
  have htrj : ξ₁.trajectory p q =
      gp '' {u | u ∈ segment l m ∧ u ∈ Op ∧ F u ≤ c₁} ∪
      (fun t : ℝ => H (t, 0)) '' Icc 0 τ ∪
      gr '' {u | u ∈ segment l m ∧ u ∈ Or' ∧ c₁ + τ ≤ F u} := by
    have Haxis : ∀ t : ℝ, H (t, 0) = Θ₁ t y0 := fun t => by
      change Θ₁ t (gp (P 0)) = _
      rw [P0]
    have gp00 : gp 0 = p := En.gp_zero
    have gr10 : gr (1, 0) = q := by
      change gq (S (1, 0)) = q
      rw [S0]
      exact En.gq_one
    have zero_seg : ((0, 0) : Model l m) ∈ segment l m := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have one_seg : ((1, 0) : Model l m) ∈ segment l m := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have c1p : f p ≤ c₁ := by rw [hc₁]; linarith
    have cq2 : c₂ ≤ f q := by rw [hc₂]; linarith
    have F00' : F 0 = f p := F00
    apply Subset.antisymm
    · intro y hy
      rcases hy with rfl | rfl | ⟨hyR, hyL⟩
      · refine Or.inl (Or.inl ⟨(0, 0), ⟨zero_seg, ?_, ?_⟩, gp00⟩)
        · exact axOp 0 le_rfl hρ0.le
        · rw [F00]
          exact c1p
      · refine Or.inr ⟨(1, 0), ⟨one_seg, axOr 1 (by linarith) le_rfl, ?_⟩, gr10⟩
        rw [c12, F10]
        exact cq2
      have hyp : f p ≤ f y := le_value_of_mem_rightHandSet ξ₁ hyR
      have hyq : f y ≤ f q := value_le_of_mem_leftHandSet ξ₁ hyL
      have hy01 : f y ∈ Ioo (0 : ℝ) 1 := ⟨hfp0.trans_le hyp, hyq.trans_lt hfq1⟩
      have hyN : y ∈ N := ⟨hy01, hyR, hyL⟩
      have t1 := (Rearrange.mem_rightHandSet_iff ξ₁ hy01 hpc).mp hyR
      have t2 := (Rearrange.mem_leftHandSet_iff ξ₁ hy01 hqc).mp hyL
      have hcont : Continuous fun t => f (Φ₁ t y) :=
        hfc.comp (Rearrange.continuous_flow_time ξ₁ y)
      have l1 : ∀ᶠ t in atBot, f (Φ₁ t y) < c₁ :=
        ((hfc.tendsto p).comp t1).eventually (Iio_mem_nhds (by rw [hc₁]; linarith))
      have l2 : ∀ᶠ t in atTop, c₁ < f (Φ₁ t y) :=
        ((hfc.tendsto q).comp t2).eventually (Ioi_mem_nhds (by linarith [hc1a, hqa.1]))
      obtain ⟨s1, hs1⟩ := l1.exists
      obtain ⟨s2, hs2⟩ := l2.exists
      obtain ⟨t, ht⟩ : ∃ t, f (Φ₁ t y) = c₁ :=
        mem_range_of_exists_le_of_exists_ge hcont ⟨s1, hs1.le⟩ ⟨s2, hs2.le⟩
      set x := Φ₁ t y with hx
      have hxN : x ∈ N := Ninv y hyN t
      have hxτ : Θ₁ τ x ∈ ξ₁.leftHandSet q := by
        have hs : ∀ s ∈ uIcc 0 τ, f (Θ₁ s x) ∈ Icc c₁ c₂ := by
          intro s hs
          rw [uIcc_of_le hτ0.le] at hs
          have h1 := level_ode (fun t => f (Θ₁ t x)) c₁ 0 τ le_rfl hτ0.le (by linarith)
            (by linarith [c12]) (fun s _ => Θ₁d x s) (by rw [Θ₁0, ht]) s hs
          rw [h1]
          exact ⟨by linarith [hs.1], by linarith [hs.2, c12]⟩
        obtain ⟨σ, hσ⟩ := exists_flow_eq_of_curve ξ₁ (α := fun s => Θ₁ s x) (g := h)
          hsm.continuous (t := τ) ((Θ₁i x).isMIntegralCurveOn _)
          (fun s hs' => ⟨band_pos _ (hs s hs'), (band _ (hs s hs')).1⟩)
        simp only [Θ₁0] at hσ
        rw [hσ]
        exact (Ninv x hxN σ).2.2
      have hxy0 : x = y0 := meet x ht hxN.2.1 hxτ
      have hy : y = Φ₁ (-t) y0 := by
        rw [← hxy0, hx]
        exact (Rearrange.flow_neg_flow ξ₁ t y).symm
      have hync : y ∉ f.criticalPoints := by
        intro hc'
        have h1 : Φ₁ t y = y := Rearrange.flow_criticalPoint ξ₁ hc' t
        have h2 : y = y0 := h1.symm.trans hxy0
        exact y0nc (h2 ▸ hc')
      have hmono := Rearrange.strictMono_value_flow ξ₁ hy01 hync
      have hlt1 : f p < f y := by
        refine lt_of_le_of_lt ?_ (show f (Φ₁ (-1) y) < f y by
          have h1 := hmono (show (-1 : ℝ) < 0 by norm_num)
          change f (Φ₁ (-1) y) < f (Φ₁ 0 y) at h1
          rwa [show Φ₁ 0 y = y from Rearrange.flow_zero ξ₁ y] at h1)
        exact le_value_of_mem_rightHandSet ξ₁ (Ninv y hyN (-1)).2.1
      have hlt2 : f y < f q := by
        refine lt_of_lt_of_le (show f y < f (Φ₁ 1 y) by
          have h1 := hmono (show (0 : ℝ) < 1 by norm_num)
          change f (Φ₁ 0 y) < f (Φ₁ 1 y) at h1
          rwa [show Φ₁ 0 y = y from Rearrange.flow_zero ξ₁ y] at h1) ?_
        exact value_le_of_mem_leftHandSet ξ₁ (Ninv y hyN 1).2.2
      have same : ∀ z, (∃ σ, z = Φ₁ σ y0) → f z = f y → y = z := by
        rintro z ⟨σ, rfl⟩ hz
        have : σ = -t := Φ₁mono.injective (by
          rw [← hy]
          exact hz)
        rw [this]
        exact hy
      rcases le_or_gt (f y) c₁ with h1 | h1
      · set s := Real.sqrt (f y - f p) with hs
        have hs0 : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hlt1)
        have hsq : s ^ 2 = f y - f p := Real.sq_sqrt (sub_pos.mpr hlt1).le
        have hsρ : s ≤ ρ := by
          refine (sq_le_sq₀ hs0.le hρ0.le).mp ?_
          rw [hsq]
          rw [hc₁] at h1
          linarith
        have hOs := axOp s hs0.le hsρ
        have hFs : F (s, 0) = f y := by
          rw [Fp s (hsρ.trans hρd.le), hsq]
          ring
        refine Or.inl (Or.inl ⟨(s, 0), ⟨⟨s, ⟨hs0.le, by linarith⟩, rfl⟩, hOs, hFs ▸ h1⟩, ?_⟩)
        exact (same _ (axisP ξ₁ low s hs0 hsρ) ((hfgp _ hOs).trans hFs)).symm
      rcases le_or_gt (f y) c₂ with h2 | h2
      · have ht' : f y - c₁ ∈ Icc 0 τ := ⟨by linarith, by linarith [c12]⟩
        refine Or.inl (Or.inr ⟨f y - c₁, ht', ?_⟩)
        change H (f y - c₁, 0) = y
        rw [Haxis]
        refine (same _ (Θ₁orbit _ ht') ?_).symm
        have h3 := H₁lev (f y - c₁, 0) ⟨⟨by linarith [ht'.1], by linarith [ht'.2]⟩,
          mem_ball_self hrw₀⟩
        change f (Θ₁ (f y - c₁) (gp (P 0))) = c₁ + (f y - c₁) at h3
        rw [P0] at h3
        rw [h3]
        ring
      · set s := 1 - Real.sqrt (f q - f y) with hs
        have hr0' : 0 < Real.sqrt (f q - f y) := Real.sqrt_pos.mpr (sub_pos.mpr hlt2)
        have hsq : (1 - s) ^ 2 = f q - f y := by
          rw [hs, sub_sub_cancel, Real.sq_sqrt (sub_pos.mpr hlt2).le]
        have hs1 : s < 1 := by rw [hs]; linarith
        have hsρ : 1 - ρ ≤ s := by
          have h3 : 1 - s ≤ ρ := by
            refine (sq_le_sq₀ (by linarith) hρ0.le).mp ?_
            rw [hsq]
            rw [hc₂] at h2
            linarith
          linarith
        have hOs := axOr s hsρ hs1.le
        have hFs : F (s, 0) = f y := by
          rw [Fq s (by linarith), hsq]
          ring
        refine Or.inr ⟨(s, 0), ⟨⟨s, ⟨by linarith, hs1.le⟩, rfl⟩, hOs,
          by rw [c12, hFs]; exact h2.le⟩, ?_⟩
        obtain ⟨σ, hσ⟩ := axisQ ξ₁ high s hsρ hs1
        obtain ⟨σ', hσ'⟩ := Θ₁orbit τ ⟨hτ0.le, le_rfl⟩
        rw [Θ₁τ] at hσ'
        have h4 : gr (s, 0) = Φ₁ (σ + σ') y0 := by
          rw [hσ, hσ']
          exact Rearrange.flow_flow ξ₁ σ σ' y0
        exact (same _ ⟨_, h4⟩ ((hfgr _ hOs).trans hFs)).symm
    · have inN : ∀ z, (∃ σ, z = Φ₁ σ y0) → z ∈ ξ₁.trajectory p q := by
        rintro z ⟨σ, rfl⟩
        exact Or.inr (Or.inr ⟨(Ninv y0 y0N σ).2.1, (Ninv y0 y0N σ).2.2⟩)
      rintro y ((⟨u, ⟨⟨s, hs, rfl⟩, huO, huF⟩, rfl⟩ | ⟨t, ht, rfl⟩) |
        ⟨u, ⟨⟨s, hs, rfl⟩, huO, huF⟩, rfl⟩)
      · rcases hs.1.eq_or_lt with h0 | h0
        · refine Or.inl ?_
          change gp (s, 0) = p
          rw [← h0]
          exact gp00
        have hsd : s < d := En.lt_of_mem_Op _ huO
        have huF' : F (s, 0) ≤ c₁ := huF
        have hsρ : s ≤ ρ := by
          rw [Fp s hsd.le, hc₁] at huF'
          exact (sq_le_sq₀ h0.le hρ0.le).mp (by linarith)
        exact inN _ (axisP ξ₁ low s h0 hsρ)
      · change H (t, 0) ∈ _
        rw [Haxis]
        exact inN _ (Θ₁orbit t ht)
      · rcases hs.2.eq_or_lt with h1 | h1
        · refine Or.inr (Or.inl ?_)
          change gr (s, 0) = q
          rw [h1]
          exact gr10
        have huF' : c₁ + τ ≤ F (s, 0) := huF
        have h2 : 1 - d < s := by
          have h3 : S (s, 0) ∈ Oq := huO
          rw [S0] at h3
          exact En.lt_of_mem_Oq _ h3
        have hsρ : 1 - ρ ≤ s := by
          rw [c12, Fq s h2.le, hc₂] at huF'
          have h4 : 1 - s ≤ ρ := (sq_le_sq₀ (by linarith) hρ0.le).mp (by linarith)
          linarith
        obtain ⟨σ, hσ⟩ := axisQ ξ₁ high s hsρ h1
        obtain ⟨σ', hσ'⟩ := Θ₁orbit τ ⟨hτ0.le, le_rfl⟩
        rw [Θ₁τ] at hσ'
        refine inN _ ⟨σ + σ', ?_⟩
        change gr (s, 0) = _
        rw [hσ, hσ']
        exact Rearrange.flow_flow ξ₁ σ σ' y0
  have htrU₁ : ξ₁.trajectory p q ⊆ U := by
    have gp00 : gp 0 = p := En.gp_zero
    have gr10 : gr (1, 0) = q := by
      change gq (S (1, 0)) = q
      rw [S0]
      exact En.gq_one
    have y0L : y0 ∈ ξ.leftHandSet q := by
      obtain ⟨σ, hσ⟩ := Θorbit x0 (c₁ - a) hx0band (by
        rw [hfx0, show a + (c₁ - a) = c₁ by ring]
        exact ⟨le_rfl, (hc1a.trans hac2).le⟩)
      rw [show y0 = Φ σ x0 from y0Θ.trans hσ]
      exact flowL _ _ (band x0 hx0band).1 hx0L
    have z1R : z1 ∈ ξ.rightHandSet p := by
      obtain ⟨σ, hσ⟩ := Θorbit x0 (c₂ - a) hx0band (by
        rw [hfx0, show a + (c₂ - a) = c₂ by ring]
        exact ⟨(hc1a.trans hac2).le, le_rfl⟩)
      rw [show z1 = Φ σ x0 from z1Θ.trans hσ]
      exact flowR _ _ (band x0 hx0band).1 hx0R
    rw [htrj]
    rintro y ((⟨u, ⟨⟨s, hs, rfl⟩, huO, huF⟩, rfl⟩ | ⟨t, ht, rfl⟩) |
      ⟨u, ⟨⟨s, hs, rfl⟩, huO, huF⟩, rfl⟩)
    · refine htraj ?_
      rcases hs.1.eq_or_lt with h0 | h0
      · refine Or.inl ?_
        change gp (s, 0) = p
        rw [← h0]
        exact gp00
      have huF' : F (s, 0) ≤ c₁ := huF
      have hsd : s < d := En.lt_of_mem_Op _ huO
      have hsρ : s ≤ ρ := by
        rw [Fp s hsd.le, hc₁] at huF'
        exact (sq_le_sq₀ h0.le hρ0.le).mp (by linarith)
      refine Or.inr (Or.inr ⟨gpR' (s, 0) rfl hsd (cpn s h0.le hsρ), ?_⟩)
      change gp (s, 0) ∈ ξ.leftHandSet q
      obtain ⟨σ, hσ⟩ := axisP ξ (fun _ _ => rfl) s h0 hsρ
      rw [hσ]
      exact mem_leftHandSet_flow ξ hqc y01 y0L σ
    · change Θ₁ t (gp (P 0)) ∈ U
      exact D.Θ₁_mem t ht
    · refine htraj ?_
      rcases hs.2.eq_or_lt with h1 | h1
      · refine Or.inr (Or.inl ?_)
        change gr (s, 0) = q
        rw [h1]
        exact gr10
      have huF' : c₁ + τ ≤ F (s, 0) := huF
      have h2 : 1 - d < s := by
        have h3 : S (s, 0) ∈ Oq := huO
        rw [S0] at h3
        exact En.lt_of_mem_Oq _ h3
      have hsρ : 1 - ρ ≤ s := by
        rw [c12, Fq s h2.le, hc₂] at huF'
        have h4 : 1 - s ≤ ρ := (sq_le_sq₀ (by linarith) hρ0.le).mp (by linarith)
        linarith
      refine Or.inr (Or.inr ⟨?_, ?_⟩)
      · change gr (s, 0) ∈ ξ.rightHandSet p
        obtain ⟨σ, hσ⟩ := axisQ ξ (fun _ _ => rfl) s hsρ h1
        rw [hσ]
        exact mem_rightHandSet_flow ξ hpc z11 z1R σ
      · change gr (s, 0) ∈ ξ.leftHandSet q
        have h3 : gr (s, 0) = gq (1 - (1 - s), 0, 0) := by
          change gq (S (s, 0)) = _
          rw [S0, sub_sub_cancel]
          rfl
        rw [h3]
        refine gqL (1 - s) 0 (by linarith) (by linarith) ?_
        rw [norm_zero, zero_pow two_ne_zero, add_zero]
        exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have Hsm : ContMDiffOn 𝓘(ℝ, Model l m) I ∞ H (Ioo (-e) (τ + e) ×ˢ
      ball (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) r) := H₁s.mono Hsub
  have hsn := nonempty_straightening_of_charts ξ₁ p q l m hU v hvs vneg F Fs.continuous
    (c₁ := c₁) (τ := τ) (e := e) (r := r) he (by linarith) hr G Gi Gis Gs GiG FG cf cfs cfG Gd H
    Hsm (H₁inj.mono Hsub) (fun z hz => H₁inv z (Hsub hz)) (fun z hz => H₁lev z (Hsub hz)) h hsm
    (fun z hz => (level_h _ (by
      rw [show f (H z) = c₁ + z.1 from H₁lev z (Hsub hz)]
      exact ⟨by linarith [(BB z hz).1.1], by linarith [(BB z hz).1.2, c12]⟩)).1)
    (fun z _ => Θ₁i (gp (P z.2)) z.1) gp gr hOpo hOro hgps hgrs hgpi hgri hgpinv hgrinv hfgp hfgr
    (fun u hu hF => (gpη u hu).trans (ξoff _ fun h' => by
      have h1 := (EKf _ h').1
      rw [hfgp u hu] at h1
      linarith).symm)
    (fun u hu hF => (grη u hu).trans (ξoff _ fun h' => by
      have h1 := (EKf _ h').2
      rw [hfgr u hu] at h1
      linarith [c12]).symm)
    pG rG (axOp 0 le_rfl hρ0.le) (show F 0 ≤ c₁ by
      have h1 : F 0 = f p := F00
      rw [h1, hc₁]
      linarith) En.gp_zero (axOr 1 (by linarith) le_rfl) (show c₁ + τ ≤ F (1, 0) by
      rw [c12, F10, hc₂]
      linarith) (show gr (1, 0) = q by
      change gq (S (1, 0)) = q
      rw [S0]
      exact En.gq_one) segc Gseg htrj htrU₁
  refine ⟨ξ₁, fun n => ?_, fun x hx => ?_, l, m, hsn⟩
  · ext x
    exact ⟨fun ⟨hx, hi⟩ => ⟨hx, (index_eq_of_eqOn ξ ξ₁ hx hx EKc.isOpen_compl (EKcrit x hx)
        (fun _ _ => rfl) ξoff).symm.trans hi⟩,
      fun ⟨hx, hi⟩ => ⟨hx, (index_eq_of_eqOn ξ ξ₁ hx hx EKc.isOpen_compl (EKcrit x hx)
        (fun _ _ => rfl) ξoff).trans hi⟩⟩
  · exact ξoff x fun h' => hx (EKU h')


end Ends

end Novikov.SmoothCobordism.Cancel
