module

public import Novikov.SmoothCobordism.Cancel.StraightenCharts
public import Novikov.SmoothCobordism.Cancel.StraightenFlow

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

theorem P_facts (w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) (hw : ‖w‖ < En.md.ρ / 2) :
    En.md.P w ∈ En.Op ∧ En.md.F (En.md.P w) = En.md.c₁ ∧ ContDiffAt ℝ ∞ En.md.P w ∧
      (En.md.P w).1 ^ 2 + ‖w.2‖ ^ 2 ≤ En.d ^ 2 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := En.md.P_facts w hw
  refine ⟨En.mem_Op _ h1 ?_ h5, h2, h3, h5⟩
  change ‖w.1‖ ≤ En.d
  exact (sq_le_sq₀ (norm_nonneg _) En.d_pos.le).mp h4

theorem Q_facts (w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) (hw : ‖w‖ < En.md.ρ / 2) :
    En.md.Q w ∈ En.Oq ∧ En.md.F (En.md.Q w) = En.md.c₂ ∧ ContDiffAt ℝ ∞ En.md.Q w := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := En.md.Q_facts w hw
  exact ⟨En.mem_Oq _ h1 h4 ((sq_le_sq₀ (norm_nonneg _) En.d_pos.le).mp h5), h2, h3⟩

theorem rate_chart :
    ∀ (g : Model l m → c.total) (O : Set (Model l m)), IsOpen O →
      ContMDiffOn 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) ∞ g O → (∀ u ∈ O, f (g u) = En.md.F u) →
      (∀ u ∈ O, mfderiv 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) g u (modelField En.v u) = ξ.toFun (g u)) →
      ∀ u ∈ O, Rearrange.rate ξ (g u) = En.md.Dm u := by
  set I := cobordismModel (k + 1) with hIdef
  set v := En.v
  set F : Model l m → ℝ := En.md.F with hF
  set Dm : Model l m → ℝ := En.md.Dm
  have Fη : ∀ u, fderiv ℝ F u (modelField v u) = Dm u := En.md.fderiv_F_modelField
  have hrate : ∀ (g : Model l m → c.total) (O : Set (Model l m)), IsOpen O →
      ContMDiffOn 𝓘(ℝ, Model l m) I ∞ g O → (∀ u ∈ O, f (g u) = F u) →
      (∀ u ∈ O, mfderiv 𝓘(ℝ, Model l m) I g u (modelField v u) = ξ.toFun (g u)) →
      ∀ u ∈ O, Rearrange.rate ξ (g u) = Dm u := by
    intro g O hO hg hfg hgη u hu
    have hgd : MDifferentiableAt 𝓘(ℝ, Model l m) I g u :=
      (hg.contMDiffAt (hO.mem_nhds hu)).mdifferentiableAt (by simp)
    have hfd : MDifferentiableAt I 𝓘(ℝ) f (g u) := (f.contMDiff _).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp u hfd hgd
    have e : (f.toFun ∘ g) =ᶠ[𝓝 u] F := by
      filter_upwards [hO.mem_nhds hu] with z hz using hfg z hz
    rw [e.mfderiv_eq, mfderiv_eq_fderiv] at h1
    have h2 := DFunLike.congr_fun h1 (modelField v u)
    change (show ℝ from mfderiv I 𝓘(ℝ) f (g u) (ξ.toFun (g u))) = Dm u
    rw [← hgη u hu]
    exact h2.symm.trans (Fη u)
  exact hrate

theorem push :
    ∀ (g : Model l m → c.total) (O : Set (Model l m)), IsOpen O →
      ContMDiffOn 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) ∞ g O → (∀ u ∈ O, f (g u) = En.md.F u) →
      (∀ u ∈ O, mfderiv 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) g u (modelField En.v u) = ξ.toFun (g u)) →
      ∀ v0 ∈ O, ‖v0‖ < 10 → ∃ e1 > (0 : ℝ), ∀ᶠ z in 𝓝 v0, ∀ t ∈ Icc (-e1) e1,
        En.levelFlow t (g z) = g (En.md.flow z t) := by
  set I := cobordismModel (k + 1) with hIdef
  have hm : l + m = k + 1 := En.dim
  set v := En.v
  set F : Model l m → ℝ := En.md.F with hF
  set κ : ℝ → ℝ := En.md.κ
  set h : c.total → ℝ := En.levelRate with hh
  set Y : Π y : c.total, TangentSpace (cobordismModel (k + 1)) y := Rearrange.scaled ξ h
  have hYs : Rearrange.IsSmoothField Y := En.isSmoothField_levelField
  set Θ : ℝ → c.total → c.total := En.levelFlow
  have Θ0 : ∀ y, Θ 0 y = y := En.levelFlow_zero
  have Θi : ∀ y, IsMIntegralCurve (fun t => Θ t y) Y := En.isMIntegralCurve_levelFlow
  set Dm : Model l m → ℝ := En.md.Dm
  set χm : ContDiffBump (0 : Model l m) := cancelBump l m
  have χ1 : ∀ u : Model l m, ‖u‖ ≤ 10 → χm u = 1 := fun u hu =>
    χm.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hu)
  set hm' : Model l m → ℝ := En.md.hm
  set Yh : Model l m → Model l m := En.md.Yh
  set Θm : Model l m → ℝ → Model l m := En.md.flow
  have Θm0 : ∀ u, Θm u 0 = u := En.md.flow_zero
  have Θmd : ∀ u t, HasDerivAt (Θm u) (Yh (Θm u t)) t := En.md.hasDerivAt_flow
  have Θmc : Continuous (uncurry Θm) := En.md.continuous_flow
  have hrate : ∀ (g : Model l m → c.total) (O : Set (Model l m)), IsOpen O →
      ContMDiffOn 𝓘(ℝ, Model l m) I ∞ g O → (∀ u ∈ O, f (g u) = F u) →
      (∀ u ∈ O, mfderiv 𝓘(ℝ, Model l m) I g u (modelField v u) = ξ.toFun (g u)) →
      ∀ u ∈ O, Rearrange.rate ξ (g u) = Dm u := En.rate_chart
  have push : ∀ (g : Model l m → c.total) (O : Set (Model l m)), IsOpen O →
      ContMDiffOn 𝓘(ℝ, Model l m) I ∞ g O → (∀ u ∈ O, f (g u) = F u) →
      (∀ u ∈ O, mfderiv 𝓘(ℝ, Model l m) I g u (modelField v u) = ξ.toFun (g u)) →
      ∀ v0 ∈ O, ‖v0‖ < 10 → ∃ e1 > (0 : ℝ), ∀ᶠ z in 𝓝 v0, ∀ t ∈ Icc (-e1) e1,
        Θ t (g z) = g (Θm z t) := by
    intro g O hO hg hfg hgη v0 hv0O hv0n
    have hgood : IsOpen (O ∩ {u : Model l m | ‖u‖ < 10}) :=
      hO.inter (isOpen_lt continuous_norm continuous_const)
    have hev : ∀ᶠ w in 𝓝 (v0, (0 : ℝ)), Θm w.1 w.2 ∈ O ∩ {u : Model l m | ‖u‖ < 10} := by
      refine Θmc.continuousAt.preimage_mem_nhds (hgood.mem_nhds ?_)
      change Θm v0 0 ∈ _
      rw [Θm0]
      exact ⟨hv0O, hv0n⟩
    obtain ⟨N, hN, J', hJ', hsub⟩ := mem_nhds_prod_iff.mp hev
    obtain ⟨e, he, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hJ'
    refine ⟨e, he, ?_⟩
    filter_upwards [hN] with z hz
    have hmem : ∀ t ∈ Icc (-e) e, Θm z t ∈ O ∩ {u : Model l m | ‖u‖ < 10} := fun t ht =>
      hsub (mk_mem_prod hz (hb (mem_closedBall_zero_iff.mpr (abs_le.mpr ht))))
    have hcur : IsMIntegralCurveOn (fun t => g (Θm z t)) Y (Icc (-e) e) := by
      intro t ht
      obtain ⟨hO', hn⟩ := hmem t ht
      have hgd := ((hg.contMDiffAt (hO.mem_nhds hO')).mdifferentiableAt (by simp)).hasMFDerivAt
      have h1 := hgd.comp t (Θmd z t).hasFDerivAt.hasMFDerivAt
      refine (h1.congr_mfderiv ?_).hasMFDerivWithinAt
      refine ContinuousLinearMap.ext_ring ?_
      change mfderiv 𝓘(ℝ, Model l m) I g (Θm z t) ((1 : ℝ) • Yh (Θm z t)) =
        (1 : ℝ) • (h (g (Θm z t)) • ξ.toFun (g (Θm z t)))
      rw [one_smul, one_smul]
      change mfderiv 𝓘(ℝ, Model l m) I g (Θm z t)
        ((χm (Θm z t) * hm' (Θm z t)) • modelField v (Θm z t)) = _
      rw [χ1 _ (le_of_lt hn), one_mul]
      refine (map_smul (mfderiv 𝓘(ℝ, Model l m) I g (Θm z t)) _ _).trans ?_
      rw [hgη _ hO']
      congr 1
      change κ (F (Θm z t)) / Dm (Θm z t) =
        κ (f (g (Θm z t))) / Rearrange.rate ξ (g (Θm z t))
      rw [hfg _ hO', hrate g O hO hg hfg hgη _ hO']
    have := curve_eqOn_symm hYs ((Θi (g z)).isMIntegralCurveOn _) hcur
      (by rw [Θ0, Θm0])
    exact fun t ht => this ht
  exact push

def box (z : ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) : c.total :=
  En.levelFlow z.1 (En.gp (En.md.P z.2))

theorem value_box :
    ∀ t ∈ Icc (-En.md.e0) (En.md.τ + En.md.e0), ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m),
      ‖w‖ < En.md.ρ / 2 → f (En.box (t, w)) = En.md.c₁ + t := by
  have hpq : f p < f q := En.hpq
  have hfp0 : 0 < f p := En.hfp0
  have hfq1 : f q < 1 := En.hfq1
  have hm : l + m = k + 1 := En.dim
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
  set c₂ := En.md.c₂
  have hc1a : c₁ < a := En.c₁_lt
  have hac2 : a < c₂ := En.lt_c₂
  set τ := En.md.τ
  have hτ0 : 0 < τ := En.md.τ_pos
  set e0 := En.md.e0
  have he00 : 0 < e0 := En.md.e0_pos
  set Θ : ℝ → c.total → c.total := En.levelFlow
  have Θlevel : ∀ y t, f y ∈ Icc (c₁ - e0) (c₂ + e0) → f y + t ∈ Icc (c₁ - e0) (c₂ + e0) →
      f (Θ t y) = f y + t := En.value_levelFlow
  have c1band : c₁ ∈ Icc (c₁ - e0) (c₂ + e0) := En.md.c₁_mem_band
  have c12 : c₁ + τ = c₂ := En.md.c₁_add_τ
  set P : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.P
  have Pfacts : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ < ρ / 2 →
      P w ∈ Op ∧ F (P w) = c₁ ∧ ContDiffAt ℝ ∞ P w ∧ (P w).1 ^ 2 + ‖w.2‖ ^ 2 ≤ d ^ 2 := En.P_facts
  set E : ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → c.total := En.box with hE
  have fE : ∀ t ∈ Icc (-e0) (τ + e0), ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m),
      ‖w‖ < ρ / 2 → f (E (t, w)) = c₁ + t := by
    intro t ht w hw
    obtain ⟨h1, h2, -, -⟩ := Pfacts w hw
    have h3 : f (gp (P w)) = c₁ := (hfgp _ h1).trans h2
    change f (Θ t (gp (P w))) = c₁ + t
    rw [Θlevel _ t (h3.symm ▸ c1band) (by
      rw [h3]
      exact ⟨by linarith [ht.1], by linarith [ht.2, c12]⟩), h3]
  exact fE

theorem gp_eq_levelFlow :
    En.gp (En.md.ρ, 0) = En.levelFlow (En.md.c₁ - a) (L.incl En.x) := by
  have hpq : f p < f q := En.hpq
  have hfp0 : 0 < f p := En.hfp0
  have hfq1 : f q < 1 := En.hfq1
  have hm : l + m = k + 1 := En.dim
  set x := En.x
  set x0 := L.incl x with hx0def
  have hfx0 : f x0 = a := En.value_x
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
  set c₂ := En.md.c₂
  have hc1a : c₁ < a := En.c₁_lt
  have hac2 : a < c₂ := En.lt_c₂
  set τ := En.md.τ
  have hτ0 : 0 < τ := En.md.τ_pos
  set e0 := En.md.e0
  have he00 : 0 < e0 := En.md.e0_pos
  set h : c.total → ℝ := En.levelRate with hh
  set Θ : ℝ → c.total → c.total := En.levelFlow
  have level_point : ∀ (γ : ℝ → c.total) (T : ℝ), 0 ≤ T →
      IsMIntegralCurveOn γ (fun y => -ξ.toFun y) (Icc 0 T) →
      (∀ t ∈ Icc 0 T, f (γ t) ∈ Icc c₁ c₂) → γ T = Θ (f (γ T) - f (γ 0)) (γ 0) :=
    En.eq_levelFlow_of_curve
  have Fρ : F (ρ, 0) = c₁ := En.md.F_start
  have c12 : c₁ + τ = c₂ := En.md.c₁_add_τ
  set P : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.P
  have P0 : P 0 = (ρ, 0) := En.md.P_zero
  have Pfacts : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ < ρ / 2 →
      P w ∈ Op ∧ F (P w) = c₁ ∧ ContDiffAt ℝ ∞ P w ∧ (P w).1 ^ 2 + ‖w.2‖ ^ 2 ≤ d ^ 2 := En.P_facts
  have hn0 : ‖(0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))‖ < ρ / 2 := by
    rw [norm_zero]
    linarith
  have hy0O : (ρ, 0) ∈ Op := P0 ▸ (Pfacts 0 hn0).1
  have fy0 : f (gp (ρ, 0)) = c₁ := (hfgp _ hy0O).trans Fρ
  have y0Θ : gp (ρ, 0) = Θ (c₁ - a) x0 := by
    obtain ⟨γp, γp0', γpc, t, ht0, h'⟩ := En.reach_p
    have γp0 : γp 0 = x0 := γp0'
    have h : gp (ρ, 0) = γp t := h'.symm
    have hcur : IsMIntegralCurveOn (fun s => γp (-s)) (fun y => -ξ.toFun y) (Icc 0 (-t)) := by
      have h1 := γpc.comp_mul (-1)
      have e1 : (γp ∘ fun s => s * -1) = fun s => γp (-s) := by
        funext s
        simp
      have e2 : ((-1 : ℝ) • ξ.toFun) = fun y => -ξ.toFun y :=
        funext fun y => neg_one_smul ℝ (ξ.toFun y)
      rw [e1, e2] at h1
      refine h1.mono fun s hs => ?_
      change s * -1 ≤ 0
      linarith [hs.1]
    have hb : ∀ s ∈ Icc 0 (-t), f (γp (-s)) ∈ Icc c₁ c₂ := by
      intro s hs
      have m1 := monotoneOn_value_curve ξ (convex_Iic 0) γpc (show t ∈ Iic (0 : ℝ) from ht0)
        (show -s ∈ Iic (0 : ℝ) from neg_nonpos.mpr hs.1) (by linarith [hs.2])
      have m2 := monotoneOn_value_curve ξ (convex_Iic 0) γpc
        (show -s ∈ Iic (0 : ℝ) from neg_nonpos.mpr hs.1) (show (0 : ℝ) ∈ Iic (0 : ℝ) from le_rfl)
        (neg_nonpos.mpr hs.1)
      simp only [← h, fy0] at m1
      simp only [γp0, hfx0] at m2
      exact ⟨m1, m2.trans hac2.le⟩
    have := level_point (fun s => γp (-s)) (-t) (neg_nonneg.mpr ht0) hcur hb
    simp only [neg_neg, neg_zero, γp0, hfx0, ← h, fy0] at this
    exact this
  exact y0Θ

theorem gq_eq_levelFlow :
    En.gq (1 - En.md.ρ, 0) = En.levelFlow (En.md.c₂ - a) (L.incl En.x) := by
  have hpq : f p < f q := En.hpq
  have hfp0 : 0 < f p := En.hfp0
  have hfq1 : f q < 1 := En.hfq1
  have hm : l + m = k + 1 := En.dim
  set x := En.x
  set x0 := L.incl x with hx0def
  have hfx0 : f x0 = a := En.value_x
  set d := En.d
  have hd0 : 0 < d := En.d_pos
  set ρ := En.md.ρ
  have hρ0 : 0 < ρ := En.md.ρ_pos
  have hρd : ρ < d := En.md.ρ_lt
  have hρsq : 0 < ρ ^ 2 := pow_pos hρ0 2
  set gq : Model l m → c.total := En.gq
  set Oq : Set (Model l m) := En.Oq
  set F : Model l m → ℝ := En.md.F with hF
  have hfgq : ∀ u ∈ Oq, f (gq u) = F u := En.chart_q.value
  set c₁ := En.md.c₁
  set c₂ := En.md.c₂
  have hc1a : c₁ < a := En.c₁_lt
  have hac2 : a < c₂ := En.lt_c₂
  set τ := En.md.τ
  have hτ0 : 0 < τ := En.md.τ_pos
  set e0 := En.md.e0
  have he00 : 0 < e0 := En.md.e0_pos
  set Θ : ℝ → c.total → c.total := En.levelFlow
  have Θ0 : ∀ y, Θ 0 y = y := En.levelFlow_zero
  have Θg : ∀ s t y, Θ s (Θ t y) = Θ (s + t) y := En.levelFlow_levelFlow
  have level_point : ∀ (γ : ℝ → c.total) (T : ℝ), 0 ≤ T →
      IsMIntegralCurveOn γ (fun y => -ξ.toFun y) (Icc 0 T) →
      (∀ t ∈ Icc 0 T, f (γ t) ∈ Icc c₁ c₂) → γ T = Θ (f (γ T) - f (γ 0)) (γ 0) :=
    En.eq_levelFlow_of_curve
  have F1ρ : F (1 - ρ, 0) = c₂ := En.md.F_end
  have c12 : c₁ + τ = c₂ := En.md.c₁_add_τ
  set Q : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.Q
  have Q0' : Q 0 = (1 - ρ, 0) := En.md.Q_zero
  have Qfacts : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ < ρ / 2 →
      Q w ∈ Oq ∧ F (Q w) = c₂ ∧ ContDiffAt ℝ ∞ Q w := En.Q_facts
  have hn0 : ‖(0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))‖ < ρ / 2 := by
    rw [norm_zero]
    linarith
  have hz1O : (1 - ρ, 0) ∈ Oq := Q0' ▸ (Qfacts 0 hn0).1
  have fz1 : f (gq (1 - ρ, 0)) = c₂ := (hfgq _ hz1O).trans F1ρ
  have z1Θ : gq (1 - ρ, 0) = Θ (c₂ - a) x0 := by
    obtain ⟨γq, γq0', γqc, s', hs', h''⟩ := En.reach_q
    have γq0 : γq 0 = x0 := γq0'
    obtain ⟨t, rfl⟩ : ∃ t, s' = -t := ⟨-s', (neg_neg s').symm⟩
    have ht0 : t ≤ 0 := neg_nonneg.mp hs'
    have ht' : 0 ≤ -t := hs'
    have h' : gq (1 - ρ, 0) = γq (-t) := h''.symm
    have hcur : IsMIntegralCurveOn (fun s => γq (-t - s)) (fun y => -ξ.toFun y) (Icc 0 (-t)) := by
      intro s hs
      have hm : MapsTo (fun s : ℝ => -t - s) (Icc 0 (-t)) (Ici 0) := fun u hu =>
        sub_nonneg.mpr hu.2
      have hd : HasDerivAt (fun s : ℝ => -t - s) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub (-t)
      have h1 := (γqc (-t - s) (hm hs)).comp s hd.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt hm
      refine h1.congr_mfderiv ?_
      refine ContinuousLinearMap.ext_ring ?_
      change ((1 : ℝ) * -1) • ξ.toFun (γq (-t - s)) = (1 : ℝ) • -ξ.toFun (γq (-t - s))
      rw [one_mul, neg_one_smul, one_smul]
    have hb : ∀ s ∈ Icc 0 (-t), f (γq (-t - s)) ∈ Icc c₁ c₂ := by
      intro s hs
      have m1 := monotoneOn_value_curve ξ (convex_Ici 0) γqc (show -t - s ∈ Ici (0 : ℝ) from
        sub_nonneg.mpr hs.2) (show -t ∈ Ici (0 : ℝ) from ht') (by linarith [hs.1])
      have m2 := monotoneOn_value_curve ξ (convex_Ici 0) γqc (show (0 : ℝ) ∈ Ici (0 : ℝ) from le_rfl)
        (show -t - s ∈ Ici (0 : ℝ) from sub_nonneg.mpr hs.2) (sub_nonneg.mpr hs.2)
      simp only [← h', fz1] at m1
      simp only [γq0, hfx0] at m2
      exact ⟨hc1a.le.trans m2, m1⟩
    have h2 := level_point (fun s => γq (-t - s)) (-t) ht' hcur hb
    simp only [sub_self, sub_zero, γq0, hfx0, ← h', fz1] at h2
    have h3 := congrArg (Θ (c₂ - a)) h2
    rw [Θg, show c₂ - a + (a - c₂) = 0 by ring, Θ0] at h3
    exact h3.symm
  exact z1Θ

theorem box_τ :
    En.box (En.md.τ, 0) = En.gq (1 - En.md.ρ, 0) := by
  set x := En.x
  set x0 := L.incl x with hx0def
  set ρ := En.md.ρ
  set gp : Model l m → c.total := En.gp
  set gq : Model l m → c.total := En.gq
  set c₁ := En.md.c₁
  set c₂ := En.md.c₂
  set τ := En.md.τ
  set Θ : ℝ → c.total → c.total := En.levelFlow
  have Θg : ∀ s t y, Θ s (Θ t y) = Θ (s + t) y := En.levelFlow_levelFlow
  have c12 : c₁ + τ = c₂ := En.md.c₁_add_τ
  set P : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.P
  have P0 : P 0 = (ρ, 0) := En.md.P_zero
  set E : ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → c.total := En.box with hE
  have y0Θ : gp (ρ, 0) = Θ (c₁ - a) x0 := En.gp_eq_levelFlow
  have z1Θ : gq (1 - ρ, 0) = Θ (c₂ - a) x0 := En.gq_eq_levelFlow
  have Eτ0 : E (τ, 0) = gq (1 - ρ, 0) := by
    change Θ τ (gp (P 0)) = _
    rw [P0, y0Θ, z1Θ, Θg, show τ + (c₁ - a) = c₂ - a by rw [← c12]; ring]
  exact Eτ0

def boxRadius : ℝ :=
  Classical.choose (En.md.exists_box (l := l) (m := m))

theorem boxRadius_pos : 0 < En.boxRadius :=
  (Classical.choose_spec (En.md.exists_box (l := l) (m := m))).1

theorem boxRadius_spec : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) En.boxRadius, ‖w‖ < En.md.ρ / 2 ∧
    (∀ t ∈ Icc (-(En.md.τ + En.md.e0)) (En.md.τ + En.md.e0), ‖En.md.flow (En.md.P w) t‖ < 10) ∧
    (En.md.flow (En.md.P w) En.md.τ).1 < 1 ∧ 1 - En.d < (En.md.flow (En.md.P w) En.md.τ).1 ∧
    ‖(En.md.flow (En.md.P w) En.md.τ).2‖ < En.md.ρ / 2 :=
  (Classical.choose_spec (En.md.exists_box (l := l) (m := m))).2

theorem model_t :
    ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) En.boxRadius,
      ∀ t ∈ Icc (-En.md.e0) (En.md.τ + En.md.e0), En.md.F (En.md.flow (En.md.P w) t) = En.md.c₁ + t := by
  have hpq : f p < f q := En.hpq
  have hfp0 : 0 < f p := En.hfp0
  have hfq1 : f q < 1 := En.hfq1
  have hm : l + m = k + 1 := En.dim
  set d := En.d
  have hd0 : 0 < d := En.d_pos
  set ρ := En.md.ρ
  have hρ0 : 0 < ρ := En.md.ρ_pos
  have hρd : ρ < d := En.md.ρ_lt
  have hρsq : 0 < ρ ^ 2 := pow_pos hρ0 2
  set Op : Set (Model l m) := En.Op
  set F : Model l m → ℝ := En.md.F with hF
  set c₁ := En.md.c₁
  set c₂ := En.md.c₂
  have hc1a : c₁ < a := En.c₁_lt
  have hac2 : a < c₂ := En.lt_c₂
  set τ := En.md.τ
  have hτ0 : 0 < τ := En.md.τ_pos
  set e0 := En.md.e0
  have he00 : 0 < e0 := En.md.e0_pos
  set Θm : Model l m → ℝ → Model l m := En.md.flow
  have model_level : ∀ u t, F u ∈ Icc (c₁ - e0) (c₂ + e0) → F u + t ∈ Icc (c₁ - e0) (c₂ + e0) →
      (∀ s ∈ uIcc 0 t, ‖Θm u s‖ ≤ 10) → F (Θm u t) = F u + t := En.md.F_flow
  have c1band : c₁ ∈ Icc (c₁ - e0) (c₂ + e0) := En.md.c₁_mem_band
  have c12 : c₁ + τ = c₂ := En.md.c₁_add_τ
  set P : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.P
  have Pfacts : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ < ρ / 2 →
      P w ∈ Op ∧ F (P w) = c₁ ∧ ContDiffAt ℝ ∞ P w ∧ (P w).1 ^ 2 + ‖w.2‖ ^ 2 ≤ d ^ 2 := En.P_facts
  set rw₀ := En.boxRadius
  have hrw₀ : 0 < rw₀ := En.boxRadius_pos
  have hbox : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) rw₀, ‖w‖ < ρ / 2 ∧
      (∀ t ∈ Icc (-(τ + e0)) (τ + e0), ‖Θm (P w) t‖ < 10) ∧ (Θm (P w) τ).1 < 1 ∧
      1 - d < (Θm (P w) τ).1 ∧ ‖(Θm (P w) τ).2‖ < ρ / 2 := En.boxRadius_spec
  have model_t : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) rw₀,
      ∀ t ∈ Icc (-e0) (τ + e0), F (Θm (P w) t) = c₁ + t := by
    intro w hw t ht
    obtain ⟨h1, h2, -⟩ := hbox w hw
    have h3 := (Pfacts w h1).2.1
    rw [model_level (P w) t (h3.symm ▸ c1band) (by
      rw [h3]
      exact ⟨by linarith [ht.1], by linarith [ht.2, c12]⟩) (fun s hs => ?_), h3]
    refine (h2 s ?_).le
    have : s ∈ Icc (-e0) (τ + e0) := ordConnected_Icc.uIcc_subset
      (show (0 : ℝ) ∈ Icc (-e0) (τ + e0) from ⟨by linarith, by linarith⟩) ht hs
    exact ⟨by linarith [this.1], this.2⟩
  exact model_t

theorem model_end :
    ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) En.boxRadius,
      En.md.flow (En.md.P w) En.md.τ = En.md.Q ((En.md.flow (En.md.P w) En.md.τ).2) := by
  have hpq : f p < f q := En.hpq
  have hfp0 : 0 < f p := En.hfp0
  have hfq1 : f q < 1 := En.hfq1
  have hm : l + m = k + 1 := En.dim
  set d := En.d
  have hd0 : 0 < d := En.d_pos
  set ρ := En.md.ρ
  have hρ0 : 0 < ρ := En.md.ρ_pos
  have hρd : ρ < d := En.md.ρ_lt
  have hρsq : 0 < ρ ^ 2 := pow_pos hρ0 2
  set F : Model l m → ℝ := En.md.F with hF
  set c₁ := En.md.c₁
  set c₂ := En.md.c₂
  have hc1a : c₁ < a := En.c₁_lt
  have hac2 : a < c₂ := En.lt_c₂
  set τ := En.md.τ
  have hτ0 : 0 < τ := En.md.τ_pos
  set e0 := En.md.e0
  have he00 : 0 < e0 := En.md.e0_pos
  set Θm : Model l m → ℝ → Model l m := En.md.flow
  have c12 : c₁ + τ = c₂ := En.md.c₁_add_τ
  set P : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.P
  set Q : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.Q
  have levelQ : ∀ u : Model l m, F u = c₂ → u.1 < 1 → 1 - d ≤ u.1 → u = Q u.2 := En.md.eq_Q
  set rw₀ := En.boxRadius
  have hrw₀ : 0 < rw₀ := En.boxRadius_pos
  have hbox : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) rw₀, ‖w‖ < ρ / 2 ∧
      (∀ t ∈ Icc (-(τ + e0)) (τ + e0), ‖Θm (P w) t‖ < 10) ∧ (Θm (P w) τ).1 < 1 ∧
      1 - d < (Θm (P w) τ).1 ∧ ‖(Θm (P w) τ).2‖ < ρ / 2 := En.boxRadius_spec
  have model_t : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) rw₀,
      ∀ t ∈ Icc (-e0) (τ + e0), F (Θm (P w) t) = c₁ + t := En.model_t
  have model_end : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) rw₀,
      Θm (P w) τ = Q ((Θm (P w) τ).2) := by
    intro w hw
    obtain ⟨-, -, h3, h4, -⟩ := hbox w hw
    refine levelQ _ ?_ h3 h4.le
    rw [model_t w hw τ ⟨by linarith, by linarith⟩, c12]
  exact model_end

def hh (w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) :=
  (invFunOn En.gq En.Oq (En.levelFlow En.md.τ (En.gp (En.md.P w)))).2

def kk (w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) :=
  (invFunOn En.gp En.Op (En.levelFlow (-En.md.τ) (En.gq (En.md.Q w)))).2

theorem hh_fwd :
    ∀ᶠ w in 𝓝 (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))), En.levelFlow En.md.τ (En.gp (En.md.P w)) = En.gq (En.md.Q (En.hh w)) ∧ En.md.Q (En.hh w) ∈ En.Oq := by
  set I := cobordismModel (k + 1) with hIdef
  have hpq : f p < f q := En.hpq
  have hfp0 : 0 < f p := En.hfp0
  have hfq1 : f q < 1 := En.hfq1
  have hm : l + m = k + 1 := En.dim
  set d := En.d
  have hd0 : 0 < d := En.d_pos
  set ρ := En.md.ρ
  have hρ0 : 0 < ρ := En.md.ρ_pos
  have hρd : ρ < d := En.md.ρ_lt
  have hρsq : 0 < ρ ^ 2 := pow_pos hρ0 2
  set gp : Model l m → c.total := En.gp
  set gq : Model l m → c.total := En.gq
  set Op : Set (Model l m) := En.Op
  set Oq : Set (Model l m) := En.Oq
  have hOpo : IsOpen Op := En.chart_p.isOpen
  have hOqo : IsOpen Oq := En.chart_q.isOpen
  have hgps : ContMDiffOn 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) ∞ gp Op := En.chart_p.smooth
  have hgqs : ContMDiffOn 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) ∞ gq Oq := En.chart_q.smooth
  have hgqi : InjOn gq Oq := En.chart_q.injOn
  have hgqinv : ∀ u ∈ Oq, (show Model l m →L[ℝ] (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
      mfderiv 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) gq u).IsInvertible := En.chart_q.invertible
  set F : Model l m → ℝ := En.md.F with hF
  have hfgq : ∀ u ∈ Oq, f (gq u) = F u := En.chart_q.value
  set c₁ := En.md.c₁
  set c₂ := En.md.c₂
  have hc1a : c₁ < a := En.c₁_lt
  have hac2 : a < c₂ := En.lt_c₂
  set τ := En.md.τ
  have hτ0 : 0 < τ := En.md.τ_pos
  set e0 := En.md.e0
  have he00 : 0 < e0 := En.md.e0_pos
  set h : c.total → ℝ := En.levelRate with hh
  set Θ : ℝ → c.total → c.total := En.levelFlow
  have Θcx : ∀ t, Continuous (Θ t) := En.continuous_levelFlow_point
  have c12 : c₁ + τ = c₂ := En.md.c₁_add_τ
  set P : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.P
  set Q : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.Q
  have Pc : Continuous P := En.md.continuous_P
  have Q0' : Q 0 = (1 - ρ, 0) := En.md.Q_zero
  have levelQ : ∀ u : Model l m, F u = c₂ → u.1 < 1 → 1 - d ≤ u.1 → u = Q u.2 := En.md.eq_Q
  have Pfacts : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ < ρ / 2 →
      P w ∈ Op ∧ F (P w) = c₁ ∧ ContDiffAt ℝ ∞ P w ∧ (P w).1 ^ 2 + ‖w.2‖ ^ 2 ≤ d ^ 2 := En.P_facts
  have Qfacts : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ < ρ / 2 →
      Q w ∈ Oq ∧ F (Q w) = c₂ ∧ ContDiffAt ℝ ∞ Q w := En.Q_facts
  set E : ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → c.total := En.box with hE
  have fE : ∀ t ∈ Icc (-e0) (τ + e0), ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m),
      ‖w‖ < ρ / 2 → f (E (t, w)) = c₁ + t := En.value_box
  have hn0 : ‖(0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))‖ < ρ / 2 := by
    rw [norm_zero]
    linarith
  have hz1O : (1 - ρ, 0) ∈ Oq := Q0' ▸ (Qfacts 0 hn0).1
  have Eτ0 : E (τ, 0) = gq (1 - ρ, 0) := En.box_τ
  set rw₀ := En.boxRadius
  have hrw₀ : 0 < rw₀ := En.boxRadius_pos
  have nhds0 : ∀ r : ℝ, 0 < r → ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)), w ∈ ball (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) r := fun _ hr =>
    Metric.ball_mem_nhds _ hr
  have gqsm : ∀ u ∈ Oq, ContMDiffAt 𝓘(ℝ, Model l m) I ∞ gq u := fun u hu =>
    hgqs.contMDiffAt (hOqo.mem_nhds hu)
  have gpsm : ∀ u ∈ Op, ContMDiffAt 𝓘(ℝ, Model l m) I ∞ gp u := fun u hu =>
    hgps.contMDiffAt (hOpo.mem_nhds hu)
  set Sq : Set (Model l m) := Oq ∩ {u | ‖u.2‖ < ρ / 2 ∧ u.1 < 1}
  have hSqo : IsOpen Sq := hOqo.inter
    ((isOpen_lt continuous_snd.norm continuous_const).inter
      (isOpen_lt continuous_fst continuous_const))
  have z1S : (1 - ρ, 0) ∈ Sq := ⟨hz1O, show ‖(0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)))‖ < ρ / 2 from hn0,
    show 1 - ρ < 1 by linarith⟩
  have imq : gq '' Sq ∈ 𝓝 (gq (1 - ρ, 0)) :=
    image_mem_nhds_of_isInvertible hOqo hz1O (gqsm _ hz1O) (hgqinv _ hz1O) (hSqo.mem_nhds z1S)
  set iq := invFunOn gq Oq
  have iql : ∀ u ∈ Oq, iq (gq u) = u := fun u hu => hgqi.leftInvOn_invFunOn hu
  set hh₀ : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) := En.hh
  have Eτc : ContinuousAt (fun w : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) => Θ τ (gp (P w))) 0 := by
    have h1 : ContinuousAt (fun w : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) => gp (P w)) 0 :=
      (gpsm _ (Pfacts 0 hn0).1).continuousAt.comp Pc.continuousAt
    exact (Θcx τ).continuousAt.comp h1
  have Eτv : Θ τ (gp (P 0)) = gq (1 - ρ, 0) := Eτ0
  have fwd : ∀ᶠ w in 𝓝 (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))), Θ τ (gp (P w)) = gq (Q (hh₀ w)) ∧ Q (hh₀ w) ∈ Oq := by
    have h1 : ∀ᶠ w in 𝓝 (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))), Θ τ (gp (P w)) ∈ gq '' Sq :=
      Eτc.preimage_mem_nhds (Eτv.symm ▸ imq)
    filter_upwards [h1, nhds0 _ hrw₀, nhds0 _ (half_pos hρ0)] with w hw hw1 hw2
    obtain ⟨u, ⟨huO, hu2, hu1⟩, he⟩ := hw
    have hn : ‖w‖ < ρ / 2 := mem_ball_zero_iff.mp hw2
    have hF : F u = c₂ := by
      rw [← hfgq u huO, he]
      change f (E (τ, w)) = c₂
      rw [fE τ ⟨by linarith, by linarith⟩ w hn, c12]
    have hu : u = Q u.2 := levelQ u hF hu1 (En.lt_of_mem_Oq _ huO).le
    have e1 : hh₀ w = u.2 := by
      change (iq (Θ τ (gp (P w)))).2 = u.2
      rw [← he, iql u huO]
    rw [e1, ← hu]
    exact ⟨he.symm, huO⟩
  exact fwd

theorem kk_bwd :
    ∀ᶠ w in 𝓝 (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))), En.levelFlow (-En.md.τ) (En.gq (En.md.Q w)) = En.gp (En.md.P (En.kk w)) ∧ En.md.P (En.kk w) ∈ En.Op := by
  set I := cobordismModel (k + 1) with hIdef
  have hpq : f p < f q := En.hpq
  have hfp0 : 0 < f p := En.hfp0
  have hfq1 : f q < 1 := En.hfq1
  have hm : l + m = k + 1 := En.dim
  set d := En.d
  have hd0 : 0 < d := En.d_pos
  set ρ := En.md.ρ
  have hρ0 : 0 < ρ := En.md.ρ_pos
  have hρd : ρ < d := En.md.ρ_lt
  have hρsq : 0 < ρ ^ 2 := pow_pos hρ0 2
  set gp : Model l m → c.total := En.gp
  set gq : Model l m → c.total := En.gq
  set Op : Set (Model l m) := En.Op
  set Oq : Set (Model l m) := En.Oq
  have hOpo : IsOpen Op := En.chart_p.isOpen
  have hOqo : IsOpen Oq := En.chart_q.isOpen
  have hgps : ContMDiffOn 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) ∞ gp Op := En.chart_p.smooth
  have hgqs : ContMDiffOn 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) ∞ gq Oq := En.chart_q.smooth
  have hgpi : InjOn gp Op := En.chart_p.injOn
  have hgpinv : ∀ u ∈ Op, (show Model l m →L[ℝ] (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
      mfderiv 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) gp u).IsInvertible := En.chart_p.invertible
  set F : Model l m → ℝ := En.md.F with hF
  have hfgp : ∀ u ∈ Op, f (gp u) = F u := En.chart_p.value
  have hfgq : ∀ u ∈ Oq, f (gq u) = F u := En.chart_q.value
  set c₁ := En.md.c₁
  set c₂ := En.md.c₂
  have hc1a : c₁ < a := En.c₁_lt
  have hac2 : a < c₂ := En.lt_c₂
  set τ := En.md.τ
  have hτ0 : 0 < τ := En.md.τ_pos
  set e0 := En.md.e0
  have he00 : 0 < e0 := En.md.e0_pos
  set Θ : ℝ → c.total → c.total := En.levelFlow
  have Θcx : ∀ t, Continuous (Θ t) := En.continuous_levelFlow_point
  have Θinv : ∀ t y, Θ (-t) (Θ t y) = y := En.levelFlow_neg_levelFlow
  have Θlevel : ∀ y t, f y ∈ Icc (c₁ - e0) (c₂ + e0) → f y + t ∈ Icc (c₁ - e0) (c₂ + e0) →
      f (Θ t y) = f y + t := En.value_levelFlow
  have c1band : c₁ ∈ Icc (c₁ - e0) (c₂ + e0) := En.md.c₁_mem_band
  have c2band : c₂ ∈ Icc (c₁ - e0) (c₂ + e0) := En.md.c₂_mem_band
  have c12 : c₁ + τ = c₂ := En.md.c₁_add_τ
  set P : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.P
  set Q : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.Q
  have Qc : Continuous Q := En.md.continuous_Q
  have P0 : P 0 = (ρ, 0) := En.md.P_zero
  have Q0' : Q 0 = (1 - ρ, 0) := En.md.Q_zero
  have levelP : ∀ u : Model l m, F u = c₁ → 0 < u.1 → u.1 ≤ d → u = P u.2 := En.md.eq_P
  have Pfacts : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ < ρ / 2 →
      P w ∈ Op ∧ F (P w) = c₁ ∧ ContDiffAt ℝ ∞ P w ∧ (P w).1 ^ 2 + ‖w.2‖ ^ 2 ≤ d ^ 2 := En.P_facts
  have Qfacts : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ < ρ / 2 →
      Q w ∈ Oq ∧ F (Q w) = c₂ ∧ ContDiffAt ℝ ∞ Q w := En.Q_facts
  set E : ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → c.total := En.box with hE
  have hn0 : ‖(0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))‖ < ρ / 2 := by
    rw [norm_zero]
    linarith
  have hy0O : (ρ, 0) ∈ Op := P0 ▸ (Pfacts 0 hn0).1
  have Eτ0 : E (τ, 0) = gq (1 - ρ, 0) := En.box_τ
  have nhds0 : ∀ r : ℝ, 0 < r → ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)), w ∈ ball (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) r := fun _ hr =>
    Metric.ball_mem_nhds _ hr
  have gqsm : ∀ u ∈ Oq, ContMDiffAt 𝓘(ℝ, Model l m) I ∞ gq u := fun u hu =>
    hgqs.contMDiffAt (hOqo.mem_nhds hu)
  have gpsm : ∀ u ∈ Op, ContMDiffAt 𝓘(ℝ, Model l m) I ∞ gp u := fun u hu =>
    hgps.contMDiffAt (hOpo.mem_nhds hu)
  set Sp : Set (Model l m) := Op ∩ {u | ‖u.2‖ < ρ / 2 ∧ 0 < u.1}
  have hSpo : IsOpen Sp := hOpo.inter
    ((isOpen_lt continuous_snd.norm continuous_const).inter
      (isOpen_lt continuous_const continuous_fst))
  have y0S : (ρ, 0) ∈ Sp := ⟨hy0O, show ‖(0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)))‖ < ρ / 2 from hn0, hρ0⟩
  have imp : gp '' Sp ∈ 𝓝 (gp (ρ, 0)) :=
    image_mem_nhds_of_isInvertible hOpo hy0O (gpsm _ hy0O) (hgpinv _ hy0O) (hSpo.mem_nhds y0S)
  set ip := invFunOn gp Op
  have ipl : ∀ u ∈ Op, ip (gp u) = u := fun u hu => hgpi.leftInvOn_invFunOn hu
  set kk₀ : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) := En.kk
  have Bτc : ContinuousAt (fun w : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) => Θ (-τ) (gq (Q w))) 0 := by
    have h1 : ContinuousAt (fun w : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) => gq (Q w)) 0 :=
      (gqsm _ (Qfacts 0 hn0).1).continuousAt.comp Qc.continuousAt
    exact (Θcx (-τ)).continuousAt.comp h1
  have Eτv : Θ τ (gp (P 0)) = gq (1 - ρ, 0) := Eτ0
  have Bτv : Θ (-τ) (gq (Q 0)) = gp (ρ, 0) := by
    rw [Q0', ← Eτv, Θinv, P0]
  have bwd : ∀ᶠ w in 𝓝 (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))), Θ (-τ) (gq (Q w)) = gp (P (kk₀ w)) ∧ P (kk₀ w) ∈ Op := by
    have h1 : ∀ᶠ w in 𝓝 (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))), Θ (-τ) (gq (Q w)) ∈ gp '' Sp :=
      Bτc.preimage_mem_nhds (Bτv.symm ▸ imp)
    filter_upwards [h1, nhds0 _ (half_pos hρ0)] with w hw hw2
    obtain ⟨u, ⟨huO, hu2, hu1⟩, he⟩ := hw
    have hn : ‖w‖ < ρ / 2 := mem_ball_zero_iff.mp hw2
    have hF : F u = c₁ := by
      obtain ⟨h1, h2, -⟩ := Qfacts w hn
      have h3 : f (gq (Q w)) = c₂ := (hfgq _ h1).trans h2
      have hb : f (gq (Q w)) + -τ = c₁ := by
        rw [h3, ← c12]
        ring
      rw [← hfgp u huO, he, Θlevel _ _ (h3.symm ▸ c2band) (hb.symm ▸ c1band), hb]
    have hu : u = P u.2 := levelP u hF hu1 (En.lt_of_mem_Op _ huO).le
    have e1 : kk₀ w = u.2 := by
      change (ip (Θ (-τ) (gq (Q w)))).2 = u.2
      rw [← he, ipl u huO]
    rw [e1, ← hu]
    exact ⟨he.symm, huO⟩
  exact bwd

theorem hh_zero :
    En.hh 0 = 0 := by
  have hpq : f p < f q := En.hpq
  have hfp0 : 0 < f p := En.hfp0
  have hfq1 : f q < 1 := En.hfq1
  have hm : l + m = k + 1 := En.dim
  set d := En.d
  have hd0 : 0 < d := En.d_pos
  set ρ := En.md.ρ
  have hρ0 : 0 < ρ := En.md.ρ_pos
  have hρd : ρ < d := En.md.ρ_lt
  have hρsq : 0 < ρ ^ 2 := pow_pos hρ0 2
  set gp : Model l m → c.total := En.gp
  set gq : Model l m → c.total := En.gq
  set Oq : Set (Model l m) := En.Oq
  have hgqi : InjOn gq Oq := En.chart_q.injOn
  set F : Model l m → ℝ := En.md.F with hF
  set c₁ := En.md.c₁
  set c₂ := En.md.c₂
  have hc1a : c₁ < a := En.c₁_lt
  have hac2 : a < c₂ := En.lt_c₂
  set τ := En.md.τ
  have hτ0 : 0 < τ := En.md.τ_pos
  set e0 := En.md.e0
  have he00 : 0 < e0 := En.md.e0_pos
  set h : c.total → ℝ := En.levelRate with hh
  set Θ : ℝ → c.total → c.total := En.levelFlow
  have c12 : c₁ + τ = c₂ := En.md.c₁_add_τ
  set P : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.P
  set Q : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.Q
  have Q0' : Q 0 = (1 - ρ, 0) := En.md.Q_zero
  have Qfacts : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ < ρ / 2 →
      Q w ∈ Oq ∧ F (Q w) = c₂ ∧ ContDiffAt ℝ ∞ Q w := En.Q_facts
  set E : ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → c.total := En.box with hE
  have hn0 : ‖(0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))‖ < ρ / 2 := by
    rw [norm_zero]
    linarith
  have hz1O : (1 - ρ, 0) ∈ Oq := Q0' ▸ (Qfacts 0 hn0).1
  have Eτ0 : E (τ, 0) = gq (1 - ρ, 0) := En.box_τ
  set iq := invFunOn gq Oq
  have iql : ∀ u ∈ Oq, iq (gq u) = u := fun u hu => hgqi.leftInvOn_invFunOn hu
  set hh₀ : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) := En.hh
  have Eτv : Θ τ (gp (P 0)) = gq (1 - ρ, 0) := Eτ0
  have hh0 : hh₀ 0 = 0 := by
    change (iq (Θ τ (gp (P 0)))).2 = 0
    rw [Eτv, iql _ hz1O]
  exact hh0

theorem kk_zero :
    En.kk 0 = 0 := by
  have hpq : f p < f q := En.hpq
  have hfp0 : 0 < f p := En.hfp0
  have hfq1 : f q < 1 := En.hfq1
  have hm : l + m = k + 1 := En.dim
  set d := En.d
  have hd0 : 0 < d := En.d_pos
  set ρ := En.md.ρ
  have hρ0 : 0 < ρ := En.md.ρ_pos
  have hρd : ρ < d := En.md.ρ_lt
  have hρsq : 0 < ρ ^ 2 := pow_pos hρ0 2
  set gp : Model l m → c.total := En.gp
  set gq : Model l m → c.total := En.gq
  set Op : Set (Model l m) := En.Op
  have hgpi : InjOn gp Op := En.chart_p.injOn
  set F : Model l m → ℝ := En.md.F with hF
  set c₁ := En.md.c₁
  set c₂ := En.md.c₂
  have hc1a : c₁ < a := En.c₁_lt
  have hac2 : a < c₂ := En.lt_c₂
  set τ := En.md.τ
  have hτ0 : 0 < τ := En.md.τ_pos
  set e0 := En.md.e0
  have he00 : 0 < e0 := En.md.e0_pos
  set Θ : ℝ → c.total → c.total := En.levelFlow
  have Θinv : ∀ t y, Θ (-t) (Θ t y) = y := En.levelFlow_neg_levelFlow
  have c12 : c₁ + τ = c₂ := En.md.c₁_add_τ
  set P : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.P
  set Q : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.Q
  have P0 : P 0 = (ρ, 0) := En.md.P_zero
  have Q0' : Q 0 = (1 - ρ, 0) := En.md.Q_zero
  have Pfacts : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ < ρ / 2 →
      P w ∈ Op ∧ F (P w) = c₁ ∧ ContDiffAt ℝ ∞ P w ∧ (P w).1 ^ 2 + ‖w.2‖ ^ 2 ≤ d ^ 2 := En.P_facts
  set E : ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → c.total := En.box with hE
  have hn0 : ‖(0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))‖ < ρ / 2 := by
    rw [norm_zero]
    linarith
  have hy0O : (ρ, 0) ∈ Op := P0 ▸ (Pfacts 0 hn0).1
  have Eτ0 : E (τ, 0) = gq (1 - ρ, 0) := En.box_τ
  set ip := invFunOn gp Op
  have ipl : ∀ u ∈ Op, ip (gp u) = u := fun u hu => hgpi.leftInvOn_invFunOn hu
  set kk₀ : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) := En.kk
  have Eτv : Θ τ (gp (P 0)) = gq (1 - ρ, 0) := Eτ0
  have Bτv : Θ (-τ) (gq (Q 0)) = gp (ρ, 0) := by
    rw [Q0', ← Eτv, Θinv, P0]
  have kk0 : kk₀ 0 = 0 := by
    change (ip (Θ (-τ) (gq (Q 0)))).2 = 0
    rw [Bτv, ipl _ hy0O]
  exact kk0

theorem hh_smooth :
    ∀ᶠ w in 𝓝 (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))), ContDiffAt ℝ ∞ En.hh w := by
  set I := cobordismModel (k + 1) with hIdef
  have hpq : f p < f q := En.hpq
  have hfp0 : 0 < f p := En.hfp0
  have hfq1 : f q < 1 := En.hfq1
  have hm : l + m = k + 1 := En.dim
  set d := En.d
  have hd0 : 0 < d := En.d_pos
  set ρ := En.md.ρ
  have hρ0 : 0 < ρ := En.md.ρ_pos
  have hρd : ρ < d := En.md.ρ_lt
  have hρsq : 0 < ρ ^ 2 := pow_pos hρ0 2
  set gp : Model l m → c.total := En.gp
  set gq : Model l m → c.total := En.gq
  set Op : Set (Model l m) := En.Op
  set Oq : Set (Model l m) := En.Oq
  have hOpo : IsOpen Op := En.chart_p.isOpen
  have hOqo : IsOpen Oq := En.chart_q.isOpen
  have hgps : ContMDiffOn 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) ∞ gp Op := En.chart_p.smooth
  have hgqs : ContMDiffOn 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) ∞ gq Oq := En.chart_q.smooth
  have hgqi : InjOn gq Oq := En.chart_q.injOn
  have hgqinv : ∀ u ∈ Oq, (show Model l m →L[ℝ] (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
      mfderiv 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) gq u).IsInvertible := En.chart_q.invertible
  set F : Model l m → ℝ := En.md.F with hF
  set c₁ := En.md.c₁
  set c₂ := En.md.c₂
  have hc1a : c₁ < a := En.c₁_lt
  have hac2 : a < c₂ := En.lt_c₂
  set τ := En.md.τ
  have hτ0 : 0 < τ := En.md.τ_pos
  set e0 := En.md.e0
  have he00 : 0 < e0 := En.md.e0_pos
  set h : c.total → ℝ := En.levelRate with hh
  set Θ : ℝ → c.total → c.total := En.levelFlow
  have Θs : ContMDiff (𝓘(ℝ).prod (cobordismModel (k + 1))) (cobordismModel (k + 1)) ∞ (uncurry Θ) :=
    En.contMDiff_levelFlow
  have Θcx : ∀ t, Continuous (Θ t) := En.continuous_levelFlow_point
  have c12 : c₁ + τ = c₂ := En.md.c₁_add_τ
  set P : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.P
  set Q : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.Q
  have Pc : Continuous P := En.md.continuous_P
  have Q0' : Q 0 = (1 - ρ, 0) := En.md.Q_zero
  have Pfacts : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ < ρ / 2 →
      P w ∈ Op ∧ F (P w) = c₁ ∧ ContDiffAt ℝ ∞ P w ∧ (P w).1 ^ 2 + ‖w.2‖ ^ 2 ≤ d ^ 2 := En.P_facts
  have Qfacts : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ < ρ / 2 →
      Q w ∈ Oq ∧ F (Q w) = c₂ ∧ ContDiffAt ℝ ∞ Q w := En.Q_facts
  set E : ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → c.total := En.box with hE
  have hn0 : ‖(0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))‖ < ρ / 2 := by
    rw [norm_zero]
    linarith
  have hz1O : (1 - ρ, 0) ∈ Oq := Q0' ▸ (Qfacts 0 hn0).1
  have Eτ0 : E (τ, 0) = gq (1 - ρ, 0) := En.box_τ
  set rw₀ := En.boxRadius
  have hrw₀ : 0 < rw₀ := En.boxRadius_pos
  have nhds0 : ∀ r : ℝ, 0 < r → ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)), w ∈ ball (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) r := fun _ hr =>
    Metric.ball_mem_nhds _ hr
  have gqsm : ∀ u ∈ Oq, ContMDiffAt 𝓘(ℝ, Model l m) I ∞ gq u := fun u hu =>
    hgqs.contMDiffAt (hOqo.mem_nhds hu)
  have gpsm : ∀ u ∈ Op, ContMDiffAt 𝓘(ℝ, Model l m) I ∞ gp u := fun u hu =>
    hgps.contMDiffAt (hOpo.mem_nhds hu)
  set Sq : Set (Model l m) := Oq ∩ {u | ‖u.2‖ < ρ / 2 ∧ u.1 < 1}
  have hSqo : IsOpen Sq := hOqo.inter
    ((isOpen_lt continuous_snd.norm continuous_const).inter
      (isOpen_lt continuous_fst continuous_const))
  have z1S : (1 - ρ, 0) ∈ Sq := ⟨hz1O, show ‖(0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)))‖ < ρ / 2 from hn0,
    show 1 - ρ < 1 by linarith⟩
  have imq : gq '' Sq ∈ 𝓝 (gq (1 - ρ, 0)) :=
    image_mem_nhds_of_isInvertible hOqo hz1O (gqsm _ hz1O) (hgqinv _ hz1O) (hSqo.mem_nhds z1S)
  set hh₀ : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) := En.hh
  have Eτc : ContinuousAt (fun w : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) => Θ τ (gp (P w))) 0 := by
    have h1 : ContinuousAt (fun w : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) => gp (P w)) 0 :=
      (gpsm _ (Pfacts 0 hn0).1).continuousAt.comp Pc.continuousAt
    exact (Θcx τ).continuousAt.comp h1
  have Eτv : Θ τ (gp (P 0)) = gq (1 - ρ, 0) := Eτ0
  have hhs : ∀ᶠ w in 𝓝 (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))), ContDiffAt ℝ ∞ hh₀ w := by
    have h1 : ∀ᶠ w in 𝓝 (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))), Θ τ (gp (P w)) ∈ gq '' Sq :=
      Eτc.preimage_mem_nhds (Eτv.symm ▸ imq)
    filter_upwards [h1, nhds0 _ (half_pos hρ0)] with w hw hw2
    obtain ⟨u, ⟨huO, -, -⟩, he⟩ := hw
    have hn : ‖w‖ < ρ / 2 := mem_ball_zero_iff.mp hw2
    obtain ⟨p1, -, p3, -⟩ := Pfacts w hn
    have h2 : ContMDiffAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) I ∞ (fun w : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) => Θ τ (gp (P w))) w := by
      have h3 : ContMDiffAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) I ∞ (fun w : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) => gp (P w)) w :=
        (gpsm _ p1).comp w p3.contMDiffAt
      have h4 : ContMDiff I I ∞ (Θ τ) := Θs.comp (contMDiff_const.prodMk contMDiff_id)
      exact h4.contMDiffAt.comp w h3
    have h5 := contMDiffAt_invFunOn_of_isInvertible hOqo hgqi huO (gqsm _ huO) (hgqinv _ huO)
    rw [he] at h5
    have h6 := h5.comp w h2
    exact contDiffAt_snd.comp w (contMDiffAt_iff_contDiffAt.mp h6)
  exact hhs

theorem kk_smooth :
    ∀ᶠ w in 𝓝 (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))), ContDiffAt ℝ ∞ En.kk w := by
  set I := cobordismModel (k + 1) with hIdef
  have hpq : f p < f q := En.hpq
  have hfp0 : 0 < f p := En.hfp0
  have hfq1 : f q < 1 := En.hfq1
  have hm : l + m = k + 1 := En.dim
  set d := En.d
  have hd0 : 0 < d := En.d_pos
  set ρ := En.md.ρ
  have hρ0 : 0 < ρ := En.md.ρ_pos
  have hρd : ρ < d := En.md.ρ_lt
  have hρsq : 0 < ρ ^ 2 := pow_pos hρ0 2
  set gp : Model l m → c.total := En.gp
  set gq : Model l m → c.total := En.gq
  set Op : Set (Model l m) := En.Op
  set Oq : Set (Model l m) := En.Oq
  have hOpo : IsOpen Op := En.chart_p.isOpen
  have hOqo : IsOpen Oq := En.chart_q.isOpen
  have hgps : ContMDiffOn 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) ∞ gp Op := En.chart_p.smooth
  have hgqs : ContMDiffOn 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) ∞ gq Oq := En.chart_q.smooth
  have hgpi : InjOn gp Op := En.chart_p.injOn
  have hgpinv : ∀ u ∈ Op, (show Model l m →L[ℝ] (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
      mfderiv 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) gp u).IsInvertible := En.chart_p.invertible
  set F : Model l m → ℝ := En.md.F with hF
  set c₁ := En.md.c₁
  set c₂ := En.md.c₂
  have hc1a : c₁ < a := En.c₁_lt
  have hac2 : a < c₂ := En.lt_c₂
  set τ := En.md.τ
  have hτ0 : 0 < τ := En.md.τ_pos
  set e0 := En.md.e0
  have he00 : 0 < e0 := En.md.e0_pos
  set Θ : ℝ → c.total → c.total := En.levelFlow
  have Θs : ContMDiff (𝓘(ℝ).prod (cobordismModel (k + 1))) (cobordismModel (k + 1)) ∞ (uncurry Θ) :=
    En.contMDiff_levelFlow
  have Θcx : ∀ t, Continuous (Θ t) := En.continuous_levelFlow_point
  have Θinv : ∀ t y, Θ (-t) (Θ t y) = y := En.levelFlow_neg_levelFlow
  have c12 : c₁ + τ = c₂ := En.md.c₁_add_τ
  set P : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.P
  set Q : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.Q
  have Qc : Continuous Q := En.md.continuous_Q
  have P0 : P 0 = (ρ, 0) := En.md.P_zero
  have Q0' : Q 0 = (1 - ρ, 0) := En.md.Q_zero
  have Pfacts : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ < ρ / 2 →
      P w ∈ Op ∧ F (P w) = c₁ ∧ ContDiffAt ℝ ∞ P w ∧ (P w).1 ^ 2 + ‖w.2‖ ^ 2 ≤ d ^ 2 := En.P_facts
  have Qfacts : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ < ρ / 2 →
      Q w ∈ Oq ∧ F (Q w) = c₂ ∧ ContDiffAt ℝ ∞ Q w := En.Q_facts
  set E : ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → c.total := En.box with hE
  have hn0 : ‖(0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))‖ < ρ / 2 := by
    rw [norm_zero]
    linarith
  have hy0O : (ρ, 0) ∈ Op := P0 ▸ (Pfacts 0 hn0).1
  have Eτ0 : E (τ, 0) = gq (1 - ρ, 0) := En.box_τ
  have nhds0 : ∀ r : ℝ, 0 < r → ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)), w ∈ ball (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) r := fun _ hr =>
    Metric.ball_mem_nhds _ hr
  have gqsm : ∀ u ∈ Oq, ContMDiffAt 𝓘(ℝ, Model l m) I ∞ gq u := fun u hu =>
    hgqs.contMDiffAt (hOqo.mem_nhds hu)
  have gpsm : ∀ u ∈ Op, ContMDiffAt 𝓘(ℝ, Model l m) I ∞ gp u := fun u hu =>
    hgps.contMDiffAt (hOpo.mem_nhds hu)
  set Sp : Set (Model l m) := Op ∩ {u | ‖u.2‖ < ρ / 2 ∧ 0 < u.1}
  have hSpo : IsOpen Sp := hOpo.inter
    ((isOpen_lt continuous_snd.norm continuous_const).inter
      (isOpen_lt continuous_const continuous_fst))
  have y0S : (ρ, 0) ∈ Sp := ⟨hy0O, show ‖(0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)))‖ < ρ / 2 from hn0, hρ0⟩
  have imp : gp '' Sp ∈ 𝓝 (gp (ρ, 0)) :=
    image_mem_nhds_of_isInvertible hOpo hy0O (gpsm _ hy0O) (hgpinv _ hy0O) (hSpo.mem_nhds y0S)
  set kk₀ : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) := En.kk
  have Bτc : ContinuousAt (fun w : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) => Θ (-τ) (gq (Q w))) 0 := by
    have h1 : ContinuousAt (fun w : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) => gq (Q w)) 0 :=
      (gqsm _ (Qfacts 0 hn0).1).continuousAt.comp Qc.continuousAt
    exact (Θcx (-τ)).continuousAt.comp h1
  have Eτv : Θ τ (gp (P 0)) = gq (1 - ρ, 0) := Eτ0
  have Bτv : Θ (-τ) (gq (Q 0)) = gp (ρ, 0) := by
    rw [Q0', ← Eτv, Θinv, P0]
  have kks : ∀ᶠ w in 𝓝 (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))), ContDiffAt ℝ ∞ kk₀ w := by
    have h1 : ∀ᶠ w in 𝓝 (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))), Θ (-τ) (gq (Q w)) ∈ gp '' Sp :=
      Bτc.preimage_mem_nhds (Bτv.symm ▸ imp)
    filter_upwards [h1, nhds0 _ (half_pos hρ0)] with w hw hw2
    obtain ⟨u, ⟨huO, -, -⟩, he⟩ := hw
    have hn : ‖w‖ < ρ / 2 := mem_ball_zero_iff.mp hw2
    obtain ⟨q1, -, q3⟩ := Qfacts w hn
    have h2 : ContMDiffAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) I ∞ (fun w : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) => Θ (-τ) (gq (Q w))) w := by
      have h3 : ContMDiffAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) I ∞ (fun w : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) => gq (Q w)) w :=
        (gqsm _ q1).comp w q3.contMDiffAt
      have h4 : ContMDiff I I ∞ (Θ (-τ)) := Θs.comp (contMDiff_const.prodMk contMDiff_id)
      exact h4.contMDiffAt.comp w h3
    have h5 := contMDiffAt_invFunOn_of_isInvertible hOpo hgpi huO (gpsm _ huO) (hgpinv _ huO)
    rw [he] at h5
    have h6 := h5.comp w h2
    exact contDiffAt_snd.comp w (contMDiffAt_iff_contDiffAt.mp h6)
  exact kks

theorem kk_hh :
    ∀ᶠ w in 𝓝 (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))), En.kk (En.hh w) = w := by
  set d := En.d
  set ρ := En.md.ρ
  have hρ0 : 0 < ρ := En.md.ρ_pos
  set gp : Model l m → c.total := En.gp
  set gq : Model l m → c.total := En.gq
  set Op : Set (Model l m) := En.Op
  set Oq : Set (Model l m) := En.Oq
  have hgpi : InjOn gp Op := En.chart_p.injOn
  set F : Model l m → ℝ := En.md.F with hF
  set c₁ := En.md.c₁
  set τ := En.md.τ
  set h : c.total → ℝ := En.levelRate with hh
  set Θ : ℝ → c.total → c.total := En.levelFlow
  have Θinv : ∀ t y, Θ (-t) (Θ t y) = y := En.levelFlow_neg_levelFlow
  set P : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.P
  set Q : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.Q
  have Pfacts : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ < ρ / 2 →
      P w ∈ Op ∧ F (P w) = c₁ ∧ ContDiffAt ℝ ∞ P w ∧ (P w).1 ^ 2 + ‖w.2‖ ^ 2 ≤ d ^ 2 := En.P_facts
  have nhds0 : ∀ r : ℝ, 0 < r → ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)), w ∈ ball (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) r := fun _ hr =>
    Metric.ball_mem_nhds _ hr
  set ip := invFunOn gp Op
  have ipl : ∀ u ∈ Op, ip (gp u) = u := fun u hu => hgpi.leftInvOn_invFunOn hu
  set hh₀ : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) := En.hh
  set kk₀ : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) := En.kk
  have fwd : ∀ᶠ w in 𝓝 (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))), Θ τ (gp (P w)) = gq (Q (hh₀ w)) ∧ Q (hh₀ w) ∈ Oq := En.hh_fwd
  have kh : ∀ᶠ w in 𝓝 (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))), kk₀ (hh₀ w) = w := by
    filter_upwards [fwd, nhds0 _ (half_pos hρ0)] with w hw hw2
    have hn : ‖w‖ < ρ / 2 := mem_ball_zero_iff.mp hw2
    change (ip (Θ (-τ) (gq (Q (hh₀ w))))).2 = w
    rw [← hw.1, Θinv, ipl _ (Pfacts w hn).1]
    rfl
  exact kh

theorem hh_kk :
    ∀ᶠ w in 𝓝 (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))), En.hh (En.kk w) = w := by
  set ρ := En.md.ρ
  have hρ0 : 0 < ρ := En.md.ρ_pos
  set gp : Model l m → c.total := En.gp
  set gq : Model l m → c.total := En.gq
  set Op : Set (Model l m) := En.Op
  set Oq : Set (Model l m) := En.Oq
  have hgqi : InjOn gq Oq := En.chart_q.injOn
  set F : Model l m → ℝ := En.md.F with hF
  set c₂ := En.md.c₂
  set τ := En.md.τ
  set h : c.total → ℝ := En.levelRate with hh
  set Θ : ℝ → c.total → c.total := En.levelFlow
  have Θ0 : ∀ y, Θ 0 y = y := En.levelFlow_zero
  have Θg : ∀ s t y, Θ s (Θ t y) = Θ (s + t) y := En.levelFlow_levelFlow
  set P : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.P
  set Q : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.Q
  have Qfacts : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ < ρ / 2 →
      Q w ∈ Oq ∧ F (Q w) = c₂ ∧ ContDiffAt ℝ ∞ Q w := En.Q_facts
  have nhds0 : ∀ r : ℝ, 0 < r → ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)), w ∈ ball (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) r := fun _ hr =>
    Metric.ball_mem_nhds _ hr
  set iq := invFunOn gq Oq
  have iql : ∀ u ∈ Oq, iq (gq u) = u := fun u hu => hgqi.leftInvOn_invFunOn hu
  set hh₀ : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) := En.hh
  set kk₀ : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) := En.kk
  have bwd : ∀ᶠ w in 𝓝 (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))), Θ (-τ) (gq (Q w)) = gp (P (kk₀ w)) ∧ P (kk₀ w) ∈ Op := En.kk_bwd
  have hk : ∀ᶠ w in 𝓝 (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))), hh₀ (kk₀ w) = w := by
    filter_upwards [bwd, nhds0 _ (half_pos hρ0)] with w hw hw2
    have hn : ‖w‖ < ρ / 2 := mem_ball_zero_iff.mp hw2
    change (iq (Θ τ (gp (P (kk₀ w))))).2 = w
    rw [← hw.1, Θg, add_neg_cancel, Θ0, iql _ (Qfacts w hn).1]
    rfl
  exact hk

theorem det_fderiv_hh_ne_zero :
    LinearMap.det
      ((fderiv ℝ En.hh 0) : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) ≠ 0 := by
  set h : c.total → ℝ := En.levelRate with hh
  set hh₀ : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) := En.hh
  set kk₀ : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) := En.kk
  have hh0 : hh₀ 0 = 0 := En.hh_zero
  have hhs : ∀ᶠ w in 𝓝 (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))), ContDiffAt ℝ ∞ hh₀ w := En.hh_smooth
  have kks : ∀ᶠ w in 𝓝 (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))), ContDiffAt ℝ ∞ kk₀ w := En.kk_smooth
  have kh : ∀ᶠ w in 𝓝 (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))), kk₀ (hh₀ w) = w := En.kk_hh
  set M0 := fderiv ℝ hh₀ 0
  set N0 := fderiv ℝ kk₀ 0
  have hhd : HasFDerivAt hh₀ M0 0 := (hhs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have kkd : HasFDerivAt kk₀ N0 0 := (kks.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have NM : N0.comp M0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := by
    have h1 : HasFDerivAt (kk₀ ∘ hh₀) (N0.comp M0) 0 :=
      HasFDerivAt.comp 0 (show HasFDerivAt kk₀ N0 (hh₀ 0) from hh0.symm ▸ kkd) hhd
    have h2 : HasFDerivAt (kk₀ ∘ hh₀) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) 0 :=
      (hasFDerivAt_id (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)))).congr_of_eventuallyEq kh
    exact h1.unique h2
  have Mdet : LinearMap.det
      (M0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) ≠ 0 := by
    intro h
    have e := congrArg (fun T : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →L[ℝ] _ =>
      LinearMap.det (T : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →ₗ[ℝ] _)) NM
    change LinearMap.det (N0.toLinearMap.comp M0.toLinearMap) =
      LinearMap.det (LinearMap.id : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →ₗ[ℝ] _)
      at e
    rw [LinearMap.det_comp, h, mul_zero, LinearMap.det_id] at e
    exact zero_ne_one e
  exact Mdet

theorem gp_scaled_mem :
    ∀ v0 : Model l m, v0.2.1 = 0 → v0.1 < En.d → v0.1 ^ 2 + ‖v0.2.2‖ ^ 2 ≤ En.d ^ 2 → ∀ t ≤ (0 : ℝ),
      (Real.exp t * v0.1, (0 : EuclideanSpace ℝ (Fin l)), Real.exp t • v0.2.2) ∈ En.Op := by
  have hpq : f p < f q := En.hpq
  have hfp0 : 0 < f p := En.hfp0
  have hfq1 : f q < 1 := En.hfq1
  have hm : l + m = k + 1 := En.dim
  set d := En.d
  have hd0 : 0 < d := En.d_pos
  set ρ := En.md.ρ
  have hρ0 : 0 < ρ := En.md.ρ_pos
  have hρd : ρ < d := En.md.ρ_lt
  have hρsq : 0 < ρ ^ 2 := pow_pos hρ0 2
  set Op : Set (Model l m) := En.Op
  set c₁ := En.md.c₁
  set c₂ := En.md.c₂
  have hc1a : c₁ < a := En.c₁_lt
  have hac2 : a < c₂ := En.lt_c₂
  set τ := En.md.τ
  have hτ0 : 0 < τ := En.md.τ_pos
  set e0 := En.md.e0
  have he00 : 0 < e0 := En.md.e0_pos
  set h : c.total → ℝ := En.levelRate with hh
  have c12 : c₁ + τ = c₂ := En.md.c₁_add_τ
  set rw₀ := En.boxRadius
  have hrw₀ : 0 < rw₀ := En.boxRadius_pos
  have gpR : ∀ v0 : Model l m, v0.2.1 = 0 → v0.1 < d → v0.1 ^ 2 + ‖v0.2.2‖ ^ 2 ≤ d ^ 2 → ∀ t ≤ (0 : ℝ),
      (Real.exp t * v0.1, (0 : EuclideanSpace ℝ (Fin l)), Real.exp t • v0.2.2) ∈ Op := by
    intro v0 h1 h2 h3 t ht
    have he : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr ht
    refine En.mem_Op _ ?_ ?_ ?_
    · change Real.exp t * v0.1 < d
      rcases le_total v0.1 0 with h | h
      · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h).trans_lt hd0
      · exact (mul_le_of_le_one_left h he).trans_lt h2
    · change ‖(0 : EuclideanSpace ℝ (Fin l))‖ ≤ d
      rw [norm_zero]
      exact hd0.le
    · change (Real.exp t * v0.1) ^ 2 + ‖Real.exp t • v0.2.2‖ ^ 2 ≤ d ^ 2
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        show (Real.exp t * v0.1) ^ 2 + (Real.exp t * ‖v0.2.2‖) ^ 2 =
          Real.exp t ^ 2 * (v0.1 ^ 2 + ‖v0.2.2‖ ^ 2) by ring]
      exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (Real.exp_pos _).le he)).trans h3
  exact gpR

theorem gp_curve :
    ∀ v0 : Model l m, v0.2.1 = 0 → v0.1 < En.d → v0.1 ^ 2 + ‖v0.2.2‖ ^ 2 ≤ En.d ^ 2 → ∀ t ≤ (0 : ℝ),
      HasMFDerivAt 𝓘(ℝ) (cobordismModel (k + 1)) (fun t => En.gp (Real.exp t * v0.1, 0, Real.exp t • v0.2.2)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (ξ.toFun (En.gp (Real.exp t * v0.1, 0, Real.exp t • v0.2.2)))) := by
  set I := cobordismModel (k + 1) with hIdef
  have hm : l + m = k + 1 := En.dim
  set d := En.d
  set v := En.v
  have hv0 : ∀ s ≤ d, v s = s := En.v_low
  set gp : Model l m → c.total := En.gp
  set Op : Set (Model l m) := En.Op
  have hOpo : IsOpen Op := En.chart_p.isOpen
  have hgps : ContMDiffOn 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) ∞ gp Op := En.chart_p.smooth
  have gpη : ∀ u ∈ Op, mfderiv 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) gp u (modelField v u) = ξ.toFun (gp u) :=
    En.chart_p.field
  have gpsm : ∀ u ∈ Op, ContMDiffAt 𝓘(ℝ, Model l m) I ∞ gp u := fun u hu =>
    hgps.contMDiffAt (hOpo.mem_nhds hu)
  have gpR : ∀ v0 : Model l m, v0.2.1 = 0 → v0.1 < d → v0.1 ^ 2 + ‖v0.2.2‖ ^ 2 ≤ d ^ 2 → ∀ t ≤ (0 : ℝ),
      (Real.exp t * v0.1, (0 : EuclideanSpace ℝ (Fin l)), Real.exp t • v0.2.2) ∈ Op := En.gp_scaled_mem
  have gpcurve : ∀ v0 : Model l m, v0.2.1 = 0 → v0.1 < d → v0.1 ^ 2 + ‖v0.2.2‖ ^ 2 ≤ d ^ 2 → ∀ t ≤ (0 : ℝ),
      HasMFDerivAt 𝓘(ℝ) I (fun t => gp (Real.exp t * v0.1, 0, Real.exp t • v0.2.2)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (ξ.toFun (gp (Real.exp t * v0.1, 0, Real.exp t • v0.2.2)))) := by
    intro v0 h1 h2 h3 t ht
    have hm := gpR v0 h1 h2 h3 t ht
    have hcur : HasDerivAt (fun t => ((Real.exp t * v0.1, (0 : EuclideanSpace ℝ (Fin l)),
        Real.exp t • v0.2.2) : Model l m)) (Real.exp t * v0.1, 0, Real.exp t • v0.2.2) t :=
      ((Real.hasDerivAt_exp t).mul_const v0.1).prodMk
        ((hasDerivAt_const t _).prodMk ((Real.hasDerivAt_exp t).smul_const v0.2.2))
    have hgd := ((gpsm _ hm).mdifferentiableAt (by simp)).hasMFDerivAt
    refine (hgd.comp t hcur.hasFDerivAt.hasMFDerivAt).congr_mfderiv ?_
    refine ContinuousLinearMap.ext_ring ?_
    set u : Model l m := (Real.exp t * v0.1, 0, Real.exp t • v0.2.2) with hu
    change mfderiv 𝓘(ℝ, Model l m) I gp u ((1 : ℝ) • u) = (1 : ℝ) • ξ.toFun (gp u)
    rw [one_smul, one_smul]
    have e : u = modelField v u := by
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · change u.1 = v u.1
        rw [hv0 _ (En.lt_of_mem_Op _ hm).le]
      · change (0 : EuclideanSpace ℝ (Fin l)) = -0
        rw [neg_zero]
    exact (congrArg (mfderiv 𝓘(ℝ, Model l m) I gp u) e).trans (gpη u hm)
  exact gpcurve

theorem gp_mem_rightHandSet :
    ∀ v0 : Model l m, v0.2.1 = 0 → v0.1 < En.d → v0.1 ^ 2 + ‖v0.2.2‖ ^ 2 ≤ En.d ^ 2 →
      En.gp v0 ∈ ξ.rightHandSet p := by
  set I := cobordismModel (k + 1) with hIdef
  set x := En.x
  set d := En.d
  have hd0 : 0 < d := En.d_pos
  set gp : Model l m → c.total := En.gp
  set Op : Set (Model l m) := En.Op
  have hOpo : IsOpen Op := En.chart_p.isOpen
  have hgps : ContMDiffOn 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) ∞ gp Op := En.chart_p.smooth
  set h : c.total → ℝ := En.levelRate with hh
  have gpsm : ∀ u ∈ Op, ContMDiffAt 𝓘(ℝ, Model l m) I ∞ gp u := fun u hu =>
    hgps.contMDiffAt (hOpo.mem_nhds hu)
  have gpcurve : ∀ v0 : Model l m, v0.2.1 = 0 → v0.1 < d → v0.1 ^ 2 + ‖v0.2.2‖ ^ 2 ≤ d ^ 2 → ∀ t ≤ (0 : ℝ),
      HasMFDerivAt 𝓘(ℝ) I (fun t => gp (Real.exp t * v0.1, 0, Real.exp t • v0.2.2)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (ξ.toFun (gp (Real.exp t * v0.1, 0, Real.exp t • v0.2.2)))) := En.gp_curve
  have gpR' : ∀ v0 : Model l m, v0.2.1 = 0 → v0.1 < d → v0.1 ^ 2 + ‖v0.2.2‖ ^ 2 ≤ d ^ 2 →
      gp v0 ∈ ξ.rightHandSet p := by
    intro v0 h1 h2 h3
    refine ⟨fun t => gp (Real.exp t * v0.1, 0, Real.exp t • v0.2.2), ?_,
      fun t ht => (gpcurve v0 h1 h2 h3 t ht).hasMFDerivWithinAt, ?_⟩
    · change gp (Real.exp 0 * v0.1, 0, Real.exp 0 • v0.2.2) = gp v0
      rw [Real.exp_zero, one_mul, one_smul, ← h1]
    · have h0O : (0 : Model l m) ∈ Op := by
        refine En.mem_Op _ hd0 ?_ ?_
        · change ‖(0 : EuclideanSpace ℝ (Fin l))‖ ≤ d
          rw [norm_zero]
          exact hd0.le
        · change (0 : ℝ) ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin m))‖ ^ 2 ≤ d ^ 2
          rw [norm_zero, zero_pow two_ne_zero, add_zero]
          exact sq_nonneg d
      have hg0 : gp 0 = p := En.gp_zero
      have hc : Tendsto (fun t : ℝ => ((Real.exp t * v0.1, (0 : EuclideanSpace ℝ (Fin l)),
          Real.exp t • v0.2.2) : Model l m)) atBot (𝓝 0) := by
        have h := (Real.tendsto_exp_atBot.mul_const v0.1).prodMk_nhds
          ((tendsto_const_nhds (x := (0 : EuclideanSpace ℝ (Fin l))) (f := atBot)).prodMk_nhds
            (Real.tendsto_exp_atBot.smul_const v0.2.2))
        rwa [zero_mul, zero_smul] at h
      rw [← hg0]
      exact (gpsm 0 h0O).continuousAt.tendsto.comp hc
  exact gpR'

theorem gq_curve :
    ∀ (σ : ℝ) (y : EuclideanSpace ℝ (Fin l)), 0 ≤ σ → σ < En.d →
      σ ^ 2 + ‖y‖ ^ 2 ≤ En.d ^ 2 → ∀ t, 0 ≤ t →
      (1 - Real.exp (-t) * σ, Real.exp (-t) • y, (0 : EuclideanSpace ℝ (Fin m))) ∈ En.Oq ∧
      HasMFDerivAt 𝓘(ℝ) (cobordismModel (k + 1)) (fun t => En.gq (1 - Real.exp (-t) * σ, Real.exp (-t) • y, 0)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (ξ.toFun (En.gq (1 - Real.exp (-t) * σ, Real.exp (-t) • y, 0)))) := by
  set I := cobordismModel (k + 1) with hIdef
  have hpq : f p < f q := En.hpq
  have hfp0 : 0 < f p := En.hfp0
  have hfq1 : f q < 1 := En.hfq1
  have hm : l + m = k + 1 := En.dim
  set d := En.d
  have hd0 : 0 < d := En.d_pos
  set v := En.v
  have hv1 : ∀ s, 1 - d ≤ s → v s = 1 - s := En.v_high
  set ρ := En.md.ρ
  have hρ0 : 0 < ρ := En.md.ρ_pos
  have hρd : ρ < d := En.md.ρ_lt
  have hρsq : 0 < ρ ^ 2 := pow_pos hρ0 2
  set gq : Model l m → c.total := En.gq
  set Oq : Set (Model l m) := En.Oq
  have hOqo : IsOpen Oq := En.chart_q.isOpen
  have hgqs : ContMDiffOn 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) ∞ gq Oq := En.chart_q.smooth
  have gqη : ∀ u ∈ Oq, mfderiv 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) gq u (modelField v u) = ξ.toFun (gq u) :=
    En.chart_q.field
  set c₁ := En.md.c₁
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
  have gqsm : ∀ u ∈ Oq, ContMDiffAt 𝓘(ℝ, Model l m) I ∞ gq u := fun u hu =>
    hgqs.contMDiffAt (hOqo.mem_nhds hu)
  have gqcurve : ∀ (σ : ℝ) (y : EuclideanSpace ℝ (Fin l)), 0 ≤ σ → σ < d →
      σ ^ 2 + ‖y‖ ^ 2 ≤ d ^ 2 → ∀ t, 0 ≤ t →
      (1 - Real.exp (-t) * σ, Real.exp (-t) • y, (0 : EuclideanSpace ℝ (Fin m))) ∈ Oq ∧
      HasMFDerivAt 𝓘(ℝ) I (fun t => gq (1 - Real.exp (-t) * σ, Real.exp (-t) • y, 0)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (ξ.toFun (gq (1 - Real.exp (-t) * σ, Real.exp (-t) • y, 0)))) := by
    intro σ y hσ hσd hn t ht
    have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
    have he0' : 0 < Real.exp (-t) := Real.exp_pos _
    set u : Model l m := (1 - Real.exp (-t) * σ, Real.exp (-t) • y, 0) with hu
    have hu1 : 1 - d < u.1 := by
      change 1 - d < 1 - Real.exp (-t) * σ
      have := mul_le_of_le_one_left hσ he
      linarith
    have hm : u ∈ Oq := by
      refine En.mem_Oq _ hu1 ?_ ?_
      · change (1 - Real.exp (-t) * σ - 1) ^ 2 + ‖Real.exp (-t) • y‖ ^ 2 ≤ d ^ 2
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos he0',
          show (1 - Real.exp (-t) * σ - 1) ^ 2 + (Real.exp (-t) * ‖y‖) ^ 2 =
            Real.exp (-t) ^ 2 * (σ ^ 2 + ‖y‖ ^ 2) by ring]
        refine (mul_le_of_le_one_left (by positivity) ?_).trans hn
        exact pow_le_one₀ he0'.le he
      · change ‖(0 : EuclideanSpace ℝ (Fin m))‖ ≤ d
        rw [norm_zero]
        exact hd0.le
    have hex : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
      have := (hasDerivAt_id t).neg.exp
      simpa using this
    have hcur : HasDerivAt (fun t => ((1 - Real.exp (-t) * σ, Real.exp (-t) • y,
        (0 : EuclideanSpace ℝ (Fin m))) : Model l m))
        (-(-Real.exp (-t) * σ), -Real.exp (-t) • y, 0) t :=
      ((hex.mul_const σ).const_sub 1).prodMk ((hex.smul_const y).prodMk (hasDerivAt_const t _))
    have hgd := ((gqsm _ hm).mdifferentiableAt (by simp)).hasMFDerivAt
    refine ⟨hm, (hgd.comp t hcur.hasFDerivAt.hasMFDerivAt).congr_mfderiv ?_⟩
    refine ContinuousLinearMap.ext_ring ?_
    change mfderiv 𝓘(ℝ, Model l m) I gq u ((1 : ℝ) •
      ((-(-Real.exp (-t) * σ), -Real.exp (-t) • y, 0) : Model l m)) = (1 : ℝ) • ξ.toFun (gq u)
    rw [one_smul, one_smul]
    have e : ((-(-Real.exp (-t) * σ), -Real.exp (-t) • y, 0) : Model l m) = modelField v u := by
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · change -(-Real.exp (-t) * σ) = v u.1
        rw [hv1 _ hu1.le]
        change _ = 1 - (1 - Real.exp (-t) * σ)
        ring
      · change -Real.exp (-t) • y = -(Real.exp (-t) • y)
        rw [neg_smul]
    exact (congrArg (mfderiv 𝓘(ℝ, Model l m) I gq u) e).trans (gqη u hm)
  exact gqcurve

theorem gq_mem_leftHandSet :
    ∀ (σ : ℝ) (y : EuclideanSpace ℝ (Fin l)), 0 ≤ σ → σ < En.d →
      σ ^ 2 + ‖y‖ ^ 2 ≤ En.d ^ 2 → En.gq (1 - σ, y, 0) ∈ ξ.leftHandSet q := by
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
  set gq : Model l m → c.total := En.gq
  set Oq : Set (Model l m) := En.Oq
  have hOqo : IsOpen Oq := En.chart_q.isOpen
  have hgqs : ContMDiffOn 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) ∞ gq Oq := En.chart_q.smooth
  set c₁ := En.md.c₁
  set c₂ := En.md.c₂
  have hc1a : c₁ < a := En.c₁_lt
  have hac2 : a < c₂ := En.lt_c₂
  set τ := En.md.τ
  have hτ0 : 0 < τ := En.md.τ_pos
  set e0 := En.md.e0
  have he00 : 0 < e0 := En.md.e0_pos
  set h : c.total → ℝ := En.levelRate with hh
  have c12 : c₁ + τ = c₂ := En.md.c₁_add_τ
  set rw₀ := En.boxRadius
  have hrw₀ : 0 < rw₀ := En.boxRadius_pos
  have gqsm : ∀ u ∈ Oq, ContMDiffAt 𝓘(ℝ, Model l m) I ∞ gq u := fun u hu =>
    hgqs.contMDiffAt (hOqo.mem_nhds hu)
  have gqcurve : ∀ (σ : ℝ) (y : EuclideanSpace ℝ (Fin l)), 0 ≤ σ → σ < d →
      σ ^ 2 + ‖y‖ ^ 2 ≤ d ^ 2 → ∀ t, 0 ≤ t →
      (1 - Real.exp (-t) * σ, Real.exp (-t) • y, (0 : EuclideanSpace ℝ (Fin m))) ∈ Oq ∧
      HasMFDerivAt 𝓘(ℝ) I (fun t => gq (1 - Real.exp (-t) * σ, Real.exp (-t) • y, 0)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (ξ.toFun (gq (1 - Real.exp (-t) * σ, Real.exp (-t) • y, 0)))) := En.gq_curve
  have gqL : ∀ (σ : ℝ) (y : EuclideanSpace ℝ (Fin l)), 0 ≤ σ → σ < d →
      σ ^ 2 + ‖y‖ ^ 2 ≤ d ^ 2 → gq (1 - σ, y, 0) ∈ ξ.leftHandSet q := by
    intro σ y hσ hσd hn
    refine ⟨fun t => gq (1 - Real.exp (-t) * σ, Real.exp (-t) • y, 0), ?_,
      fun t ht => (gqcurve σ y hσ hσd hn t ht).2.hasMFDerivWithinAt, ?_⟩
    · change gq (1 - Real.exp (-0) * σ, Real.exp (-0) • y, 0) = _
      rw [neg_zero, Real.exp_zero, one_mul, one_smul]
    · have h1O : ((1, 0) : Model l m) ∈ Oq := by
        refine En.mem_Oq _ (show 1 - d < 1 by linarith) ?_ ?_
        · change ((1 : ℝ) - 1) ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin l))‖ ^ 2 ≤ d ^ 2
          rw [norm_zero, sub_self, zero_pow two_ne_zero, add_zero]
          exact sq_nonneg d
        · change ‖(0 : EuclideanSpace ℝ (Fin m))‖ ≤ d
          rw [norm_zero]
          exact hd0.le
      have hg1 : gq (1, 0) = q := En.gq_one
      have hc : Tendsto (fun t : ℝ => ((1 - Real.exp (-t) * σ, Real.exp (-t) • y,
          (0 : EuclideanSpace ℝ (Fin m))) : Model l m)) atTop (𝓝 (1, 0)) := by
        have h := (((Real.tendsto_exp_neg_atTop_nhds_zero.mul_const σ).const_sub 1).prodMk_nhds
          ((Real.tendsto_exp_neg_atTop_nhds_zero.smul_const y).prodMk_nhds
            (tendsto_const_nhds (x := (0 : EuclideanSpace ℝ (Fin m))) (f := atTop))))
        rwa [zero_mul, sub_zero, zero_smul] at h
      rw [← hg1]
      exact (gqsm _ h1O).continuousAt.tendsto.comp hc
  exact gqL

end Ends

end Novikov.SmoothCobordism.Cancel
