module

public import Novikov.SmoothCobordism.Cancel.StraightenTransition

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

theorem transverse :
    Injective ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin l)) (EuclideanSpace ℝ (Fin m))).comp
      ((fderiv ℝ En.hh 0).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin l)) (EuclideanSpace ℝ (Fin m))))) := by
  set I := cobordismModel (k + 1) with hIdef
  obtain ⟨hpc, hip⟩ := En.hp
  obtain ⟨hqc, hiq⟩ := En.hq
  set b₀ := En.b₀
  set b₁ := En.b₁
  have hb₀ : 0 < b₀ := En.hb₀
  have hpa : b₀ < f p ∧ f p < a := En.hpa
  have hqa : a < f q ∧ f q < b₁ := En.hqa
  have hb₁ : b₁ < 1 := En.hb₁
  have honly : ∀ r ∈ f.criticalPoints, f r ∈ Icc b₀ b₁ → r = p ∨ r = q := En.honly
  have hpq : f p < f q := En.hpq
  have hfp0 : 0 < f p := En.hfp0
  have hfq1 : f q < 1 := En.hfq1
  have hm : l + m = k + 1 := En.dim
  set x := En.x
  set x0 := L.incl x with hx0def
  have hx : L.incl ⁻¹' ξ.rightHandSet p ∩ L.incl ⁻¹' ξ.leftHandSet q = {x} := En.hx
  have hxS : x ∈ L.incl ⁻¹' ξ.rightHandSet p ∩ L.incl ⁻¹' ξ.leftHandSet q := by
    rw [hx]
    rfl
  have hx0R : x0 ∈ ξ.rightHandSet p := hxS.1
  have hx0L : x0 ∈ ξ.leftHandSet q := hxS.2
  set d := En.d
  have hd0 : 0 < d := En.d_pos
  set v := En.v
  set ρ := En.md.ρ
  have hρ0 : 0 < ρ := En.md.ρ_pos
  have hρd : ρ < d := En.md.ρ_lt
  have hρ2 : ρ ^ 2 ≤ d ^ 2 := En.md.ρ_sq_le
  have hρsq : 0 < ρ ^ 2 := pow_pos hρ0 2
  set gp : Model l m → c.total := En.gp
  set gq : Model l m → c.total := En.gq
  set Op : Set (Model l m) := En.Op
  set Oq : Set (Model l m) := En.Oq
  have hOpo : IsOpen Op := En.chart_p.isOpen
  have hgps : ContMDiffOn 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) ∞ gp Op := En.chart_p.smooth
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
  have hτ : τ = c₂ - c₁ := rfl
  have hτ0 : 0 < τ := En.md.τ_pos
  set e0 := En.md.e0
  have he00 : 0 < e0 := En.md.e0_pos
  set κ : ℝ → ℝ := En.md.κ
  set h : c.total → ℝ := En.levelRate with hh
  have hsm : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ h := En.contMDiff_levelRate
  set Θ : ℝ → c.total → c.total := En.levelFlow
  have Θs : ContMDiff (𝓘(ℝ).prod (cobordismModel (k + 1))) (cobordismModel (k + 1)) ∞ (uncurry Θ) :=
    En.contMDiff_levelFlow
  have Θ0 : ∀ y, Θ 0 y = y := En.levelFlow_zero
  have Θg : ∀ s t y, Θ s (Θ t y) = Θ (s + t) y := En.levelFlow_levelFlow
  have Θinv : ∀ t y, Θ (-t) (Θ t y) = y := En.levelFlow_neg_levelFlow
  have Θlevel : ∀ y t, f y ∈ Icc (c₁ - e0) (c₂ + e0) → f y + t ∈ Icc (c₁ - e0) (c₂ + e0) →
      f (Θ t y) = f y + t := En.value_levelFlow
  set Φ := Rearrange.flow ξ
  have band : ∀ y, f y ∈ Icc c₁ c₂ → f y ∈ Ioo (0 : ℝ) 1 ∧ f y ∈ Icc (c₁ - e0) (c₂ + e0) ∧
      κ (f y) = 1 := En.band
  have Θorbit : ∀ y t, f y ∈ Icc c₁ c₂ → f y + t ∈ Icc c₁ c₂ → ∃ s, Θ t y = Φ s y :=
    En.exists_levelFlow_eq_flow
  have flowR : ∀ y t, f y ∈ Ioo (0 : ℝ) 1 → y ∈ ξ.rightHandSet p → Φ t y ∈ ξ.rightHandSet p :=
    fun y t hy hr => mem_rightHandSet_flow ξ En.hpc hy hr t
  have flowL : ∀ y t, f y ∈ Ioo (0 : ℝ) 1 → y ∈ ξ.leftHandSet q → Φ t y ∈ ξ.leftHandSet q :=
    fun y t hy hl => mem_leftHandSet_flow ξ En.hqc hy hl t
  have c1band : c₁ ∈ Icc (c₁ - e0) (c₂ + e0) := En.md.c₁_mem_band
  have c12 : c₁ + τ = c₂ := En.md.c₁_add_τ
  set P : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.P
  set Q : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.Q
  have P0 : P 0 = (ρ, 0) := En.md.P_zero
  have Pfacts : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ < ρ / 2 →
      P w ∈ Op ∧ F (P w) = c₁ ∧ ContDiffAt ℝ ∞ P w ∧ (P w).1 ^ 2 + ‖w.2‖ ^ 2 ≤ d ^ 2 := En.P_facts
  have Qfacts : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ < ρ / 2 →
      Q w ∈ Oq ∧ F (Q w) = c₂ ∧ ContDiffAt ℝ ∞ Q w := En.Q_facts
  have hn0 : ‖(0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))‖ < ρ / 2 := by
    rw [norm_zero]
    linarith
  have y0Θ : gp (ρ, 0) = Θ (c₁ - a) x0 := En.gp_eq_levelFlow
  set rw₀ := En.boxRadius
  have hrw₀ : 0 < rw₀ := En.boxRadius_pos
  have nhds0 : ∀ r : ℝ, 0 < r → ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)), w ∈ ball (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) r := fun _ hr =>
    Metric.ball_mem_nhds _ hr
  have gpsm : ∀ u ∈ Op, ContMDiffAt 𝓘(ℝ, Model l m) I ∞ gp u := fun u hu =>
    hgps.contMDiffAt (hOpo.mem_nhds hu)
  set hh₀ : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) := En.hh
  set kk₀ : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) := En.kk
  have bwd : ∀ᶠ w in 𝓝 (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))), Θ (-τ) (gq (Q w)) = gp (P (kk₀ w)) ∧ P (kk₀ w) ∈ Op := En.kk_bwd
  have hh0 : hh₀ 0 = 0 := En.hh_zero
  have kk0 : kk₀ 0 = 0 := En.kk_zero
  have hhs : ∀ᶠ w in 𝓝 (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))), ContDiffAt ℝ ∞ hh₀ w := En.hh_smooth
  have kks : ∀ᶠ w in 𝓝 (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))), ContDiffAt ℝ ∞ kk₀ w := En.kk_smooth
  have kkc : ContinuousAt kk₀ 0 := kks.self_of_nhds.continuousAt
  have kh : ∀ᶠ w in 𝓝 (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))), kk₀ (hh₀ w) = w := En.kk_hh
  have hk : ∀ᶠ w in 𝓝 (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))), hh₀ (kk₀ w) = w := En.hh_kk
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
  have MN : M0.comp N0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := by
    have h1 : HasFDerivAt (hh₀ ∘ kk₀) (M0.comp N0) 0 :=
      HasFDerivAt.comp 0 (show HasFDerivAt hh₀ M0 (kk₀ 0) from kk0.symm ▸ hhd) kkd
    have h2 : HasFDerivAt (hh₀ ∘ kk₀) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) 0 :=
      (hasFDerivAt_id (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)))).congr_of_eventuallyEq hk
    exact h1.unique h2
  have NMv : ∀ w, N0 (M0 w) = w := fun w => DFunLike.congr_fun NM w
  have MNv : ∀ w, M0 (N0 w) = w := fun w => DFunLike.congr_fun MN w
  have Minj : Injective M0 := fun a b h => by rw [← NMv a, ← NMv b, h]
  have gpR' : ∀ v0 : Model l m, v0.2.1 = 0 → v0.1 < d → v0.1 ^ 2 + ‖v0.2.2‖ ^ 2 ≤ d ^ 2 →
      gp v0 ∈ ξ.rightHandSet p := En.gp_mem_rightHandSet
  have gqL : ∀ (σ : ℝ) (y : EuclideanSpace ℝ (Fin l)), 0 ≤ σ → σ < d →
      σ ^ 2 + ‖y‖ ^ 2 ≤ d ^ 2 → gq (1 - σ, y, 0) ∈ ξ.leftHandSet q := En.gq_mem_leftHandSet
  set i₁ := ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin l)) (EuclideanSpace ℝ (Fin m))
  set i₂ := ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin l)) (EuclideanSpace ℝ (Fin m))
  set p₂ := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin l)) (EuclideanSpace ℝ (Fin m))
  have zz : Injective (p₂.comp (M0.comp i₂)) := by
    by_cases hl0 : l = 0
    · intro a b hab
      have : IsEmpty (Fin l) := by
        rw [hl0]
        infer_instance
      have e : M0 (i₂ a) = M0 (i₂ b) := Prod.ext (Subsingleton.elim _ _) hab
      exact congrArg Prod.snd (Minj e)
    by_cases hm0 : m = 0
    · intro a b _
      have : IsEmpty (Fin m) := by
        rw [hm0]
        infer_instance
      exact Subsingleton.elim _ _
    have hreg₁ : ∀ r ∈ f.criticalPoints, r ≠ p → f r ≤ a →
        ¬(ξ.rightHandSet p ∩ ξ.leftHandSet r).Nonempty := by
      rintro r hr hrp hra ⟨y, hy1, hy2⟩
      have h1 := le_value_of_mem_rightHandSet ξ hy1
      have h2 := value_le_of_mem_leftHandSet ξ hy2
      rcases honly r hr ⟨(hpa.1.trans_le (h1.trans h2)).le,
        hra.trans (hqa.1.trans hqa.2).le⟩ with h | h
      · exact hrp h
      · rw [h] at hra
        exact absurd hra (not_le.mpr hqa.1)
    have hreg₂ : ∀ r ∈ f.criticalPoints, r ≠ q → a ≤ f r →
        ¬(ξ.rightHandSet r ∩ ξ.leftHandSet q).Nonempty := by
      rintro r hr hrq' har ⟨y, hy1, hy2⟩
      have h1 := le_value_of_mem_rightHandSet ξ hy1
      have h2 := value_le_of_mem_leftHandSet ξ hy2
      rcases honly r hr ⟨(hpa.1.trans (hpa.2.trans_le har)).le,
        (h1.trans h2).trans hqa.2.le⟩ with h | h
      · rw [h] at har
        exact absurd har (not_le.mpr hpa.2)
      · exact hrq' h
    obtain ⟨i, hi, hir, -⟩ := ξ.exists_rightHandSphere (p := p) (l := l) ⟨hpc, hip⟩ (by omega) L
      (hqa.1.trans (hqa.2.trans hb₁)) hpa.2 hreg₁
    obtain ⟨j, hj, hjr, -⟩ := ξ.exists_leftHandSphere (p := q) (l := l + 1) ⟨hqc, hiq⟩
      (by omega) (by omega) L (hb₀.trans (hpa.1.trans hpa.2)) hqa.1 hreg₂
    obtain ⟨yi, hyi⟩ : x ∈ range i := by
      rw [hir]
      exact hxS.1
    obtain ⟨zj, hzj⟩ : x ∈ range j := by
      rw [hjr]
      exact hxS.2
    have htr := En.htransverse hx0R hx0L i j hi hj hir hjr yi zj hyi hzj
    obtain ⟨rΛ, hrΛ, hΛ⟩ : ∃ r > (0 : ℝ), r ≤ ρ / 2 ∧ r ≤ rw₀ := by
      exact ⟨min (ρ / 2) rw₀, lt_min (half_pos hρ0) hrw₀, min_le_left _ _, min_le_right _ _⟩
    set W0 : Opens (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := ⟨ball 0 rΛ, isOpen_ball⟩ with hW0
    have w0mem : (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) ∈ W0 := mem_ball_self hrΛ
    set Λ0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → c.total := fun w => Θ (a - c₁) (gp (P w)) with hΛ0
    have Λ0s : ∀ w ∈ ball (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) rΛ, ContMDiffAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) I ∞ Λ0 w := by
      intro w hw
      have hn : ‖w‖ < ρ / 2 := (mem_ball_zero_iff.mp hw).trans_le hΛ.1
      obtain ⟨p1, -, p3, -⟩ := Pfacts w hn
      have h3 : ContMDiffAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) I ∞ (fun w : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) => gp (P w)) w :=
        (gpsm _ p1).comp w p3.contMDiffAt
      have h4 : ContMDiff I I ∞ (Θ (a - c₁)) := Θs.comp (contMDiff_const.prodMk contMDiff_id)
      exact h4.contMDiffAt.comp w h3
    have Λlev : ∀ w ∈ ball (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) rΛ, f (Λ0 w) = a ∧ f (gp (P w)) = c₁ := by
      intro w hw
      have hn : ‖w‖ < ρ / 2 := (mem_ball_zero_iff.mp hw).trans_le hΛ.1
      obtain ⟨p1, p2, -⟩ := Pfacts w hn
      have h3 : f (gp (P w)) = c₁ := (hfgp _ p1).trans p2
      have hs : f (gp (P w)) + (a - c₁) = a := by
        rw [h3]
        ring
      refine ⟨?_, h3⟩
      change f (Θ (a - c₁) (gp (P w))) = a
      rw [Θlevel _ _ (h3.symm ▸ c1band) (hs.symm ▸ ⟨by linarith, by linarith⟩), hs]
    have : Nonempty L.manifold := ⟨x⟩
    set Λ : W0 → L.manifold := fun w => invFunOn L.incl univ (Λ0 w) with hΛd
    have inclΛ : ∀ w : W0, L.incl (Λ w) = Λ0 w := by
      intro w
      have : Λ0 w ∈ range L.incl := by
        rw [L.range_eq]
        exact (Λlev w w.2).1
      obtain ⟨y, hy⟩ := this
      exact invFunOn_eq ⟨y, mem_univ _, hy⟩
    have Λsm : ContMDiff 𝓘(ℝ, (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) (manifoldModel (k + 1)) ∞ Λ := by
      refine UnitField.contMDiff_of_comp_isSmoothEmbedding L.isSmoothEmbedding ?_
      rw [show L.incl ∘ Λ = Λ0 ∘ Subtype.val from funext inclΛ]
      intro w
      exact (Λ0s w w.2).comp w contMDiff_subtype_val.contMDiffAt
    set z0 : W0 := ⟨0, w0mem⟩ with hz0
    set AΛ : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →L[ℝ] (Fin (k + 1) → ℝ) := mfderiv 𝓘(ℝ, (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) (manifoldModel (k + 1)) Λ z0 with hAΛ
    have Λ00 : Λ0 0 = x0 := by
      change Θ (a - c₁) (gp (P 0)) = x0
      rw [P0, y0Θ, Θg, show a - c₁ + (c₁ - a) = 0 by ring, Θ0]
    have Λx : Λ z0 = x := by
      refine L.isSmoothEmbedding.isEmbedding.injective ?_
      rw [inclΛ]
      exact Λ00
    have Pd0 : ContDiffAt ℝ ∞ P 0 := (Pfacts 0 hn0).2.2.1
    have hP0O : P 0 ∈ Op := (Pfacts 0 hn0).1
    have Ainj : Injective AΛ := by
      have h1 : HasMFDerivAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) (manifoldModel (k + 1)) Λ z0 AΛ :=
        ((Λsm z0).mdifferentiableAt (by simp)).hasMFDerivAt
      have h2 : HasMFDerivAt (manifoldModel (k + 1)) I L.incl (Λ z0)
          (mfderiv (manifoldModel (k + 1)) I L.incl (Λ z0)) :=
        ((L.isSmoothEmbedding.isImmersion.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt
      have h3 := h2.comp z0 h1
      have hv := RelativeCobordism.MorseFunction.GradientLikeField.hasMFDerivAt_opens_val W0 z0
      have h4 : HasMFDerivAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) I Λ0 0 (mfderiv 𝓘(ℝ, (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) I Λ0 0) :=
        ((Λ0s 0 w0mem).mdifferentiableAt (by simp)).hasMFDerivAt
      have h5 := (show HasMFDerivAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) I Λ0 (Subtype.val z0)
        (mfderiv 𝓘(ℝ, (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) I Λ0 0) from h4).comp z0 hv
      rw [show L.incl ∘ Λ = Λ0 ∘ Subtype.val from funext inclΛ] at h3
      have huniq := hasMFDerivAt_unique h3 h5
      have inj0 : Injective (show (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →L[ℝ] (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv 𝓘(ℝ, (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) I Λ0 0) := by
        have d1 : MDifferentiableAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) I (fun w : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) => gp (P w)) 0 :=
          ((gpsm _ hP0O).comp 0 Pd0.contMDiffAt).mdifferentiableAt (by simp)
        have d2 : ∀ t, MDifferentiable I I (Θ t) := fun t =>
          (show ContMDiff I I ∞ (Θ t) from
            Θs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)
        have c1 := mfderiv_comp (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) (d2 (a - c₁) _) d1
        have dP : HasFDerivAt P (fderiv ℝ P 0) 0 :=
          (Pd0.differentiableAt (by simp)).hasFDerivAt
        have c2 := mfderiv_comp (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) (I' := 𝓘(ℝ, Model l m))
          ((gpsm _ hP0O).mdifferentiableAt (by simp)) dP.differentiableAt.mdifferentiableAt
        have injP : Injective (fderiv ℝ P 0) := by
          have h1 : HasFDerivAt (fun w => (P w).2)
              ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))).comp (fderiv ℝ P 0)) 0 := dP.snd
          have h2 : HasFDerivAt (fun w => (P w).2) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) 0 :=
            hasFDerivAt_id 0
          intro u v huv
          have e := h1.unique h2
          have eu := DFunLike.congr_fun e u
          have ev := DFunLike.congr_fun e v
          change (fderiv ℝ P 0 u).2 = u at eu
          change (fderiv ℝ P 0 v).2 = v at ev
          rw [← eu, ← ev, huv]
        have injΘ : ∀ y, Injective (mfderiv I I (Θ (a - c₁)) y) := by
          intro y u v huv
          have h1 := mfderiv_comp y (d2 (-(a - c₁)) _) (d2 (a - c₁) y)
          rw [show Θ (-(a - c₁)) ∘ Θ (a - c₁) = id from funext fun z => Θinv _ z,
            mfderiv_id] at h1
          have eu := DFunLike.congr_fun h1 u
          have ev := DFunLike.congr_fun h1 v
          exact eu.trans ((congrArg _ huv).trans ev.symm)
        intro u v huv
        change mfderiv 𝓘(ℝ, (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) I (Θ (a - c₁) ∘ fun w => gp (P w)) 0 u =
          mfderiv 𝓘(ℝ, (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) I (Θ (a - c₁) ∘ fun w => gp (P w)) 0 v at huv
        rw [c1] at huv
        have h6 := injΘ _ huv
        change mfderiv 𝓘(ℝ, (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) I (gp ∘ P) 0 u = mfderiv 𝓘(ℝ, (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) I (gp ∘ P) 0 v at h6
        rw [c2, mfderiv_eq_fderiv] at h6
        obtain ⟨e, he⟩ := hgpinv _ hP0O
        have h7 : fderiv ℝ P 0 u = fderiv ℝ P 0 v := by
          refine e.injective ?_
          have e' := DFunLike.congr_fun he
          exact (e' _).trans (h6.trans (e' _).symm)
        exact injP h7
      intro u v huv
      refine inj0 ?_
      have eu := DFunLike.congr_fun huniq u
      have ev := DFunLike.congr_fun huniq v
      exact eu.symm.trans ((congrArg _ huv).trans ev)
    have factor : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {d' : ℕ} [Fact (finrank ℝ
        (EuclideanSpace ℝ (Fin (d' + 1))) = d' + 1)] (e : HandleSphere (d' + 1) → L.manifold),
        Manifold.IsSmoothEmbedding (𝓡 d') (manifoldModel (k + 1)) ∞ e →
        ∀ (s : G → (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) (s' : G →L[ℝ] (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) (r : ℝ), 0 < r → s 0 = 0 → HasFDerivAt s s' 0 →
        (∀ ζ ∈ ball (0 : G) r, ContDiffAt ℝ ∞ s ζ ∧ s ζ ∈ ball (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) rΛ ∧
          Λ0 (s ζ) ∈ L.incl '' range e) →
        ∀ y, e y = x → ∀ v, ∃ w, AΛ (s' v) = mfderiv (𝓡 d') (manifoldModel (k + 1)) e y w := by
      intro G _ _ d' _ e he s s' r hr hs0 hsd hsm y hy v
      set Z0 : Opens G := ⟨ball 0 r, isOpen_ball⟩ with hZ0
      have z00 : (0 : G) ∈ Z0 := mem_ball_self hr
      set ι : Z0 → W0 := fun ζ => ⟨s ζ, (hsm ζ ζ.2).2.1⟩ with hι
      have ιs : ContMDiff 𝓘(ℝ, G) 𝓘(ℝ, (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) ∞ ι := by
        intro ζ
        have h1 : ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) ∞ (Subtype.val ∘ ι) ζ :=
          (hsm ζ ζ.2).1.contMDiffAt.comp ζ contMDiff_subtype_val.contMDiffAt
        refine contMDiffAt_iff_target.mpr ⟨?_, ?_⟩
        · have hsc : Continuous fun ζ' : Z0 => s ζ' := continuous_iff_continuousAt.mpr
            fun ζ' : Z0 => ContinuousAt.comp (f := Subtype.val) (g := s)
              (hsm ζ' ζ'.2).1.continuousAt continuous_subtype_val.continuousAt
          exact (hsc.subtype_mk fun ζ' => (hsm ζ' ζ'.2).2.1).continuousAt
        · exact h1
      have : Nonempty (HandleSphere (d' + 1)) := ⟨y⟩
      set γ : Z0 → HandleSphere (d' + 1) := fun ζ => invFunOn e univ (Λ (ι ζ)) with hγ
      have eγ : ∀ ζ : Z0, e (γ ζ) = Λ (ι ζ) := by
        intro ζ
        obtain ⟨y', ⟨y'', hy''⟩, h'⟩ := (hsm ζ ζ.2).2.2
        have : Λ (ι ζ) = y' := by
          refine L.isSmoothEmbedding.isEmbedding.injective ?_
          rw [inclΛ, h']
        exact invFunOn_eq ⟨y'', mem_univ _, hy''.trans this.symm⟩
      have γs : ContMDiff 𝓘(ℝ, G) (𝓡 d') ∞ γ := by
        refine UnitField.contMDiff_of_comp_isSmoothEmbedding he ?_
        rw [show e ∘ γ = Λ ∘ ι from funext eγ]
        exact Λsm.comp ιs
      set ζ0 : Z0 := ⟨0, z00⟩ with hζ0
      have ι0 : ι ζ0 = z0 := Subtype.ext hs0
      have γ0 : γ ζ0 = y := he.isEmbedding.injective (by rw [eγ, ι0, Λx, hy])
      have hvZ := RelativeCobordism.MorseFunction.GradientLikeField.hasMFDerivAt_opens_val Z0 ζ0
      have hvW := RelativeCobordism.MorseFunction.GradientLikeField.hasMFDerivAt_opens_val W0 z0
      have ιd : HasMFDerivAt 𝓘(ℝ, G) 𝓘(ℝ, (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) ι ζ0 s' := by
        have h1 : HasMFDerivAt 𝓘(ℝ, G) 𝓘(ℝ, (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) ι ζ0 (mfderiv 𝓘(ℝ, G) 𝓘(ℝ, (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) ι ζ0) :=
          ((ιs ζ0).mdifferentiableAt (by simp)).hasMFDerivAt
        have h2 := (show HasMFDerivAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) 𝓘(ℝ, (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) (Subtype.val : W0 → (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) (ι ζ0)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) from by rw [ι0]; exact hvW).comp ζ0 h1
        have h3 := (show HasMFDerivAt 𝓘(ℝ, G) 𝓘(ℝ, (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) s (Subtype.val ζ0) s' from
          hsd.hasMFDerivAt).comp ζ0 hvZ
        have h4 := hasMFDerivAt_unique (f := s ∘ Subtype.val) h3 h2
        exact h1.congr_mfderiv (ContinuousLinearMap.ext fun w =>
          (DFunLike.congr_fun h4 w).symm)
      have h1 : HasMFDerivAt 𝓘(ℝ, G) (manifoldModel (k + 1)) (Λ ∘ ι) ζ0 (AΛ.comp s') := by
        have h2 : HasMFDerivAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) (manifoldModel (k + 1)) Λ (ι ζ0) AΛ := by
          rw [ι0]
          exact ((Λsm z0).mdifferentiableAt (by simp)).hasMFDerivAt
        exact h2.comp ζ0 ιd
      have h3 : HasMFDerivAt 𝓘(ℝ, G) (manifoldModel (k + 1)) (e ∘ γ) ζ0
          ((mfderiv (𝓡 d') (manifoldModel (k + 1)) e (γ ζ0)).comp
            (mfderiv 𝓘(ℝ, G) (𝓡 d') γ ζ0)) :=
        ((he.isImmersion.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt.comp ζ0
          ((γs ζ0).mdifferentiableAt (by simp)).hasMFDerivAt
      rw [show e ∘ γ = Λ ∘ ι from funext eγ] at h3
      have h4 := DFunLike.congr_fun (hasMFDerivAt_unique h1 h3) v
      rw [γ0] at h4
      exact ⟨_, h4⟩
    have range1 : LinearMap.range (AΛ.comp i₂).toLinearMap ≤
        LinearMap.range (show EuclideanSpace ℝ (Fin (k + 2 - l - 1)) →L[ℝ] (Fin (k + 1) → ℝ)
          from mfderiv (𝓡 (k + 2 - l - 1)) (manifoldModel (k + 1)) i yi).toLinearMap := by
      rintro _ ⟨v, rfl⟩
      obtain ⟨d1, hd1⟩ : ∃ d1, k + 2 - l = d1 + 1 := ⟨k + 1 - l, by omega⟩
      have key : ∀ (n : ℕ) (hn : n = d1 + 1) (e : HandleSphere n → L.manifold) (y : HandleSphere n),
          Manifold.IsSmoothEmbedding (𝓡 (n - 1)) (manifoldModel (k + 1)) ∞ e →
          range e = L.incl ⁻¹' ξ.rightHandSet p → e y = x →
          ∃ w, AΛ (i₂ v) = mfderiv (𝓡 (n - 1)) (manifoldModel (k + 1)) e y w := by
        rintro n rfl e y he her hey
        have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (d1 + 1))) = d1 + 1) :=
          ⟨finrank_euclideanSpace_fin⟩
        refine factor (d' := d1) e he (fun ζ => i₂ ζ) i₂ rΛ hrΛ (map_zero _) i₂.hasFDerivAt
          (fun ζ hζ => ?_) y hey v
        have hmem : i₂ ζ ∈ ball (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) rΛ := by
          rw [mem_ball_zero_iff, Prod.norm_def]
          change max ‖(0 : EuclideanSpace ℝ (Fin l))‖ ‖ζ‖ < rΛ
          rw [norm_zero, max_eq_right (norm_nonneg _)]
          exact mem_ball_zero_iff.mp hζ
        have hn : ‖i₂ ζ‖ < ρ / 2 := (mem_ball_zero_iff.mp hmem).trans_le hΛ.1
        obtain ⟨p1, -, -, p4⟩ := Pfacts _ hn
        refine ⟨i₂.contDiff.contDiffAt, hmem, ?_⟩
        rw [her, image_preimage_eq_inter_range, L.range_eq]
        refine ⟨?_, (Λlev _ hmem).1⟩
        have hR : gp (P (i₂ ζ)) ∈ ξ.rightHandSet p := gpR' _ rfl (En.lt_of_mem_Op _ p1) p4
        have hf1 := (Λlev _ hmem).2
        have hf01 : f (gp (P (i₂ ζ))) ∈ Ioo (0 : ℝ) 1 := by
          exact (band (gp (P (i₂ ζ))) (hf1.symm ▸ ⟨le_rfl, (hc1a.trans hac2).le⟩)).1
        obtain ⟨s', hs'⟩ := Θorbit (gp (P (i₂ ζ))) (a - c₁)
          (hf1.symm ▸ ⟨le_rfl, (hc1a.trans hac2).le⟩) (by
            rw [hf1, show c₁ + (a - c₁) = a by ring]
            exact ⟨hc1a.le, hac2.le⟩)
        change Θ (a - c₁) (gp (P (i₂ ζ))) ∈ _
        rw [hs']
        exact flowR _ _ hf01 hR
      obtain ⟨w, hw⟩ := key (k + 2 - l) hd1 i yi hi hir hyi
      exact ⟨w, hw.symm⟩
    have range2 : LinearMap.range (AΛ.comp (N0.comp i₁)).toLinearMap ≤
        LinearMap.range (show EuclideanSpace ℝ (Fin (l + 1 - 1)) →L[ℝ] (Fin (k + 1) → ℝ)
          from mfderiv (𝓡 (l + 1 - 1)) (manifoldModel (k + 1)) j zj).toLinearMap := by
      rintro _ ⟨v, rfl⟩
      have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (l + 1))) = l + 1) :=
        ⟨finrank_euclideanSpace_fin⟩
      have h1 : ∀ᶠ ζ in 𝓝 (0 : EuclideanSpace ℝ (Fin l)),
          ContDiffAt ℝ ∞ (fun ζ => kk₀ (i₁ ζ)) ζ ∧ kk₀ (i₁ ζ) ∈ ball (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) rΛ ∧
            Θ τ (gp (P (kk₀ (i₁ ζ)))) = gq (Q (i₁ ζ)) ∧ ‖ζ‖ < ρ / 2 := by
        have hc : Tendsto (fun ζ => i₁ ζ) (𝓝 (0 : EuclideanSpace ℝ (Fin l))) (𝓝 (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)))) := by
          have h := i₁.continuous.tendsto 0
          rwa [map_zero] at h
        have hck : Tendsto (fun ζ => kk₀ (i₁ ζ)) (𝓝 (0 : EuclideanSpace ℝ (Fin l)))
            (𝓝 (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)))) := by
          have h := kkc.tendsto
          rw [kk0] at h
          exact h.comp hc
        filter_upwards [hc.eventually kks, hck.eventually (nhds0 rΛ hrΛ), hc.eventually bwd,
          Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin l)) (half_pos hρ0)] with ζ a1 a2 a3 a4
        refine ⟨a1.comp ζ i₁.contDiff.contDiffAt, a2, ?_, mem_ball_zero_iff.mp a4⟩
        rw [← a3.1, Θg, add_neg_cancel, Θ0]
      obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff.mp h1
      have hsd : HasFDerivAt (fun ζ => kk₀ (i₁ ζ)) (N0.comp i₁) 0 :=
        HasFDerivAt.comp 0 (show HasFDerivAt kk₀ N0 (i₁ 0) by rw [map_zero]; exact kkd)
          i₁.hasFDerivAt
      suffices key : ∃ w, AΛ (N0 (i₁ v)) =
          mfderiv (𝓡 (l + 1 - 1)) (manifoldModel (k + 1)) j zj w by
        obtain ⟨w, hw⟩ := key
        exact ⟨w, hw.symm⟩
      refine factor (d' := l) j hj (fun ζ => kk₀ (i₁ ζ)) (N0.comp i₁) r hr
        (by rw [map_zero, kk0]) hsd (fun ζ hζ => ?_) zj hzj v
      obtain ⟨a1, a2, a3, a4⟩ := h1 hζ
      refine ⟨a1, a2, ?_⟩
      rw [hjr, image_preimage_eq_inter_range, L.range_eq]
      refine ⟨?_, (Λlev _ a2).1⟩
      have hσ : Real.sqrt (ρ ^ 2 - ‖ζ‖ ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin m))‖ ^ 2) ^ 2 =
          ρ ^ 2 - ‖ζ‖ ^ 2 := by
        rw [norm_zero, zero_pow two_ne_zero, add_zero, Real.sq_sqrt]
        have := pow_le_pow_left₀ (norm_nonneg ζ) a4.le 2
        linarith only [this, sq_nonneg ρ, show (ρ / 2) ^ 2 = ρ ^ 2 / 4 by ring]
      set σ := Real.sqrt (ρ ^ 2 - ‖ζ‖ ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin m))‖ ^ 2)
      have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
      have hσd : σ < d := by
        refine lt_of_le_of_lt ?_ hρd
        refine (sq_le_sq₀ hσ0 hρ0.le).mp ?_
        rw [hσ]
        exact sub_le_self _ (sq_nonneg _)
      have hn : σ ^ 2 + ‖ζ‖ ^ 2 ≤ d ^ 2 := by
        rw [hσ, sub_add_cancel]
        exact hρ2
      have hL : gq (Q (i₁ ζ)) ∈ ξ.leftHandSet q := gqL σ ζ hσ0 hσd hn
      have hQn : ‖i₁ ζ‖ < ρ / 2 := by
        rw [Prod.norm_def]
        change max ‖ζ‖ ‖(0 : EuclideanSpace ℝ (Fin m))‖ < ρ / 2
        rw [norm_zero, max_eq_left (norm_nonneg _)]
        exact a4
      have hf2 : f (gq (Q (i₁ ζ))) = c₂ :=
        (hfgq _ (Qfacts _ hQn).1).trans (Qfacts _ hQn).2.1
      have hf01 : f (gq (Q (i₁ ζ))) ∈ Ioo (0 : ℝ) 1 :=
        (band (gq (Q (i₁ ζ))) (hf2.symm ▸ ⟨(hc1a.trans hac2).le, le_rfl⟩)).1
      obtain ⟨s', hs'⟩ := Θorbit (gq (Q (i₁ ζ))) (a - c₂)
        (hf2.symm ▸ ⟨(hc1a.trans hac2).le, le_rfl⟩) (by
          rw [hf2, show c₂ + (a - c₂) = a by ring]
          exact ⟨hc1a.le, hac2.le⟩)
      have e : Λ0 (kk₀ (i₁ ζ)) = Θ (a - c₂) (gq (Q (i₁ ζ))) := by
        change Θ (a - c₁) (gp (P (kk₀ (i₁ ζ)))) = _
        rw [← a3, Θg, show a - c₂ + τ = a - c₁ by rw [hτ]; ring]
      rw [e, hs']
      exact flowL _ _ hf01 hL
    have finj : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
        (T : G →L[ℝ] (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))), Injective T →
        finrank ℝ (LinearMap.range (AΛ.comp T).toLinearMap) = finrank ℝ G := by
      intro G _ _ _ T hT
      exact LinearMap.finrank_range_of_inj (Ainj.comp hT)
    have N0inj : Injective N0 := fun a b h => by rw [← MNv a, ← MNv b, h]
    have r1 := Submodule.eq_of_le_of_finrank_le range1 (by
      rw [finj i₂ (fun a b h => congrArg Prod.snd h), finrank_euclideanSpace_fin]
      refine (LinearMap.finrank_range_le _).trans ?_
      rw [finrank_euclideanSpace_fin]
      omega)
    have r2 := Submodule.eq_of_le_of_finrank_le range2 (by
      rw [finj (N0.comp i₁) (N0inj.comp fun a b h => congrArg Prod.fst h),
        finrank_euclideanSpace_fin]
      refine (LinearMap.finrank_range_le _).trans ?_
      rw [finrank_euclideanSpace_fin]
      omega)
    rw [← r1, ← r2] at htr
    have hsurj : Surjective (p₂.comp (M0.comp i₂)) := by
      intro z
      have hmem : AΛ (N0 (0, z)) ∈ LinearMap.range (AΛ.comp i₂).toLinearMap ⊔
          LinearMap.range (AΛ.comp (N0.comp i₁)).toLinearMap := by
        rw [htr]
        exact Submodule.mem_top
      obtain ⟨u, ⟨z1, hz1⟩, v', ⟨y1, hy1⟩, huv⟩ := Submodule.mem_sup.mp hmem
      have e : N0 (0, z) = i₂ z1 + N0 (i₁ y1) := by
        refine Ainj ?_
        rw [map_add, ← huv, ← hz1, ← hy1]
        rfl
      have e2 := congrArg M0 e
      rw [map_add, MNv, MNv] at e2
      refine ⟨z1, ?_⟩
      have := congrArg Prod.snd e2
      change z = (M0 (i₂ z1)).2 + 0 at this
      rw [add_zero] at this
      exact this.symm
    exact LinearMap.injective_iff_surjective.mpr
      (show Surjective (p₂.comp (M0.comp i₂)).toLinearMap from hsurj)
  exact zz

end Ends

end Novikov.SmoothCobordism.Cancel
