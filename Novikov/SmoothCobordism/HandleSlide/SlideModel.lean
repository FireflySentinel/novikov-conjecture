module

public import Novikov.SmoothCobordism.HandleSlide.SlideClass
public import Novikov.SmoothCobordism.HandleSlide.SlideTools
public import Novikov.SmoothCobordism.HandleSlide.Parallel
public import Novikov.SmoothCobordism.HandleSlide.PushOff

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric OAI.Topology.SingularHomology
  OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff unitInterval

namespace Novikov.SmoothCobordism.HandleSlide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level Slide Slide.Inverse Whitney
  HandleHomology Novikov.Fibering

universe u

theorem homology_empty_eq_zero {X : Type u} [TopologicalSpace X] [ContractibleSpace X] (n : ℕ)
    (z : Relative.Homology ℤ (∅ : Set X) (n + 1)) : z = 0 := by
  obtain ⟨c', hc, rfl⟩ := (Relative.complex ℤ (∅ : Set X)).exists_representative (n + 1) z
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c'
  have hx : boundary ℤ n x = 0 := by
    have h : boundary ℤ n x ∈ supportedIn ℤ (∅ : Set X) n := (Submodule.Quotient.mk_eq_zero _).1 hc
    rw [supportedIn_empty_eq_bot] at h
    exact (Submodule.mem_bot ℤ).1 h
  have : Subsingleton (Homology ℤ X (n + 1)) := subsingleton_of_contractible ℤ n
  have hx' : x ∈ (singularComplex ℤ X).cycles (n + 1) :=
    ((singularComplex ℤ X).mem_cycles_succ n x).2 hx
  have h0 : (singularComplex ℤ X).cycleClass x hx' = 0 := Subsingleton.elim _ _
  have h1 : (⟨x, hx'⟩ : (singularComplex ℤ X).cycles (n + 1)) ∈
      (singularComplex ℤ X).boundariesInCycles (n + 1) := (Submodule.Quotient.mk_eq_zero _).1 h0
  obtain ⟨y, hy⟩ : x ∈ (singularComplex ℤ X).boundaries (n + 1) := h1
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  refine ⟨Submodule.Quotient.mk y, ?_⟩
  exact congrArg (Submodule.Quotient.mk (p := supportedIn ℤ (∅ : Set X) (n + 1))) hy

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}
  {ξ : f.GradientLikeField}

theorem modelDisc_flow_curve {p : c.total} {l : ℕ} (D : ModelDisc ξ p l)
    {u : EuclideanSpace ℝ (Fin l)} {e : EuclideanSpace ℝ (Fin (k + 2 - l))} (hu : ‖u‖ = 1)
    (he : ‖e‖ = 1) {ρ a : ℝ} (hρ0 : 0 < ρ) (hρr : ρ ≤ D.radius) (ha : a ∈ Icc (0 : ℝ) 1)
    (hlow : 0 < f p - D.radius ^ 2) (hhigh : f p + D.radius ^ 2 < 1) :
    ∃ s, D.toFun (ρ • u, (a * √(D.radius ^ 2 + (a * ρ) ^ 2)) • e) =
      flow ξ s (pushOffPoint D u ((a * ρ) • e)) := by
  set r := D.radius with hr
  have hr0 : 0 < r := D.radius_pos
  set μ := a * ρ with hμ
  have hμ0 : 0 ≤ μ := mul_nonneg ha.1 hρ0.le
  have hμρ : μ ≤ ρ := mul_le_of_le_one_left hρ0.le ha.2
  set R := √(r ^ 2 + μ ^ 2) with hR
  have hR0 : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hRsq : R ^ 2 = r ^ 2 + μ ^ 2 := Real.sq_sqrt (by positivity)
  have hR2 : R ≤ 2 * r := sqrt_radius_le D hμ0 (hμρ.trans hρr)
  have hrR : r ≤ R := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hρR : ρ ≤ R := hρr.trans hrR
  set T := Real.log (R / ρ) with hT
  have hT0 : 0 ≤ T := Real.log_nonneg ((one_le_div hρ0).mpr hρR)
  have heT : Real.exp T = R / ρ := Real.exp_log (div_pos hR0 hρ0)
  set x : EuclideanSpace ℝ (Fin l) := R • u with hx
  set y : EuclideanSpace ℝ (Fin (k + 2 - l)) := μ • e with hy
  have hxn : ‖x‖ = R := by rw [hx, norm_smul, Real.norm_of_nonneg hR0.le, hu, mul_one]
  have hyn : ‖y‖ = μ := by rw [hy, norm_smul, Real.norm_of_nonneg hμ0, he, mul_one]
  set α : ℝ → c.total := fun t => D.toFun (Real.exp (-1 * t) • x, Real.exp (1 * t) • y) with hα
  have hxt : ∀ t, ‖Real.exp (-1 * t) • x‖ = Real.exp (-t) * R := fun t => by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hxn, neg_one_mul]
  have hyt : ∀ t, ‖Real.exp (1 * t) • y‖ = Real.exp t * μ := fun t => by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hyn, one_mul]
  have hyT : Real.exp T * μ = a * R := by
    rw [heT, hμ]
    field_simp
  have hxT : Real.exp (-T) * R = ρ := by
    rw [Real.exp_neg, heT, inv_div, div_mul_cancel₀ _ hR0.ne']
  have haR : a * R ≤ R := mul_le_of_le_one_left hR0.le ha.2
  have hbound : ∀ t, 0 ≤ t → t ≤ T →
      Real.exp (-t) * R ≤ R ∧ ρ ≤ Real.exp (-t) * R ∧ Real.exp t * μ ≤ a * R ∧
        μ ≤ Real.exp t * μ := by
    intro t h0 h1
    refine ⟨mul_le_of_le_one_left hR0.le (Real.exp_le_one_iff.mpr (by linarith)), ?_, ?_,
      le_mul_of_one_le_left hμ0 (Real.one_le_exp h0)⟩
    · conv_lhs => rw [← hxT]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hR0.le
    · rw [← hyT]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h1) hμ0
  have hdom : ∀ t, 0 ≤ t → t ≤ T →
      (Real.exp (-1 * t) • x, Real.exp (1 * t) • y) ∈ D.domain := by
    intro t h0 h1
    obtain ⟨h₁, -, h₃, -⟩ := hbound t h0 h1
    refine D.mem_domain _ ?_ ?_
    · change ‖Real.exp (-1 * t) • x‖ ≤ _
      rw [hxt]
      exact h₁.trans hR2
    · change ‖Real.exp (1 * t) • y‖ ≤ _
      rw [hyt]
      exact h₃.trans (haR.trans hR2)
  have hval : ∀ t, 0 ≤ t → t ≤ T →
      f (α t) = f p - (Real.exp (-t) * R) ^ 2 + (Real.exp t * μ) ^ 2 := by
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
    have e₁ := pow_le_pow_left₀ (mul_nonneg (Real.exp_pos (-t)).le hR0.le) h₁ 2
    have e₂ := pow_le_pow_left₀ hρ0.le h₂ 2
    have e₃ := pow_le_pow_left₀ (mul_nonneg (Real.exp_pos t).le hμ0) h₃ 2
    have e₄ := pow_le_pow_left₀ hμ0 h₄ 2
    have e₅ : (a * R) ^ 2 = a ^ 2 * r ^ 2 + a ^ 2 * μ ^ 2 := by
      rw [mul_pow, hRsq]
      ring
    have e₆ : a ^ 2 ≤ 1 := pow_le_one₀ ha.1 ha.2
    have e₇ : a ^ 2 * r ^ 2 ≤ r ^ 2 := mul_le_of_le_one_left (sq_nonneg _) e₆
    have e₈ : a ^ 2 * μ ^ 2 ≤ ρ ^ 2 :=
      (mul_le_of_le_one_left (sq_nonneg _) e₆).trans (pow_le_pow_left₀ hμ0 hμρ 2)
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
  have hTv : α T = D.toFun (ρ • u, (a * R) • e) := by
    change D.toFun _ = D.toFun _
    rw [neg_one_mul, one_mul, hx, hy, smul_smul, smul_smul, hxT, hyT]
  exact ⟨s, by rw [← hTv, hs, h0]⟩

theorem pathCover_mk_congr {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] {x : X} {S : Type*} [TopologicalSpace S] (T U : S → X)
    (hT : Continuous T) (hU : Continuous U) (h : T = U) {s₀ y : S} (a : Path x (T s₀))
    (b : Path x (U s₀)) (hab : ∀ t, a t = b t) (ρ : Path s₀ y) :
    (⟨T y, .mk (a.trans (ρ.map hT))⟩ : PathCover x) = ⟨U y, .mk (b.trans (ρ.map hU))⟩ := by
  subst h
  have e : a = b := Path.ext (funext hab)
  subst e
  rfl

theorem coreDiskPoint_mem_levelDomain {p : c.total} {l : ℕ} (D : ModelDisc ξ p l)
    {e : EuclideanSpace ℝ (Fin (k + 2 - l))} (he : ‖e‖ = 1) {z : EuclideanSpace ℝ (Fin l)}
    (hz : z ≠ 0) (hzr : ‖z‖ ≤ D.radius) (hlow : 0 < f p - D.radius ^ 2)
    (hhigh : f p + D.radius ^ 2 < 1)
    (hreg : ∀ r ∈ f.criticalPoints, f r ≠ f p + D.radius ^ 2) {a : ℝ}
    (h : pushOffPoint D (‖z‖⁻¹ • z) (‖z‖ • e) ∈ levelDomain ξ a) :
    coreDiskPoint D e z ∈ levelDomain ξ a := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hu : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hzn.ne']
  have h' := levelPush_pushOffPoint D hu he hzn hzr hlow hhigh hreg
  rw [smul_inv_smul₀ hzn.ne'] at h'
  rw [← h']
  exact (LevelGroup.flow_mem_levelDomain_iff ξ _ _ _).2 h

theorem exists_slide_homotopy {w w' : ℝ} (L : f.Level w) (hww' : w < w') (hw0 : 0 < w)
    (hw1 : w' < 1) (hreg : ∀ p ∈ f.criticalPoints, f p ∉ Icc w w')
    (iso : Isotopy L.manifold L.manifold) (h0 : iso.slice 0 = Homeomorph.refl L.manifold)
    (τ : ℝ → unitInterval) (hτ : Continuous τ) (hτ0 : τ 0 = 0) (hτ1 : τ (w' - w) = 1)
    (η : f.GradientLikeField)
    (htr : ∀ y : L.manifold, ∀ s ∈ Icc 0 (w' - w), L.incl y ∈ Level.hitSet η (w + s) ∧
      L.incl ((iso.slice (τ s)).symm y) ∈ Level.hitSet ξ (w + s) ∧
      Level.hitPoint η (w + s) (L.incl y) =
        Level.hitPoint ξ (w + s) (L.incl ((iso.slice (τ s)).symm y)))
    (heqhi : ∀ z, w' ≤ f z → ξ.toFun z = η.toFun z)
    {p : c.total} (hp : p ∈ f.criticalPoints) (hfp : w' < f p)
    (hLη : L.incl ⁻¹' η.leftHandSet p = iso.slice 1 '' (L.incl ⁻¹' ξ.leftHandSet p))
    {q : ℕ} (S0 : C(HandleSphere (q + 3), L.manifold))
    (G : C(Disc (q + 3), c.total)) (hG : ∀ z, G z ∈ ξ.leftHandSet p ∧ w ≤ f (G z))
    (hGS : ∀ θ, G (sphereIncl _ θ) = L.incl (S0 θ)) :
    ∃ Λ : C(unitInterval × Disc (q + 3), c.total), (∀ z, Λ (0, z) = G z) ∧
      (∀ l θ, Λ (l, sphereIncl _ θ) = L.incl (iso.slice l (S0 θ))) ∧
      ∀ z, Λ (1, z) ∈ η.leftHandSet p ∧ w ≤ f (Λ (1, z)) := by
  classical
  have hwI : w ∈ Ioo (0 : ℝ) 1 := ⟨hw0, hww'.trans hw1⟩
  have hwreg : ∀ r ∈ f.criticalPoints, f r ≠ w := fun r hr h =>
    hreg r hr (h.symm ▸ ⟨le_rfl, hww'.le⟩)
  have hJreg : ∀ a ∈ Icc w w', ∀ r ∈ f.criticalPoints, f r ≠ a := fun a ha r hr h =>
    hreg r hr (h.symm ▸ ha)
  have hLv : ∀ y, f (L.incl y) = w := fun y => by
    have h : L.incl y ∈ f.toFun ⁻¹' {w} := L.range_eq ▸ mem_range_self y
    exact h
  have hp1 : f p ≤ 1 := (f.mem_Icc _).2
  have hfG : ∀ z, f (G z) ≤ f p := fun z => by
    have h01 : f (G z) ∈ Ioo (0 : ℝ) 1 → f (G z) ≤ f p := fun h => by
      have hlim : Tendsto (fun t => f (flow ξ t (G z))) atTop (𝓝 (f p)) :=
        (f.contMDiff.continuous.tendsto _).comp ((mem_leftHandSet_iff ξ h hp).1 (hG z).1)
      refine ge_of_tendsto hlim ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => ?_)
      have := monotone_value_flow ξ (G z) ht
      simp only [flow_zero] at this
      exact this
    by_cases h1 : f (G z) < 1
    · exact h01 ⟨hw0.trans_le (hG z).2, h1⟩
    · obtain ⟨γ, hγ0, hγ, hlim⟩ := (hG z).1
      have hmono := ξ.monotoneOn_comp_integralCurve (convex_Ici 0) hγ
      have hlim' : Tendsto (fun t => f (γ t)) atTop (𝓝 (f p)) :=
        (f.contMDiff.continuous.tendsto _).comp hlim
      refine ge_of_tendsto hlim' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => ?_)
      rw [← hγ0]
      exact hmono self_mem_Ici ht ht
  have hGd : ∀ z, f (G z) ≤ w' → G z ∈ levelDomain ξ w := by
    intro z hz
    have h01 : f (G z) ∈ Ioo (0 : ℝ) 1 := ⟨hw0.trans_le (hG z).2, hz.trans_lt hw1⟩
    rcases mem_levelDomain_or (ξ := ξ) hwreg hwI h01 with h | ⟨r, hr, hrw, h⟩ | ⟨r, hr, hrw, h⟩
    · exact h
    · have hne : r ≠ p := fun e => by
        rw [e] at hrw
        linarith
      exact absurd ((ξ.disjoint_leftHandSet hne).le_bot ⟨h, (hG z).1⟩) (not_false)
    · exact absurd ⟨hrw.le, (le_apply_of_mem_rightHandSet' ξ h).trans hz⟩ (hreg r hr)
  set D : Set (Disc (q + 3)) := {z | f (G z) ≤ w'} with hD
  have hGc : Continuous fun z => f (G z) := f.contMDiff.continuous.comp G.continuous
  have hy : ∀ z : D, ∃ y : L.manifold, L.incl y = levelPush ξ w (G z.1) := fun z => by
    have h : levelPush ξ w (G z.1) ∈ f.toFun ⁻¹' {w} := apply_levelPush (hGd _ z.2)
    rw [← L.range_eq] at h
    exact h
  choose y hy using hy
  have hyc : Continuous y := by
    refine L.isSmoothEmbedding.isEmbedding.continuous_iff.2 ?_
    have e : L.incl ∘ y = fun z : D => levelPush ξ w (G z.1) := funext hy
    rw [e]
    exact continuous_levelPush_comp ξ hwreg (G.continuous.comp continuous_subtype_val)
      fun z => hGd _ z.2
  set s : D → ℝ := fun z => f (G z.1) - w with hs
  have hsm : ∀ z : D, s z ∈ Icc 0 (w' - w) := fun z =>
    ⟨sub_nonneg.2 (hG _).2, sub_le_sub_right z.2 _⟩
  have hsc : Continuous s := (hGc.comp continuous_subtype_val).sub continuous_const
  set U : unitInterval × D → L.manifold := fun a =>
    (iso.slice (a.1 * τ (s a.2))).symm (iso.slice a.1 (y a.2)) with hU
  have hUc : Continuous U := by
    have h1 : Continuous fun a : unitInterval × D => (iso.toHomeomorph (a.1, y a.2)).2 :=
      continuous_snd.comp (iso.toHomeomorph.continuous.comp
        (continuous_fst.prodMk (hyc.comp continuous_snd)))
    have h2 : Continuous fun a : unitInterval × D => a.1 * τ (s a.2) :=
      (continuous_fst.mul (hτ.comp (hsc.comp continuous_snd))).congr fun _ => rfl
    exact continuous_snd.comp (iso.toHomeomorph.symm.continuous.comp (h2.prodMk h1))
  have hUd : ∀ (a : unitInterval × D), L.incl (U a) ∈ levelDomain ξ (f (G a.2.1)) := by
    intro a
    have h := (htr (iso.slice (τ (s a.2)) (U a)) (s a.2) (hsm _)).2.1
    rw [Homeomorph.symm_apply_apply] at h
    have e : w + s a.2 = f (G a.2.1) := by
      change w + (f (G a.2.1) - w) = _
      ring
    rw [e] at h
    exact ⟨h.1, h.2.2⟩
  set Φ : unitInterval × D → c.total := fun a =>
    levelPush ξ (f (G a.2.1)) (L.incl (U a)) with hΦ
  have hΦc : Continuous Φ := by
    have hg : Continuous fun a : unitInterval × D => (f (G a.2.1), L.incl (U a)) :=
      (hGc.comp (continuous_subtype_val.comp continuous_snd)).prodMk
        (L.isSmoothEmbedding.isEmbedding.continuous.comp hUc)
    have ht : Continuous fun a : unitInterval × D => levelTime ξ (f (G a.2.1)) (L.incl (U a)) :=
      (continuousOn_levelTime_joint ξ (Icc w w') hJreg).comp_continuous hg fun a =>
        ⟨⟨(hG _).2, a.2.2⟩, hUd a⟩
    exact (continuous_flow ξ).comp (ht.prodMk (continuous_snd.comp hg))
  have htop : ∀ (l : unitInterval) (z : D), f (G z.1) = w' → Φ (l, z) = G z.1 := by
    intro l z hz
    have e1 : τ (s z) = 1 := by
      rw [show s z = w' - w by
        change f (G z.1) - w = _
        rw [hz], hτ1]
    have e2 : U (l, z) = y z := by
      change (iso.slice (l * τ (s z))).symm (iso.slice l (y z)) = _
      rw [e1, mul_one, Homeomorph.symm_apply_apply]
    change levelPush ξ (f (G z.1)) (L.incl (U (l, z))) = _
    rw [e2, hy]
    have hz01 : f (G z.1) ∈ Ioo (0 : ℝ) 1 := ⟨hw0.trans_le (hG _).2, hz ▸ hw1⟩
    have hself : G z.1 ∈ levelDomain ξ (f (G z.1)) := ⟨hz01, 0, by rw [flow_zero]⟩
    have hzr : ∀ r ∈ f.criticalPoints, f r ≠ f (G z.1) := hJreg _ ⟨(hG _).2, z.2⟩
    change levelPush ξ (f (G z.1)) (flow ξ (levelTime ξ w (G z.1)) (G z.1)) = _
    rw [levelPush_flow hzr hz01 hself, levelPush_eq_self hzr hz01 rfl]
  set F : unitInterval × Disc (q + 3) → c.total := fun a =>
    if h : f (G a.2) ≤ w' then Φ (a.1, ⟨a.2, h⟩) else G a.2 with hF
  have hFle : ∀ (l : unitInterval) (z : Disc (q + 3)) (h : f (G z) ≤ w'),
      F (l, z) = Φ (l, ⟨z, h⟩) := fun l z h => dite_eq_left h
  have hFge : ∀ (l : unitInterval) (z : Disc (q + 3)), w' ≤ f (G z) → F (l, z) = G z := by
    intro l z h
    by_cases h' : f (G z) ≤ w'
    · rw [hFle l z h']
      exact htop l ⟨z, h'⟩ (le_antisymm h' h)
    · exact dite_eq_right h'
  have hFc : Continuous F := by
    have h1 : ContinuousOn F {a | f (G a.2) ≤ w'} := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hg : Continuous fun a : {a : unitInterval × Disc (q + 3) | f (G a.2) ≤ w'} =>
          ((a.1.1, ⟨a.1.2, a.2⟩) : unitInterval × D) :=
        (continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
      exact (hΦc.comp hg).congr fun a => (hFle _ _ a.2).symm
    have h2 : ContinuousOn F {a | w' ≤ f (G a.2)} :=
      (G.continuous.comp continuous_snd).continuousOn.congr fun a ha => hFge _ _ ha
    have hcl1 : IsClosed {a : unitInterval × Disc (q + 3) | f (G a.2) ≤ w'} :=
      isClosed_le (hGc.comp continuous_snd) continuous_const
    have hcl2 : IsClosed {a : unitInterval × Disc (q + 3) | w' ≤ f (G a.2)} :=
      isClosed_le continuous_const (hGc.comp continuous_snd)
    have h := h1.union_of_isClosed h2 hcl1 hcl2
    rw [show {a : unitInterval × Disc (q + 3) | f (G a.2) ≤ w'} ∪ {a | w' ≤ f (G a.2)} = univ from
      eq_univ_of_forall fun a => (mem_union _ _ _).2 (le_total (f (G a.2)) w')] at h
    exact continuousOn_univ.1 h
  have hηmono : ∀ z, w' ≤ f z → ∀ t : ℝ, 0 ≤ t → flow η t z = flow ξ t z := by
    intro z hz t ht
    refine (flow_congr η ξ ht fun s' hs' => (heqhi _ ?_).symm).symm
    have h := monotone_value_flow ξ z hs'.1
    simp only [flow_zero] at h
    exact hz.trans h
  refine ⟨⟨F, hFc⟩, fun z => ?_, fun l θ => ?_, fun z => ?_⟩
  · change F (0, z) = G z
    by_cases h : f (G z) ≤ w'
    · rw [hFle 0 z h]
      have e : U (0, ⟨z, h⟩) = y ⟨z, h⟩ := by
        change (iso.slice (0 * τ (s ⟨z, h⟩))).symm (iso.slice 0 (y ⟨z, h⟩)) = _
        rw [zero_mul, h0]
        rfl
      change levelPush ξ (f (G z)) (L.incl (U (0, ⟨z, h⟩))) = _
      rw [e, hy]
      have hz01 : f (G z) ∈ Ioo (0 : ℝ) 1 := ⟨hw0.trans_le (hG _).2, h.trans_lt hw1⟩
      have hself : G z ∈ levelDomain ξ (f (G z)) := ⟨hz01, 0, by rw [flow_zero]⟩
      have hzr : ∀ r ∈ f.criticalPoints, f r ≠ f (G z) := hJreg _ ⟨(hG _).2, h⟩
      change levelPush ξ (f (G z)) (flow ξ (levelTime ξ w (G z)) (G z)) = _
      rw [levelPush_flow hzr hz01 hself, levelPush_eq_self hzr hz01 rfl]
    · exact hFge _ _ (le_of_not_ge h)
  · change F (l, sphereIncl _ θ) = _
    have hv : f (G (sphereIncl _ θ)) = w := by rw [hGS, hLv]
    have h : f (G (sphereIncl (q + 3) θ)) ≤ w' := hv.trans_le hww'.le
    rw [hFle l _ h]
    have e0 : y ⟨_, h⟩ = S0 θ := by
      refine L.isSmoothEmbedding.isEmbedding.injective ?_
      rw [hy, hGS]
      exact levelPush_eq_self hwreg hwI (hLv _)
    have e1 : τ (s ⟨_, h⟩) = 0 := by
      rw [show s ⟨_, h⟩ = 0 by
        change f (G (sphereIncl _ θ)) - w = 0
        rw [hv, sub_self], hτ0]
    have e2 : U (l, ⟨_, h⟩) = iso.slice l (S0 θ) := by
      change (iso.slice (l * τ (s ⟨_, h⟩))).symm (iso.slice l (y ⟨_, h⟩)) = _
      rw [e1, mul_zero, h0, e0]
      rfl
    change levelPush ξ (f (G (sphereIncl _ θ))) (L.incl (U (l, ⟨_, h⟩))) = _
    rw [e2, hv]
    exact levelPush_eq_self hwreg hwI (hLv _)
  · change F (1, z) ∈ _ ∧ w ≤ f (F (1, z))
    by_cases h : f (G z) ≤ w'
    swap
    · rw [hFge _ _ (le_of_not_ge h)]
      have hz : w' ≤ f (G z) := le_of_not_ge h
      refine ⟨?_, (hG z).2⟩
      obtain ⟨γ, hγ0, hγ, hlim⟩ := (hG z).1
      exact leftHandSet_of_eqOn_above ξ η heqhi hz (hG z).1
    rw [hFle 1 z h]
    set z' : D := ⟨z, h⟩ with hz'
    have e : U (1, z') = (iso.slice (τ (s z'))).symm (iso.slice 1 (y z')) := by
      change (iso.slice (1 * τ (s z'))).symm (iso.slice 1 (y z')) = _
      rw [one_mul]
    obtain ⟨h1, h2, h3⟩ := htr (iso.slice 1 (y z')) (s z') (hsm _)
    have es : w + s z' = f (G z) := by
      change w + (f (G z) - w) = _
      ring
    have ev : Φ (1, z') = Level.hitPoint η (w + s z') (L.incl (iso.slice 1 (y z'))) := by
      rw [h3, es]
      change levelPush ξ (f (G z)) (L.incl (U (1, z'))) = _
      rw [e]
      rfl
    have hmem : L.incl (iso.slice 1 (y z')) ∈ η.leftHandSet p := by
      have hyp : y z' ∈ L.incl ⁻¹' ξ.leftHandSet p := by
        change L.incl (y z') ∈ ξ.leftHandSet p
        rw [hy]
        have hz01 : f (G z) ∈ Ioo (0 : ℝ) 1 := ⟨hw0.trans_le (hG _).2, h.trans_lt hw1⟩
        exact (LevelGroup.flow_mem_leftHandSet_iff ξ hz01 hp _).2 (hG z).1
      have := mem_image_of_mem (iso.slice 1) hyp
      rw [← hLη] at this
      exact this
    have h01 : f (L.incl (iso.slice 1 (y z'))) ∈ Ioo (0 : ℝ) 1 := (hLv _).symm ▸ hwI
    refine ⟨?_, ?_⟩
    · rw [ev]
      exact (LevelGroup.flow_mem_leftHandSet_iff η h01 hp _).2 hmem
    · rw [ev, value_hitPoint h1, es]
      exact (hG z).2

end Novikov.SmoothCobordism.HandleSlide
