module

public import Novikov.SmoothCobordism.Slide.Eliminate.One.Move
public import Novikov.SmoothCobordism.Slide.Eliminate.One.CancelPair
public import Novikov.SmoothCobordism.Slide.Separation
public import Novikov.SmoothCobordism.Whitney.KervaireAux

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology TopologicalSpace Module
open scoped Manifold ContDiff unitInterval

namespace Novikov.SmoothCobordism.Slide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level LevelGroup

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {g g₁ : c.MorseFunction}

theorem contMDiffAt_hitTime (ξ : g.GradientLikeField) {b : ℝ} {x : c.total}
    (hx : x ∈ hitSet ξ b) : ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ) ∞ (hitTime ξ b) x := by
  have hc : flow ξ (hitTime ξ b x) x ∉ g.criticalPoints :=
    flow_notMem_criticalPoints ξ hx.2.1 _
  obtain ⟨U, hUo, hxU, τ, -, hτs, hτv⟩ := exists_hit ξ hx.1 hc
  refine (hτs.contMDiffAt (hUo.mem_nhds hxU)).congr_of_eventuallyEq ?_
  filter_upwards [hUo.mem_nhds hxU, (isOpen_hitSet ξ b).mem_nhds hx] with y hyU hy
  exact hitTime_eq hy ((hτv y hyU).trans (value_hitPoint hx))

theorem deriv_value_flow_ne_zero (η : g.GradientLikeField) (η₁ : g₁.GradientLikeField)
    {p : c.total} (hp : g p ∈ Ioo (0 : ℝ) 1) (hpc : p ∉ g.criticalPoints)
    (hp₁ : g₁ p ∈ Ioo (0 : ℝ) 1) (hp₁c : p ∉ g₁.criticalPoints)
    (h : ∀ t, ∃ s, flow η₁ t p = flow η s p) :
    deriv (fun s => g₁ (flow η s p)) 0 ≠ 0 := by
  have hsmooth : ∀ (f : c.MorseFunction), ContDiff ℝ ∞ fun s => f (flow η s p) := fun f =>
    contMDiff_iff_contDiff.1 (f.contMDiff.comp ((contMDiff_flow η).comp
      (contMDiff_id.prodMk contMDiff_const)))
  set h₀ : ℝ → ℝ := fun s => g (flow η s p) with hh₀
  set d : ℝ := speed (g (flow η 0 p)) * rate η (flow η 0 p) with hd
  have hd0 : 0 < d := by
    rw [hd, flow_zero]
    exact mul_pos (speed_pos hp) (rate_pos η hpc)
  have hs : HasStrictDerivAt h₀ d 0 :=
    (hsmooth g).contDiffAt.hasStrictDerivAt' (hasDerivAt_value_flow η p 0) (by simp)
  set m := hs.localInverse h₀ d 0 hd0.ne' with hm
  have hmd : HasDerivAt m d⁻¹ (h₀ 0) := (hs.to_localInverse hd0.ne').hasDerivAt
  have hm0 : m (h₀ 0) = 0 := (hs.eventually_left_inverse hd0.ne').self_of_nhds
  choose sg hsg using h
  have hmono : StrictMono h₀ := strictMono_value_flow η hp hpc
  have hφ : HasDerivAt (fun t => g (flow η₁ t p))
      (deriv (fun t => g (flow η₁ t p)) 0) 0 := by
    have hc : ContDiff ℝ ∞ fun t => g (flow η₁ t p) :=
      contMDiff_iff_contDiff.1 (g.contMDiff.comp ((contMDiff_flow η₁).comp
        (contMDiff_id.prodMk contMDiff_const)))
    exact (hc.differentiable (by simp) 0).hasDerivAt
  have hφ0 : g (flow η₁ 0 p) = h₀ 0 := by
    change g (flow η₁ 0 p) = g (flow η 0 p)
    rw [flow_zero, flow_zero]
  have hlim : Tendsto (fun t => h₀ (sg t)) (𝓝 0) (𝓝 (h₀ 0)) := by
    have e : (fun t => h₀ (sg t)) = fun t => g (flow η₁ t p) :=
      funext fun t => congrArg g (hsg t).symm
    rw [e, ← hφ0]
    exact hφ.continuousAt
  have hsg0 : Tendsto sg (𝓝 0) (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hlim.eventually (Ioo_mem_nhds (hmono (neg_lt_zero.2 hε)) (hmono hε))]
      with t ht
    rw [Real.dist_0_eq_abs, abs_lt]
    exact ⟨hmono.lt_iff_lt.1 ht.1, hmono.lt_iff_lt.1 ht.2⟩
  have hev : (fun t => g₁ (flow η₁ t p)) =ᶠ[𝓝 0]
      (fun s => g₁ (flow η s p)) ∘ m ∘ fun t => g (flow η₁ t p) := by
    filter_upwards [hsg0.eventually (hs.eventually_left_inverse hd0.ne')] with t ht
    change g₁ (flow η₁ t p) = g₁ (flow η (m (g (flow η₁ t p))) p)
    have e : g (flow η₁ t p) = h₀ (sg t) := congrArg g (hsg t)
    have ht' : m (h₀ (sg t)) = sg t := ht
    rw [e, ht', hsg t]
  intro hzero
  have hk0 : HasDerivAt (fun s => g₁ (flow η s p)) (deriv (fun s => g₁ (flow η s p)) 0) 0 :=
    ((hsmooth g₁).differentiable (by simp) 0).hasDerivAt
  rw [hzero] at hk0
  have hk : HasDerivAt (fun s => g₁ (flow η s p)) 0 (m (g (flow η₁ 0 p))) := by
    rw [hφ0, hm0]
    exact hk0
  have hm' : HasDerivAt m d⁻¹ (g (flow η₁ 0 p)) := hφ0 ▸ hmd
  have hcomp := hk.comp 0 (hm'.comp 0 hφ)
  rw [zero_mul] at hcomp
  have hpos := hasDerivAt_value_flow (f := g₁) η₁ p 0
  rw [flow_zero] at hpos
  have heq := hpos.unique (hcomp.congr_of_eventuallyEq hev)
  exact (mul_pos (speed_pos hp₁) (rate_pos η₁ hp₁c)).ne' heq

theorem exists_cancel_moved [ConnectedSpace c.total] (hk : 4 ≤ k) (η η' : g.GradientLikeField)
    (hη' : η'.IsOrdered) (h₀ : η'.criticalOfIndex 0 = ∅)
    (heq : EqOn (fun x => (η'.toFun x : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)))
      (fun x => η.toFun x) (g ⁻¹' Ioo (5 / 8) (11 / 16))ᶜ)
    {z Q : c.total} (hz : z ∈ η'.criticalOfIndex 1) (hQ : Q ∈ η'.criticalOfIndex 2)
    (hzb : g z < 3 / 8) (hgQ : 11 / 16 < g Q)
    (hreg3 : ∀ r ∈ g.criticalPoints, g r ≠ 3 / 8)
    (hreg5 : ∀ r ∈ g.criticalPoints, g r ≠ 5 / 8)
    (hlow : ∀ r (hr : r ∈ g.criticalPoints), g r < 3 / 8 → η'.index r hr = 1)
    (η₁ : g₁.GradientLikeField) (hreg1 : ∀ r ∈ g₁.criticalPoints, g₁ r ≠ 3 / 8)
    (L₁ : g₁.Level (3 / 8)) (S₁ : HandleSphere (k + 1) → L₁.manifold)
    (hS₁ : Manifold.IsSmoothEmbedding (𝓡 k) (manifoldModel (k + 1)) ∞ S₁)
    (hS₁r : range S₁ = L₁.incl ⁻¹' η₁.rightHandSet z)
    (γ₁ : HandleSphere 2 → L₁.manifold) (hγ₁ : ContMDiff (𝓡 1) (manifoldModel (k + 1)) ∞ γ₁)
    (s₁ : HandleSphere (k + 1)) (θ₁ : HandleSphere 2) (hγθ : γ₁ θ₁ = S₁ s₁)
    (htr₁ : LinearMap.range (show EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin (k + 1) → ℝ) from
          mfderiv (𝓡 k) (manifoldModel (k + 1)) S₁ s₁).toLinearMap ⊔
        LinearMap.range (show EuclideanSpace ℝ (Fin 1) →L[ℝ] (Fin (k + 1) → ℝ) from
          mfderiv (𝓡 1) (manifoldModel (k + 1)) γ₁ θ₁).toLinearMap = ⊤)
    (hγright : ∀ θ, L₁.incl (γ₁ θ) ∈ η₁.rightHandSet z → θ = θ₁)
    (hrz : η.rightHandSet z = η₁.rightHandSet z)
    {γ : HandleSphere 2 → c.total} (hγs : ContMDiff (𝓡 1) (cobordismModel (k + 1)) ∞ γ)
    (hγl : ∀ θ, γ θ ∈ levelSet g (5 / 8))
    (hγQ : ∀ θ, γ θ ∈ η'.leftHandSet Q)
    (hγonly : ∀ u ∈ levelSet g (5 / 8), u ∈ η'.leftHandSet Q → ∃ θ, u = γ θ)
    (hmiss : ∀ θ, ∀ r ∈ g.criticalPoints, 3 / 8 < g r → g r < 5 / 8 → γ θ ∉ η.rightHandSet r)
    {C : Set c.total} (hfree : ∀ θ t, flow η₁ t (γ θ) ∉ C)
    (horb : ∀ u, g₁ u ∈ Ioo (0 : ℝ) 1 → ∀ t, (∀ τ ∈ uIcc 0 t, flow η₁ τ u ∉ C) →
      ∃ s, flow η₁ t u = flow η s u)
    (hγc : ∀ θ, ∃ s, L₁.incl (γ₁ θ) = flow η₁ s (γ θ)) :
    ∃ (g' : c.MorseFunction) (η'' : g'.GradientLikeField),
      (∀ l, η''.criticalOfIndex l = η'.criticalOfIndex l \ {z, Q}) ∧
      ∀ᶠ x in 𝓝ˢ ((cobordismModel (k + 1)).boundary c.total), g' x = g x := by
  classical
  have hI38 : (3 / 8 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hI58 : (5 / 8 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨hzc, -⟩ := id hz
  obtain ⟨hQc, -⟩ := id hQ
  obtain ⟨L⟩ := exists_level g (by omega : 1 ≤ k) hI38.1 hI38.2 hreg3
  have hγv : ∀ θ, g (γ θ) = 5 / 8 := fun θ => (hγl θ).1
  have hγI : ∀ θ, g (γ θ) ∈ Ioo (0 : ℝ) 1 := fun θ => (hγv θ).symm ▸ hI58
  have hγnc : ∀ θ, γ θ ∉ g.criticalPoints := fun θ h => hreg5 _ h (hγv θ)
  have hγhit : ∀ θ, γ θ ∈ hitSet η (3 / 8) := fun θ => by
    refine mem_hitSet_of_regular (η := η) hI38 hreg3 (hγI θ) (hγnc θ) (fun r _ hr hm => ?_)
      fun r hrc hr hm => ?_
    · have h := η.value_le_of_mem_leftHandSet hm
      rw [hγv θ] at h
      linarith
    · have h := η.le_value_of_mem_rightHandSet hm
      rw [hγv θ] at h
      exact hmiss θ r hrc hr (lt_of_le_of_ne h (hreg5 r hrc)) hm
  set γ4 : HandleSphere 2 → c.total := fun θ => hitPoint η (3 / 8) (γ θ) with hγ4
  have hγ4s : ContMDiff (𝓡 1) (cobordismModel (k + 1)) ∞ γ4 := fun θ =>
    ((contMDiffOn_hitPoint η (3 / 8)).contMDiffAt
      ((isOpen_hitSet η (3 / 8)).mem_nhds (hγhit θ))).comp θ (hγs θ)
  have hγ4v : ∀ θ, g (γ4 θ) = 3 / 8 := fun θ => value_hitPoint (hγhit θ)
  have hγ4I : ∀ θ, g (γ4 θ) ∈ Ioo (0 : ℝ) 1 := fun θ => (hγ4v θ).symm ▸ hI38
  have hγ4l : ∀ θ, γ4 θ ∈ levelSet g (3 / 8) := fun θ =>
    levelPush_mem_levelSet η (mem_interior_of_mem_levelSet g hI58 (hγl θ)) (hγhit θ)
  obtain ⟨γM, hγMs, hγMv, -⟩ := exists_levelLift η L hI38 hreg3 hγ4s hγ4l
  have hfields : EqOn (fun x => (η.toFun x : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)))
      (fun x => η'.toFun x) (g ⁻¹' Ioo (5 / 8) (11 / 16))ᶜ := fun x hx => (heq hx).symm
  have hsame : ∀ x, g x = 3 / 8 → (x ∈ η'.rightHandSet z ↔ x ∈ η.rightHandSet z) := by
    intro x hx
    have hxI : g x ∈ Ioo (0 : ℝ) 1 := hx.symm ▸ hI38
    have hfl : (fun t => flow η' t x) =ᶠ[atBot] fun t => flow η t x := by
      filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
      refine flow_eq_of_eqOn_band η η' heq t fun τ hτ hm => ?_
      rw [uIcc_of_ge ht] at hτ
      have h := monotone_value_flow η x hτ.2
      simp only [flow_zero] at h
      exact absurd hm.1 (not_lt.2 (h.trans (hx.le.trans (by norm_num))))
    rw [mem_rightHandSet_iff η' hxI hzc, mem_rightHandSet_iff η hxI hzc, tendsto_congr' hfl]
  obtain ⟨S, hS, hSr, -⟩ := exists_rightHandSphere η' hz (by omega : 1 ≠ k + 1) L
    (by norm_num : (3 : ℝ) / 8 < 1) hzb fun r hr hne hle hn => by
      have hr1 := hlow r hr (lt_of_le_of_ne hle (hreg3 r hr))
      have := hη' 1 1 z r hz ⟨hr, hr1⟩ hne.symm hn
      omega
  have horb' : ∀ θ t, ∃ s, flow η₁ t (γ θ) = flow η s (γ θ) := fun θ t =>
    horb (γ θ) ((apply_mem_Ioo_iff g g₁ _).1 (hγI θ)) t fun τ _ => hfree θ τ
  have hp : ∀ θ, ∃ s, L₁.incl (γ₁ θ) = flow η s (γ θ) := fun θ => by
    obtain ⟨s, hs⟩ := hγc θ
    obtain ⟨s', hs'⟩ := horb' θ s
    exact ⟨s', hs.trans hs'⟩
  have hphit : ∀ θ, L₁.incl (γ₁ θ) ∈ hitSet η (3 / 8) := fun θ => by
    obtain ⟨s, hs⟩ := hp θ
    rw [hs]
    exact (flow_mem_hitSet_iff η s).2 (hγhit θ)
  have hp4 : ∀ θ, hitPoint η (3 / 8) (L₁.incl (γ₁ θ)) = γ4 θ := fun θ => by
    obtain ⟨s, hs⟩ := hp θ
    rw [hs]
    exact (hitPoint_flow η (hγhit θ) s).2
  have hright4 : ∀ θ, (L₁.incl (γ₁ θ) ∈ η.rightHandSet z ↔ γ4 θ ∈ η.rightHandSet z) := by
    intro θ
    obtain ⟨s, hs⟩ := hp θ
    rw [hs, flow_mem_rightHandSet_iff (ξ := η) (hγI θ) hzc]
    exact (flow_mem_rightHandSet_iff (ξ := η) (hγI θ) hzc (hitTime η (3 / 8) (γ θ))).symm
  have hS₁z : ∀ s, L₁.incl (S₁ s) ∈ η.rightHandSet z := fun s => by
    have h : S₁ s ∈ range S₁ := mem_range_self s
    rw [hS₁r] at h
    rw [hrz]
    exact h
  have hx0 : γ4 θ₁ ∈ η.rightHandSet z := (hright4 θ₁).1 (hγθ ▸ hS₁z s₁)
  obtain ⟨s₀, hs₀⟩ : γM θ₁ ∈ range S := by
    rw [hSr, mem_preimage, hγMv]
    exact (hsame _ (hγ4v θ₁)).2 hx0
  have hγQ4 : ∀ θ, L.incl (γM θ) ∈ η'.leftHandSet Q := by
    intro θ
    rw [hγMv]
    set τ := hitTime η (3 / 8) (γ θ) with hτ
    have hback : flow η (-τ) (γ4 θ) = γ θ := flow_neg_flow η τ (γ θ)
    have hτ0 : τ < 0 := by
      by_contra h
      have h1 := monotone_value_flow η (γ θ) (not_lt.1 h)
      have h2 : g (flow η τ (γ θ)) = 3 / 8 := hγ4v θ
      simp only [flow_zero, h2, hγv θ] at h1
      norm_num at h1
    have hfl : flow η' (-τ) (γ4 θ) = γ θ := by
      refine (flow_eq_of_eqOn_band η η' heq (-τ) fun s hs hm => ?_).trans hback
      rw [uIcc_of_le (neg_nonneg.2 hτ0.le)] at hs
      have h1 := monotone_value_flow η (γ θ) (show s + τ ≤ 0 by linarith [hs.2])
      simp only [flow_zero, hγv θ] at h1
      change g (flow η s (flow η τ (γ θ))) ∈ Ioo (5 / 8 : ℝ) (11 / 16) at hm
      rw [flow_flow] at hm
      exact absurd hm.1 (not_lt.2 h1)
    refine (flow_mem_leftHandSet_iff (ξ := η') (hγ4I θ) hQc (-τ)).1 ?_
    rw [hfl]
    exact hγQ θ
  have hval : ∀ x, g (L.incl x) = 3 / 8 := fun x => by
    have h : L.incl x ∈ g.toFun ⁻¹' {(3 / 8 : ℝ)} := L.range_eq ▸ mem_range_self x
    exact h
  have hone : ∀ x : L.manifold, L.incl x ∈ η'.leftHandSet Q → L.incl x ∈ η'.rightHandSet z →
      x = S s₀ := by
    intro x hxQ hxz
    set u := L.incl x with hu
    have huv : g u = 3 / 8 := hval x
    have huI : g u ∈ Ioo (0 : ℝ) 1 := huv.symm ▸ hI38
    have htop : Tendsto (fun t => flow η' t u) atTop (𝓝 Q) :=
      (mem_leftHandSet_iff η' huI hQc).1 hxQ
    obtain ⟨T, hT⟩ := (((g.contMDiff.continuous.tendsto Q).comp htop).eventually
      (lt_mem_nhds (show 5 / 8 < g Q by linarith))).exists
    obtain ⟨t, ht⟩ := exists_value_flow (ζ := η') (x := u) (a := 5 / 8) (s := 0) (t := T)
      (by rw [flow_zero, huv]; norm_num) (le_of_lt hT)
    have ht0 : 0 ≤ t := by
      by_contra h
      have h1 := monotone_value_flow η' u (not_le.1 h).le
      simp only [flow_zero, ht, huv] at h1
      norm_num at h1
    have hwQ : flow η' t u ∈ η'.leftHandSet Q :=
      (flow_mem_leftHandSet_iff (ξ := η') huI hQc t).2 hxQ
    have hwz : flow η' t u ∈ η'.rightHandSet z :=
      (flow_mem_rightHandSet_iff (ξ := η') huI hzc t).2 hxz
    have hwl : flow η' t u ∈ levelSet g (5 / 8) :=
      ⟨ht, notMem_side_of_mem_trajectory η' hzc hQc (Or.inr (Or.inr ⟨hwz, hwQ⟩))⟩
    obtain ⟨θ, hθ⟩ := hγonly _ hwl hwQ
    have hfl : flow η t u = flow η' t u := by
      refine flow_eq_of_eqOn_band η' η hfields t fun τ hτ hm => ?_
      rw [uIcc_of_le ht0] at hτ
      have h1 := monotone_value_flow η' u hτ.2
      simp only [ht] at h1
      exact absurd hm.1 (not_lt.2 h1)
    have huγ : flow η (-t) (γ θ) = u := by rw [← hθ, ← hfl, flow_neg_flow]
    have h4 : γ4 θ = u := by
      have h := (hitPoint_eq_of_value η (b := 3 / 8) (hγI θ) (hγnc θ) (s := -t)
        (by rw [huγ, huv])).2
      exact h.trans huγ
    have hθ1 : θ = θ₁ := by
      refine hγright θ ?_
      rw [← hrz, hright4, h4]
      exact (hsame u huv).1 hxz
    refine L.isSmoothEmbedding.isEmbedding.injective ?_
    rw [hs₀, hγMv, ← hθ1, h4]
  set W : Set L₁.manifold := L₁.incl ⁻¹' hitSet η (3 / 8) with hW
  have hWo : IsOpen W :=
    (isOpen_hitSet η (3 / 8)).preimage L₁.isSmoothEmbedding.isEmbedding.continuous
  set Ψ : L₁.manifold → L.manifold := fun y =>
    if h : hitPoint η (3 / 8) (L₁.incl y) ∈ range L.incl then h.choose else γM θ₁ with hΨd
  have hΨ : ∀ y ∈ W, L.incl (Ψ y) = hitPoint η (3 / 8) (L₁.incl y) := fun y hy => by
    have h : hitPoint η (3 / 8) (L₁.incl y) ∈ range L.incl := by
      rw [L.range_eq]
      exact value_hitPoint hy
    simp only [hΨd, dite_eq_left h]
    exact h.choose_spec
  have hΨs : ContMDiffOn (manifoldModel (k + 1)) (manifoldModel (k + 1)) ∞ Ψ W := by
    refine contMDiffOn_to_level L hWo ?_
    exact ((contMDiffOn_hitPoint η (3 / 8)).comp (t := hitSet η (3 / 8))
      L₁.isSmoothEmbedding.contMDiff.contMDiffOn Subset.rfl).congr hΨ
  have hΨγ : ∀ θ, Ψ (γ₁ θ) = γM θ := fun θ => by
    refine L.isSmoothEmbedding.isEmbedding.injective ?_
    rw [hΨ _ (hphit θ), hp4, hγMv]
  have hp1W : γ₁ θ₁ ∈ W := hphit θ₁
  set p : c.total := L₁.incl (γ₁ θ₁) with hpdef
  have hpv : g₁ p = 3 / 8 := by
    have h : p ∈ g₁.toFun ⁻¹' {(3 / 8 : ℝ)} := L₁.range_eq ▸ mem_range_self _
    exact h
  have hpI : g p ∈ Ioo (0 : ℝ) 1 := (hphit θ₁).1
  have hpc : p ∉ g.criticalPoints := (hphit θ₁).2.1
  have hderiv : deriv (fun s => g₁ (flow η s p)) 0 ≠ 0 := by
    refine deriv_value_flow_ne_zero η η₁ hpI hpc (hpv.symm ▸ hI38) (fun h => hreg1 _ h hpv)
      fun t => ?_
    obtain ⟨s, hs⟩ := hγc θ₁
    have hps : ∀ τ, flow η₁ τ p = flow η₁ (τ + s) (γ θ₁) := fun τ => by
      rw [hpdef, hs, flow_flow]
    exact horb p (hpv.symm ▸ hI38) t fun τ _ => by
      rw [hps]
      exact hfree θ₁ _
  have hΨd1 : MDifferentiableAt (manifoldModel (k + 1)) (manifoldModel (k + 1)) Ψ (γ₁ θ₁) :=
    (hΨs.contMDiffAt (hWo.mem_nhds hp1W)).mdifferentiableAt (by simp)
  set dΨ : (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) :=
    mfderiv (manifoldModel (k + 1)) (manifoldModel (k + 1)) Ψ (γ₁ θ₁) with hdΨ
  have hinj : Injective dΨ := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    set sg : L₁.manifold → ℝ := fun y => -hitTime η (3 / 8) (L₁.incl y) with hsg
    set b : L₁.manifold → c.total := L.incl ∘ Ψ with hb
    have hsgd : MDifferentiableAt (manifoldModel (k + 1)) 𝓘(ℝ) sg (γ₁ θ₁) :=
      (((contMDiffAt_hitTime η hp1W).comp (γ₁ θ₁)
        L₁.isSmoothEmbedding.contMDiff.contMDiffAt).mdifferentiableAt (by simp)).neg
    have hbd : MDifferentiableAt (manifoldModel (k + 1)) (cobordismModel (k + 1)) b (γ₁ θ₁) :=
      (L.isSmoothEmbedding.contMDiff.mdifferentiableAt (by simp)).comp _ hΨd1
    have hdb : mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) b (γ₁ θ₁) w = 0 := by
      have h := mfderiv_comp (γ₁ θ₁)
        (L.isSmoothEmbedding.contMDiff.mdifferentiableAt (x := Ψ (γ₁ θ₁)) (by simp)) hΨd1
      refine (DFunLike.congr_fun h w).trans ?_
      exact (congrArg (mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) L.incl
        (Ψ (γ₁ θ₁))) hw).trans (map_zero _)
    set F : ℝ × c.total → c.total := fun q => flow η q.1 q.2 with hF
    have hFd : MDifferentiableAt (𝓘(ℝ).prod (cobordismModel (k + 1))) (cobordismModel (k + 1)) F
        (sg (γ₁ θ₁), b (γ₁ θ₁)) := (contMDiff_flow η).mdifferentiableAt (by simp)
    have heqv : L₁.incl =ᶠ[𝓝 (γ₁ θ₁)] F ∘ fun y => (sg y, b y) := by
      filter_upwards [hWo.mem_nhds hp1W] with y hy
      change L₁.incl y = flow η (-hitTime η (3 / 8) (L₁.incl y)) (L.incl (Ψ y))
      rw [hΨ y hy]
      exact (flow_neg_flow η _ _).symm
    have hFpt : F (sg (γ₁ θ₁), b (γ₁ θ₁)) = p := (heqv.self_of_nhds).symm
    have hchain : mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) L₁.incl (γ₁ θ₁) w =
        mfderiv (𝓘(ℝ).prod (cobordismModel (k + 1))) (cobordismModel (k + 1)) F
          (sg (γ₁ θ₁), b (γ₁ θ₁))
          (mfderiv (manifoldModel (k + 1)) 𝓘(ℝ) sg (γ₁ θ₁) w,
            mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) b (γ₁ θ₁) w) := by
      rw [heqv.mfderiv_eq, mfderiv_comp (γ₁ θ₁) (by exact hFd) (hsgd.prodMk hbd),
        mfderiv_prodMk hsgd hbd]
      rfl
    set a : ℝ := mfderiv (manifoldModel (k + 1)) 𝓘(ℝ) sg (γ₁ θ₁) w with ha
    have hcurve := isMIntegralCurve_flow η (b (γ₁ θ₁)) (sg (γ₁ θ₁))
    have htime : mfderiv (𝓘(ℝ).prod (cobordismModel (k + 1))) (cobordismModel (k + 1)) F
        (sg (γ₁ θ₁), b (γ₁ θ₁)) (a, 0) = a • field η p := by
      have h3 : flow η (sg (γ₁ θ₁)) (b (γ₁ θ₁)) = p := hFpt
      have h2 : (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv 𝓘(ℝ) (cobordismModel (k + 1)) (fun t => flow η t (b (γ₁ θ₁)))
            (sg (γ₁ θ₁)) a) =
          (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from a • field η p) := by
        rw [hcurve.mfderiv]
        change a • field η (flow η (sg (γ₁ θ₁)) (b (γ₁ θ₁))) = a • field η p
        rw [h3]
      have h4 : (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1))
            (fun y => flow η (sg (γ₁ θ₁)) y) (b (γ₁ θ₁)) 0) = 0 := map_zero _
      have h1 : (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (𝓘(ℝ).prod (cobordismModel (k + 1))) (cobordismModel (k + 1)) F
            (sg (γ₁ θ₁), b (γ₁ θ₁)) (a, 0)) =
          (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
            mfderiv 𝓘(ℝ) (cobordismModel (k + 1)) (fun t => flow η t (b (γ₁ θ₁)))
              (sg (γ₁ θ₁)) a) +
          (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
            mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1))
              (fun y => flow η (sg (γ₁ θ₁)) y) (b (γ₁ θ₁)) 0) :=
        mfderiv_prod_eq_add_apply hFd
      exact h1.trans ((congrArg₂ (· + ·) h2 h4).trans (add_zero _))
    have hchain' : mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) L₁.incl (γ₁ θ₁) w =
        a • field η p :=
      (hchain.trans (congrArg (fun q => mfderiv (𝓘(ℝ).prod (cobordismModel (k + 1)))
        (cobordismModel (k + 1)) F (sg (γ₁ θ₁), b (γ₁ θ₁)) (a, q)) hdb)).trans htime
    have hg₁d : MDifferentiableAt (cobordismModel (k + 1)) 𝓘(ℝ) g₁ p :=
      g₁.contMDiff.mdifferentiableAt (by simp)
    have hzero : mfderiv (manifoldModel (k + 1)) 𝓘(ℝ) (g₁ ∘ L₁.incl) (γ₁ θ₁) w = 0 := by
      have e : g₁ ∘ L₁.incl = fun _ => (3 / 8 : ℝ) := funext fun y => by
        have h : L₁.incl y ∈ g₁.toFun ⁻¹' {(3 / 8 : ℝ)} := L₁.range_eq ▸ mem_range_self y
        exact h
      rw [e, mfderiv_const]
      rfl
    have hfield : (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) g₁ p (field η p)) =
        deriv (fun s => g₁ (flow η s p)) 0 := by
      have hc := (isMIntegralCurve_flow η p 0)
      have hg : MDifferentiableAt (cobordismModel (k + 1)) 𝓘(ℝ) g₁ (flow η 0 p) :=
        g₁.contMDiff.mdifferentiableAt (by simp)
      have h1 := mfderiv_comp (0 : ℝ) (g := g₁) (f := fun s => flow η s p) hg hc.mdifferentiableAt
      have h2 : (show ℝ from mfderiv 𝓘(ℝ) 𝓘(ℝ) (g₁ ∘ fun s => flow η s p) 0 (1 : ℝ)) =
          deriv (fun s => g₁ (flow η s p)) 0 := by
        rw [mfderiv_eq_fderiv]
        exact fderiv_apply_one_eq_deriv
      refine Eq.trans ?_ h2
      rw [h1]
      change _ = (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) g₁ (flow η 0 p)
        (mfderiv 𝓘(ℝ) (cobordismModel (k + 1)) (fun s => flow η s p) 0 (1 : ℝ)))
      rw [hc.mfderiv]
      change _ = (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) g₁ (flow η 0 p)
        ((1 : ℝ) • field η (flow η 0 p)))
      rw [one_smul, flow_zero]
    have ha0 : a * deriv (fun s => g₁ (flow η s p)) 0 = 0 := by
      have h := mfderiv_comp (γ₁ θ₁) (I' := cobordismModel (k + 1)) (g := g₁) (f := L₁.incl)
        (by exact hg₁d) (L₁.isSmoothEmbedding.contMDiff.mdifferentiableAt (by simp))
      have h' := (DFunLike.congr_fun h w).symm.trans hzero
      change (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) g₁ p
        (mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) L₁.incl (γ₁ θ₁) w)) = 0 at h'
      rw [hchain'] at h'
      rw [← hfield]
      refine Eq.trans ?_ h'
      exact ((mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) g₁ p).map_smul a (field η p)).symm
    have haz : a = 0 := (mul_eq_zero.1 ha0).resolve_right hderiv
    have hdw : mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) L₁.incl (γ₁ θ₁) w = 0 := by
      rw [hchain', haz]
      exact zero_smul ℝ _
    have hinc : Injective (mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) L₁.incl
        (γ₁ θ₁)) :=
      (L₁.isSmoothEmbedding.isImmersion.isImmersionOfComplement_complement _).mfderiv_injective
        (by simp)
    exact hinc (hdw.trans (map_zero _).symm)
  have hsurj : Surjective dΨ :=
    (LinearMap.injective_iff_surjective (f := dΨ.toLinearMap)).1 hinj
  have htr : LinearMap.range (show EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin (k + 1) → ℝ) from
        mfderiv (𝓡 k) (manifoldModel (k + 1)) S s₀).toLinearMap ⊔
      LinearMap.range (show EuclideanSpace ℝ (Fin 1) →L[ℝ] (Fin (k + 1) → ℝ) from
        mfderiv (𝓡 1) (manifoldModel (k + 1)) γM θ₁).toLinearMap = ⊤ := by
    set dS : EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin (k + 1) → ℝ) :=
      mfderiv (𝓡 k) (manifoldModel (k + 1)) S s₀ with hdS
    set dγ : EuclideanSpace ℝ (Fin 1) →L[ℝ] (Fin (k + 1) → ℝ) :=
      mfderiv (𝓡 1) (manifoldModel (k + 1)) γM θ₁ with hdγ
    set dS₁ : EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin (k + 1) → ℝ) :=
      mfderiv (𝓡 k) (manifoldModel (k + 1)) S₁ s₁ with hdS₁
    set dγ₁ : EuclideanSpace ℝ (Fin 1) →L[ℝ] (Fin (k + 1) → ℝ) :=
      mfderiv (𝓡 1) (manifoldModel (k + 1)) γ₁ θ₁ with hdγ₁
    have htr0 : LinearMap.range dS₁.toLinearMap ⊔ LinearMap.range dγ₁.toLinearMap = ⊤ := htr₁
    have hγd : ∀ v, dΨ (dγ₁ v) ∈ LinearMap.range dγ.toLinearMap := by
      intro v
      refine ⟨v, ?_⟩
      have e : Ψ ∘ γ₁ = γM := funext hΨγ
      have h := mfderiv_comp θ₁ (I' := manifoldModel (k + 1)) (g := Ψ) (f := γ₁) hΨd1
        (hγ₁.mdifferentiableAt (by simp))
      rw [e] at h
      exact DFunLike.congr_fun h v
    have hSd : ∀ v, dΨ (dS₁ v) ∈ LinearMap.range dS.toLinearMap := by
      intro v
      have hO : IsOpen (S₁ ⁻¹' W) := hWo.preimage hS₁.isEmbedding.continuous
      set O : Opens (HandleSphere (k + 1)) := ⟨S₁ ⁻¹' W, hO⟩ with hOd
      have hs1 : s₁ ∈ O := by
        change S₁ s₁ ∈ W
        rw [← hγθ]
        exact hp1W
      set i : O → L.manifold := fun s => Ψ (S₁ s.1) with hi
      have his : ContMDiff (𝓡 k) (manifoldModel (k + 1)) ∞ i :=
        (hΨs.comp (t := W) (hS₁.contMDiff.contMDiffOn (s := O)) fun s hs => hs).comp_contMDiff
          contMDiff_subtype_val fun s => s.2
      have hir : range i ⊆ range S := by
        rintro _ ⟨s, rfl⟩
        have hsW : S₁ s.1 ∈ W := s.2
        rw [hSr, mem_preimage, hi, hΨ _ hsW]
        refine (hsame _ (value_hitPoint hsW)).2 ?_
        exact (flow_mem_rightHandSet_iff (ξ := η) (hsW : L₁.incl (S₁ s.1) ∈ hitSet η (3 / 8)).1
          hzc _).2 (hS₁z s.1)
      have hiS : i ⟨s₁, hs1⟩ = S s₀ := by
        rw [hi]
        change Ψ (S₁ s₁) = S s₀
        rw [← hγθ, hΨγ, hs₀]
      have hr := GradientLikeField.range_mfderiv_le (y := (⟨s₁, hs1⟩ : O)) (z := s₀) his hS hir hiS
      have hΨS : MDifferentiableAt (𝓡 k) (manifoldModel (k + 1)) (Ψ ∘ S₁) s₁ := by
        refine MDifferentiableAt.comp s₁ ?_ (hS₁.contMDiff.mdifferentiableAt (by simp))
        rw [← hγθ]
        exact hΨd1
      have hval := Whitney.mfderiv_subtype_val_id (E := EuclideanSpace ℝ (Fin k)) O
        (⟨s₁, hs1⟩ : O)
      have h1 := mfderiv_comp (⟨s₁, hs1⟩ : O) (I' := 𝓡 k) (g := Ψ ∘ S₁) (f := Subtype.val)
        hΨS hval.1
      have h2 := mfderiv_comp_of_eq (x := s₁) (I' := manifoldModel (k + 1)) (g := Ψ) (f := S₁)
        (y := γ₁ θ₁) hΨd1 (hS₁.contMDiff.mdifferentiableAt (by simp)) hγθ.symm
      refine hr ⟨v, ?_⟩
      have h3 : mfderiv (𝓡 k) (manifoldModel (k + 1)) i ⟨s₁, hs1⟩ v =
          mfderiv (𝓡 k) (manifoldModel (k + 1)) (Ψ ∘ S₁) s₁ v :=
        (DFunLike.congr_fun h1 v).trans
          (congrArg (mfderiv (𝓡 k) (manifoldModel (k + 1)) (Ψ ∘ S₁) s₁)
            (DFunLike.congr_fun hval.2 v))
      have he : ∀ q, q = γ₁ θ₁ → ∀ u : Fin (k + 1) → ℝ, (show Fin (k + 1) → ℝ from
          mfderiv (manifoldModel (k + 1)) (manifoldModel (k + 1)) Ψ q u) = dΨ u := by
        rintro q rfl u
        rfl
      exact h3.trans ((DFunLike.congr_fun h2 v).trans (he _ hγθ.symm (dS₁ v)))
    refine eq_top_iff.2 fun v _ => ?_
    obtain ⟨u, rfl⟩ := hsurj v
    have hu : u ∈ (⊤ : Submodule ℝ (Fin (k + 1) → ℝ)) := Submodule.mem_top
    rw [← htr0] at hu
    obtain ⟨_, ⟨v₁, rfl⟩, _, ⟨v₂, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hu
    rw [map_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (hSd v₁)) (Submodule.mem_sup_right (hγd v₂))
  exact exists_cancel_one_two hk η' hη' h₀ hz hQ hI38 hreg3 hlow hzb L γM hγMs hγQ4 S hS hSr s₀
    θ₁ hs₀.symm hone htr

end Novikov.SmoothCobordism.Slide
