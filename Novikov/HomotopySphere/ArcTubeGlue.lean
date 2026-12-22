module

public import Novikov.HomotopySphere.ArcTubeBasic

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel CompactManifold IsSmoothOpenEmbedding openUnitBall)
open SmoothCobordism.Slide (ManifoldInterior)
open SmoothCobordism.Whitney
open Novikov.WallSurgery
open Novikov.EndCollar (isLocalDiffeomorphAt_of_injective_fderiv)

variable {n : ℕ}


theorem exists_gluedCollarArc
    (W : CompactManifold.{u} (manifoldModel (n + 1))) {M₀ M₁ : Type u} [TopologicalSpace M₀]
    [CompactSpace M₀] [ChartedSpace (Fin n → ℝ) M₀] [IsManifold (closedModel n) ∞ M₀]
    [TopologicalSpace M₁] [CompactSpace M₁] [ChartedSpace (Fin n → ℝ) M₁]
    [IsManifold (closedModel n) ∞ M₁]
    (κ₀ : M₀ × EuclideanHalfSpace 1 → W) (κ₁ : M₁ × EuclideanHalfSpace 1 → W)
    (h₀ : IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) κ₀)
    (h₁ : IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) κ₁)
    (g₀ : W → M₀ × EuclideanHalfSpace 1) (g₁ : W → M₁ × EuclideanHalfSpace 1)
    (hg₀ : ∀ q, g₀ (κ₀ q) = q) (hg₁ : ∀ q, g₁ (κ₁ q) = q)
    (hg₀s : ∀ q, ContMDiffAt (manifoldModel (n + 1)) ((closedModel n).prod (𝓡∂ 1)) ∞ g₀ (κ₀ q))
    (hg₁s : ∀ q, ContMDiffAt (manifoldModel (n + 1)) ((closedModel n).prod (𝓡∂ 1)) ∞ g₁ (κ₁ q))
    {H : ℝ}
    (hsep : ∀ (p : M₀ × EuclideanHalfSpace 1) (q : M₁ × EuclideanHalfSpace 1), p.2.1 0 ≤ H →
      q.2.1 0 ≤ H → κ₀ p ≠ κ₁ q)
    (Γ : ℝ → W) (hΓinj : InjOn Γ (Icc 0 1)) {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1)
    (q₀ : M₀ × EuclideanHalfSpace 1) (q₁ : M₁ × EuclideanHalfSpace 1) (hε₀ : 0 < q₀.2.1 0)
    (hε₀H : q₀.2.1 0 < H) (hε₁ : 0 < q₁.2.1 0) (hε₁H : q₁.2.1 0 < H) (hΓa : Γ a = κ₀ q₀)
    (hΓb : Γ b = κ₁ q₁)
    (hd₀ : ∃ c, 0 < c ∧ HasDerivAt (fun t => (g₀ (Γ t)).2.1 0) c a)
    (hd₁ : ∃ c, 0 < c ∧ HasDerivAt (fun t => (g₁ (Γ (-t))).2.1 0) c (-b))
    (hafter₀ : ∀ t ∈ Ioc a 1, ∀ q : M₀ × EuclideanHalfSpace 1, q.2.1 0 ≤ q₀.2.1 0 → Γ t ≠ κ₀ q)
    (hbefore₁ : ∀ t ∈ Ico a b, ∀ q : M₁ × EuclideanHalfSpace 1, q.2.1 0 ≤ q₁.2.1 0 →
      Γ t ≠ κ₁ q)
    (N : (Fin n → ℝ) × ℝ → W) {Ô : Set ((Fin n → ℝ) × ℝ)} (hÔo : IsOpen Ô)
    (hsegment : ∀ t ∈ Icc a b, ((0 : Fin n → ℝ), t) ∈ Ô)
    (hNcore : ∀ t, ((0 : Fin n → ℝ), t) ∈ Ô → N (0, t) = Γ t)
    (hNl : ∀ z ∈ Ô, IsLocalDiffeomorphAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) (manifoldModel (n + 1)) ∞ N z) :
    ∃ (T : (Fin n → ℝ) × ℝ → W) (e₀ : OpenPartialHomeomorph M₀ (Fin n → ℝ)) (u₀ : Fin n → ℝ)
      (A₀ : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) (e₁ : OpenPartialHomeomorph M₁ (Fin n → ℝ))
      (u₁ : Fin n → ℝ) (A₁ : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) (r t₀ t₁ η m₀ m₁ : ℝ),
      e₀ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₀ ∧
      e₁ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₁ ∧ 0 < r ∧ 0 < η ∧ 0 < m₀ ∧ 0 < m₁ ∧
      t₀ + η < t₁ - η ∧ (∀ v ∈ ball (0 : Fin n → ℝ) r, u₀ + A₀ v ∈ e₀.target) ∧
      (∀ v ∈ ball (0 : Fin n → ℝ) r, u₁ + A₁ v ∈ e₁.target) ∧
      (∀ v ∈ ball (0 : Fin n → ℝ) r, ∀ t < t₀ + η,
        T (v, t) = κ₀ (e₀.symm (u₀ + A₀ v), Collaring.atTime (m₀ * (t - t₀)))) ∧
      (∀ v ∈ ball (0 : Fin n → ℝ) r, ∀ t, t₁ - η < t →
        T (v, t) = κ₁ (e₁.symm (u₁ + A₁ v), Collaring.atTime (m₁ * (t₁ - t)))) ∧
      (∀ v ∈ ball (0 : Fin n → ℝ) r, ∀ t ∈ Icc (t₀ + η) (t₁ - η),
        IsLocalDiffeomorphAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) (manifoldModel (n + 1)) ∞ T (v, t)) ∧
      InjOn (fun t => T (0, t)) (Icc t₀ t₁) := by
  set ε₀ : ℝ := q₀.2.1 0 with hε₀d
  set ε₁ : ℝ := q₁.2.1 0 with hε₁d
  have hq₀ : q₀.2.1 0 = ε₀ := hε₀d.symm
  have hq₁ : q₁.2.1 0 = ε₁ := hε₁d.symm
  set a' : ℝ := -b with ha'
  have hb : b = -a' := by rw [ha', neg_neg]
  have hσ₀ : ∃ c, 0 < c ∧ HasDerivAt (fun t => (g₀ (N (0, t))).2.1 0) c a := by
    obtain ⟨c, hc, h⟩ := hd₀
    refine ⟨c, hc, h.congr_of_eventuallyEq ?_⟩
    have hm : ∀ᶠ t in 𝓝 a, ((0 : Fin n → ℝ), t) ∈ Ô :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hÔo.mem_nhds (hsegment a (left_mem_Icc.2 hab.le)))
    filter_upwards [hm] with t ht
    rw [hNcore t ht]
  obtain ⟨e₀, u₀, H₀, A₀, r₀, s₀, m₀, η₀, he₀, hr₀, hη₀, hm₀, hs₀, hA₀, hlin₀, hglue₀, hld₀,
    hct₀, hmono₀, htop₀⟩ := exists_collarEnd h₀ g₀ hg₀ hg₀s N hÔo hNl
      (hsegment a (left_mem_Icc.2 hab.le)) q₀
      ((hNcore a (hsegment a (left_mem_Icc.2 hab.le))).trans hΓa) (hq₀ ▸ hε₀) hσ₀.choose_spec.1
      hσ₀.choose_spec.2
  set flip : (Fin n → ℝ) × ℝ → (Fin n → ℝ) × ℝ := fun z => (z.1, -z.2) with hflip
  have hflipc : Continuous flip := continuous_fst.prodMk continuous_snd.neg
  set N' : (Fin n → ℝ) × ℝ → W := fun z => N (flip z) with hN'
  have hfl : ∀ z, IsLocalDiffeomorphAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) 𝓘(ℝ, (Fin n → ℝ) × ℝ) ∞
      flip z := by
    intro z
    have hs : ContDiff ℝ ∞ flip := contDiff_fst.prodMk contDiff_snd.neg
    refine isLocalDiffeomorphAt_of_injective_fderiv rfl isOpen_univ hs.contDiffOn
      (mem_univ z) ?_
    have h : HasFDerivAt flip ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).prod
        (-ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ)) z :=
      hasFDerivAt_fst.prodMk hasFDerivAt_snd.neg
    rw [h.fderiv]
    intro x y hxy
    exact Prod.ext (congrArg Prod.fst hxy :) (neg_injective (congrArg Prod.snd hxy :))
  have hN'l : ∀ z ∈ flip ⁻¹' Ô, IsLocalDiffeomorphAt 𝓘(ℝ, (Fin n → ℝ) × ℝ)
      (manifoldModel (n + 1)) ∞ N' z := fun z hz =>
    IsLocalDiffeomorphAt.comp (hf := hfl z) (hg := hNl _ hz)
  have hbmem : ((0 : Fin n → ℝ), a') ∈ flip ⁻¹' Ô := by
    change ((0 : Fin n → ℝ), -a') ∈ Ô
    rw [← hb]
    exact hsegment b (right_mem_Icc.2 hab.le)
  have hσ₁ : ∃ c, 0 < c ∧ HasDerivAt (fun t => (g₁ (N' (0, t))).2.1 0) c a' := by
    obtain ⟨c, hc, h⟩ := hd₁
    refine ⟨c, hc, h.congr_of_eventuallyEq ?_⟩
    have hm : ∀ᶠ t in 𝓝 a', ((0 : Fin n → ℝ), t) ∈ flip ⁻¹' Ô :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        ((hÔo.preimage hflipc).mem_nhds hbmem)
    filter_upwards [hm] with t ht
    change (g₁ (N (0, -t))).2.1 0 = (g₁ (Γ (-t))).2.1 0
    rw [hNcore (-t) ht]
  obtain ⟨e₁, u₁, H₁, A₁, r₁, s₁, m₁, η₁, he₁, hr₁, hη₁, hm₁, hs₁, hA₁, hlin₁, hglue₁, hld₁,
    hct₁, hmono₁, htop₁⟩ := exists_collarEnd h₁ g₁ hg₁ hg₁s N' (hÔo.preimage hflipc) hN'l
      hbmem q₁ (by
        change N (0, -a') = κ₁ q₁
        rw [← hb]
        exact (hNcore b (hsegment b (right_mem_Icc.2 hab.le))).trans hΓb) (hq₁ ▸ hε₁)
      hσ₁.choose_spec.1 hσ₁.choose_spec.2
  obtain ⟨r₂, δ, hr₂, hδ, hbox⟩ : ∃ r₂ δ : ℝ, 0 < r₂ ∧ 0 < δ ∧
      ∀ v ∈ ball (0 : Fin n → ℝ) r₂, ∀ t ∈ Ioo (a - δ) (b + δ), (v, t) ∈ Ô := by
    have hK : ({0} : Set (Fin n → ℝ)) ×ˢ Icc a b ⊆ Ô := by
      rintro ⟨v, t⟩ ⟨hv, ht⟩
      obtain rfl : v = 0 := hv
      exact hsegment t ht
    obtain ⟨U, I', hU, hI', hKU, hKI, hUI⟩ := generalized_tube_lemma
      (isCompact_singleton (x := (0 : Fin n → ℝ))) (isCompact_Icc (a := a) (b := b)) hÔo hK
    obtain ⟨r₂, hr₂, h₂⟩ := Metric.isOpen_iff.1 hU 0 (hKU rfl)
    obtain ⟨δ, hδ, h₃⟩ := (isCompact_Icc (a := a) (b := b)).exists_thickening_subset_open hI' hKI
    refine ⟨r₂, δ, hr₂, hδ, fun v hv t ht => hUI ⟨h₂ hv, h₃ ?_⟩⟩
    rw [Metric.mem_thickening_iff]
    refine ⟨max a (min t b), ⟨le_max_left _ _, max_le hab.le (min_le_right _ _)⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    rcases le_total t a with h | h
    · rw [max_eq_left ((min_le_left _ _).trans h)]
      exact ⟨by linarith [ht.1], by linarith⟩
    rcases le_total t b with h' | h'
    · rw [min_eq_left h', max_eq_right h]
      exact ⟨by linarith, by linarith⟩
    · rw [min_eq_right h', max_eq_right hab.le]
      exact ⟨by linarith, by linarith [ht.2]⟩
  set η : ℝ := min (min η₀ η₁) (min δ ((b - a) / 4)) with hη
  have hη0 : 0 < η := lt_min (lt_min hη₀ hη₁) (lt_min hδ (by linarith))
  have hηη₀ : η ≤ η₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hηη₁ : η ≤ η₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hηδ : η ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hηab : η ≤ (b - a) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  set r : ℝ := min r₀ (min r₁ r₂) with hr
  have hr0 : 0 < r := lt_min hr₀ (lt_min hr₁ hr₂)
  have hrr₀ : ball (0 : Fin n → ℝ) r ⊆ ball 0 r₀ := ball_subset_ball (min_le_left _ _)
  have hrr₁ : ball (0 : Fin n → ℝ) r ⊆ ball 0 r₁ :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hrr₂ : ball (0 : Fin n → ℝ) r ⊆ ball 0 r₂ :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  set t₀ : ℝ := s₀ with ht₀
  set t₁ : ℝ := -s₁ with ht₁
  have ht₀a : t₀ + η₀ < a - 2 * η₀ := hs₀
  have ht₁b : b + 2 * η₁ < t₁ - η₁ := by
    have := hs₁
    rw [ht₁, hb]
    linarith
  set Δ : ℝ := t₁ - t₀ with hΔ
  have hΔ0 : 0 < Δ := by
    rw [hΔ]
    linarith
  set Ψ₀ : (Fin n → ℝ) × ℝ → W := fun z => κ₀ (e₀.symm (u₀ + z.1), Collaring.atTime z.2) with hΨ₀
  set Ψ₁ : (Fin n → ℝ) × ℝ → W := fun z => κ₁ (e₁.symm (u₁ + z.1), Collaring.atTime z.2) with hΨ₁
  set T : (Fin n → ℝ) × ℝ → W := fun z =>
    if z.2 < a then Ψ₀ (H₀ z) else if z.2 ≤ b then N z else Ψ₁ (H₁ (flip z)) with hT
  have hT₀ : ∀ v ∈ ball (0 : Fin n → ℝ) r, ∀ t < a + η, T (v, t) = Ψ₀ (H₀ (v, t)) := by
    intro v hv t ht
    by_cases h : t < a
    · exact ite_eq_left h
    have h' : t ≤ b := by linarith
    refine (ite_eq_right h).trans ((ite_eq_left h').trans ?_)
    exact (hglue₀ v (hrr₀ hv) t
      ⟨by linarith [not_lt.1 h], by linarith⟩).2.symm
  have hflipm : ∀ t : ℝ, b - η < t → t < b + η → -t ∈ Ioo (a' - η₁) (a' + η₁) := by
    intro t h h'
    have e : a' = -b := by rw [hb, neg_neg]
    exact ⟨by linarith, by linarith⟩
  have hTN : ∀ v ∈ ball (0 : Fin n → ℝ) r, ∀ t ∈ Ioo (a - η) (b + η), T (v, t) = N (v, t) := by
    intro v hv t ht
    by_cases h : t < a
    · exact (ite_eq_left h).trans (hglue₀ v (hrr₀ hv) t ⟨by linarith [ht.1], by linarith⟩).2
    by_cases h' : t ≤ b
    · exact (ite_eq_right h).trans (ite_eq_left h')
    refine (ite_eq_right h).trans ((ite_eq_right h').trans ?_)
    have k := (hglue₁ v (hrr₁ hv) (-t)
      (hflipm t (by linarith [not_le.1 h']) ht.2)).2
    refine k.trans ?_
    change N (v, - -t) = N (v, t)
    rw [neg_neg]
  have hT₁ : ∀ v ∈ ball (0 : Fin n → ℝ) r, ∀ t, b - η < t → T (v, t) = Ψ₁ (H₁ (v, -t)) := by
    intro v hv t ht
    have h : ¬t < a := by
      rw [not_lt]
      linarith
    by_cases h' : t ≤ b
    · refine (ite_eq_right h).trans ((ite_eq_left h').trans ?_)
      have k := (hglue₁ v (hrr₁ hv) (-t) (hflipm t ht (by linarith))).2
      refine Eq.trans ?_ k.symm
      change N (v, t) = N (v, - -t)
      rw [neg_neg]
    · exact (ite_eq_right h).trans (ite_eq_right h')
  have hheight₀ : ∀ t ∈ Ico t₀ a, ∃ h : ℝ, 0 ≤ h ∧ h < ε₀ ∧ (H₀ (0, t)).2 = h ∧
      T (0, t) = κ₀ (e₀.symm (u₀ + (H₀ (0, t)).1), Collaring.atTime h) := by
    intro t ht
    have h00 : (H₀ (0, t₀)).2 = 0 := by
      rw [hlin₀ 0 (mem_ball_self hr₀) t₀ (by linarith)]
      change m₀ * (t₀ - t₀) = 0
      rw [sub_self, mul_zero]
    have hat : t₀ ≤ a := by linarith
    have h₁' : (H₀ (0, t₀)).2 ≤ (H₀ (0, t)).2 :=
      hmono₀.monotoneOn (left_mem_Icc.2 hat) ⟨ht.1, ht.2.le⟩ ht.1
    have h₂' : (H₀ (0, t)).2 < (H₀ (0, a)).2 :=
      hmono₀ ⟨ht.1, ht.2.le⟩ (right_mem_Icc.2 hat) ht.2
    rw [htop₀, hq₀] at h₂'
    refine ⟨_, h00 ▸ h₁', h₂', rfl, hT₀ 0 (mem_ball_self hr0) t (by linarith [ht.2])⟩
  have hheight₁ : ∀ t ∈ Ioc b t₁, ∃ h : ℝ, 0 ≤ h ∧ h < ε₁ ∧ (H₁ (0, -t)).2 = h ∧
      T (0, t) = κ₁ (e₁.symm (u₁ + (H₁ (0, -t)).1), Collaring.atTime h) := by
    intro t ht
    have h00 : (H₁ (0, s₁)).2 = 0 := by
      rw [hlin₁ 0 (mem_ball_self hr₁) s₁ (by linarith)]
      change m₁ * (s₁ - s₁) = 0
      rw [sub_self, mul_zero]
    have e : a' = -b := by rw [hb, neg_neg]
    have hat : s₁ ≤ a' := by linarith
    have hm : -t ∈ Icc s₁ a' := ⟨by rw [ht₁] at ht; linarith [ht.2], by linarith [ht.1]⟩
    have h₁' : (H₁ (0, s₁)).2 ≤ (H₁ (0, -t)).2 :=
      hmono₁.monotoneOn (left_mem_Icc.2 hat) hm hm.1
    have h₂' : (H₁ (0, -t)).2 < (H₁ (0, a')).2 :=
      hmono₁ hm (right_mem_Icc.2 hat) (by linarith [ht.1])
    rw [htop₁, hq₁] at h₂'
    refine ⟨_, h00 ▸ h₁', h₂', rfl, hT₁ 0 (mem_ball_self hr0) t (by linarith [ht.1])⟩
  have hmid' : ∀ t ∈ Icc a b, T (0, t) = Γ t := fun t ht => by
    rw [hTN 0 (mem_ball_self hr0) t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    exact hNcore t (hsegment t ht)
  have hcol : ∀ {M : Type u} [TopologicalSpace M] (κ : M × EuclideanHalfSpace 1 → W)
      (g : W → M × EuclideanHalfSpace 1), (∀ q, g (κ q) = q) → ∀ (x y : M) (h k : ℝ), 0 ≤ h →
      0 ≤ k → κ (x, Collaring.atTime h) = κ (y, Collaring.atTime k) → h = k := by
    intro M _ κ g hg x y h k hh hk e
    have e' := congrArg (fun w => Collaring.time (g w).2) e
    simp only [hg] at e'
    rwa [Collaring.time_atTime_of_nonneg hh, Collaring.time_atTime_of_nonneg hk] at e'
  have htime₀ : ∀ h : ℝ, 0 ≤ h → h < ε₀ → (Collaring.atTime h).1 0 ≤ H := fun h hh hh' => by
    change Collaring.time (Collaring.atTime h) ≤ H
    rw [Collaring.time_atTime_of_nonneg hh]
    linarith
  have htime₁ : ∀ h : ℝ, 0 ≤ h → h < ε₁ → (Collaring.atTime h).1 0 ≤ H := fun h hh hh' => by
    change Collaring.time (Collaring.atTime h) ≤ H
    rw [Collaring.time_atTime_of_nonneg hh]
    linarith
  have h01 : ∀ t ∈ Ico t₀ a, ∀ t' ∈ Ioc b t₁, T (0, t) ≠ T (0, t') := by
    intro t ht t' ht' e
    obtain ⟨h, hh, hhε, -, hv⟩ := hheight₀ t ht
    obtain ⟨k, hk, hkε, -, hw⟩ := hheight₁ t' ht'
    rw [hv, hw] at e
    exact hsep _ _ (htime₀ h hh hhε) (htime₁ k hk hkε) e
  have h0m : ∀ t ∈ Ico t₀ a, ∀ t' ∈ Icc a b, T (0, t) ≠ T (0, t') := by
    intro t ht t' ht' e
    obtain ⟨h, hh, hhε, -, hv⟩ := hheight₀ t ht
    rw [hv, hmid' t' ht'] at e
    have hq : (Collaring.atTime h).1 0 ≤ ε₀ := by
      change Collaring.time (Collaring.atTime h) ≤ ε₀
      rw [Collaring.time_atTime_of_nonneg hh]
      exact hhε.le
    rcases ht'.1.lt_or_eq with k | k
    · exact hafter₀ t' ⟨k, ht'.2.trans hb1.le⟩ _ hq e.symm
    · rw [← k, hΓa] at e
      have e' := congrArg (fun w => Collaring.time (g₀ w).2) e
      simp only [hg₀] at e'
      rw [Collaring.time_atTime_of_nonneg hh] at e'
      change h = q₀.2.1 0 at e'
      rw [hq₀] at e'
      exact hhε.ne e'
  have h1m : ∀ t ∈ Ioc b t₁, ∀ t' ∈ Icc a b, T (0, t) ≠ T (0, t') := by
    intro t ht t' ht' e
    obtain ⟨h, hh, hhε, -, hv⟩ := hheight₁ t ht
    rw [hv, hmid' t' ht'] at e
    have hq : (Collaring.atTime h).1 0 ≤ ε₁ := by
      change Collaring.time (Collaring.atTime h) ≤ ε₁
      rw [Collaring.time_atTime_of_nonneg hh]
      exact hhε.le
    rcases ht'.2.lt_or_eq with k | k
    · exact hbefore₁ t' ⟨ht'.1, k⟩ _ hq e.symm
    · rw [k, hΓb] at e
      have e' := congrArg (fun w => Collaring.time (g₁ w).2) e
      simp only [hg₁] at e'
      rw [Collaring.time_atTime_of_nonneg hh] at e'
      change h = q₁.2.1 0 at e'
      rw [hq₁] at e'
      exact hhε.ne e'
  have hcore : InjOn (fun t => T (0, t)) (Icc t₀ t₁) := by
    intro t ht t' ht' e
    have split : ∀ s ∈ Icc t₀ t₁, s ∈ Ico t₀ a ∨ s ∈ Icc a b ∨ s ∈ Ioc b t₁ := by
      intro s hs
      rcases lt_or_ge s a with h | h
      · exact Or.inl ⟨hs.1, h⟩
      rcases le_or_gt s b with h' | h'
      · exact Or.inr (Or.inl ⟨h, h'⟩)
      · exact Or.inr (Or.inr ⟨h', hs.2⟩)
    rcases split t ht with h | h | h <;> rcases split t' ht' with h' | h' | h'
    · obtain ⟨k, hk, -, hk₀, hv⟩ := hheight₀ t h
      obtain ⟨k', hk', -, hk₀', hv'⟩ := hheight₀ t' h'
      have e' : T (0, t) = T (0, t') := e
      rw [hv, hv'] at e'
      have hkk := hcol κ₀ g₀ hg₀ _ _ k k' hk hk' e'
      exact hmono₀.injOn ⟨h.1, h.2.le⟩ ⟨h'.1, h'.2.le⟩ (hk₀.trans (hkk.trans hk₀'.symm))
    · exact absurd e (h0m t h t' h')
    · exact absurd e (h01 t h t' h')
    · exact absurd e.symm (h0m t' h' t h)
    · have e' : T (0, t) = T (0, t') := e
      rw [hmid' t h, hmid' t' h'] at e'
      have m : ∀ s ∈ Icc a b, s ∈ Icc (0 : ℝ) 1 := fun s hs =>
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact hΓinj (m t h) (m t' h') e'
    · exact absurd e.symm (h1m t' h' t h)
    · exact absurd e.symm (h01 t' h' t h)
    · exact absurd e (h1m t h t' h')
    · obtain ⟨k, hk, -, hk₀, hv⟩ := hheight₁ t h
      obtain ⟨k', hk', -, hk₀', hv'⟩ := hheight₁ t' h'
      have e' : T (0, t) = T (0, t') := e
      rw [hv, hv'] at e'
      have hkk := hcol κ₁ g₁ hg₁ _ _ k k' hk hk' e'
      have m : ∀ s ∈ Ioc b t₁, -s ∈ Icc s₁ a' := fun s hs =>
        ⟨by have := hs.2; rw [ht₁] at this; linarith, by
          have := hs.1
          rw [hb] at this
          linarith⟩
      exact neg_injective (hmono₁.injOn (m t h) (m t' h') (hk₀.trans (hkk.trans hk₀'.symm)))
  have hlin₀' : ∀ v ∈ ball (0 : Fin n → ℝ) r, ∀ t < t₀ + η,
      T (v, t) = κ₀ (e₀.symm (u₀ + A₀ v), Collaring.atTime (m₀ * (t - t₀))) := by
    intro v hv t ht
    have h : t < a + η := by linarith
    rw [hT₀ v hv t h, hlin₀ v (hrr₀ hv) t (by linarith)]
  have hlin₁' : ∀ v ∈ ball (0 : Fin n → ℝ) r, ∀ t, t₁ - η < t →
      T (v, t) = κ₁ (e₁.symm (u₁ + A₁ v), Collaring.atTime (m₁ * (t₁ - t))) := by
    intro v hv t ht
    have h : b - η < t := by linarith
    have h' : -t < s₁ + η₁ := by
      rw [ht₁] at ht
      linarith
    have e : -t - s₁ = t₁ - t := by
      rw [ht₁]
      ring
    rw [hT₁ v hv t h, hlin₁ v (hrr₁ hv) (-t) h', e]
  have hloc : ∀ v ∈ ball (0 : Fin n → ℝ) r, ∀ t ∈ Icc (t₀ + η) (t₁ - η),
      IsLocalDiffeomorphAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) (manifoldModel (n + 1)) ∞ T (v, t) := by
    intro v hv t ht
    have htt₀ : t₀ < t := by linarith [ht.1]
    have htt₁ : t < t₁ := by linarith [ht.2]
    have hnv : ∀ᶠ w : (Fin n → ℝ) × ℝ in 𝓝 (v, t), w.1 ∈ ball (0 : Fin n → ℝ) r :=
      continuous_fst.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hv)
    have hnt : ∀ l u : ℝ, l < t → t < u →
        ∀ᶠ w : (Fin n → ℝ) × ℝ in 𝓝 (v, t), w.2 ∈ Ioo l u := fun l u hl hu =>
      continuous_snd.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hl hu)
    rcases lt_or_ge t (a + η / 2) with k | k
    · refine WallSurgery.Tori.isLocalDiffeomorphAt_congr
        (hld₀ v (hrr₀ hv) t ⟨htt₀, by linarith⟩) ?_
      filter_upwards [hnv, hnt (t₀) (a + η) htt₀ (by linarith)] with w hw hw'
      exact hT₀ w.1 hw w.2 hw'.2
    rcases lt_or_ge t (b + η / 2) with k' | k'
    · have hm : (v, t) ∈ Ô := hbox _ (hrr₂ hv) t ⟨by linarith, by linarith⟩
      refine WallSurgery.Tori.isLocalDiffeomorphAt_congr (hNl _ hm) ?_
      filter_upwards [hnv, hnt (a - η) (b + η) (by linarith) (by linarith)] with w hw hw'
      exact hTN w.1 hw w.2 hw'
    · have hk := hld₁ v (hrr₁ hv) (-t)
        ⟨by rw [ht₁] at htt₁; linarith, by rw [hb] at k'; linarith⟩
      have hc := IsLocalDiffeomorphAt.comp (hf := hfl (v, t)) (hg := hk)
      refine WallSurgery.Tori.isLocalDiffeomorphAt_congr hc ?_
      filter_upwards [hnv, hnt (b - η) (t + 1) (by linarith) (lt_add_one t)] with w hw hw'
      exact hT₁ w.1 hw w.2 hw'.1
  have htη : t₀ + η < t₁ - η := by linarith
  exact ⟨T, e₀, u₀, A₀, e₁, u₁, A₁, r, t₀, t₁, η, m₀, m₁, he₀, he₁, hr0, hη0, hm₀, hm₁, htη,
    fun v hv => hA₀ v (hrr₀ hv), fun v hv => hA₁ v (hrr₁ hv), hlin₀', hlin₁', hloc, hcore⟩

end Novikov.HomotopySphere
