module

public import Novikov.WallSurgery.Odd.LevelFlowReach

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff NNReal

namespace Novikov.WallSurgery.Odd

open Novikov.SmoothCobordism Novikov.SmoothCobordism.Rearrange
  Novikov.SmoothCobordism.RelativeCobordism.MorseFunction.GradientLikeField

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {g : c.MorseFunction}
  {N : ℕ} {e : c.total → EuclideanSpace ℝ (Fin N)} {η : g.GradientLikeField}

theorem exists_bumpFlow (ha : IsAmbient e) (η : g.GradientLikeField) {K : Set c.total}
    (hK : IsClosed K) (hd : Disjoint K g.criticalPoints) :
    ∃ φ : c.total → ℝ, Nonempty (BumpFlow η e φ) ∧ ∀ x ∈ K, φ x = 0 := by
  obtain ⟨φ, hφ, h01, hK0, hb, hc⟩ := exists_level_bump hK hd η
  exact ⟨φ, nonempty_bumpFlow η ha.smooth ha.isClosedEmbedding ha.injective_mfderiv hφ h01 hb hc,
    hK0⟩

theorem IsLevelCurve.mem_window {x : c.total} {m M : ℝ} {δ : ℝ → c.total}
    (h : IsLevelCurve η e x m M δ) {τ : ℝ} (hτ : τ ∈ Icc m M) :
    τ ∈ Icc (-g x) (1 - g x) := by
  have h1 := g.mem_Icc (δ τ)
  rw [h.value τ hτ] at h1
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

theorem BumpFlow.eqOn (ha : IsAmbient e) {φ : c.total → ℝ} (F : BumpFlow η e φ) {x : c.total}
    {m M : ℝ} {δ : ℝ → c.total} (h : IsLevelCurve η e x m M δ)
    (hφ : ∀ τ ∈ Icc m M, φ (δ τ) = 0) : EqOn δ (F.Φ x) (Icc m M) := by
  have h0 : (0 : ℝ) ∈ Icc m M := ⟨h.low, h.high⟩
  have heq := ambient_eqOn F.lipschitz (α := fun τ => e (δ τ)) (β := F.Θ (e x))
    (fun τ hτ => by rw [F.velocity_eq _ (hφ τ hτ)]; exact h.deriv τ hτ)
    (fun τ _ => (F.deriv (e x) τ).hasDerivWithinAt) h0 (by rw [F.zero, h.zero])
  intro τ hτ
  refine ha.isClosedEmbedding.injective ?_
  rw [F.spec x τ (h.mem_window hτ)]
  exact heq hτ

theorem BumpFlow.continuousOn (ha : IsAmbient e) {φ : c.total → ℝ} (F : BumpFlow η e φ)
    (x : c.total) : ContinuousOn (F.Φ x) (Icc (-g x) (1 - g x)) := by
  refine ha.isClosedEmbedding.isEmbedding.continuousOn_iff.2 ?_
  have hc : Continuous (F.Θ (e x)) :=
    F.smooth.continuous.comp (continuous_const.prodMk continuous_id)
  exact hc.continuousOn.congr fun t ht => F.spec x t ht

theorem IsLevelCurve.mono {x : c.total} {m M m' M' : ℝ} {δ : ℝ → c.total}
    (h : IsLevelCurve η e x m M δ) (hm : m ≤ m') (hm0 : m' ≤ 0) (hM0 : 0 ≤ M') (hM : M' ≤ M) :
    IsLevelCurve η e x m' M' δ := by
  have hs : Icc m' M' ⊆ Icc m M := Icc_subset_Icc hm hM
  exact ⟨hm0, hM0, h.zero, fun τ hτ => h.regular τ (hs hτ), fun τ hτ => h.value τ (hs hτ),
    fun τ hτ => (h.deriv τ (hs hτ)).mono hs⟩

theorem IsLevelCurve.shift {x : c.total} {m M : ℝ} {δ : ℝ → c.total}
    (h : IsLevelCurve η e x m M δ) {τ₁ : ℝ} (h1 : τ₁ ∈ Icc m M) :
    IsLevelCurve η e (δ τ₁) (m - τ₁) (M - τ₁) fun τ => δ (τ + τ₁) := by
  have hs : MapsTo (fun τ => τ + τ₁) (Icc (m - τ₁) (M - τ₁)) (Icc m M) := fun τ hτ =>
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  refine ⟨by linarith [h1.1], by linarith [h1.2], congrArg δ (zero_add τ₁),
    fun τ hτ => h.regular _ (hs hτ), fun τ hτ => ?_, fun τ hτ => ?_⟩
  · rw [h.value _ (hs hτ), h.value _ h1]
    ring
  · have h2 := (h.deriv _ (hs hτ)).scomp τ
      ((hasDerivAt_id τ).add_const τ₁).hasDerivWithinAt hs
    rw [one_smul] at h2
    exact h2

theorem IsLevelCurve.union (ha : IsAmbient e) {x : c.total} {m M m' M' : ℝ}
    {δ δ' : ℝ → c.total} (h : IsLevelCurve η e x m M δ) (h' : IsLevelCurve η e x m' M' δ') :
    ∃ δ'', IsLevelCurve η e x (min m m') (max M M') δ'' ∧ EqOn δ'' δ (Icc m M) ∧
      EqOn δ'' δ' (Icc m' M') := by
  set K : Set c.total := δ '' Icc m M ∪ δ' '' Icc m' M' with hK
  have hKc : IsCompact K :=
    (isCompact_Icc.image_of_continuousOn (h.continuousOn ha.isClosedEmbedding)).union
      (isCompact_Icc.image_of_continuousOn (h'.continuousOn ha.isClosedEmbedding))
  have hKd : Disjoint K g.criticalPoints := by
    refine disjoint_left.2 ?_
    rintro y (⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩)
    · exact h.regular τ hτ
    · exact h'.regular τ hτ
  obtain ⟨φ, ⟨F⟩, hφ⟩ := exists_bumpFlow ha η hKc.isClosed hKd
  have e1 := F.eqOn ha h fun τ hτ => hφ _ (Or.inl (mem_image_of_mem δ hτ))
  have e2 := F.eqOn ha h' fun τ hτ => hφ _ (Or.inr (mem_image_of_mem δ' hτ))
  refine ⟨F.Φ x, F.unit x _ _ ?_ (min_le_of_left_le h.low) (le_max_of_le_left h.high) ?_
    fun τ hτ => ?_, e1.symm, e2.symm⟩
  · exact le_min (h.mem_window (left_mem_Icc.2 (h.low.trans h.high))).1
      (h'.mem_window (left_mem_Icc.2 (h'.low.trans h'.high))).1
  · exact max_le (h.mem_window (right_mem_Icc.2 (h.low.trans h.high))).2
      (h'.mem_window (right_mem_Icc.2 (h'.low.trans h'.high))).2
  · have : τ ∈ Icc m M ∨ τ ∈ Icc m' M' := by
      rcases le_total τ 0 with h0 | h0
      · rcases min_le_iff.1 hτ.1 with h1 | h1
        · exact Or.inl ⟨h1, h0.trans h.high⟩
        · exact Or.inr ⟨h1, h0.trans h'.high⟩
      · rcases le_max_iff.1 hτ.2 with h1 | h1
        · exact Or.inl ⟨h.low.trans h0, h1⟩
        · exact Or.inr ⟨h'.low.trans h0, h1⟩
    rcases this with h1 | h1
    · rw [← e1 h1]
      exact hφ _ (Or.inl (mem_image_of_mem δ h1))
    · rw [← e2 h1]
      exact hφ _ (Or.inr (mem_image_of_mem δ' h1))

theorem exists_flow_level (ha : IsAmbient e) (η : g.GradientLikeField) {y : c.total}
    (hy : g y ∈ Ioo (0 : ℝ) 1) (hyc : y ∉ g.criticalPoints) {r₁ r₂ : ℝ} (h1 : r₁ ≤ 0)
    (h2 : 0 ≤ r₂) :
    ∃ δ, IsLevelCurve η e y (g (flow η r₁ y) - g y) (g (flow η r₂ y) - g y) δ := by
  have h := isLevelCurve_reparam (η := η) ha (γ := fun r => flow η r y)
    (κ := fun r => speed (g (flow η r y))) h1 h2
    (fun r _ => HasMFDerivAt.hasMFDerivWithinAt (isMIntegralCurve_flow η y r))
    (fun r _ => speed_pos (value_flow_mem_Ioo η hy r))
    fun r _ => flow_notMem_criticalPoints η hyc r
  obtain ⟨δ, hδ, -⟩ := h
  simp only [flow_zero] at hδ
  exact ⟨δ, hδ⟩

section

variable {a b : ℝ} {p : c.total}

theorem exists_level_above (ha : IsAmbient e) (hp : p ∈ g.criticalPoints)
    (hpab : g p ∈ Ioo a b) (hb₁ : b ≤ 1)
    (honly : ∀ q ∈ g.criticalPoints, g q ∈ Icc a b → q = p) {y : c.total}
    (hy : g y ∈ Ioo (0 : ℝ) 1) (hya : a ≤ g y) (hyp : g y < g p) (hyc : y ∉ g.criticalPoints)
    (hL : y ∉ η.leftHandSet p) : ∃ δ, IsLevelCurve η e y 0 (g p - g y) δ := by
  have hu : ∃ u, 0 ≤ u ∧ g p ≤ g (flow η u y) := by
    have h : ∀ᶠ u in atTop, g p < g (flow η u y) := by
      rcases tendsto_criticalPoint_or_tendsto_one η hy with ⟨q, hq, ht⟩ | h1
      · have hqp : q ≠ p := fun h => hL (mem_leftHandSet_of_tendsto_flow η hy hp (h ▸ ht))
        have hgt : Tendsto (fun t => g (flow η t y)) atTop (𝓝 (g q)) :=
          (g.contMDiff.continuous.tendsto q).comp ht
        have hyq : g y ≤ g q := by
          refine ge_of_tendsto hgt ?_
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          have := monotone_value_flow η y ht
          simpa only [flow_zero] using this
        have hq' : b < g q := by
          by_contra hc
          exact hqp (honly q hq ⟨hya.trans hyq, not_lt.1 hc⟩)
        exact hgt.eventually_const_lt (hpab.2.trans hq')
      · exact h1.eventually_const_lt (lt_of_lt_of_le hpab.2 hb₁)
    obtain ⟨u, h1, h2⟩ := ((eventually_ge_atTop (0 : ℝ)).and h).exists
    exact ⟨u, h1, h2.le⟩
  obtain ⟨u, hu0, hu⟩ := hu
  obtain ⟨δ, hδ⟩ := exists_flow_level ha η hy hyc (le_refl (0 : ℝ)) hu0
  rw [flow_zero, sub_self] at hδ
  exact ⟨δ, hδ.mono le_rfl le_rfl (sub_nonneg.2 hyp.le) (by linarith)⟩

theorem exists_level_below (ha : IsAmbient e) (ha₀ : 0 ≤ a) (hp : p ∈ g.criticalPoints)
    (hpab : g p ∈ Ioo a b)
    (honly : ∀ q ∈ g.criticalPoints, g q ∈ Icc a b → q = p) {y : c.total}
    (hy : g y ∈ Ioo (0 : ℝ) 1) (hyb : g y ≤ b) (hyp : g p < g y) (hyc : y ∉ g.criticalPoints)
    (hR : y ∉ η.rightHandSet p) : ∃ δ, IsLevelCurve η e y (g p - g y) 0 δ := by
  have hu : ∃ u, u ≤ 0 ∧ g (flow η u y) ≤ g p := by
    have h : ∀ᶠ u in atBot, g (flow η u y) < g p := by
      rcases tendsto_criticalPoint_or_tendsto_zero η hy with ⟨q, hq, ht⟩ | h1
      · have hqp : q ≠ p := fun h => hR ((mem_rightHandSet_iff η hy hp).2 (h ▸ ht))
        have hgt : Tendsto (fun t => g (flow η t y)) atBot (𝓝 (g q)) :=
          (g.contMDiff.continuous.tendsto q).comp ht
        have hyq : g q ≤ g y := by
          refine le_of_tendsto hgt ?_
          filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
          have := monotone_value_flow η y ht
          simpa only [flow_zero] using this
        have hq' : g q < a := by
          by_contra hc
          exact hqp (honly q hq ⟨not_lt.1 hc, hyq.trans hyb⟩)
        exact hgt.eventually_lt_const (hq'.trans hpab.1)
      · exact h1.eventually_lt_const (lt_of_le_of_lt ha₀ hpab.1)
    obtain ⟨u, h1, h2⟩ := ((eventually_le_atBot (0 : ℝ)).and h).exists
    exact ⟨u, h1, h2.le⟩
  obtain ⟨u, hu0, hu⟩ := hu
  obtain ⟨δ, hδ⟩ := exists_flow_level ha η hy hyc hu0 (le_refl (0 : ℝ))
  rw [flow_zero, sub_self] at hδ
  exact ⟨δ, hδ.mono (by linarith) (sub_nonpos.2 hyp.le) le_rfl le_rfl⟩

end

end Novikov.WallSurgery.Odd
