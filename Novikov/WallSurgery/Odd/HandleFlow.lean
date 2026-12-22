module

public import Novikov.SmoothCobordism.Slide.Ordered
public import Novikov.WallSurgery.Odd.LevelFlowExist

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel RelativeCobordism)
open Novikov.SmoothCobordism Novikov.SmoothCobordism.Rearrange
  Novikov.SmoothCobordism.RelativeCobordism.MorseFunction.GradientLikeField

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}

theorem exists_isLevelCurve {N : ℕ} {e : c.total → EuclideanSpace ℝ (Fin N)} (ha : IsAmbient e)
    {g : c.MorseFunction} {η : g.GradientLikeField} {a b : ℝ} (ha₀ : 0 ≤ a) (hb₁ : b ≤ 1)
    {p : c.total} (hp : p ∈ g.criticalPoints) (hpab : g p ∈ Ioo a b)
    (honly : ∀ q ∈ g.criticalPoints, g q ∈ Icc a b → q = p) {x : c.total} {s : ℝ}
    (hx : g x ∈ Icc a b) (hs : s ∈ Icc a b) (hxp : x ≠ p)
    (hL : x ∈ η.leftHandSet p → s < g p) (hR : x ∈ η.rightHandSet p → g p < s) :
    ∃ δ, IsLevelCurve η e x (min 0 (s - g x)) (max 0 (s - g x)) δ := by
  have hxc : x ∉ g.criticalPoints := fun h => hxp (honly x h hx)
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ = s - g x := ⟨_, rfl⟩
  rw [← ht₀]
  set P : ℝ → Prop := fun l => ∃ δ, IsLevelCurve η e x (min 0 (l * t₀)) (max 0 (l * t₀)) δ
    with hP
  have P0 : P 0 := by
    change ∃ δ, IsLevelCurve η e x (min 0 (0 * t₀)) (max 0 (0 * t₀)) δ
    rw [zero_mul, min_self, max_self]
    exact ⟨_, isLevelCurve_const η hxc⟩
  have hwin : ∀ l ∈ Icc (0 : ℝ) 1, g x + l * t₀ ∈ Icc a b := by
    intro l hl
    have h := (convex_Icc a b) hx hs (sub_nonneg.2 hl.2) hl.1 (sub_add_cancel 1 l)
    have e1 : (1 - l) • g x + l • s = g x + l * t₀ := by
      rw [ht₀, smul_eq_mul, smul_eq_mul]
      ring
    rwa [e1] at h
  have hbounds : ∀ l ∈ Icc (0 : ℝ) 1, -g x ≤ min 0 (l * t₀) ∧ max 0 (l * t₀) ≤ 1 - g x := by
    intro l hl
    have h := hwin l hl
    have h0 := g.mem_Icc x
    exact ⟨le_min (by linarith [h0.1]) (by linarith [h.1]),
      max_le (by linarith [h0.2]) (by linarith [h.2])⟩
  have down : ∀ l l', 0 ≤ l → l ≤ l' → P l' → P l := by
    rintro l l' hl hll ⟨δ, hδ⟩
    refine ⟨δ, hδ.mono ?_ (min_le_left _ _) (le_max_left _ _) ?_⟩
    · rcases le_total 0 t₀ with h | h
      · rw [min_eq_left (mul_nonneg (hl.trans hll) h), min_eq_left (mul_nonneg hl h)]
      · rw [min_eq_right (mul_nonpos_of_nonneg_of_nonpos (hl.trans hll) h),
          min_eq_right (mul_nonpos_of_nonneg_of_nonpos hl h)]
        exact mul_le_mul_of_nonpos_right hll h
    · rcases le_total 0 t₀ with h | h
      · rw [max_eq_right (mul_nonneg (hl.trans hll) h), max_eq_right (mul_nonneg hl h)]
        exact mul_le_mul_of_nonneg_right hll h
      · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos (hl.trans hll) h),
          max_eq_left (mul_nonpos_of_nonneg_of_nonpos hl h)]
  set T : Set ℝ := {l | l ∈ Icc (0 : ℝ) 1 ∧ P l} with hT
  have T0 : (0 : ℝ) ∈ T := ⟨⟨le_rfl, zero_le_one⟩, P0⟩
  have Tbdd : BddAbove T := ⟨1, fun l hl => hl.1.2⟩
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = sSup T := ⟨_, rfl⟩
  have lam0 : 0 ≤ lam := hlam ▸ le_csSup Tbdd T0
  have lam1 : lam ≤ 1 := hlam ▸ csSup_le ⟨0, T0⟩ fun l hl => hl.1.2
  have below : ∀ l, 0 ≤ l → l < lam → P l := by
    intro l hl h
    obtain ⟨l', hl', hll⟩ := exists_lt_of_lt_csSup ⟨0, T0⟩ (hlam ▸ h)
    exact down l l' hl hll.le hl'.2
  have closed : P lam := by
    rcases eq_or_lt_of_le lam0 with h0 | lpos
    · rwa [← h0]
    by_cases ht0 : t₀ = 0
    · have e1 : lam * t₀ = 0 * t₀ := by rw [ht0, mul_zero, mul_zero]
      change ∃ δ, IsLevelCurve η e x (min 0 (lam * t₀)) (max 0 (lam * t₀)) δ
      rw [e1]
      exact P0
    have htw := hwin lam ⟨lam0, lam1⟩
    by_cases hcv : g x + lam * t₀ = g p
    · have hl1 : 0 ≤ lam / 2 := by linarith
      obtain ⟨δ₁, h1⟩ := below (lam / 2) hl1 (by linarith)
      rcases lt_or_gt_of_ne ht0 with hneg | hpos
      · have ht1 : lam / 2 * t₀ < 0 := mul_neg_of_pos_of_neg (by linarith) hneg
        rw [min_eq_right ht1.le, max_eq_left ht1.le] at h1
        have hlt : lam * t₀ < lam / 2 * t₀ := mul_lt_mul_of_neg_right (by linarith) hneg
        have hsp : s ≤ g p := by
          have h2 : t₀ ≤ lam * t₀ := by
            have := mul_le_mul_of_nonpos_right lam1 hneg.le
            rwa [one_mul] at this
          linarith
        have hxR : x ∉ η.rightHandSet p := fun h => absurd (hR h) (not_lt.2 hsp)
        have hm : lam / 2 * t₀ ∈ Icc (lam / 2 * t₀) 0 := left_mem_Icc.2 ht1.le
        have h0m : (0 : ℝ) ∈ Icc (lam / 2 * t₀) 0 := right_mem_Icc.2 ht1.le
        have hgy := h1.value _ hm
        have hyR : δ₁ (lam / 2 * t₀) ∉ η.rightHandSet p := fun h =>
          hxR (h1.zero ▸ (h1.handSet_iff ha hm h0m p).2.1 h)
        have hgyp : g p < g (δ₁ (lam / 2 * t₀)) := by linarith
        have hgy01 : g (δ₁ (lam / 2 * t₀)) ∈ Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_lt ha₀ (hpab.1.trans hgyp), by linarith [(g.mem_Icc x).2]⟩
        obtain ⟨δ₂, h2⟩ := exists_level_below ha ha₀ hp hpab honly hgy01
          (by linarith [hx.2]) hgyp (h1.regular _ hm) hyR
        obtain ⟨δ₃, h3, e3, -⟩ := (h1.shift hm).union ha h2
        rw [sub_self, zero_sub, min_eq_right (by linarith : g p - g (δ₁ (lam / 2 * t₀)) ≤ 0),
          max_eq_left (by linarith : (0 : ℝ) ≤ -(lam / 2 * t₀))] at h3
        rw [sub_self, zero_sub] at e3
        have hm3 : -(lam / 2 * t₀) ∈ Icc (g p - g (δ₁ (lam / 2 * t₀))) (-(lam / 2 * t₀)) :=
          right_mem_Icc.2 (by linarith)
        have h4 := h3.shift hm3
        have ex : δ₃ (-(lam / 2 * t₀)) = x := by
          rw [e3 (right_mem_Icc.2 (by linarith : (0 : ℝ) ≤ -(lam / 2 * t₀)))]
          change δ₁ (-(lam / 2 * t₀) + lam / 2 * t₀) = x
          rw [neg_add_cancel, h1.zero]
        have ea : g p - g (δ₁ (lam / 2 * t₀)) - -(lam / 2 * t₀) = lam * t₀ := by
          rw [hgy, ← hcv]
          ring
        rw [ex, ea, sub_self] at h4
        have htn : lam * t₀ ≤ 0 := by linarith
        refine ⟨fun τ => δ₃ (τ + -(lam / 2 * t₀)), ?_⟩
        rw [min_eq_right htn, max_eq_left htn]
        exact h4
      · have ht1 : 0 < lam / 2 * t₀ := mul_pos (by linarith) hpos
        rw [min_eq_left ht1.le, max_eq_right ht1.le] at h1
        have hlt : lam / 2 * t₀ < lam * t₀ := mul_lt_mul_of_pos_right (by linarith) hpos
        have hsp : g p ≤ s := by
          have h2 : lam * t₀ ≤ t₀ := by
            have := mul_le_mul_of_nonneg_right lam1 hpos.le
            rwa [one_mul] at this
          linarith
        have hxL : x ∉ η.leftHandSet p := fun h => absurd (hL h) (not_lt.2 hsp)
        have hm : lam / 2 * t₀ ∈ Icc 0 (lam / 2 * t₀) := right_mem_Icc.2 ht1.le
        have h0m : (0 : ℝ) ∈ Icc 0 (lam / 2 * t₀) := left_mem_Icc.2 ht1.le
        have hgy := h1.value _ hm
        have hyL : δ₁ (lam / 2 * t₀) ∉ η.leftHandSet p := fun h =>
          hxL (h1.zero ▸ (h1.handSet_iff ha hm h0m p).1.1 h)
        have hgyp : g (δ₁ (lam / 2 * t₀)) < g p := by linarith
        have hgy01 : g (δ₁ (lam / 2 * t₀)) ∈ Ioo (0 : ℝ) 1 :=
          ⟨by linarith [(g.mem_Icc x).1], hgyp.trans_le (hpab.2.le.trans hb₁)⟩
        obtain ⟨δ₂, h2⟩ := exists_level_above ha hp hpab hb₁ honly hgy01
          (by linarith [hx.1]) hgyp (h1.regular _ hm) hyL
        obtain ⟨δ₃, h3, e3, -⟩ := (h1.shift hm).union ha h2
        rw [sub_self, zero_sub, min_eq_left (by linarith : -(lam / 2 * t₀) ≤ 0),
          max_eq_right (by linarith : (0 : ℝ) ≤ g p - g (δ₁ (lam / 2 * t₀)))] at h3
        rw [sub_self, zero_sub] at e3
        have hm3 : -(lam / 2 * t₀) ∈ Icc (-(lam / 2 * t₀)) (g p - g (δ₁ (lam / 2 * t₀))) :=
          left_mem_Icc.2 (by linarith)
        have h4 := h3.shift hm3
        have ex : δ₃ (-(lam / 2 * t₀)) = x := by
          rw [e3 (left_mem_Icc.2 (by linarith : -(lam / 2 * t₀) ≤ 0))]
          change δ₁ (-(lam / 2 * t₀) + lam / 2 * t₀) = x
          rw [neg_add_cancel, h1.zero]
        have ea : g p - g (δ₁ (lam / 2 * t₀)) - -(lam / 2 * t₀) = lam * t₀ := by
          rw [hgy, ← hcv]
          ring
        rw [ex, ea, sub_self] at h4
        have htn : 0 ≤ lam * t₀ := by linarith
        refine ⟨fun τ => δ₃ (τ + -(lam / 2 * t₀)), ?_⟩
        rw [min_eq_left htn, max_eq_right htn]
        exact h4
    · have hnc : g x + lam * t₀ ∉ g '' g.criticalPoints := by
        rintro ⟨q, hq, h⟩
        have hqp := honly q hq (h ▸ htw)
        exact hcv (hqp ▸ h).symm
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
        (((η.finite_criticalPoints.image g).isClosed.isOpen_compl).mem_nhds hnc)
      set κ := ε / (2 * (|t₀| + 1)) with hκ
      have hκ0 : 0 < κ := div_pos hε (by positivity)
      obtain ⟨l₁, hl₁⟩ : ∃ l₁, l₁ = max 0 (lam - κ) := ⟨_, rfl⟩
      have l₁0 : 0 ≤ l₁ := hl₁ ▸ le_max_left _ _
      have l₁lt : l₁ < lam := hl₁ ▸ max_lt lpos (by linarith)
      have l₁d : (lam - l₁) * |t₀| ≤ ε / 2 := by
        have h1 : lam - l₁ ≤ κ := by
          have := le_max_right 0 (lam - κ)
          rw [← hl₁] at this
          linarith
        have h2 : κ * (|t₀| + 1) = ε / 2 := by
          rw [hκ]
          field_simp
        calc (lam - l₁) * |t₀| ≤ κ * (|t₀| + 1) :=
              mul_le_mul h1 (by linarith) (abs_nonneg _) hκ0.le
          _ = ε / 2 := h2
      obtain ⟨δ₁, h1⟩ := below l₁ l₁0 l₁lt
      set K : Set c.total := g ⁻¹' closedBall (g x + lam * t₀) (ε / 2) ∪
        δ₁ '' Icc (min 0 (l₁ * t₀)) (max 0 (l₁ * t₀)) with hK
      have hKc : IsClosed K :=
        (isClosed_closedBall.preimage g.contMDiff.continuous).union
          (isCompact_Icc.image_of_continuousOn
            (h1.continuousOn ha.isClosedEmbedding)).isClosed
      have hKd : Disjoint K g.criticalPoints := by
        refine disjoint_left.2 ?_
        rintro y (hy | ⟨τ, hτ, rfl⟩) hc
        · exact hball (closedBall_subset_ball (half_lt_self hε) hy) (mem_image_of_mem g hc)
        · exact h1.regular τ hτ hc
      obtain ⟨φ, ⟨F⟩, hφ⟩ := exists_bumpFlow ha η hKc hKd
      have e1 := F.eqOn ha h1 fun τ hτ => hφ _ (Or.inr (mem_image_of_mem δ₁ hτ))
      have hb := hbounds lam ⟨lam0, lam1⟩
      refine ⟨F.Φ x, F.unit x _ _ hb.1 (min_le_left _ _) (le_max_left _ _) hb.2 fun τ hτ => ?_⟩
      by_cases hin : τ ∈ Icc (min 0 (l₁ * t₀)) (max 0 (l₁ * t₀))
      · rw [← e1 hin]
        exact hφ _ (Or.inr (mem_image_of_mem δ₁ hin))
      have hτw : τ ∈ Icc (-g x) (1 - g x) := Icc_subset_Icc hb.1 hb.2 hτ
      have hl1w : l₁ * t₀ ∈ Icc (-g x) (1 - g x) := by
        have h := hbounds l₁ ⟨l₁0, l₁lt.le.trans lam1⟩
        exact ⟨h.1.trans (min_le_right _ _), (le_max_right _ _).trans h.2⟩
      have hv : g (F.Φ x (l₁ * t₀)) = g x + l₁ * t₀ := by
        have hm : l₁ * t₀ ∈ Icc (min 0 (l₁ * t₀)) (max 0 (l₁ * t₀)) :=
          ⟨min_le_right _ _, le_max_right _ _⟩
        rw [← e1 hm, h1.value _ hm]
      refine hφ _ (Or.inl ?_)
      change g (F.Φ x τ) ∈ closedBall (g x + lam * t₀) (ε / 2)
      rw [mem_closedBall, Real.dist_eq, abs_le]
      rcases le_total 0 t₀ with h | h
      · rw [min_eq_left (mul_nonneg l₁0 h), max_eq_right (mul_nonneg l₁0 h)] at hin
        rw [min_eq_left (mul_nonneg lam0 h), max_eq_right (mul_nonneg lam0 h)] at hτ
        have hlτ : l₁ * t₀ ≤ τ := by
          by_contra hc
          exact hin ⟨hτ.1, (not_le.1 hc).le⟩
        have hm := F.mono x _ _ hl1w hτw hlτ
        rw [abs_of_nonneg h] at l₁d
        exact ⟨by linarith [hm.1, hτ.2], by linarith [hm.2, hτ.2]⟩
      · rw [min_eq_right (mul_nonpos_of_nonneg_of_nonpos l₁0 h),
          max_eq_left (mul_nonpos_of_nonneg_of_nonpos l₁0 h)] at hin
        rw [min_eq_right (mul_nonpos_of_nonneg_of_nonpos lam0 h),
          max_eq_left (mul_nonpos_of_nonneg_of_nonpos lam0 h)] at hτ
        have hlτ : τ ≤ l₁ * t₀ := by
          by_contra hc
          exact hin ⟨(not_le.1 hc).le, hτ.2⟩
        have hm := F.mono x _ _ hτw hl1w hlτ
        rw [abs_of_nonpos h] at l₁d
        exact ⟨by linarith [hm.2, hτ.1], by linarith [hm.1, hτ.1]⟩
  have top : lam = 1 := by
    by_contra hne
    have hlt : lam < 1 := lt_of_le_of_ne lam1 hne
    obtain ⟨δ, hδ⟩ := closed
    have htm : lam * t₀ ∈ Icc (min 0 (lam * t₀)) (max 0 (lam * t₀)) :=
      ⟨min_le_right _ _, le_max_right _ _⟩
    obtain ⟨Nb, hNb, hNbc, hNbs⟩ := exists_mem_nhds_isClosed_subset
      (η.isClosed_criticalPoints.isOpen_compl.mem_nhds (hδ.regular _ htm))
    set K : Set c.total := δ '' Icc (min 0 (lam * t₀)) (max 0 (lam * t₀)) ∪ Nb with hK
    have hKc : IsClosed K :=
      (isCompact_Icc.image_of_continuousOn
        (hδ.continuousOn ha.isClosedEmbedding)).isClosed.union hNbc
    have hKd : Disjoint K g.criticalPoints := by
      refine disjoint_left.2 ?_
      rintro y (⟨τ, hτ, rfl⟩ | hy) hc
      · exact hδ.regular τ hτ hc
      · exact hNbs hy hc
    obtain ⟨φ, ⟨F⟩, hφ⟩ := exists_bumpFlow ha η hKc hKd
    have e1 := F.eqOn ha hδ fun τ hτ => hφ _ (Or.inl (mem_image_of_mem δ hτ))
    have hb := hbounds lam ⟨lam0, lam1⟩
    have htw : lam * t₀ ∈ Icc (-g x) (1 - g x) :=
      ⟨hb.1.trans (min_le_right _ _), (le_max_right _ _).trans hb.2⟩
    have hmem : F.Φ x ⁻¹' Nb ∈ 𝓝[Icc (-g x) (1 - g x)] (lam * t₀) := by
      refine (F.continuousOn ha x _ htw).preimage_mem_nhdsWithin ?_
      rw [← e1 htm]
      exact hNb
    obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hmem
    set κ := ρ / (2 * (|t₀| + 1)) with hκ
    have hκ0 : 0 < κ := div_pos hρ (by positivity)
    obtain ⟨l', hl'⟩ : ∃ l', l' = min 1 (lam + κ) := ⟨_, rfl⟩
    have l'1 : l' ≤ 1 := hl' ▸ min_le_left _ _
    have l'gt : lam < l' := hl' ▸ lt_min hlt (by linarith)
    have l'd : (l' - lam) * |t₀| < ρ := by
      have h1 : l' - lam ≤ κ := by
        have := min_le_right 1 (lam + κ)
        rw [← hl'] at this
        linarith
      have h2 : κ * (|t₀| + 1) = ρ / 2 := by
        rw [hκ]
        field_simp
      calc (l' - lam) * |t₀| ≤ κ * (|t₀| + 1) :=
            mul_le_mul h1 (by linarith) (abs_nonneg _) hκ0.le
        _ = ρ / 2 := h2
        _ < ρ := half_lt_self hρ
    have l'0 : 0 ≤ l' := lam0.trans l'gt.le
    have hb' := hbounds l' ⟨l'0, l'1⟩
    have hP' : P l' := by
      refine ⟨F.Φ x, F.unit x _ _ hb'.1 (min_le_left _ _) (le_max_left _ _) hb'.2
        fun τ hτ => ?_⟩
      by_cases hin : τ ∈ Icc (min 0 (lam * t₀)) (max 0 (lam * t₀))
      · rw [← e1 hin]
        exact hφ _ (Or.inl (mem_image_of_mem δ hin))
      have hτw : τ ∈ Icc (-g x) (1 - g x) := Icc_subset_Icc hb'.1 hb'.2 hτ
      refine hφ _ (Or.inr (hsub ⟨?_, hτw⟩))
      rw [mem_ball, Real.dist_eq]
      refine lt_of_le_of_lt ?_ l'd
      rcases le_total 0 t₀ with h | h
      · rw [min_eq_left (mul_nonneg lam0 h), max_eq_right (mul_nonneg lam0 h)] at hin
        rw [min_eq_left (mul_nonneg l'0 h), max_eq_right (mul_nonneg l'0 h)] at hτ
        have hlτ : lam * t₀ ≤ τ := by
          by_contra hc
          exact hin ⟨hτ.1, (not_le.1 hc).le⟩
        rw [abs_of_nonneg h, abs_of_nonneg (sub_nonneg.2 hlτ), sub_mul]
        linarith [hτ.2]
      · rw [min_eq_right (mul_nonpos_of_nonneg_of_nonpos lam0 h),
          max_eq_left (mul_nonpos_of_nonneg_of_nonpos lam0 h)] at hin
        rw [min_eq_right (mul_nonpos_of_nonneg_of_nonpos l'0 h),
          max_eq_left (mul_nonpos_of_nonneg_of_nonpos l'0 h)] at hτ
        have hlτ : τ ≤ lam * t₀ := by
          by_contra hc
          exact hin ⟨(not_le.1 hc).le, hτ.2⟩
        rw [abs_of_nonpos h, abs_of_nonpos (sub_nonpos.2 hlτ), mul_neg, sub_mul]
        linarith [hτ.1]
    exact absurd (hlam ▸ le_csSup Tbdd ⟨⟨l'0, l'1⟩, hP'⟩ : l' ≤ lam) (not_le.2 l'gt)
  rw [top] at closed
  change ∃ δ, IsLevelCurve η e x (min 0 (1 * t₀)) (max 0 (1 * t₀)) δ at closed
  rwa [one_mul] at closed

theorem isLevelCurve_side {N : ℕ} {e : c.total → EuclideanSpace ℝ (Fin N)} (ha : IsAmbient e)
    {g : c.MorseFunction} (η : g.GradientLikeField) (β : B) (s : unitInterval) :
    IsLevelCurve η e (c.side (β, s)) (-s) (1 - s)
      fun τ => c.side (β, projIcc 0 1 zero_le_one (s + τ)) := by
  have hm : MapsTo (fun τ : ℝ => (s : ℝ) + τ) (Icc (-(s : ℝ)) (1 - s)) (Icc 0 1) := fun τ hτ =>
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hreg : ∀ t : unitInterval, c.side (β, t) ∉ g.criticalPoints := fun t hc => by
    have h := rate_side η β t
    rw [rate_eq_zero η hc] at h
    exact zero_ne_one h
  refine ⟨neg_nonpos.2 s.2.1, sub_nonneg.2 s.2.2, ?_, fun τ _ => hreg _, fun τ hτ => ?_,
    fun τ hτ => ?_⟩
  · rw [add_zero, projIcc_val]
  · rw [g.apply_side, g.apply_side, projIcc_of_mem zero_le_one (hm hτ)]
  · have h := hasDerivWithinAt_comp_ambient ha.smooth
      (Novikov.SmoothCobordism.LevelGroup.isMIntegralCurveOn_side_curve (ξ := η) β _ (hm hτ))
    have h2 := h.scomp τ ((hasDerivAt_id τ).const_add (s : ℝ)).hasDerivWithinAt hm
    rw [one_smul] at h2
    refine h2.congr_deriv ?_
    rw [velocity, rate_side, inv_one, one_smul]

def levelFlowDomain (g : c.MorseFunction) (η : g.GradientLikeField) (a b : ℝ) (p : c.total) :
    Set (c.total × ℝ) :=
  {z | g z.1 ∈ Icc a b ∧ z.2 ∈ Icc a b ∧ z.1 ≠ p ∧ (z.1 ∈ η.leftHandSet p → z.2 < g p) ∧
    (z.1 ∈ η.rightHandSet p → g p < z.2)}

theorem exists_levelFlow (g : c.MorseFunction) (η : g.GradientLikeField) {a b : ℝ} (ha₀ : 0 ≤ a)
    (hb₁ : b ≤ 1) (p : c.total) (hp : p ∈ g.criticalPoints) (hpab : g p ∈ Ioo a b)
    (honly : ∀ q ∈ g.criticalPoints, g q ∈ Icc a b → q = p) :
    ∃ Ψ : c.total × ℝ → c.total,
      ContMDiffOn ((cobordismModel (k + 1)).prod 𝓘(ℝ)) (cobordismModel (k + 1)) ∞ Ψ
        (levelFlowDomain g η a b p) ∧
      (∀ z ∈ levelFlowDomain g η a b p, g (Ψ z) = z.2) ∧
      (∀ z ∈ levelFlowDomain g η a b p, Ψ (z.1, g z.1) = z.1) ∧
      (∀ z ∈ levelFlowDomain g η a b p, ∀ s,
        (Ψ z, s) ∈ levelFlowDomain g η a b p ↔ (z.1, s) ∈ levelFlowDomain g η a b p) ∧
      (∀ z ∈ levelFlowDomain g η a b p, ∀ s, (z.1, s) ∈ levelFlowDomain g η a b p →
        Ψ (Ψ z, s) = Ψ (z.1, s)) ∧
      (∀ (γ : ℝ → c.total) (T : ℝ), IsMIntegralCurveOn γ η.toFun (uIcc 0 T) →
        (∀ t ∈ uIcc 0 T, g (γ t) ∈ Icc a b) → γ 0 ≠ p → Ψ (γ 0, g (γ T)) = γ T) ∧
      ∀ β s t, (c.side (β, s), t) ∈ levelFlowDomain g η a b p →
        ∃ s', Ψ (c.side (β, s), t) = c.side (β, s') := by
  classical
  obtain ⟨N, e, he, hemb, hinj⟩ :=
    exists_embedding_euclidean_of_compact (I := cobordismModel (k + 1)) (M := c.total)
  have ha : IsAmbient e := ⟨he, hemb, hinj⟩
  set D := levelFlowDomain g η a b p with hD
  let Q : c.total × ℝ → (ℝ → c.total) → Prop := fun z δ =>
    ∃ m M, IsLevelCurve η e z.1 m M δ ∧ z.2 - g z.1 ∈ Icc m M
  let Ψ : c.total × ℝ → c.total := fun z =>
    if h : ∃ δ, Q z δ then h.choose (z.2 - g z.1) else z.1
  have Ψeq : ∀ (x : c.total) (s m M : ℝ) (δ : ℝ → c.total), IsLevelCurve η e x m M δ →
      s - g x ∈ Icc m M → Ψ (x, s) = δ (s - g x) := by
    intro x s m M δ hδ hm
    have h : ∃ δ, Q (x, s) δ := ⟨δ, m, M, hδ, hm⟩
    obtain ⟨m', M', h', hm'⟩ := h.choose_spec
    obtain ⟨δ'', -, e1, e2⟩ := hδ.union ha h'
    change (if h : ∃ δ, Q (x, s) δ then h.choose (s - g x) else x) = δ (s - g x)
    rw [dite_eq_left h]
    exact (e2 hm').symm.trans (e1 hm)
  have reach : ∀ z ∈ D, ∃ δ, IsLevelCurve η e z.1 (min 0 (z.2 - g z.1))
      (max 0 (z.2 - g z.1)) δ := by
    rintro ⟨x, s⟩ ⟨hx, hs, hxp, hL, hR⟩
    exact exists_isLevelCurve ha ha₀ hb₁ hp hpab honly hx hs hxp hL hR
  have hmm : ∀ t : ℝ, t ∈ Icc (min 0 t) (max 0 t) := fun t =>
    ⟨min_le_right _ _, le_max_right _ _⟩
  have hreg : ∀ z ∈ D, z.1 ∉ g.criticalPoints := fun z hz h => hz.2.2.1 (honly _ h hz.1)
  refine ⟨Ψ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z₀ hz₀
    obtain ⟨δ₀, h0⟩ := reach z₀ hz₀
    set I₀ := Icc (min 0 (z₀.2 - g z₀.1)) (max 0 (z₀.2 - g z₀.1)) with hI₀
    have hKc : IsClosed (δ₀ '' I₀) :=
      (isCompact_Icc.image_of_continuousOn (h0.continuousOn ha.isClosedEmbedding)).isClosed
    have hKd : δ₀ '' I₀ ⊆ g.criticalPointsᶜ := by
      rintro y ⟨τ, hτ, rfl⟩
      exact h0.regular τ hτ
    obtain ⟨U, hU, hKU, hUc⟩ :=
      normal_exists_closure_subset hKc η.isClosed_criticalPoints.isOpen_compl hKd
    obtain ⟨φ, ⟨F⟩, hφ⟩ := exists_bumpFlow ha η (K := closure U) isClosed_closure
      (disjoint_left.2 fun y hy hc => hUc hy hc)
    obtain ⟨V, hV, hVU⟩ := ha.isClosedEmbedding.isEmbedding.isOpen_iff.1 hU
    have e1 := F.eqOn ha h0 fun τ hτ => hφ _ (subset_closure (hKU (mem_image_of_mem δ₀ hτ)))
    have hwin : ∀ z ∈ D, ∀ τ ∈ Icc (min 0 (z.2 - g z.1)) (max 0 (z.2 - g z.1)),
        τ ∈ Icc (-g z.1) (1 - g z.1) := by
      intro z hz τ hτ
      have h1 := g.mem_Icc z.1
      have h2 : z.2 ∈ Icc (0 : ℝ) 1 := ⟨ha₀.trans hz.2.1.1, hz.2.1.2.trans hb₁⟩
      exact ⟨(le_min (by linarith [h1.1]) (by linarith [h2.1])).trans hτ.1,
        hτ.2.trans (max_le (by linarith [h1.2]) (by linarith [h2.2]))⟩
    have hf : ContMDiff ((cobordismModel (k + 1)).prod 𝓘(ℝ))
        𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ fun z : c.total × ℝ => F.Θ (e z.1) (z.2 - g z.1) := by
      have h1 : ContMDiff ((cobordismModel (k + 1)).prod 𝓘(ℝ))
          𝓘(ℝ, EuclideanSpace ℝ (Fin N) × ℝ) ∞ fun z : c.total × ℝ => (e z.1, z.2 - g z.1) :=
        (ha.smooth.comp contMDiff_fst).prodMk_space
          (contMDiff_snd.sub (g.contMDiff.comp contMDiff_fst))
      exact F.smooth.contMDiff.comp h1
    have hF : Continuous fun q : (c.total × ℝ) × ℝ =>
        F.Θ (e q.1.1) (q.2 * (q.1.2 - g q.1.1)) := by
      have h1 : Continuous fun q : (c.total × ℝ) × ℝ => e q.1.1 :=
        ha.smooth.continuous.comp (continuous_fst.comp continuous_fst)
      have h2 : Continuous fun q : (c.total × ℝ) × ℝ => q.2 * (q.1.2 - g q.1.1) :=
        continuous_snd.mul ((continuous_snd.comp continuous_fst).sub
          (g.contMDiff.continuous.comp (continuous_fst.comp continuous_fst)))
      exact F.smooth.continuous.comp (h1.prodMk h2)
    have hW : ∀ᶠ z in 𝓝 z₀, ∀ l ∈ Icc (0 : ℝ) 1, F.Θ (e z.1) (l * (z.2 - g z.1)) ∈ V := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun l hl => ?_
      refine hF.continuousAt.preimage_mem_nhds (hV.mem_nhds ?_)
      have hτ : l * (z₀.2 - g z₀.1) ∈ I₀ := by
        rcases le_total 0 (z₀.2 - g z₀.1) with h | h
        · rw [hI₀, min_eq_left h, max_eq_right h]
          exact ⟨mul_nonneg hl.1 h, mul_le_of_le_one_left h hl.2⟩
        · rw [hI₀, min_eq_right h, max_eq_left h]
          refine ⟨?_, mul_nonpos_of_nonneg_of_nonpos hl.1 h⟩
          have := mul_le_mul_of_nonpos_right hl.2 h
          rwa [one_mul] at this
      change F.Θ (e z₀.1) (l * (z₀.2 - g z₀.1)) ∈ V
      rw [← F.spec _ _ (hwin z₀ hz₀ _ hτ), ← e1 hτ]
      change δ₀ (l * (z₀.2 - g z₀.1)) ∈ e ⁻¹' V
      rw [hVU]
      exact hKU (mem_image_of_mem δ₀ hτ)
    set W : Set (c.total × ℝ) :=
      {z | ∀ l ∈ Icc (0 : ℝ) 1, F.Θ (e z.1) (l * (z.2 - g z.1)) ∈ V} with hWd
    have hG : ContMDiffOn ((cobordismModel (k + 1)).prod 𝓘(ℝ)) (cobordismModel (k + 1)) ∞
        (fun z => F.Φ z.1 (z.2 - g z.1)) (D ∩ W) :=
      contMDiffOn_of_comp_ambient ha.smooth ha.isClosedEmbedding ha.injective_mfderiv hf
        fun z hz => F.spec _ _ (hwin z hz.1 _ (hmm _))
    have hEq : ∀ z ∈ D ∩ W, Ψ z = F.Φ z.1 (z.2 - g z.1) := by
      rintro z ⟨hz, hzW⟩
      have h1 := hwin z hz
      have h2 : IsLevelCurve η e z.1 (min 0 (z.2 - g z.1)) (max 0 (z.2 - g z.1)) (F.Φ z.1) := by
        refine F.unit _ _ _ (h1 _ (left_mem_Icc.2 ((min_le_left _ _).trans (le_max_left _ _)))).1
          (min_le_left _ _) (le_max_left _ _)
          (h1 _ (right_mem_Icc.2 ((min_le_left _ _).trans (le_max_left _ _)))).2 fun τ hτ => ?_
        obtain ⟨l, hl, hlτ⟩ : ∃ l ∈ Icc (0 : ℝ) 1, l * (z.2 - g z.1) = τ := by
          by_cases h : z.2 - g z.1 = 0
          · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
            rw [h, min_self, max_self] at hτ
            rw [zero_mul, le_antisymm hτ.2 hτ.1]
          refine ⟨τ / (z.2 - g z.1), ?_, div_mul_cancel₀ _ h⟩
          rcases lt_or_gt_of_ne h with h' | h'
          · rw [min_eq_right h'.le, max_eq_left h'.le] at hτ
            exact ⟨div_nonneg_of_nonpos hτ.2 h'.le, (div_le_one_of_neg h').2 hτ.1⟩
          · rw [min_eq_left h'.le, max_eq_right h'.le] at hτ
            exact ⟨div_nonneg hτ.1 h'.le, (div_le_one h').2 hτ.2⟩
        have h3 := hzW l hl
        rw [hlτ, ← F.spec _ _ (h1 τ hτ)] at h3
        have h4 : F.Φ z.1 τ ∈ e ⁻¹' V := h3
        rw [hVU] at h4
        exact hφ _ (subset_closure h4)
      exact Ψeq z.1 z.2 _ _ _ h2 (hmm _)
    have hWn : W ∈ 𝓝 z₀ := hW
    have hz₀W : z₀ ∈ D ∩ W := ⟨hz₀, mem_of_mem_nhds hWn⟩
    exact ((hG.congr hEq) z₀ hz₀W).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hWn))
  · intro z hz
    obtain ⟨δ, h⟩ := reach z hz
    rw [show Ψ z = δ (z.2 - g z.1) from Ψeq z.1 z.2 _ _ δ h (hmm _), h.value _ (hmm _)]
    ring
  · intro z hz
    have h := isLevelCurve_const (e := e) η (hreg z hz)
    exact Ψeq z.1 (g z.1) 0 0 _ h (by rw [sub_self]; exact ⟨le_rfl, le_rfl⟩)
  · intro z hz s
    obtain ⟨δ, h⟩ := reach z hz
    have e1 : Ψ z = δ (z.2 - g z.1) := Ψeq z.1 z.2 _ _ δ h (hmm _)
    have h0 : (0 : ℝ) ∈ Icc (min 0 (z.2 - g z.1)) (max 0 (z.2 - g z.1)) := ⟨h.low, h.high⟩
    have hv : g (Ψ z) ∈ Icc a b := by
      have e2 : g (Ψ z) = z.2 := by
        rw [e1, h.value _ (hmm _)]
        ring
      rw [e2]
      exact hz.2.1
    have hne : Ψ z ≠ p := fun hc => h.regular _ (hmm _) (by rw [← e1, hc]; exact hp)
    have hL : Ψ z ∈ η.leftHandSet p ↔ z.1 ∈ η.leftHandSet p := by
      rw [e1]
      exact ((h.handSet_iff ha (hmm _) h0 p).1).trans (by rw [h.zero])
    have hR : Ψ z ∈ η.rightHandSet p ↔ z.1 ∈ η.rightHandSet p := by
      rw [e1]
      exact ((h.handSet_iff ha (hmm _) h0 p).2).trans (by rw [h.zero])
    change (g (Ψ z) ∈ Icc a b ∧ s ∈ Icc a b ∧ Ψ z ≠ p ∧ (Ψ z ∈ η.leftHandSet p → s < g p) ∧
        (Ψ z ∈ η.rightHandSet p → g p < s)) ↔
      (g z.1 ∈ Icc a b ∧ s ∈ Icc a b ∧ z.1 ≠ p ∧ (z.1 ∈ η.leftHandSet p → s < g p) ∧
        (z.1 ∈ η.rightHandSet p → g p < s))
    rw [hL, hR]
    exact ⟨fun h' => ⟨hz.1, h'.2.1, hz.2.2.1, h'.2.2.2⟩,
      fun h' => ⟨hv, h'.2.1, hne, h'.2.2.2⟩⟩
  · intro z hz s hs
    obtain ⟨δ₁, h1⟩ := reach z hz
    obtain ⟨δ₂, h2⟩ := reach (z.1, s) hs
    obtain ⟨δ, h, e1, e2⟩ := h1.union ha h2
    have m1 : z.2 - g z.1 ∈ Icc (min (min 0 (z.2 - g z.1)) (min 0 (s - g z.1)))
        (max (max 0 (z.2 - g z.1)) (max 0 (s - g z.1))) :=
      ⟨(min_le_left _ _).trans (min_le_right _ _), (le_max_right _ _).trans (le_max_left _ _)⟩
    have m2 : s - g z.1 ∈ Icc (min (min 0 (z.2 - g z.1)) (min 0 (s - g z.1)))
        (max (max 0 (z.2 - g z.1)) (max 0 (s - g z.1))) :=
      ⟨(min_le_right _ _).trans (min_le_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
    have a1 : Ψ z = δ (z.2 - g z.1) := Ψeq z.1 z.2 _ _ δ h m1
    have a2 : Ψ (z.1, s) = δ (s - g z.1) := Ψeq z.1 s _ _ δ h m2
    have h3 := h.shift m1
    have hv : g (δ (z.2 - g z.1)) = z.2 := by
      rw [h.value _ m1]
      ring
    have m3 : s - g (δ (z.2 - g z.1)) ∈
        Icc (min (min 0 (z.2 - g z.1)) (min 0 (s - g z.1)) - (z.2 - g z.1))
          (max (max 0 (z.2 - g z.1)) (max 0 (s - g z.1)) - (z.2 - g z.1)) := by
      rw [hv]
      exact ⟨by linarith [m2.1], by linarith [m2.2]⟩
    rw [a1, a2, Ψeq _ s _ _ _ h3 m3]
    change δ (s - g (δ (z.2 - g z.1)) + (z.2 - g z.1)) = δ (s - g z.1)
    rw [hv]
    exact congrArg δ (by ring)
  · intro γ T hγ hv hγp
    have h0T : (0 : ℝ) ∈ uIcc 0 T := left_mem_uIcc
    have hTT : T ∈ uIcc 0 T := right_mem_uIcc
    have hγ0 : γ 0 ∉ g.criticalPoints := fun h => hγp (honly _ h (hv 0 h0T))
    change IsMIntegralCurveOn γ η.toFun (Icc (min 0 T) (max 0 T)) at hγ
    have hr : ∀ r ∈ Icc (min 0 T) (max 0 T), γ r ∉ g.criticalPoints := fun r hr =>
      notMem_criticalPoints_of_curve ha hγ h0T hr hγ0
    obtain ⟨δ, hδ, hδγ⟩ := isLevelCurve_reparam ha (γ := γ) (κ := fun _ => 1) (min_le_left 0 T)
      (le_max_left 0 T) (fun r hr => by rw [one_smul]; exact hγ r hr) (fun _ _ => one_pos) hr
    have hm : g (γ T) - g (γ 0) ∈ Icc (g (γ (min 0 T)) - g (γ 0))
        (g (γ (max 0 T)) - g (γ 0)) := by
      have hlh := hδ.low.trans hδ.high
      rcases le_total 0 T with h | h
      · rw [max_eq_right h] at hlh ⊢
        exact right_mem_Icc.2 hlh
      · rw [min_eq_right h] at hlh ⊢
        exact left_mem_Icc.2 hlh
    rw [Ψeq _ _ _ _ _ hδ hm]
    exact hδγ T hTT
  · intro β s t hz
    have h := isLevelCurve_side ha η β s
    have hgs : g (c.side (β, s)) = s := g.apply_side β s
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨ha₀.trans hz.2.1.1, hz.2.1.2.trans hb₁⟩
    have hm : t - g (c.side (β, s)) ∈ Icc (-(s : ℝ)) (1 - s) := by
      rw [hgs]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨_, Ψeq _ t _ _ _ h hm⟩

end Novikov.WallSurgery.Odd
