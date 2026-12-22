module

public import OAI.DifferentialTopology.IsotopyExtension
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace OAI OAI.DifferentialTopology
open OAI.GeometricTopology.SmoothEmbedding
open scoped ContDiff

namespace Novikov.SmoothCobordism.SphereSum

variable {X Y : Type} [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]
  {f : ℝ × Y → X} {K : Set Y} {U P : Set X} {I : Set ℝ} {s t m : ℝ}

def TracedOn (f : ℝ × Y → X) (K : Set Y) (U P : Set X) (I : Set ℝ) (s t : ℝ) : Prop :=
  ∃ p : ℝ × X → X, IsDiffeomorphism (track p) ∧ (∀ x, p (0, x) = x) ∧
    (∃ C, IsCompact C ∧ C ⊆ U ∧ ∀ l : ℝ, ∀ x ∉ C, p (l, x) = x) ∧
    (∀ l : ℝ, EqOn (fun x => p (l, x)) id P) ∧
    ∃ γ : ℝ → ℝ, Continuous γ ∧ γ 0 = s ∧ γ 1 = t ∧ (∀ l, γ l ∈ I) ∧
      ∀ᶠ y in 𝓝ˢ K, ∀ l : ℝ, p (l, f (s, y)) = f (γ l, y)

theorem contDiff_step (a : ℝ) : ContDiff ℝ ∞ fun l : ℝ => Real.smoothTransition (3 * l - a) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem smoothAt_of_contDiff {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (x : ℝ) : SmoothAt g x :=
  smoothAt_iff.2 (SmoothNear.of hg)

omit [SmoothRetract Y] in
theorem TracedOn.symm (h : TracedOn f K U P I s t)
    (hst : ∀ᶠ y in 𝓝ˢ K, ∀ p : ℝ × X → X, ∀ γ : ℝ → ℝ, γ 1 = t →
      p (1, f (s, y)) = f (γ 1, y) → p (1, f (s, y)) = f (t, y)) :
    TracedOn f K U P I t s := by
  obtain ⟨p, hp, h0, ⟨C, hC, hCU, hfix⟩, hP, γ, hγ, hγ0, hγ1, hγI, htr⟩ := h
  have h1 : IsDiffeomorphism fun x => p (1, x) := hp.of_track 1
  set e := h1.toHomeomorph with he
  have hev : ∀ x, e x = p (1, x) := fun _ => rfl
  have hes : IsDiffeomorphism ⇑e.symm := (show IsDiffeomorphism ⇑e from h1).symm
  set q : ℝ × X → X := fun z => p (1 - z.1, e.symm z.2) with hq
  have hsm : ∀ z, SmoothAt p z := fun z =>
    (hp.localDiffeoAt z).smoothAt.thenComp (SmoothAt.snd _)
  refine ⟨q, ?_, fun x => ?_, ⟨C, hC, hCU, fun l x hx => ?_⟩, fun l x hx => ?_,
    fun l => γ (1 - l), by fun_prop, ?_, ?_, fun l => hγI _, ?_⟩
  · refine IsDiffeomorphism.track (fun l => ?_) fun z => ?_
    · exact hes.join (hp.of_track (1 - l))
    · have h₁ : SmoothAt (fun w : ℝ × X => (1 - w.1, e.symm w.2)) z := by
        have h₂ : SmoothAt e.symm z.2 := (hes.localDiffeoAt _).smoothAt
        have h₃ : SmoothAt (fun l : ℝ => 1 - l) z.1 :=
          smoothAt_of_contDiff (contDiff_const.sub contDiff_id) _
        exact (SmoothAt.thenComp (SmoothAt.fst z) h₃).mk (SmoothAt.thenComp (SmoothAt.snd z) h₂)
      exact SmoothAt.thenComp h₁ (hsm _)
  · change p (1 - 0, e.symm x) = x
    rw [sub_zero, ← hev, e.apply_symm_apply]
  · change p (1 - l, e.symm x) = x
    have h₁ : e.symm x = x := by
      apply e.injective
      rw [e.apply_symm_apply, hev, hfix 1 x hx]
    rw [h₁, hfix _ x hx]
  · have h₁ : e.symm x = x := by
      apply e.injective
      rw [e.apply_symm_apply, hev]
      exact (hP 1 hx).symm
    change p (1 - l, e.symm x) = x
    rw [h₁]
    exact hP _ hx
  · change γ (1 - 0) = t
    rw [sub_zero, hγ1]
  · change γ (1 - 1) = s
    rw [sub_self, hγ0]
  · filter_upwards [htr, hst] with y hy hy' l
    have h₁ : e.symm (f (t, y)) = f (s, y) := by
      apply e.injective
      rw [e.apply_symm_apply, hev]
      exact (hy' p γ hγ1 (hy 1)).symm
    change p (1 - l, e.symm (f (t, y))) = _
    rw [h₁, hy]

omit [SmoothRetract Y] in
theorem TracedOn.trans (h₁ : TracedOn f K U P I s m) (h₂ : TracedOn f K U P I m t) :
    TracedOn f K U P I s t := by
  obtain ⟨p, hp, h0, ⟨C, hC, hCU, hfix⟩, hP, γ, hγ, hγ0, hγ1, hγI, htr⟩ := h₁
  obtain ⟨p', hp', h0', ⟨C', hC', hCU', hfix'⟩, hP', γ', hγ', hγ0', hγ1', hγI', htr'⟩ := h₂
  set β : ℝ → ℝ := fun l => Real.smoothTransition (3 * l - 0) with hβ
  set β' : ℝ → ℝ := fun l => Real.smoothTransition (3 * l - 2) with hβ'
  have hβ0 : β 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have hβ1 : ∀ l, 1 / 3 ≤ l → β l = 1 := fun l hl =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hβ'0 : ∀ l, l ≤ 2 / 3 → β' l = 0 := fun l hl =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hβ'1 : β' 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  set q : ℝ × X → X := fun z =>
    if z.1 ≤ 1 / 2 then p (β z.1, z.2) else p' (β' z.1, p (1, z.2)) with hq
  have hqa : ∀ z : ℝ × X, z.1 < 2 / 3 → q z = p (β z.1, z.2) := by
    intro z hz
    change (if z.1 ≤ 1 / 2 then _ else _) = _
    split_ifs with h
    · rfl
    · rw [hβ'0 _ hz.le, h0', hβ1 _ (by linarith)]
  have hqb : ∀ z : ℝ × X, 1 / 3 < z.1 → q z = p' (β' z.1, p (1, z.2)) := by
    intro z hz
    change (if z.1 ≤ 1 / 2 then _ else _) = _
    split_ifs with h
    · rw [hβ'0 _ (by linarith), h0', hβ1 _ hz.le]
    · rfl
  have hsm : ∀ z, SmoothAt p z := fun z =>
    (hp.localDiffeoAt z).smoothAt.thenComp (SmoothAt.snd _)
  have hsm' : ∀ z, SmoothAt p' z := fun z =>
    (hp'.localDiffeoAt z).smoothAt.thenComp (SmoothAt.snd _)
  have hslice : ∀ l, IsDiffeomorphism fun x => q (l, x) := by
    intro l
    by_cases hl : l ≤ 1 / 2
    · have e : (fun x => q (l, x)) = fun x => p (β l, x) := funext fun x => ite_eq_left hl
      rw [e]
      exact hp.of_track _
    · have e : (fun x => q (l, x)) = (fun x => p' (β' l, x)) ∘ fun x => p (1, x) :=
        funext fun x => ite_eq_right hl
      rw [e]
      exact (hp.of_track 1).join (hp'.of_track _)
  have hqs : ∀ z, SmoothAt q z := by
    intro z
    have hb : ∀ a : ℝ, SmoothAt (fun w : ℝ × X => Real.smoothTransition (3 * w.1 - a)) z :=
      fun a => SmoothAt.thenComp (SmoothAt.fst z) (smoothAt_of_contDiff (contDiff_step a) _)
    by_cases hz : z.1 < 2 / 3
    · have h : SmoothAt (fun w : ℝ × X => p (β w.1, w.2)) z :=
        SmoothAt.thenComp ((hb 0).mk (SmoothAt.snd z)) (hsm _)
      refine SmoothAt.congrOfEqOnNhd h ?_
      filter_upwards [(continuous_fst.tendsto z).eventually (gt_mem_nhds hz)] with w hw
      exact hqa w hw
    · have h₁ : SmoothAt (fun w : ℝ × X => p (1, w.2)) z :=
        SmoothAt.thenComp ((SmoothAt.const ..).mk (SmoothAt.snd z)) (hsm _)
      have h : SmoothAt (fun w : ℝ × X => p' (β' w.1, p (1, w.2))) z :=
        SmoothAt.thenComp ((hb 2).mk h₁) (hsm' _)
      refine SmoothAt.congrOfEqOnNhd h ?_
      have hz' : 1 / 3 < z.1 := by linarith [not_lt.1 hz]
      filter_upwards [(continuous_fst.tendsto z).eventually (lt_mem_nhds hz')] with w hw
      exact hqb w hw
  set δ : ℝ → ℝ := fun l => if l ≤ 1 / 2 then γ (β l) else γ' (β' l) with hδ
  have hδc : Continuous δ := by
    refine Continuous.if_le (hγ.comp (contDiff_step 0).continuous)
      (hγ'.comp (contDiff_step 2).continuous) continuous_id continuous_const fun l hl => ?_
    have h : l = 1 / 2 := hl
    change γ (β l) = γ' (β' l)
    rw [h, hβ1 _ (by norm_num), hβ'0 _ (by norm_num), hγ1, hγ0']
  refine ⟨q, IsDiffeomorphism.track hslice hqs, fun x => ?_,
    ⟨C ∪ C', hC.union hC', union_subset hCU hCU', fun l x hx => ?_⟩, fun l x hx => ?_,
    δ, hδc, ?_, ?_, fun l => ?_, ?_⟩
  · rw [hqa (0, x) (by norm_num)]
    change p (β 0, x) = x
    rw [hβ0, h0]
  · rw [mem_union, not_or] at hx
    change (if l ≤ 1 / 2 then p (β l, x) else p' (β' l, p (1, x))) = x
    split_ifs
    · exact hfix _ _ hx.1
    · rw [hfix 1 x hx.1, hfix' _ x hx.2]
  · change (if l ≤ 1 / 2 then p (β l, x) else p' (β' l, p (1, x))) = x
    split_ifs
    · exact hP _ hx
    · have e₁ : p (1, x) = x := hP 1 hx
      rw [e₁]
      exact hP' _ hx
  · change (if (0 : ℝ) ≤ 1 / 2 then γ (β 0) else _) = s
    rw [ite_eq_left (by norm_num), hβ0, hγ0]
  · change (if (1 : ℝ) ≤ 1 / 2 then _ else γ' (β' 1)) = t
    rw [ite_eq_right (by norm_num), hβ'1, hγ1']
  · change (if l ≤ 1 / 2 then γ (β l) else γ' (β' l)) ∈ I
    split_ifs
    · exact hγI _
    · exact hγI' _
  · filter_upwards [htr, htr'] with y hy hy' l
    change (if l ≤ 1 / 2 then p (β l, f (s, y)) else p' (β' l, p (1, f (s, y)))) =
      f (if l ≤ 1 / 2 then γ (β l) else γ' (β' l), y)
    split_ifs
    · exact hy _
    · rw [hy 1, hγ1, hy']

theorem tracedOn_step (a : EmbeddingFamily f s K) (b : FixedGermCondition f s K P)
    (k : IsCompact K) (u : U ∈ 𝓝ˢ ((fun x => f (s, x)) '' K)) (hI : Convex ℝ I) (hs : s ∈ I) :
    ∀ᶠ t in 𝓝[I] s, TracedOn f K U P I s t ∧
      ∀ᶠ y in 𝓝ˢ K, ∀ p : ℝ × X → X, ∀ γ : ℝ → ℝ, γ 1 = t →
        p (1, f (s, y)) = f (γ 1, y) → p (1, f (s, y)) = f (t, y) := by
  have htriv : ∀ t : ℝ, ∀ᶠ y in 𝓝ˢ K, ∀ p : ℝ × X → X, ∀ γ : ℝ → ℝ, γ 1 = t →
      p (1, f (s, y)) = f (γ 1, y) → p (1, f (s, y)) = f (t, y) := fun t =>
    Eventually.of_forall fun y p γ e h => e ▸ h
  rcases isEmpty_or_nonempty Y with hY | hY
  · have hK : ∀ Q : Y → Prop, ∀ᶠ y in 𝓝ˢ K, Q y := fun Q =>
      Eventually.of_forall fun y => (hY.false y).elim
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hid : IsDiffeomorphism (track (Prod.snd : ℝ × X → X)) :=
      IsDiffeomorphism.track (fun _ => (IsAmbientIsotopyEnd.refl (X := X) univ).diffeo)
        fun z => SmoothAt.snd z
    refine ⟨⟨Prod.snd, hid, fun _ => rfl,
      ⟨∅, isCompact_empty, empty_subset _, fun _ _ _ => rfl⟩, fun _ _ _ => rfl,
      fun l => s + Real.smoothTransition l * (t - s), ?_, ?_, ?_, fun l => ?_, hK _⟩, hK _⟩
    · exact continuous_const.add (Real.smoothTransition.continuous.mul continuous_const)
    · simp [Real.smoothTransition.zero]
    · simp [Real.smoothTransition.one]
    · exact hI.add_smul_sub_mem hs ht
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have n : Nonempty X := Nonempty.map (fun x => f (s, x)) hY
  let h (x : Y) := f (s, x)
  obtain ⟨g, d⟩ := a.embeddingOn.exists_leftInverseGerms k
  let p (z : ℝ × X) := retract (X := X) (embed z.2 + (embed (f (z.1, g z.2)) - embed (h (g z.2))))
  have w (t : ℝ) (y : X) (e : f (t, g y) = h (g y)) : p (t, y) = y := by simp [p, e]
  have i : LocalDeformation p s (h '' K) P := by
    refine ⟨?_, Filter.Eventually.of_forall fun _ => w _ _ rfl, ?_⟩
    · rintro _ ⟨x, m, rfl⟩
      have v : SmoothAt g (h x) := (d x m).inverseSmoothAt
      have y : SmoothAt f (s, g (h x)) := by
        rw [show g (h x) = x from (d x m).leftInverse_apply]
        exact a.smoothAt _ m
      have j : SmoothAt h (g (h x)) := y.right
      unfold p
      have r : SmoothAt (retract (X := X))
          (embed (h x) + (embed (f (s, g (h x))) - embed (h (g (h x))))) := by
        simpa [h] using SmoothAt.smooth_retract (h x)
      fun_prop
    rintro _ ⟨x, m, rfl⟩
    exact (b x m _ (d x m)).mono fun _ c z => w _ _ (c z)
  obtain ⟨Q, B, hBU, hQ, hQg, hQP⟩ :=
    i.exists_compact_deformation (k.image_of_continuousOn a.embeddingOn.cont) u
  have hfam : ∀ᶠ y in 𝓝ˢ K, ∀ t : ℝ, Q (t, h y) = f (t, y) := by
    refine eventually_nhdsSet_iff_forall.mpr fun x m => ?_
    have hQ' : ∀ᶠ z in 𝓝 (h x), ∀ t : ℝ, Q (t, z) = p (t, z) :=
      hQg.filter_mono (nhds_le_nhdsSet (mem_image_of_mem h m))
    filter_upwards [(d x m).smoothAt.continuousAt.eventually hQ', (d x m).leftInverseNear]
      with r q v t
    change g (h r) = r at v
    rw [q t]
    change retract (embed (h r) + (embed (f (t, g (h r))) - embed (h (g (h r))))) = _
    rw [v]
    simp [h]
  have hgood := hQ.diffeo.and hQP
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hgood
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds s hε)]
    with t ht htε
  refine ⟨?_, htriv t⟩
  set q : ℝ → ℝ := fun l => s + Real.smoothTransition l * (t - s) with hq
  have hqI : ∀ l, q l ∈ I := fun l => hI.add_smul_sub_mem hs ht
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hqb : ∀ l, q l ∈ Metric.ball s ε := fun l =>
    (convex_ball s ε).add_smul_sub_mem (Metric.mem_ball_self hε) htε
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hqs : ContDiff ℝ ∞ q :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have hq0 : q 0 = s := by simp [hq, Real.smoothTransition.zero]
  have hq1 : q 1 = t := by simp [hq, Real.smoothTransition.one]
  refine ⟨fun z => Q (q z.1, z.2), ?_, fun x => ?_,
    ⟨B, hQ.compact, hBU, fun l x hx => hQ.identityOutside _ _ hx⟩,
    fun l => (hball _ (hqb l)).2, q, hqs.continuous, hq0, hq1, hqI, ?_⟩
  · refine IsDiffeomorphism.track (fun l => (hball _ (hqb l)).1.1) fun z => ?_
    exact SmoothAt.thenComp ((SmoothAt.thenComp (SmoothAt.fst z)
      (smoothAt_of_contDiff hqs _)).mk (SmoothAt.snd z)) ((hball _ (hqb _)).1.2 _)
  · change Q (q 0, x) = x
    rw [hq0]
    exact hQ.initial x
  · filter_upwards [hfam] with y hy l
    exact hy _

theorem tracedOn_of_family (a : ∀ s ∈ I, EmbeddingFamily f s K)
    (b : ∀ s ∈ I, FixedGermCondition f s K P) (k : IsCompact K)
    (u : ∀ s ∈ I, U ∈ 𝓝ˢ ((fun x => f (s, x)) '' K)) (hI : Convex ℝ I) {s t : ℝ} (c : s ∈ I)
    (d : t ∈ I) : TracedOn f K U P I s t := by
  have key : ∀ x ∈ I, ∀ᶠ y in 𝓝[I] x, TracedOn f K U P I x y ∧ TracedOn f K U P I y x := by
    intro z m
    refine (tracedOn_step (a z m) (b z m) k (u z m) hI m).mono fun t h => ⟨h.1, h.1.symm h.2⟩
  exact hI.isPreconnected.induction₂' (fun s t => TracedOn f K U P I s t) key
    (fun _ _ _ _ _ _ h w => h.trans w) c d

end Novikov.SmoothCobordism.SphereSum
