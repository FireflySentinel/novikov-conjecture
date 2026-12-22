module

public import Novikov.SmoothCobordism.Rearrange.Local
public import Novikov.SmoothCobordism.Trajectory
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Topology.Sequences

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric TopologicalSpace MeasureTheory
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Rearrange

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField

universe u

theorem exists_bump {a b α : ℝ} (hα : max 0 α < b - a) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ x, 0 ≤ β x) ∧ (∀ x, α * β x < 1) ∧
      (∃ e > 0, ∀ x, x ∉ Ioo (a + e) (b - e) → β x = 0) ∧ ∫ x, β x = 1 := by
  set L := b - a with hL
  set m := max 0 α with hm
  have hm0 : 0 ≤ m := le_max_left _ _
  have hL0 : 0 < L := hm0.trans_lt hα
  set rIn := (m + L) / 4 with hrIn
  set rOut := (rIn + L / 2) / 2 with hrOut
  have h1 : 0 < rIn := by
    rw [hrIn]
    linarith
  have h2 : rIn < rOut := by
    rw [hrOut, hrIn]
    linarith
  have h3 : rOut < L / 2 := by
    rw [hrOut, hrIn]
    linarith
  let χ : ContDiffBump ((a + b) / 2) := ⟨rIn, rOut, h1, h2⟩
  refine ⟨χ.normed volume, χ.contDiff_normed, fun x => χ.nonneg_normed x, fun x => ?_,
    ⟨L / 2 - rOut, by linarith, fun x hx => ?_⟩, χ.integral_normed⟩
  · have hb : χ.normed volume x ≤ (2 * rIn)⁻¹ := by
      have h := χ.normed_le_div_measure_closedBall_rIn volume x
      rw [measureReal_def, Real.volume_closedBall,
        ENNReal.toReal_ofReal (by change 0 ≤ 2 * rIn; positivity), one_div] at h
      exact h
    have h0 := χ.nonneg_normed (μ := volume) x
    have hαm : α * χ.normed volume x ≤ m * (2 * rIn)⁻¹ :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) h0).trans
        (mul_le_mul_of_nonneg_left hb hm0)
    refine hαm.trans_lt ?_
    rw [← div_eq_mul_inv, div_lt_one (by positivity), hrIn]
    linarith
  · have hs : x ∉ Function.support (χ.normed volume) := by
      rw [χ.support_normed_eq]
      intro h
      rw [mem_ball, Real.dist_eq, abs_lt] at h
      change -rOut < x - (a + b) / 2 ∧ x - (a + b) / 2 < rOut at h
      refine hx ⟨?_, ?_⟩
      · linarith [h.1]
      · linarith [h.2]
    exact notMem_support.mp hs

theorem exists_reparametrization {b0 b1 t s : ℝ} (ht : t ∈ Ioo b0 b1) (hs : s ∈ Ioo b0 b1) :
    ∃ δ : ℝ → ℝ, ContDiff ℝ ∞ δ ∧ (∀ x, -1 < deriv δ x) ∧ (∀ᶠ x in 𝓝 t, δ x = s - t) ∧
      ∃ e > 0, ∀ x, x ∉ Ioo (b0 + e) (b1 - e) → δ x = 0 := by
  set α := s - t with hα
  have h₁ : max 0 (-α) < t - b0 := max_lt (sub_pos.mpr ht.1) (by
    rw [hα]
    linarith [hs.1])
  have h₂ : max 0 α < b1 - t := max_lt (sub_pos.mpr ht.2) (by
    rw [hα]
    linarith [hs.2])
  obtain ⟨β₁, c₁, n₁, l₁, ⟨e₁, he₁, z₁⟩, i₁⟩ := exists_bump h₁
  obtain ⟨β₂, c₂, n₂, l₂, ⟨e₂, he₂, z₂⟩, i₂⟩ := exists_bump h₂
  set φ : ℝ → ℝ := fun x => α * (β₁ x - β₂ x) with hφ
  have hφc : Continuous φ := continuous_const.mul (c₁.continuous.sub c₂.continuous)
  set δ : ℝ → ℝ := fun x => ∫ y in b0..x, φ y with hδ
  have hd : ∀ x, HasDerivAt δ (φ x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hφc.intervalIntegrable _ _)
      (hφc.stronglyMeasurableAtFilter volume (𝓝 x)) hφc.continuousAt
  have hder : deriv δ = φ := funext fun x => (hd x).deriv
  have hδc : ContDiff ℝ ∞ δ := by
    refine contDiff_infty_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt, ?_⟩
    rw [hder]
    exact contDiff_const.mul (c₁.sub c₂)
  have int : ∀ (β : ℝ → ℝ), (∫ x, β x = 1) → Continuous β → ∀ a b : ℝ, a ≤ b →
      (∀ x, x ∉ Ioc a b → β x = 0) → ∫ x in a..b, β x = 1 := by
    intro β hi hc a b hab hz
    rw [intervalIntegral.integral_of_le hab, ← hi]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero hz
  have zero : ∀ a b : ℝ, (∀ y ∈ uIcc a b, β₁ y = 0) → ∫ y in a..b, β₁ y = 0 := fun a b h => by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) h,
      intervalIntegral.integral_zero]
  have zero₂ : ∀ a b : ℝ, (∀ y ∈ uIcc a b, β₂ y = 0) → ∫ y in a..b, β₂ y = 0 := fun a b h => by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) h,
      intervalIntegral.integral_zero]
  have hsplit : ∀ x, δ x = α * ((∫ y in b0..x, β₁ y) - ∫ y in b0..x, β₂ y) := by
    intro x
    change (∫ y in b0..x, α * (β₁ y - β₂ y)) = _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (c₁.continuous.intervalIntegrable _ _) (c₂.continuous.intervalIntegrable _ _)]
  have full₁ : ∫ y in b0..t, β₁ y = 1 := by
    refine int β₁ i₁ c₁.continuous b0 t ht.1.le fun x hx => z₁ x fun h => hx ?_
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have htb : b0 < t := ht.1
  have htb' : t < b1 := ht.2
  refine ⟨δ, hδc, fun x => ?_, ?_, min e₁ e₂, lt_min he₁ he₂, fun x hx => ?_⟩
  · rw [hder]
    change -1 < α * (β₁ x - β₂ x)
    by_cases h : β₁ x = 0
    · rw [h, zero_sub, mul_neg]
      exact neg_lt_neg (l₂ x)
    · have h' : β₂ x = 0 := by
        refine z₂ x fun hx => ?_
        have : x ∈ Ioo (b0 + e₁) (t - e₁) := by
          by_contra hn
          exact h (z₁ x hn)
        linarith [this.2, hx.1]
      rw [h', sub_zero]
      have := l₁ x
      rw [neg_mul] at this
      linarith
  · have hn : Ioo (t - min e₁ e₂) (t + min e₁ e₂) ∈ 𝓝 t :=
      Ioo_mem_nhds (by linarith [lt_min he₁ he₂]) (by linarith [lt_min he₁ he₂])
    filter_upwards [hn] with x hx
    have hm₁ := min_le_left e₁ e₂
    have hm₂ := min_le_right e₁ e₂
    have a₁ : ∫ y in t..x, β₁ y = 0 := by
      refine zero t x fun y hy => z₁ y fun h => ?_
      have : t - min e₁ e₂ < y := lt_of_lt_of_le (lt_min (by linarith [lt_min he₁ he₂]) hx.1) hy.1
      linarith [h.2]
    have a₂ : ∫ y in t..x, β₂ y = 0 := by
      refine zero₂ t x fun y hy => z₂ y fun h => ?_
      have : y < t + min e₁ e₂ := lt_of_le_of_lt hy.2 (max_lt (by linarith [lt_min he₁ he₂]) hx.2)
      linarith [h.1]
    have a₃ : ∫ y in b0..t, β₂ y = 0 := by
      refine zero₂ b0 t fun y hy => z₂ y fun h => ?_
      rw [uIcc_of_le htb.le] at hy
      linarith [h.1, hy.2]
    rw [hsplit x, ← intervalIntegral.integral_add_adjacent_intervals
      (c₁.continuous.intervalIntegrable b0 t) (c₁.continuous.intervalIntegrable t x),
      ← intervalIntegral.integral_add_adjacent_intervals
      (c₂.continuous.intervalIntegrable b0 t) (c₂.continuous.intervalIntegrable t x),
      full₁, a₁, a₂, a₃]
    ring
  · have hm₁ := min_le_left e₁ e₂
    have hm₂ := min_le_right e₁ e₂
    have hm := lt_min he₁ he₂
    rw [hsplit x]
    by_cases h : x ≤ b0 + min e₁ e₂
    · have a₁ : ∫ y in b0..x, β₁ y = 0 := by
        refine zero b0 x fun y hy => z₁ y fun hy' => ?_
        have : y ≤ b0 + min e₁ e₂ := hy.2.trans (max_le (by linarith) h)
        linarith [hy'.1]
      have a₂ : ∫ y in b0..x, β₂ y = 0 := by
        refine zero₂ b0 x fun y hy => z₂ y fun hy' => ?_
        have : y ≤ max b0 x := hy.2
        rcases le_max_iff.mp this with h' | h'
        · linarith [hy'.1]
        · rcases le_total b0 x with hb | hb
          · linarith [hy'.1]
          · rw [max_eq_left hb] at this
            linarith [hy'.1]
      rw [a₁, a₂, sub_zero, mul_zero]
    · have hx' : b1 - min e₁ e₂ ≤ x := by
        by_contra h'
        exact hx ⟨not_le.mp h, not_le.mp h'⟩
      have a₁ : ∫ y in b0..x, β₁ y = 1 := by
        refine int β₁ i₁ c₁.continuous b0 x (by linarith [not_le.mp h]) fun y hy =>
          z₁ y fun hy' => hy ?_
        refine ⟨by linarith [hy'.1], ?_⟩
        linarith [hy'.2]
      have a₂ : ∫ y in b0..x, β₂ y = 1 := by
        refine int β₂ i₂ c₂.continuous b0 x (by linarith [not_le.mp h]) fun y hy =>
          z₂ y fun hy' => hy ?_
        exact ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
      rw [a₁, a₂, sub_self, mul_zero]

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}

theorem exists_move (f : c.MorseFunction) (ξ : f.GradientLikeField) {q : c.total}
    (hq : q ∈ f.criticalPoints) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hfree : ∀ r ∈ f.criticalPoints, r ≠ q → f r ∈ uIcc (f q) s →
      ¬Link ξ q r ∧ ¬Link ξ r q) :
    ∃ (g : c.MorseFunction) (η : g.GradientLikeField), g.criticalPoints = f.criticalPoints ∧
      η.toFun = ξ.toFun ∧ (∀ l, η.criticalOfIndex l = ξ.criticalOfIndex l) ∧ g q = s ∧
      (∀ r ∈ f.criticalPoints, r ≠ q → g r = f r) ∧
      ∀ᶠ x in 𝓝ˢ ((cobordismModel (k + 1)).boundary c.total), g x = f x := by
  classical
  set I := cobordismModel (k + 1)
  have hfin : f.criticalPoints.Finite := ξ.finite_criticalPoints
  have hfc : Continuous f := f.contMDiff.continuous
  have hfq := mem_Ioo_of_mem_criticalPoints hq
  set m := min (f q) s with hm
  set M := max (f q) s with hM
  have hm0 : 0 < m := lt_min hfq.1 hs.1
  have hM1 : M < 1 := max_lt hfq.2 hs.2
  obtain ⟨b0, hb0, hb0v⟩ : ∃ b0 ∈ Ioo 0 m, ∀ r ∈ f.criticalPoints, f r < m → f r < b0 := by
    have h : ∀ᶠ b in 𝓝[<] m, 0 < b ∧ ∀ r ∈ f.criticalPoints, f r < m → f r < b := by
      refine Eventually.and (nhdsWithin_le_nhds (Ioi_mem_nhds hm0)) ?_
      refine (eventually_all_finite hfin).mpr fun r _ => ?_
      by_cases h : f r < m
      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h)] with b hb _ using hb
      · exact Eventually.of_forall fun _ h' => (h h').elim
    obtain ⟨b, ⟨h₁, h₂⟩, h₃⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨b, ⟨h₁, h₃⟩, h₂⟩
  obtain ⟨b1, hb1, hb1v⟩ : ∃ b1 ∈ Ioo M 1, ∀ r ∈ f.criticalPoints, M < f r → b1 < f r := by
    have h : ∀ᶠ b in 𝓝[>] M, b < 1 ∧ ∀ r ∈ f.criticalPoints, M < f r → b < f r := by
      refine Eventually.and (nhdsWithin_le_nhds (Iio_mem_nhds hM1)) ?_
      refine (eventually_all_finite hfin).mpr fun r _ => ?_
      by_cases h : M < f r
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h)] with b hb _ using hb
      · exact Eventually.of_forall fun _ h' => (h h').elim
    obtain ⟨b, ⟨h₁, h₂⟩, h₃⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨b, ⟨h₃, h₁⟩, h₂⟩
  have hslab : ∀ r ∈ f.criticalPoints, f r ∈ Icc b0 b1 → f r ∈ uIcc (f q) s := by
    intro r hr h
    refine ⟨not_lt.mp fun h' => ?_, not_lt.mp fun h' => ?_⟩
    · exact absurd (hb0v r hr h') (not_lt.mpr h.1)
    · exact absurd (hb1v r hr h') (not_lt.mpr h.2)
  have hqb : f q ∈ Ioo b0 b1 :=
    ⟨hb0.2.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt hb1.1⟩
  have hsb : s ∈ Ioo b0 b1 :=
    ⟨hb0.2.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt hb1.1⟩
  have hb00 : 0 < b0 := hb0.1
  have hb11 : b1 < 1 := hb1.2
  have hb01 : b0 < b1 := hqb.1.trans hqb.2
  have hreg : ∀ x, f x = b0 → x ∉ f.criticalPoints := by
    intro x hx hc
    have := hb0v x hc (hx ▸ hb0.2)
    linarith
  set O : Set c.total := f ⁻¹' Ioo b0 b1 with hO
  have hOo : IsOpen O := isOpen_Ioo.preimage hfc
  have hOi : ∀ x ∈ O, f x ∈ Ioo (0 : ℝ) 1 := fun x hx => ⟨hb00.trans hx.1, hx.2.trans hb11⟩
  set Λ : Set c.total := f ⁻¹' {b0} with hΛ
  have hΛc : IsCompact Λ := (isClosed_singleton.preimage hfc).isCompact
  have hΛi : ∀ y ∈ Λ, f y ∈ Ioo (0 : ℝ) 1 := fun y hy => by
    change f y = b0 at hy
    rw [hy]
    exact ⟨hb00, hb01.trans hb11⟩
  have chain : ∀ p r, p ∈ f.criticalPoints → b0 ≤ f p → f r ≤ b1 →
      Relation.ReflTransGen (Link ξ) p r → (r = q → p = q) ∧ (p = q → r = q) := by
    intro p r hp hpb hrb h
    constructor
    · rintro rfl
      rcases Relation.ReflTransGen.cases_tail h with e | ⟨r', h', hl⟩
      · exact e.symm
      have hfr' : f r' ∈ Icc b0 b1 :=
        ⟨hpb.trans (value_le_of_reflTransGen h'), hl.value_lt.le.trans hrb⟩
      exact ((hfree r' hl.1 hl.2.2.1 (hslab r' hl.1 hfr')).2 hl).elim
    · rintro rfl
      rcases Relation.ReflTransGen.cases_head h with e | ⟨r', hl, h'⟩
      · exact e.symm
      have hfr' : f r' ∈ Icc b0 b1 :=
        ⟨hpb.trans hl.value_lt.le, (value_le_of_reflTransGen h').trans hrb⟩
      exact ((hfree r' hl.2.1 hl.2.2.1.symm (hslab r' hl.2.1 hfr')).1 hl).elim
  set A1 : Set c.total := {y | y ∈ Λ ∧ Tendsto (fun t => flow ξ t y) atTop (𝓝 q)} with hA1
  set A0 : Set c.total := {y | y ∈ Λ ∧ (y ∈ range c.side ∨
    ∃ r ∈ f.criticalPoints, r ≠ q ∧ f r ≤ b1 ∧ Tendsto (fun t => flow ξ t y) atTop (𝓝 r))}
    with hA0
  have limit : ∀ (yn : ℕ → c.total) (y r : c.total), (∀ n, yn n ∈ Λ) → Tendsto yn atTop (𝓝 y) →
      r ∈ f.criticalPoints → f r ≤ b1 →
      (∀ n, Tendsto (fun t => flow ξ t (yn n)) atTop (𝓝 r)) →
      y ∈ Λ ∧ ∃ p ∈ f.criticalPoints, b0 ≤ f p ∧ f p ≤ f r ∧
        Tendsto (fun t => flow ξ t y) atTop (𝓝 p) ∧ Relation.ReflTransGen (Link ξ) p r := by
    intro yn y r hyn hy hr hrb ht
    have hyΛ : y ∈ Λ := (isClosed_singleton.preimage hfc).mem_of_tendsto hy
      (Eventually.of_forall hyn)
    refine ⟨hyΛ, ?_⟩
    have hyc : y ∉ f.criticalPoints := hreg y hyΛ
    obtain ⟨U, hU⟩ := (𝓝 r).exists_antitone_basis
    have htn : ∀ n, ∃ t, 0 ≤ t ∧ flow ξ t (yn n) ∈ U n := fun n =>
      ((eventually_ge_atTop (0 : ℝ)).and ((ht n).eventually (hU.1.mem_of_mem trivial))).exists
    choose tn htn0 htnU using htn
    have hzn : Tendsto (fun n => flow ξ (tn n) (yn n)) atTop (𝓝 r) := hU.tendsto htnU
    have hr1 : f r < 1 := (mem_Ioo_of_mem_criticalPoints hr).2
    rcases exists_broken_trajectory (ξ := ξ) (hΛi y hyΛ) hr1 htn0 hy hzn with
      ⟨t, -, e⟩ | ⟨p, r', hp, hyp, hl, hr', hzr⟩
    · have : flow ξ (-t) r = y := by rw [e, flow_neg_flow]
      rw [flow_criticalPoint ξ hr] at this
      exact (hyc (this ▸ hr)).elim
    have hrr : r = r' := eq_of_tendsto_criticalPoint hr hzr
    subst hrr
    have hyp' : f y ≤ f p := by
      have := value_le_of_tendsto_atTop hyp 0
      rwa [flow_zero] at this
    change f y = b0 at hyΛ
    exact ⟨p, hp, hyΛ ▸ hyp', value_le_of_reflTransGen hl, hyp, hl⟩
  have hsidec : IsClosed (range c.side) :=
    (isCompact_range c.side_isSmoothEmbedding.isEmbedding.continuous).isClosed
  have hA1c : IsClosed A1 := by
    refine IsSeqClosed.isClosed fun yn y hyn hy => ?_
    obtain ⟨hyΛ, p, hp, hpb, -, hyp, hl⟩ := limit yn y q (fun n => (hyn n).1) hy hq hqb.2.le
      fun n => (hyn n).2
    have e := (chain p q hp hpb hqb.2.le hl).1 rfl
    exact ⟨hyΛ, e ▸ hyp⟩
  have hA0c : IsClosed A0 := by
    refine IsSeqClosed.isClosed fun yn y hyn hy => ?_
    have hyΛ : y ∈ Λ := (isClosed_singleton.preimage hfc).mem_of_tendsto hy
      (Eventually.of_forall fun n => (hyn n).1)
    by_cases hside : ∃ᶠ n in atTop, yn n ∈ range c.side
    · exact ⟨hyΛ, Or.inl (hsidec.mem_of_frequently_of_tendsto hside hy)⟩
    have h : ∃ᶠ n in atTop, ∃ r ∈ {r ∈ f.criticalPoints | r ≠ q ∧ f r ≤ b1},
        Tendsto (fun t => flow ξ t (yn n)) atTop (𝓝 r) := by
      rw [not_frequently] at hside
      refine Eventually.frequently ?_
      filter_upwards [hside] with n hn
      obtain ⟨r, hr, hne, hrb, ht⟩ := (hyn n).2.resolve_left hn
      exact ⟨r, ⟨hr, hne, hrb⟩, ht⟩
    have hfin' : {r ∈ f.criticalPoints | r ≠ q ∧ f r ≤ b1}.Finite := hfin.subset fun r h => h.1
    obtain ⟨r, ⟨hr, hne, hrb⟩, hfr⟩ : ∃ r ∈ {r ∈ f.criticalPoints | r ≠ q ∧ f r ≤ b1},
        ∃ᶠ n in atTop, Tendsto (fun t => flow ξ t (yn n)) atTop (𝓝 r) := by
      by_contra hc
      push Not at hc
      have := (eventually_all_finite hfin').mpr hc
      obtain ⟨n, ⟨r, hr, ht⟩, hn⟩ := (h.and_eventually this).exists
      exact hn r hr ht
    obtain ⟨φ, hφ, hφt⟩ := extraction_of_frequently_atTop hfr
    obtain ⟨-, p, hp, hpb, hpr, hyp, hl⟩ := limit (yn ∘ φ) y r (fun n => (hyn _).1)
      (hy.comp hφ.tendsto_atTop) hr hrb hφt
    refine ⟨hyΛ, Or.inr ⟨p, hp, fun e => ?_, hpr.trans hrb, hyp⟩⟩
    exact hne ((chain p r hp hpb hrb hl).2 e)
  have side_limit : ∀ x ∈ range c.side, ∀ (l : Filter ℝ) [l.NeBot] (r : c.total),
      Tendsto (fun t => flow ξ t x) l (𝓝 r) → r ∈ range c.side := by
    rintro _ ⟨⟨b, t⟩, rfl⟩ l _ r h
    exact hsidec.mem_of_tendsto h (Eventually.of_forall fun s => flow_side ξ b t s)
  have crit_side : ∀ r ∈ f.criticalPoints, r ∉ range c.side := by
    intro r hr h
    have hi : (cobordismModel (k + 1)).IsInteriorPoint r :=
      f.isInteriorPoint_of_isCriticalPoint r hr
    have hb : r ∈ (cobordismModel (k + 1)).boundary c.total := by
      rw [c.boundary_total]
      exact Or.inl (Or.inr h)
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).mp hi hb
  have hdisj : Disjoint A0 A1 := by
    rw [disjoint_left]
    rintro y ⟨-, h | ⟨r, -, hne, -, ht⟩⟩ ⟨-, hq'⟩
    · exact crit_side q hq (side_limit y h atTop q hq')
    · exact hne (tendsto_nhds_unique ht hq')
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (cobordismModel (k + 1)) (n := (⊤ : ℕ∞)) hA0c hA1c hdisj
  set hits : c.total → Prop := fun x => ∃ t, f (flow ξ t x) = b0
  set ν : c.total → ℝ := fun x => if h : hits x then ρ (flow ξ h.choose x)
    else if Tendsto (fun t => flow ξ t x) atBot (𝓝 q) then 1 else 0
  have huniq : ∀ x ∈ O, ∀ t t', f (flow ξ t x) = b0 → f (flow ξ t' x) = b0 → t = t' := by
    intro x hx t t' ht ht'
    have hc : x ∉ f.criticalPoints := fun hc =>
      hreg _ ht (by rwa [flow_criticalPoint ξ hc])
    exact (strictMono_value_flow ξ (hOi x hx) hc).injective (ht.trans ht'.symm)
  have hνhit : ∀ x ∈ O, ∀ t, f (flow ξ t x) = b0 → ν x = ρ (flow ξ t x) := by
    intro x hx t ht
    have h : hits x := ⟨t, ht⟩
    change (dite (hits x) _ _) = _
    rw [dite_eq_left h, huniq x hx _ _ h.choose_spec ht]
  have hback : ∀ x ∈ O, ¬hits x → ∃ r ∈ f.criticalPoints, b0 < f r ∧ f r ≤ f x ∧
      Tendsto (fun t => flow ξ t x) atBot (𝓝 r) := by
    intro x hx hn
    have cross : ∀ l : ℝ, l < b0 → Tendsto (fun t => f (flow ξ t x)) atBot (𝓝 l) → False := by
      intro l hl h
      obtain ⟨t, ht, ht0⟩ := ((h.eventually_lt_const hl).and (eventually_le_atBot 0)).exists
      have h0 : f (flow ξ 0 x) = f x := by rw [flow_zero]
      obtain ⟨u, -, hu⟩ := intermediate_value_Icc ht0
        (hfc.comp (continuous_flow_time ξ x)).continuousOn
        (show b0 ∈ Icc (f (flow ξ t x)) (f (flow ξ 0 x)) from ⟨ht.le, h0 ▸ hx.1.le⟩)
      exact hn ⟨u, hu⟩
    rcases tendsto_criticalPoint_or_tendsto_zero ξ (hOi x hx) with ⟨r, hr, h⟩ | h
    · have hle : f r ≤ f x := by
        have := le_value_of_tendsto_atBot h 0
        rwa [flow_zero] at this
      refine ⟨r, hr, ?_, hle, h⟩
      rcases lt_trichotomy (f r) b0 with hlt | heq | hgt
      · exact (cross _ hlt ((hfc.tendsto r).comp h)).elim
      · exact (hreg r heq hr).elim
      · exact hgt
    · exact (cross 0 hb00 h).elim
  have hflowR : ∀ (x r : c.total) (t : ℝ),
      Tendsto (fun s => flow ξ s (flow ξ t x)) atBot (𝓝 r) →
        Tendsto (fun s => flow ξ s x) atBot (𝓝 r) := by
    intro x r t h
    have := tendsto_atBot_flow h (-t)
    rwa [flow_neg_flow] at this
  have key : ∀ x ∈ O, ∀ r ∈ f.criticalPoints, b0 < f r → f r < b1 →
      Tendsto (fun t => flow ξ t x) atBot (𝓝 r) →
      ∀ᶠ x' in 𝓝 x, ν x' = if r = q then 1 else 0 := by
    intro x hx r hr hrb0 hrb1 hxr
    by_contra hcon
    obtain ⟨xn, hxn, hxbad⟩ := exists_seq_forall_of_frequently
      ((not_eventually.mp hcon).and_eventually (hOo.mem_nhds hx))
    by_cases hcase : ∃ᶠ n in atTop, hits (xn n)
    · obtain ⟨φ, hφ, hφh⟩ := extraction_of_frequently_atTop hcase
      choose t ht using hφh
      set y : ℕ → c.total := fun n => flow ξ (t n) (xn (φ n))
      have hyΛ : ∀ n, y n ∈ Λ := ht
      obtain ⟨y₀, hy₀, ψ, hψ, hlim⟩ := hΛc.tendsto_subseq hyΛ
      have htneg : ∀ n, 0 ≤ -t n := by
        intro n
        by_contra h
        rw [not_le, neg_lt_zero] at h
        have hm : f (flow ξ 0 (xn (φ n))) ≤ f (flow ξ (t n) (xn (φ n))) :=
          monotone_value_flow ξ _ h.le
        rw [flow_zero] at hm
        rw [ht n] at hm
        exact absurd (hxbad (φ n)).2.1 (not_lt.mpr hm)
      have hzn : Tendsto (fun n => flow ξ (-t (ψ n)) (y (ψ n))) atTop (𝓝 x) := by
        refine (hxn.comp (hφ.comp hψ).tendsto_atTop).congr fun n => ?_
        exact (flow_neg_flow ξ _ _).symm
      have hy₀b : f y₀ = b0 := hy₀
      rcases exists_broken_trajectory (ξ := ξ) (hΛi y₀ hy₀) (hOi x hx).2 (fun n => htneg (ψ n))
        hlim hzn with ⟨s, -, e⟩ | ⟨p, r', hp, hyp, hl, hr', hzr⟩
      · have hy' : y₀ = flow ξ (-s) x := by rw [e, flow_neg_flow]
        have := le_value_of_tendsto_atBot (tendsto_atBot_flow hxr (-s)) 0
        rw [flow_zero, ← hy', hy₀b] at this
        linarith
      have hrr : r = r' := tendsto_nhds_unique hxr hzr
      subst hrr
      have hpb : b0 ≤ f p := by
        have := value_le_of_tendsto_atTop hyp 0
        rwa [flow_zero, hy₀b] at this
      have hch := chain p r hp hpb hrb1.le hl
      have hνn : ∀ n, ν (xn (φ (ψ n))) = ρ (y (ψ n)) := fun n =>
        hνhit _ (hxbad _).2 _ (ht (ψ n))
      by_cases hrq : r = q
      · have hy1 : y₀ ∈ A1 := ⟨hy₀, hch.1 hrq ▸ hyp⟩
        have hev := hlim.eventually (hρ1.filter_mono (nhds_le_nhdsSet hy1))
        obtain ⟨n, hn⟩ := hev.exists
        apply (hxbad (φ (ψ n))).1
        rw [hνn, ite_eq_left hrq]
        exact hn
      · have hpq : p ≠ q := fun e => hrq (hch.2 e)
        have hy0 : y₀ ∈ A0 :=
          ⟨hy₀, Or.inr ⟨p, hp, hpq, (value_le_of_reflTransGen hl).trans hrb1.le, hyp⟩⟩
        have hev := hlim.eventually (hρ0.filter_mono (nhds_le_nhdsSet hy0))
        obtain ⟨n, hn⟩ := hev.exists
        apply (hxbad (φ (ψ n))).1
        rw [hνn, ite_eq_right hrq]
        exact hn
    · have h : ∃ᶠ n in atTop, ∃ r' ∈ {r' ∈ f.criticalPoints | b0 < f r' ∧ f r' < b1},
          Tendsto (fun t => flow ξ t (xn n)) atBot (𝓝 r') ∧ ¬hits (xn n) := by
        rw [not_frequently] at hcase
        refine Eventually.frequently ?_
        filter_upwards [hcase] with n hn
        obtain ⟨r', hr', h₁, h₂, h₃⟩ := hback _ (hxbad n).2 hn
        exact ⟨r', ⟨hr', h₁, h₂.trans_lt (hxbad n).2.2⟩, h₃, hn⟩
      have hfin' : {r' ∈ f.criticalPoints | b0 < f r' ∧ f r' < b1}.Finite :=
        hfin.subset fun r h => h.1
      obtain ⟨r', ⟨hr', hr'0, hr'1⟩, hfr⟩ :
          ∃ r' ∈ {r' ∈ f.criticalPoints | b0 < f r' ∧ f r' < b1},
          ∃ᶠ n in atTop, Tendsto (fun t => flow ξ t (xn n)) atBot (𝓝 r') ∧ ¬hits (xn n) := by
        by_contra hc
        push Not at hc
        have := (eventually_all_finite hfin').mpr fun r' hr' =>
          show ∀ᶠ n in atTop, ¬(Tendsto (fun t => flow ξ t (xn n)) atBot (𝓝 r') ∧ ¬hits (xn n))
            from (hc r' hr').mono fun n h h' => h'.2 (h h'.1)
        obtain ⟨n, ⟨r', hr', ht⟩, hn⟩ := (h.and_eventually this).exists
        exact hn r' hr' ht
      obtain ⟨φ, hφ, hφt⟩ := extraction_of_frequently_atTop hfr
      have hbad : (r' = q) ≠ (r = q) := by
        intro e
        apply (hxbad (φ 0)).1
        have hn := (hφt 0).2
        have hb := (hφt 0).1
        change (dite (hits (xn (φ 0))) _ _) = _
        rw [dite_eq_right hn]
        have hiff : Tendsto (fun t => flow ξ t (xn (φ 0))) atBot (𝓝 q) ↔ r = q :=
          ⟨fun h => e ▸ tendsto_nhds_unique hb h, fun h => by
            have e' : r' = q := e ▸ h
            exact e' ▸ hb⟩
        by_cases hrq : r = q
        · rw [ite_eq_left (hiff.mpr hrq), ite_eq_left hrq]
        · rw [ite_eq_right (mt hiff.mp hrq), ite_eq_right hrq]
      obtain ⟨U, hU⟩ := (𝓝 r').exists_antitone_basis
      have htn : ∀ n, ∃ t, 0 ≤ t ∧ flow ξ (-t) (xn (φ n)) ∈ U n := fun n =>
        ((eventually_ge_atTop (0 : ℝ)).and (((hφt n).1.comp tendsto_neg_atTop_atBot).eventually
          (hU.1.mem_of_mem trivial))).exists
      choose tn htn0 htnU using htn
      have hyn : Tendsto (fun n => flow ξ (-tn n) (xn (φ n))) atTop (𝓝 r') := hU.tendsto htnU
      have hzn : Tendsto (fun n => flow ξ (tn n) (flow ξ (-tn n) (xn (φ n)))) atTop (𝓝 x) := by
        refine (hxn.comp hφ.tendsto_atTop).congr fun n => ?_
        exact (flow_flow_neg ξ _ _).symm
      have hr'i := mem_Ioo_of_mem_criticalPoints hr'
      have hl : Relation.ReflTransGen (Link ξ) r' r := by
        rcases exists_broken_trajectory (ξ := ξ) hr'i (hOi x hx).2 htn0 hyn hzn with
          ⟨t, -, e⟩ | ⟨p, r'', hp, hyp, hl, hr'', hzr⟩
        · rw [flow_criticalPoint ξ hr'] at e
          have : r' = r := eq_of_tendsto_criticalPoint hr' (e ▸ hxr)
          exact this ▸ .refl
        · have h₁ : r' = p := eq_of_tendsto_criticalPoint hr' hyp
          have h₂ : r = r'' := tendsto_nhds_unique hxr hzr
          exact h₁ ▸ h₂ ▸ hl
      have hch := chain r' r hr' hr'0.le hrb1.le hl
      exact hbad (propext ⟨hch.2, hch.1⟩)
  have hνs : ContMDiffOn (cobordismModel (k + 1)) 𝓘(ℝ) ∞ ν O := by
    intro x hx
    refine ContMDiffAt.contMDiffWithinAt ?_
    by_cases h : hits x
    · obtain ⟨t, ht⟩ := h
      have hc : flow ξ t x ∉ f.criticalPoints := hreg _ ht
      obtain ⟨U, hUo, hxU, τ, hτ0, hτs, hτv⟩ := exists_hit ξ (hOi x hx) hc
      have h₁ : ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ) ∞ (fun y => ρ (flow ξ (τ y) y)) x := by
        have h₂ : ContMDiffAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞
            (fun y => flow ξ (τ y) y) x :=
          ((contMDiff_flow ξ) _).comp x ((hτs.contMDiffAt (hUo.mem_nhds hxU)).prodMk
            contMDiffAt_id)
        exact (ρ.contMDiff _).comp x h₂
      refine h₁.congr_of_eventuallyEq ?_
      filter_upwards [hUo.mem_nhds hxU, hOo.mem_nhds hx] with y hyU hyO
      exact hνhit y hyO _ ((hτv y hyU).trans ht)
    · obtain ⟨r, hr, h₁, h₂, h₃⟩ := hback x hx h
      refine contMDiffAt_const.congr_of_eventuallyEq
        (key x hx r hr h₁ (h₂.trans_lt hx.2) h₃)
  have hν01 : ∀ x, ν x ∈ Icc (0 : ℝ) 1 := by
    intro x
    change (dite (hits x) _ _) ∈ _
    split_ifs
    exacts [hρ _, ⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩]
  have hνinv : ∀ x ∈ O, ∀ t, flow ξ t x ∈ O → ν (flow ξ t x) = ν x := by
    intro x hx t ht
    by_cases h : hits x
    · obtain ⟨u, hu⟩ := h
      have e : flow ξ (u - t) (flow ξ t x) = flow ξ u x := by
        rw [flow_flow, sub_add_cancel]
      rw [hνhit _ ht (u - t) (by rw [e]; exact hu), hνhit x hx u hu, e]
    · have h' : ¬hits (flow ξ t x) := by
        rintro ⟨u, hu⟩
        exact h ⟨u + t, by rwa [← flow_flow]⟩
      change (dite (hits (flow ξ t x)) _ _) = (dite (hits x) _ _)
      rw [dite_eq_right h', dite_eq_right h]
      have hiff : Tendsto (fun s => flow ξ s (flow ξ t x)) atBot (𝓝 q) ↔
          Tendsto (fun s => flow ξ s x) atBot (𝓝 q) :=
        ⟨hflowR x q t, fun h => tendsto_atBot_flow h t⟩
      by_cases hq' : Tendsto (fun s => flow ξ s x) atBot (𝓝 q)
      · rw [ite_eq_left (hiff.mpr hq'), ite_eq_left hq']
      · rw [ite_eq_right (mt hiff.mp hq'), ite_eq_right hq']
  have hνside : ∀ x ∈ O, x ∈ range c.side → ν x = 0 := by
    intro x hx hs
    have h : hits x := by
      by_contra h
      obtain ⟨r, hr, -, -, h₃⟩ := hback x hx h
      exact crit_side r hr (side_limit x hs atBot r h₃)
    obtain ⟨t, ht⟩ := h
    have hmem : flow ξ t x ∈ A0 := by
      obtain ⟨⟨b, u⟩, rfl⟩ := hs
      exact ⟨ht, Or.inl (flow_side ξ b u t)⟩
    rw [hνhit x hx t ht]
    exact (hρ0.filter_mono (nhds_le_nhdsSet hmem)).self_of_nhds
  have hνcrit : ∀ p ∈ f.criticalPoints, p ∈ O → ∀ᶠ x in 𝓝 p, ν x = if p = q then 1 else 0 := by
    intro p hp hpO
    refine key p hpO p hp hpO.1 hpO.2 ?_
    simp only [flow_criticalPoint ξ hp]
    exact tendsto_const_nhds
  obtain ⟨δ, hδc, hδd, hδq, e, he, hδ0⟩ := exists_reparametrization hqb hsb
  set μ : c.total → ℝ := fun x => if x ∈ O then ν x else 0
  set g : c.total → ℝ := fun x => f x + μ x * δ (f x) with hg
  have hμ01 : ∀ x, μ x ∈ Icc (0 : ℝ) 1 := by
    intro x
    change (ite (x ∈ O) _ _) ∈ _
    split_ifs
    exacts [hν01 x, ⟨le_rfl, zero_le_one⟩]
  have hzero : ∀ x, f x ∉ Icc (b0 + e) (b1 - e) → ∀ᶠ y in 𝓝 x, g y = f y := by
    intro x hx
    have h : ∀ᶠ y in 𝓝 x, f y ∉ Icc (b0 + e) (b1 - e) :=
      hfc.continuousAt.preimage_mem_nhds (isClosed_Icc.isOpen_compl.mem_nhds hx)
    filter_upwards [h] with y hy
    have : δ (f y) = 0 := hδ0 _ fun h => hy (Ioo_subset_Icc_self h)
    simp [hg, this]
  have hinO : ∀ x, f x ∈ Icc (b0 + e) (b1 - e) → x ∈ O := fun x hx =>
    ⟨(lt_add_of_pos_right _ he).trans_le hx.1, hx.2.trans_lt (sub_lt_self _ he)⟩
  have hgO : ∀ x ∈ O, g =ᶠ[𝓝 x] fun y => f y + ν y * δ (f y) := by
    intro x hx
    filter_upwards [hOo.mem_nhds hx] with y hy
    change f y + ite (y ∈ O) (ν y) 0 * δ (f y) = _
    rw [ite_eq_left hy]
  have hgs : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ g := by
    intro x
    by_cases h : f x ∈ Icc (b0 + e) (b1 - e)
    · have hx := hinO x h
      have h₁ : ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ) ∞ (fun y => δ (f y)) x :=
        (hδc.contMDiff _).comp x (f.contMDiff x)
      have h₂ := hνs.contMDiffAt (hOo.mem_nhds hx)
      have h₃ := (contDiff_fst.add (contDiff_snd.fst.mul contDiff_snd.snd) :
        ContDiff ℝ ∞ fun w : ℝ × ℝ × ℝ => w.1 + w.2.1 * w.2.2)
      have h₄ := h₃.contMDiff.contMDiffAt.comp x
        ((f.contMDiff x).prodMk_space (h₂.prodMk_space h₁))
      exact h₄.congr_of_eventuallyEq (hgO x hx)
    · exact (f.contMDiff x).congr_of_eventuallyEq (hzero x h)
  have hcrit : ∀ p ∈ f.criticalPoints, ∀ᶠ x in 𝓝 p, g x = f x + if p = q then s - f q else 0 := by
    intro p hp
    by_cases hpO : p ∈ O
    · have h₁ := hνcrit p hp hpO
      have h₂ : ∀ᶠ x in 𝓝 p, p = q → δ (f x) = s - f q := by
        by_cases hpq : p = q
        · have : ∀ᶠ x in 𝓝 p, δ (f x) = s - f q :=
            hfc.continuousAt.eventually (show ∀ᶠ t in 𝓝 (f p), δ t = s - f q by
              rw [hpq]
              exact hδq)
          exact this.mono fun x h _ => h
        · exact Eventually.of_forall fun _ h => (hpq h).elim
      filter_upwards [h₁, h₂, hOo.mem_nhds hpO] with x hx₁ hx₂ hxO
      change f x + ite (x ∈ O) (ν x) 0 * δ (f x) = _
      rw [ite_eq_left hxO, hx₁]
      split_ifs with hpq
      · rw [hx₂ hpq, one_mul]
      · rw [zero_mul]
    · have hpq : p ≠ q := fun h => hpO (h ▸ hqb)
      have h : f p ∉ Icc (b0 + e) (b1 - e) := fun h => hpO (hinO p h)
      filter_upwards [hzero p h] with x hx
      rw [hx, ite_eq_right hpq, add_zero]
  have hgx : ∀ p ∈ f.criticalPoints, g p = f p + if p = q then s - f q else 0 := fun p hp =>
    (hcrit p hp).self_of_nhds
  set H : ℝ → ℝ := fun t => t + δ t
  have hHm : StrictMono H := by
    refine strictMono_of_hasDerivAt_pos (f' := fun t => 1 + deriv δ t) (fun t => ?_) fun t => by
      linarith [hδd t]
    exact (hasDerivAt_id t).add ((hδc.differentiable (by simp) t).hasDerivAt)
  have hH0 : H 0 = 0 := by
    change (0 : ℝ) + δ 0 = 0
    rw [hδ0 0 fun h => by linarith [h.1], add_zero]
  have hH1 : H 1 = 1 := by
    change (1 : ℝ) + δ 1 = 1
    rw [hδ0 1 fun h => by linarith [h.2], add_zero]
  have hHI : ∀ t ∈ Icc (0 : ℝ) 1, H t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨hH0 ▸ hHm.monotone ht.1, hH1 ▸ hHm.monotone ht.2⟩
  have hgc : ∀ x, g x = (1 - μ x) * f x + μ x * H (f x) := fun x => by
    change f x + μ x * δ (f x) = (1 - μ x) * f x + μ x * (f x + δ (f x))
    ring
  have hgI : ∀ x, g x ∈ Icc (0 : ℝ) 1 := by
    intro x
    rw [hgc]
    exact convex_Icc (0 : ℝ) 1 (f.mem_Icc x) (hHI _ (f.mem_Icc x))
      (sub_nonneg.mpr (hμ01 x).2) (hμ01 x).1 (sub_add_cancel 1 _)
  have hcomb : ∀ a b m : ℝ, 0 ≤ a → 0 ≤ b → m ∈ Icc (0 : ℝ) 1 → (a = 0 ↔ b = 0) →
      ((1 - m) * a + m * b = 0 ↔ a = 0) := by
    intro a b m ha hb hm hab
    constructor
    · intro h
      have h₁ := mul_nonneg (sub_nonneg.mpr hm.2) ha
      have h₂ := mul_nonneg hm.1 hb
      have e₁ : (1 - m) * a = 0 := by linarith
      have e₂ : m * b = 0 := by linarith
      rcases mul_eq_zero.mp e₁ with h' | h'
      · have : m = 1 := by linarith
        rw [this, one_mul] at e₂
        exact hab.mpr e₂
      · exact h'
    · intro h
      rw [h, hab.mp h, mul_zero, mul_zero, add_zero]
  have hg0 : ∀ x, g x = 0 ↔ f x = 0 := by
    intro x
    rw [hgc]
    refine hcomb _ _ _ (f.mem_Icc x).1 (hHI _ (f.mem_Icc x)).1 (hμ01 x) ?_
    exact ⟨fun h => by rw [h, hH0], fun h => hHm.injective (h.trans hH0.symm)⟩
  have hg1 : ∀ x, g x = 1 ↔ f x = 1 := by
    intro x
    have h := hcomb (1 - f x) (1 - H (f x)) (μ x) (sub_nonneg.mpr (f.mem_Icc x).2)
      (sub_nonneg.mpr (hHI _ (f.mem_Icc x)).2) (hμ01 x) (by
        rw [sub_eq_zero, sub_eq_zero]
        exact ⟨fun h => by rw [← h, hH1], fun h => (hHm.injective (hH1.trans h)) ⟩)
    have e : (1 - μ x) * (1 - f x) + μ x * (1 - H (f x)) = 1 - g x := by
      rw [hgc]
      ring
    rw [e, sub_eq_zero, sub_eq_zero, eq_comm, @eq_comm ℝ 1] at h
    exact h
  have hside : ∀ b t, g (c.side (b, t)) = t := by
    intro b t
    have hv : f (c.side (b, t)) = t := f.apply_side b t
    by_cases h : c.side (b, t) ∈ O
    · change f _ + ite (c.side (b, t) ∈ O) (ν (c.side (b, t))) 0 * _ = _
      rw [ite_eq_left h, hνside _ h ⟨_, rfl⟩, zero_mul, add_zero, hv]
    · change f _ + ite (c.side (b, t) ∈ O) (ν (c.side (b, t))) 0 * _ = _
      rw [ite_eq_right h, zero_mul, add_zero, hv]
  have hpos : ∀ x, x ∉ f.criticalPoints →
      (0 : ℝ) < mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) g x (ξ.toFun x) := by
    intro x hx
    by_cases h : f x ∈ Icc (b0 + e) (b1 - e)
    swap
    · have e' : g =ᶠ[𝓝 x] f := hzero x h
      rw [e'.mfderiv_eq]
      exact ξ.pos x hx
    have hxO := hinO x h
    have hxi := hOi x hxO
    have hνd := (hνs.contMDiffAt (hOo.mem_nhds hxO)).mdifferentiableAt
      (by simp : (∞ : ℕ∞ω) ≠ 0)
    have hfd := (f.contMDiff x).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
    set D : ℝ := show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) ν x (ξ.toFun x)
    have hD : D = 0 := by
      have h₁ : HasDerivAt (fun t => ν (flow ξ t x)) (speed (f x) * D) 0 := by
        have hc : HasMFDerivAt (cobordismModel (k + 1)) 𝓘(ℝ) ν (flow ξ 0 x)
            (mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) ν x) := by
          rw [flow_zero]
          exact hνd.hasMFDerivAt
        have h₂ := HasMFDerivAt.comp (0 : ℝ) (f := fun t => flow ξ t x) hc
          (isMIntegralCurve_flow ξ x 0)
        have h₃ : HasFDerivAt (𝕜 := ℝ) (fun t : ℝ => (show ℝ from ν (flow ξ t x)))
            (show ℝ →L[ℝ] ℝ from (mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) ν x).comp
              ((1 : ℝ →L[ℝ] ℝ).smulRight (field ξ (flow ξ 0 x)))) 0 :=
          hasMFDerivAt_iff_hasFDerivAt.mp h₂
        refine h₃.hasDerivAt.congr_deriv ?_
        change (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) ν x
          ((1 : ℝ) • field ξ (flow ξ 0 x))) = _
        rw [one_smul, flow_zero]
        change (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) ν x
          (speed (f x) • ξ.toFun x)) = _
        rw [map_smul]
        rfl
      have h₂ : HasDerivAt (fun t => ν (flow ξ t x)) 0 0 := by
        refine (hasDerivAt_const (0 : ℝ) (ν x)).congr_of_eventuallyEq ?_
        have : ∀ᶠ t in 𝓝 (0 : ℝ), flow ξ t x ∈ O := by
          refine (continuous_flow_time ξ x).continuousAt.preimage_mem_nhds (hOo.mem_nhds ?_)
          rwa [flow_zero]
        filter_upwards [this] with t ht using hνinv x hxO t ht
      exact (mul_eq_zero.mp (h₁.unique h₂)).resolve_left (speed_pos hxi).ne'
    have hδf : HasMFDerivAt (cobordismModel (k + 1)) 𝓘(ℝ) (fun y => δ (f y)) x _ :=
      HasMFDerivAt.comp x (hasMFDerivAt_iff_hasFDerivAt.mpr
        ((hδc.differentiable (by simp) (f x)).hasDerivAt.hasFDerivAt)) hfd.hasMFDerivAt
    have htot := hfd.hasMFDerivAt.add (hνd.hasMFDerivAt.mul hδf)
    have e' : g =ᶠ[𝓝 x] (⇑f + ν * fun y => δ (f y)) := hgO x hxO
    rw [e'.mfderiv_eq, htot.mfderiv]
    have hr : (0 : ℝ) < rate ξ x := rate_pos ξ hx
    have hν := hν01 x
    have hfac : (0 : ℝ) < 1 + ν x * deriv δ (f x) := by
      have h₁ := hδd (f x)
      rcases le_total 0 (deriv δ (f x)) with hd | hd
      · have := mul_nonneg hν.1 hd
        linarith
      · have := mul_le_mul_of_nonpos_right hν.2 hd
        rw [one_mul] at this
        linarith
    have hcalc : (0 : ℝ) < rate ξ x + (ν x * (rate ξ x * deriv δ (f x)) + δ (f x) * D) := by
      rw [hD, mul_zero, add_zero]
      have := mul_pos hr hfac
      linarith
    exact hcalc
  have hzeroc : ∀ p ∈ f.criticalPoints, mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) g p = 0 := by
    intro p hp
    have e' : g =ᶠ[𝓝 p] fun x => f x + if p = q then s - f q else 0 := hcrit p hp
    have h₁ := ((f.contMDiff p).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)).hasMFDerivAt
    have h₂ := h₁.add (hasMFDerivAt_const (I := cobordismModel (k + 1)) (I' := 𝓘(ℝ))
      (if p = q then s - f q else 0 : ℝ) p)
    rw [e'.mfderiv_eq]
    refine h₂.mfderiv.trans ?_
    have h₃ : mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) f p = 0 := hp
    rw [h₃]
    exact add_zero _
  have hcritg : ∀ x, IsCriticalPoint (cobordismModel (k + 1)) g x ↔ x ∈ f.criticalPoints := by
    intro x
    refine ⟨fun h => ?_, hzeroc x⟩
    by_contra hx
    have := hpos x hx
    unfold IsCriticalPoint at h
    rw [h] at this
    exact lt_irrefl (0 : ℝ) this
  have hbd : ∀ᶠ x in 𝓝ˢ ((cobordismModel (k + 1)).boundary c.total), g x = f x := by
    refine eventually_nhdsSet_iff_forall.2 fun x hx => ?_
    by_cases h : f x ∈ Icc (b0 + e) (b1 - e)
    swap
    · exact hzero x h
    have hxO := hinO x h
    rw [c.boundary_total] at hx
    have hxs : x ∈ range c.side := by
      rcases hx with (hx | hx) | hx
      · rw [(f.eq_zero_iff x).2 hx] at h
        exact absurd h.1 (not_le.2 (add_pos hb00 he))
      · exact hx
      · rw [(f.eq_one_iff x).2 hx] at h
        exact absurd h.2 (not_le.2 ((sub_lt_self _ he).trans hb11))
    have hhit : hits x := by
      by_contra hn
      obtain ⟨r, hr, -, -, h₃⟩ := hback x hxO hn
      exact crit_side r hr (side_limit x hxs atBot r h₃)
    obtain ⟨t, ht⟩ := hhit
    have hmem : flow ξ t x ∈ A0 := by
      obtain ⟨⟨b, u⟩, rfl⟩ := hxs
      exact ⟨ht, Or.inl (flow_side ξ b u t)⟩
    obtain ⟨U, hUo, hxU, τ, hτ0, hτs, hτv⟩ := exists_hit ξ (hOi x hxO) (hreg _ ht)
    have hcont : ContinuousAt (fun y => flow ξ (τ y) y) x :=
      (continuous_flow ξ).continuousAt.comp₂
        (hτs.continuousOn.continuousAt (hUo.mem_nhds hxU)) continuousAt_id
    have hlim := hcont.tendsto
    rw [hτ0] at hlim
    have hρz := hlim.eventually (hρ0.filter_mono (nhds_le_nhdsSet hmem))
    filter_upwards [hgO x hxO, hOo.mem_nhds hxO, hUo.mem_nhds hxU, hρz] with y h₁ h₂ h₃ h₄
    rw [h₁, hνhit y h₂ _ ((hτv y h₃).trans ht), h₄]
    exact (congrArg (f y + ·) (zero_mul _)).trans (add_zero _)
  let G : c.MorseFunction :=
    { toFun := g
      contMDiff := hgs
      mem_Icc := hgI
      eq_zero_iff := fun x => (hg0 x).trans (f.eq_zero_iff x)
      eq_one_iff := fun x => (hg1 x).trans (f.eq_one_iff x)
      apply_side := hside
      isInteriorPoint_of_isCriticalPoint := fun x hx =>
        f.isInteriorPoint_of_isCriticalPoint x ((hcritg x).mp hx)
      isNondegenerate := fun x hx => by
        have hxf := (hcritg x).mp hx
        have h := f.isNondegenerate x hxf
        refine ⟨hx, fun v w hvw => h.2 ?_⟩
        have e' : writtenInExtChartAt (cobordismModel (k + 1)) 𝓘(ℝ) x g =ᶠ[𝓝[range
            (cobordismModel (k + 1))] (extChartAt (cobordismModel (k + 1)) x x)]
            fun z => writtenInExtChartAt (cobordismModel (k + 1)) 𝓘(ℝ) x f z +
              if x = q then s - f q else 0 := by
          have hc : Tendsto (extChartAt (cobordismModel (k + 1)) x).symm
              (𝓝[range (cobordismModel (k + 1))] (extChartAt (cobordismModel (k + 1)) x x))
              (𝓝 x) := by
            have h := (continuousAt_extChartAt_symm (I := cobordismModel (k + 1)) x).tendsto
            rw [extChartAt_to_inv] at h
            exact h.mono_left nhdsWithin_le_nhds
          exact hc.eventually (hcrit x hxf)
        have hi : (cobordismModel (k + 1)).IsInteriorPoint x :=
          f.isInteriorPoint_of_isCriticalPoint x hxf
        have hr : range (cobordismModel (k + 1)) ∈
            𝓝 (extChartAt (cobordismModel (k + 1)) x x) :=
          mem_interior_iff_mem_nhds.mp hi
        rw [nhdsWithin_eq_nhds.mpr hr] at e'
        have e'' : fderiv ℝ (writtenInExtChartAt (cobordismModel (k + 1)) 𝓘(ℝ) x g)
            =ᶠ[𝓝 (extChartAt (cobordismModel (k + 1)) x x)]
            fderiv ℝ (writtenInExtChartAt (cobordismModel (k + 1)) 𝓘(ℝ) x f) := by
          filter_upwards [e'.fderiv (𝕜 := ℝ)] with z hz
          rw [hz]
          exact fderiv_add_const (if x = q then s - f q else 0)
        rwa [e''.fderiv_eq] at hvw }
  have hGc : G.criticalPoints = f.criticalPoints := Set.ext hcritg
  have charts : ∀ p ∈ f.criticalPoints, ∀ C : f.CriticalChart ξ.toFun p,
      ∃ D : G.CriticalChart ξ.toFun p, D.index = C.index := by
    intro p hp C
    obtain ⟨U, hU, hUo, hpU⟩ := mem_nhds_iff.mp (hcrit p hp)
    exact exists_chart_of_eqOn C hUo hpU (fun x hx => hU hx) fun _ _ => rfl
  let η : G.GradientLikeField :=
    { toFun := ξ.toFun
      contMDiff := ξ.contMDiff
      pos := fun x hx => hpos x (hGc ▸ hx)
      criticalChart := fun p hp => by
        rw [hGc] at hp
        obtain ⟨C⟩ := ξ.criticalChart p hp
        obtain ⟨D, -⟩ := charts p hp C
        exact ⟨D⟩
      side := ξ.side }
  have hidx : ∀ p (hp : p ∈ f.criticalPoints) (hp' : p ∈ G.criticalPoints),
      η.index p hp' = ξ.index p hp := by
    intro p hp hp'
    obtain ⟨C⟩ := ξ.criticalChart p hp
    obtain ⟨D, hD⟩ := charts p hp C
    rw [← CriticalChart.index_eq_index η D hp', hD, CriticalChart.index_eq_index ξ C hp]
  refine ⟨G, η, hGc, rfl, fun l => ?_, ?_, fun r hr hne => ?_, hbd⟩
  · ext p
    constructor
    · rintro ⟨hp', h⟩
      have hp : p ∈ f.criticalPoints := hGc ▸ hp'
      exact ⟨hp, (hidx p hp hp').symm.trans h⟩
    · rintro ⟨hp, h⟩
      have hp' : p ∈ G.criticalPoints := hGc.symm ▸ hp
      exact ⟨hp', (hidx p hp hp').trans h⟩
  · change g q = s
    rw [hgx q hq, ite_eq_left rfl]
    ring
  · change g r = f r
    rw [hgx r hr, ite_eq_right hne, add_zero]

end Novikov.SmoothCobordism.Rearrange

namespace Novikov.SmoothCobordism.RelativeCobordism.MorseFunction.GradientLikeField

open Rearrange

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

theorem monotoneOn_value_of_isMIntegralCurveOn (ξ : f.GradientLikeField) {γ : ℝ → c.total}
    {s : Set ℝ} (hs : Convex ℝ s) (hγ : IsMIntegralCurveOn γ ξ.toFun s) :
    MonotoneOn (fun t => f (γ t)) s := by
  set I := cobordismModel (k + 1)
  have hd : ∀ t ∈ s, HasDerivWithinAt (fun t => f (γ t)) (rate ξ (γ t)) s t := by
    intro t ht
    have hf : MDifferentiableAt I 𝓘(ℝ) f (γ t) := (f.contMDiff _).mdifferentiableAt (by simp)
    have hc := hf.hasMFDerivAt.comp_hasMFDerivWithinAt t (hγ t ht)
    have hc' : HasFDerivWithinAt (𝕜 := ℝ) (fun t : ℝ => (show ℝ from f (γ t)))
        (show ℝ →L[ℝ] ℝ from (mfderiv I 𝓘(ℝ) f (γ t)).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (ξ.toFun (γ t)))) s t :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp hc
    refine hc'.hasDerivWithinAt.congr_deriv ?_
    change (show ℝ from mfderiv I 𝓘(ℝ) f (γ t) ((1 : ℝ) • ξ.toFun (γ t))) = _
    rw [one_smul]
    rfl
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => rate ξ (γ t)) hs
    (fun t ht => (hd t ht).continuousWithinAt) (fun t ht => ?_) fun t _ => rate_nonneg ξ _
  exact (hd t (interior_subset ht)).mono interior_subset

theorem value_le_of_mem_leftHandSet (ξ : f.GradientLikeField) {x q : c.total}
    (h : x ∈ ξ.leftHandSet q) : f x ≤ f q := by
  obtain ⟨γ, h0, hγ, hl⟩ := h
  have hm := ξ.monotoneOn_value_of_isMIntegralCurveOn (convex_Ici 0) hγ
  refine h0 ▸ ge_of_tendsto ((f.contMDiff.continuous.tendsto q).comp hl) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hm self_mem_Ici ht ht

theorem le_value_of_mem_rightHandSet (ξ : f.GradientLikeField) {x p : c.total}
    (h : x ∈ ξ.rightHandSet p) : f p ≤ f x := by
  obtain ⟨γ, h0, hγ, hl⟩ := h
  have hm := ξ.monotoneOn_value_of_isMIntegralCurveOn (convex_Iic 0) hγ
  refine h0 ▸ le_of_tendsto ((f.contMDiff.continuous.tendsto p).comp hl) ?_
  filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht using hm ht self_mem_Iic ht

theorem link_of_nonempty (ξ : f.GradientLikeField) {p q : c.total} (hp : p ∈ f.criticalPoints)
    (hq : q ∈ f.criticalPoints) (hne : p ≠ q)
    (h : (ξ.rightHandSet p ∩ ξ.leftHandSet q).Nonempty) : Link ξ p q := by
  obtain ⟨x, hxp, hxq⟩ := h
  have hx : f x ∈ Ioo (0 : ℝ) 1 :=
    ⟨(mem_Ioo_of_mem_criticalPoints hp).1.trans_le (ξ.le_value_of_mem_rightHandSet hxp),
      (ξ.value_le_of_mem_leftHandSet hxq).trans_lt (mem_Ioo_of_mem_criticalPoints hq).2⟩
  exact ⟨hp, hq, hne, x, hx, (mem_rightHandSet_iff ξ hx hp).mp hxp,
    (mem_leftHandSet_iff ξ hx hq).mp hxq⟩

theorem nonempty_of_link (ξ : f.GradientLikeField) {p q : c.total} (h : Link ξ p q) :
    (ξ.rightHandSet p ∩ ξ.leftHandSet q).Nonempty := by
  obtain ⟨hp, hq, -, x, hx, hb, ht⟩ := h
  exact ⟨x, (mem_rightHandSet_iff ξ hx hp).mpr hb, (mem_leftHandSet_iff ξ hx hq).mpr ht⟩

theorem exists_values_fixing (ξ : f.GradientLikeField) (a : c.total → ℝ)
    (ha : ∀ p ∈ f.criticalPoints, a p ∈ Ioo (0 : ℝ) 1)
    (h : ∀ p ∈ f.criticalPoints, ∀ q ∈ f.criticalPoints, p ≠ q →
      (ξ.rightHandSet p ∩ ξ.leftHandSet q).Nonempty → a p < a q) :
    ∃ (g : c.MorseFunction) (η : g.GradientLikeField),
      g.criticalPoints = f.criticalPoints ∧ η.toFun = ξ.toFun ∧
      (∀ l, η.criticalOfIndex l = ξ.criticalOfIndex l) ∧ (∀ p ∈ f.criticalPoints, g p = a p) ∧
      ∀ᶠ x in 𝓝ˢ ((cobordismModel (k + 1)).boundary c.total), g x = f x := by
  classical
  set S : Finset c.total := ξ.finite_criticalPoints.toFinset with hS
  have hmemS : ∀ p, p ∈ S ↔ p ∈ f.criticalPoints := fun p => Set.Finite.mem_toFinset _
  set State : (c.total → ℝ) → Prop := fun v =>
    ∃ (g : c.MorseFunction) (η : g.GradientLikeField),
      g.criticalPoints = f.criticalPoints ∧ η.toFun = ξ.toFun ∧
      (∀ l, η.criticalOfIndex l = ξ.criticalOfIndex l) ∧ (∀ p ∈ f.criticalPoints, g p = v p) ∧
      ∀ᶠ x in 𝓝ˢ ((cobordismModel (k + 1)).boundary c.total), g x = f x
    with hState
  have hinit : State f :=
    ⟨f, ξ, rfl, rfl, fun _ => rfl, fun _ _ => rfl, Eventually.of_forall fun _ => rfl⟩
  have move : ∀ v : c.total → ℝ, State v → ∀ q ∈ f.criticalPoints, ∀ s ∈ Ioo (0 : ℝ) 1,
      (∀ r ∈ f.criticalPoints, r ≠ q → v r ∈ uIcc (v q) s →
        (a q < a r → v q < v r → False) ∧ (a r < a q → v r < v q → False)) →
      State (fun p => if p = q then s else v p) := by
    rintro v ⟨g, η, hc, hf, hidx, hv, hbd⟩ q hq s hs hfree
    have hq' : q ∈ g.criticalPoints := hc.symm ▸ hq
    have htraj : ∀ p r, p ∈ f.criticalPoints → r ∈ f.criticalPoints → Link η p r →
        a p < a r ∧ v p < v r := by
      intro p r hp hr hl
      have hne : (ξ.rightHandSet p ∩ ξ.leftHandSet r).Nonempty := by
        have := η.nonempty_of_link hl
        have eR : η.rightHandSet p = ξ.rightHandSet p := by
          unfold rightHandSet
          rw [hf]
        have eL : η.leftHandSet r = ξ.leftHandSet r := by
          unfold leftHandSet
          rw [hf]
        rwa [eR, eL] at this
      refine ⟨h p hp r hr hl.2.2.1 hne, ?_⟩
      rw [← hv p hp, ← hv r hr]
      exact hl.value_lt
    obtain ⟨g', η', hc', hf', hidx', hgq, hgr, hbd'⟩ :=
      exists_move g η hq' hs fun r hr hne hmem => by
      have hrf : r ∈ f.criticalPoints := hc ▸ hr
      rw [hv r hrf, hv q hq] at hmem
      obtain ⟨h₁, h₂⟩ := hfree r hrf hne hmem
      exact ⟨fun hl => h₁ (htraj q r hq hrf hl).1 (htraj q r hq hrf hl).2,
        fun hl => h₂ (htraj r q hrf hq hl).1 (htraj r q hrf hq hl).2⟩
    refine ⟨g', η', hc'.trans hc, hf'.trans hf, fun l => (hidx' l).trans (hidx l),
      fun p hp => ?_, by filter_upwards [hbd', hbd] with x h₁ h₂ using h₁.trans h₂⟩
    beta_reduce
    split_ifs with hpq
    · rw [hpq, hgq]
    · rw [hgr p (hc.symm ▸ hp) hpq, hv p hp]
  have hbound : ∀ p ∈ f.criticalPoints, f p ∈ Ioo (0 : ℝ) 1 := fun p hp =>
    mem_Ioo_of_mem_criticalPoints hp
  obtain ⟨M, hM0, hM1, hMf, hMa⟩ : ∃ M : ℝ, 0 < M ∧ M < 1 ∧
      (∀ p ∈ f.criticalPoints, f p < M) ∧ ∀ p ∈ f.criticalPoints, a p < M := by
    have hev : ∀ᶠ M in 𝓝[<] (1 : ℝ), 0 < M ∧ ∀ p ∈ f.criticalPoints, f p < M ∧ a p < M := by
      refine Eventually.and (nhdsWithin_le_nhds (Ioi_mem_nhds one_pos)) ?_
      refine (eventually_all_finite ξ.finite_criticalPoints).mpr fun p hp => ?_
      exact nhdsWithin_le_nhds (Eventually.and (Ioi_mem_nhds (hbound p hp).2)
        (Ioi_mem_nhds (ha p hp).2))
    obtain ⟨M, ⟨h₁, h₂⟩, h₃⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨M, h₁, h₃, fun p hp => (h₂ p hp).1, fun p hp => (h₂ p hp).2⟩
  have lift : ∀ T : Finset c.total, T ⊆ S → (∀ r ∈ T, ∀ r' ∈ S, a r < a r' → r' ∈ T) →
      ∃ v, State v ∧ (∀ r ∈ S, r ∉ T → v r = f r) ∧ (∀ r ∈ T, v r ∈ Ioo M 1) ∧
        ∀ r ∈ T, ∀ r' ∈ T, a r < a r' → v r < v r' := by
    intro T
    induction hn : T.card using Nat.strong_induction_on generalizing T with
    | _ n ih =>
      intro hTS hup
      rcases T.eq_empty_or_nonempty with rfl | hne
      · exact ⟨f, hinit, fun _ _ _ => rfl, by simp, by simp⟩
      obtain ⟨q, hqT, hmin⟩ := T.exists_min_image a hne
      have hq : q ∈ f.criticalPoints := (hmemS q).mp (hTS hqT)
      have hup' : ∀ r ∈ T.erase q, ∀ r' ∈ S, a r < a r' → r' ∈ T.erase q := by
        intro r hr r' hr' hlt
        rw [Finset.mem_erase] at hr ⊢
        refine ⟨fun e => ?_, hup r hr.2 r' hr' hlt⟩
        rw [e] at hlt
        exact absurd (hmin r hr.2) (not_le.mpr hlt)
      obtain ⟨v, hv, hout, hin, hord⟩ := ih (T.erase q).card
        (hn ▸ Finset.card_erase_lt_of_mem hqT) (T.erase q) rfl
        ((Finset.erase_subset _ _).trans hTS) hup'
      obtain ⟨s, hsM, hs1, hsv⟩ : ∃ s, M < s ∧ s < 1 ∧ ∀ r ∈ T.erase q, s < v r := by
        have hev : ∀ᶠ s in 𝓝[>] M, s < 1 ∧ ∀ r ∈ T.erase q, s < v r := by
          refine Eventually.and (nhdsWithin_le_nhds (Iio_mem_nhds hM1)) ?_
          refine (eventually_all_finset _).mpr fun r hr => ?_
          exact nhdsWithin_le_nhds (Iio_mem_nhds (hin r hr).1)
        obtain ⟨s, ⟨h₁, h₂⟩, h₃⟩ := (hev.and self_mem_nhdsWithin).exists
        exact ⟨s, h₃, h₁, h₂⟩
      have hvq : v q = f q := hout q (hTS hqT) (Finset.notMem_erase _ _)
      have hfqs : f q < s := (hMf q hq).trans hsM
      have hstate := move v hv q hq s ⟨hM0.trans hsM, hs1⟩ fun r hr hne' hmem => by
        rw [hvq, uIcc_of_le hfqs.le] at hmem
        have hrT : r ∉ T := fun hrT =>
          absurd (hsv r (Finset.mem_erase.mpr ⟨hne', hrT⟩)) (not_lt.mpr hmem.2)
        refine ⟨fun hlt _ => hrT (hup q hqT r ((hmemS r).mpr hr) hlt), fun _ hlt => ?_⟩
        rw [hvq] at hlt
        exact absurd hmem.1 (not_le.mpr hlt)
      refine ⟨_, hstate, fun r hr hrT => ?_, fun r hr => ?_, fun r hr r' hr' hlt => ?_⟩
      · have hrq : r ≠ q := fun e => hrT (e ▸ hqT)
        rw [ite_eq_right hrq]
        exact hout r hr fun h' => hrT (Finset.mem_of_mem_erase h')
      · split_ifs with hrq
        · exact ⟨hsM, hs1⟩
        · exact hin r (Finset.mem_erase.mpr ⟨hrq, hr⟩)
      · by_cases hrq : r = q
        · have hr'q : r' ≠ q := by
            intro e
            rw [hrq, e] at hlt
            exact lt_irrefl _ hlt
          rw [ite_eq_left hrq, ite_eq_right hr'q]
          exact hsv r' (Finset.mem_erase.mpr ⟨hr'q, hr'⟩)
        · have hr'q : r' ≠ q := by
            intro e
            rw [e] at hlt
            exact absurd (hmin r hr) (not_le.mpr hlt)
          rw [ite_eq_right hrq, ite_eq_right hr'q]
          exact hord r (Finset.mem_erase.mpr ⟨hrq, hr⟩) r' (Finset.mem_erase.mpr ⟨hr'q, hr'⟩) hlt
  obtain ⟨w, hw, -, hwM, hword⟩ := lift S subset_rfl fun _ _ r' hr' _ => hr'
  have drop : ∀ T : Finset c.total, T ⊆ S → (∀ r ∈ T, ∀ r' ∈ S, a r' < a r → r' ∈ T) →
      ∃ v, State v ∧ (∀ r ∈ T, v r = a r) ∧ ∀ r ∈ S, r ∉ T → v r = w r := by
    intro T
    induction hn : T.card using Nat.strong_induction_on generalizing T with
    | _ n ih =>
      intro hTS hlow
      rcases T.eq_empty_or_nonempty with rfl | hne
      · exact ⟨w, hw, by simp, fun _ _ _ => rfl⟩
      obtain ⟨q, hqT, hmax⟩ := T.exists_max_image a hne
      have hqS := hTS hqT
      have hq : q ∈ f.criticalPoints := (hmemS q).mp hqS
      have hlow' : ∀ r ∈ T.erase q, ∀ r' ∈ S, a r' < a r → r' ∈ T.erase q := by
        intro r hr r' hr' hlt
        rw [Finset.mem_erase] at hr ⊢
        refine ⟨fun e => ?_, hlow r hr.2 r' hr' hlt⟩
        rw [e] at hlt
        exact absurd (hmax r hr.2) (not_le.mpr hlt)
      obtain ⟨v, hv, hin, hout⟩ := ih (T.erase q).card
        (hn ▸ Finset.card_erase_lt_of_mem hqT) (T.erase q) rfl
        ((Finset.erase_subset _ _).trans hTS) hlow'
      have hvq : v q = w q := hout q hqS (Finset.notMem_erase _ _)
      have haw : a q < w q := (hMa q hq).trans (hwM q hqS).1
      have hstate := move v hv q hq (a q) (ha q hq) fun r hr hne' hmem => by
        rw [hvq, uIcc_of_ge haw.le] at hmem
        have hrS := (hmemS r).mpr hr
        by_cases hrT : r ∈ T
        · have hrT' : r ∈ T.erase q := Finset.mem_erase.mpr ⟨hne', hrT⟩
          have e : a r = a q := le_antisymm (hmax r hrT) (by
            rw [← hin r hrT']
            exact hmem.1)
          exact ⟨fun hlt _ => (e ▸ hlt).ne rfl, fun hlt _ => (e ▸ hlt).ne rfl⟩
        · refine ⟨fun _ hlt => ?_, fun hlt _ => hrT (hlow q hqT r hrS hlt)⟩
          rw [hvq] at hlt
          exact absurd hmem.2 (not_le.mpr hlt)
      refine ⟨_, hstate, fun r hr => ?_, fun r hr hrT => ?_⟩
      · split_ifs with hrq
        · rw [hrq]
        · exact hin r (Finset.mem_erase.mpr ⟨hrq, hr⟩)
      · have hrq : r ≠ q := fun e => hrT (e ▸ hqT)
        rw [ite_eq_right hrq]
        exact hout r hr fun h' => hrT (Finset.mem_of_mem_erase h')
  obtain ⟨v, ⟨g, η, hc, hf, hidx, hgv, hbd⟩, hva, -⟩ := drop S subset_rfl fun _ _ r' hr' _ => hr'
  exact ⟨g, η, hc, hf, hidx, fun p hp => (hgv p hp).trans (hva p ((hmemS p).mpr hp)), hbd⟩

theorem exists_values (ξ : f.GradientLikeField) (a : c.total → ℝ)
    (ha : ∀ p ∈ f.criticalPoints, a p ∈ Ioo (0 : ℝ) 1)
    (h : ∀ p ∈ f.criticalPoints, ∀ q ∈ f.criticalPoints, p ≠ q →
      (ξ.rightHandSet p ∩ ξ.leftHandSet q).Nonempty → a p < a q) :
    ∃ (g : c.MorseFunction) (η : g.GradientLikeField),
      g.criticalPoints = f.criticalPoints ∧ η.toFun = ξ.toFun ∧
      (∀ l, η.criticalOfIndex l = ξ.criticalOfIndex l) ∧ ∀ p ∈ f.criticalPoints, g p = a p := by
  obtain ⟨g, η, hc, hf, hidx, hv, -⟩ := ξ.exists_values_fixing a ha h
  exact ⟨g, η, hc, hf, hidx, hv⟩

end Novikov.SmoothCobordism.RelativeCobordism.MorseFunction.GradientLikeField
