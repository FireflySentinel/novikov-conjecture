module

public import Novikov.SmoothCobordism.Slide.Critical
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.HandleHomology

def slope (ε t : ℝ) : ℝ :=
  3 / 4 * Real.smoothTransition (8 * t / ε) * Real.smoothTransition (8 * (2 * ε - t) / ε)

def bump (ε s : ℝ) : ℝ := ∫ t in s..2 * ε, slope ε t

theorem slope_nonneg (ε t : ℝ) : 0 ≤ slope ε t :=
  mul_nonneg (mul_nonneg (by norm_num) (Real.smoothTransition.nonneg _))
    (Real.smoothTransition.nonneg _)

theorem slope_le (ε t : ℝ) : slope ε t ≤ 3 / 4 := by
  have h₁ := Real.smoothTransition.le_one (8 * t / ε)
  have h₂ := Real.smoothTransition.le_one (8 * (2 * ε - t) / ε)
  have h₃ := Real.smoothTransition.nonneg (8 * (2 * ε - t) / ε)
  have : Real.smoothTransition (8 * t / ε) * Real.smoothTransition (8 * (2 * ε - t) / ε) ≤ 1 :=
    (mul_le_mul h₁ h₂ h₃ zero_le_one).trans (one_mul _).le
  rw [slope, mul_assoc]
  linarith

theorem contDiff_slope (ε : ℝ) : ContDiff ℝ ∞ (slope ε) :=
  (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).div_const ε))).mul
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul (contDiff_const.sub contDiff_id)).div_const ε))

theorem hasDerivAt_bump (ε s : ℝ) : HasDerivAt (bump ε) (-slope ε s) s :=
  have h := (contDiff_slope ε).continuous
  intervalIntegral.integral_hasDerivAt_left (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

theorem contDiff_bump (ε : ℝ) : ContDiff ℝ ∞ (bump ε) := by
  refine contDiff_infty_iff_deriv.2 ⟨fun s => (hasDerivAt_bump ε s).differentiableAt, ?_⟩
  rw [show deriv (bump ε) = fun s => -slope ε s from funext fun s => (hasDerivAt_bump ε s).deriv]
  exact (contDiff_slope ε).neg

theorem antitone_bump (ε : ℝ) : Antitone (bump ε) :=
  antitone_of_deriv_nonpos (fun s => (hasDerivAt_bump ε s).differentiableAt) fun s => by
    rw [(hasDerivAt_bump ε s).deriv]
    exact neg_nonpos.2 (slope_nonneg ε s)

theorem bump_eq_zero {ε s : ℝ} (hε : 0 < ε) (hs : 2 * ε ≤ s) : bump ε s = 0 := by
  refine (intervalIntegral.integral_congr (g := fun _ => 0) fun t ht => ?_).trans (by simp)
  rw [uIcc_of_ge hs] at ht
  have : Real.smoothTransition (8 * (2 * ε - t) / ε) = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.1]) hε.le)
  simp [slope, this]

theorem bump_nonneg {ε : ℝ} (hε : 0 < ε) (s : ℝ) : 0 ≤ bump ε s := by
  have h := antitone_bump ε (le_max_left s (2 * ε))
  rwa [bump_eq_zero hε (le_max_right s (2 * ε))] at h

theorem lt_bump_zero {ε : ℝ} (hε : 0 < ε) : ε < bump ε 0 := by
  have h := (contDiff_slope ε).continuous
  have h₁ : ∫ t in ε / 8..15 * ε / 8, slope ε t = ∫ _ in ε / 8..15 * ε / 8, (3 / 4 : ℝ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by linarith)] at ht
    have e₁ : Real.smoothTransition (8 * t / ε) = 1 :=
      Real.smoothTransition.one_of_one_le ((one_le_div hε).2 (by linarith [ht.1]))
    have e₂ : Real.smoothTransition (8 * (2 * ε - t) / ε) = 1 :=
      Real.smoothTransition.one_of_one_le ((one_le_div hε).2 (by linarith [ht.2]))
    simp [slope, e₁, e₂]
  have h₂ : ∫ t in ε / 8..15 * ε / 8, slope ε t ≤ bump ε 0 :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Eventually.of_forall (slope_nonneg ε)) (h.intervalIntegrable _ _)
  rw [h₁, intervalIntegral.integral_const, smul_eq_mul] at h₂
  linarith

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

abbrev Model (k i : ℕ) := EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin (k + 2 - i))

def radius {k i : ℕ} (z : Model k i) : ℝ := ‖z.1‖ ^ 2 + 2 * ‖z.2‖ ^ 2

theorem contDiff_radius {k i : ℕ} : ContDiff ℝ ∞ (radius (k := k) (i := i)) :=
  (contDiff_fst.norm_sq ℝ).add (contDiff_const.mul (contDiff_snd.norm_sq ℝ))

theorem isCompact_radius_le {k i : ℕ} (δ : ℝ) : IsCompact {z : Model k i | radius z ≤ δ} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le contDiff_radius.continuous continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := (0 : Model k i)) (r := √δ)).subset fun z hz => ?_
  have h₁ : ‖z.1‖ ^ 2 ≤ δ := le_trans (le_add_of_nonneg_right (by positivity)) hz
  have h₂ : ‖z.2‖ ^ 2 ≤ δ := le_trans (by
    unfold radius
    nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]) hz
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  exact max_le (Real.le_sqrt_of_sq_le h₁) (Real.le_sqrt_of_sq_le h₂)

structure LevelCharts (ξ : f.GradientLikeField) (level : ℝ) (ι : Type*) where
  point : ι → c.total
  point_injective : Injective point
  critical : ∀ i, point i ∈ f.criticalPoints
  value_point : ∀ i, f (point i) = level
  chart : ∀ i, CriticalChart f ξ.toFun (point i)
  index_chart : ∀ i, (chart i).index = ξ.index (point i) (critical i)
  ε : ℝ
  pos : 0 < ε
  mem_domain : ∀ i z, radius z ≤ 2 * ε → z ∈ (chart i).domain
  disjoint : ∀ i j (z : (chart i).domain) (w : (chart j).domain), radius z.1 ≤ 2 * ε →
    radius w.1 ≤ 2 * ε → (chart i).toFun z = (chart j).toFun w → i = j

theorem nonempty_levelCharts (ξ : f.GradientLikeField) (level : ℝ) {ι : Type*} [Finite ι]
    (point : ι → c.total) (hinj : Injective point) (hcrit : ∀ i, point i ∈ f.criticalPoints)
    (hvalue : ∀ i, f (point i) = level) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : LevelCharts ξ level ι, L.point = point ∧ L.ε < δ := by
  let C (i : ι) : CriticalChart f ξ.toFun (point i) :=
    Classical.choice (ξ.criticalChart (point i) (hcrit i))
  obtain ⟨W, hW, hd⟩ := (finite_range point).t2_separation
  have hball (i : ι) : ∃ r > 0, ∀ z : Model k (C i).index, ‖z‖ < r →
      ∃ h : z ∈ (C i).domain, (C i).toFun ⟨z, h⟩ ∈ W (point i) := by
    have ho : IsOpen (Subtype.val '' ((C i).toFun ⁻¹' W (point i))) :=
      (C i).domain.isOpen.isOpenMap_subtype_val _
        ((hW _).2.preimage (C i).isSmoothOpenEmbedding.isOpenEmbedding.continuous)
    have h0 : (0 : Model k (C i).index) ∈ Subtype.val '' ((C i).toFun ⁻¹' W (point i)) := by
      refine ⟨⟨0, (C i).zero_mem⟩, ?_, rfl⟩
      rw [mem_preimage, (C i).apply_zero]
      exact (hW _).1
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 ho 0 h0
    refine ⟨r, hr, fun z hz => ?_⟩
    obtain ⟨w, hw, rfl⟩ := hsub (mem_ball_zero_iff.2 hz)
    exact ⟨w.2, hw⟩
  choose r hr hrW using hball
  obtain ⟨ε, hε, hεδ, hεr⟩ : ∃ ε > 0, ε < δ ∧ ∀ i, 2 * ε < r i ^ 2 := by
    have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < δ ∧ ∀ i, 2 * ε < r i ^ 2 := by
      refine nhdsWithin_le_nhds ((eventually_lt_nhds hδ).and (eventually_all.2 fun i => ?_))
      have : Tendsto (fun ε : ℝ => 2 * ε) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_const.mul continuous_id).tendsto (0 : ℝ) (f := fun ε : ℝ => 2 * ε)
      exact this.eventually_lt_const (pow_pos (hr i) 2)
    obtain ⟨ε, h, hε⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨ε, hε, h⟩
  have hnorm (i : ι) (z : Model k (C i).index) (hz : radius z ≤ 2 * ε) : ‖z‖ < r i := by
    have h₁ : ‖z.1‖ ^ 2 < r i ^ 2 :=
      (le_trans (le_add_of_nonneg_right (by positivity)) hz).trans_lt (hεr i)
    have h₂ : ‖z.2‖ ^ 2 < r i ^ 2 := (le_trans (by
      unfold radius
      nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]) hz).trans_lt (hεr i)
    rw [Prod.norm_def]
    exact max_lt (lt_of_pow_lt_pow_left₀ 2 (hr i).le h₁) (lt_of_pow_lt_pow_left₀ 2 (hr i).le h₂)
  refine ⟨⟨point, hinj, hcrit, hvalue, C, fun _ => rfl, ε, hε,
    fun i z hz => (hrW i z (hnorm i z hz)).1, fun i j z w hz hw heq => ?_⟩, rfl, hεδ⟩
  obtain ⟨_, h₁⟩ := hrW i z.1 (hnorm i z.1 hz)
  obtain ⟨_, h₂⟩ := hrW j w.1 (hnorm j w.1 hw)
  refine hinj (by_contra fun hne => ?_)
  exact (hd (mem_range_self i) (mem_range_self j) hne).le_bot ⟨h₁, heq ▸ h₂⟩

namespace LevelCharts

variable {ξ : f.GradientLikeField} {level : ℝ} {ι : Type*} (L : LevelCharts ξ level ι)

def core (i : ι) : Set c.total := (L.chart i).toFun '' {z | radius z.1 ≤ 2 * L.ε}

theorem isCompact_core (i : ι) : IsCompact (L.core i) := by
  refine IsCompact.image ?_ (L.chart i).isSmoothOpenEmbedding.isOpenEmbedding.continuous
  refine (Topology.IsInducing.subtypeVal.isCompact_iff).2 ?_
  have : Subtype.val '' {z : (L.chart i).domain | radius z.1 ≤ 2 * L.ε} =
      {z | radius z ≤ 2 * L.ε} := by
    refine Set.ext fun z => ⟨?_, fun hz => ⟨⟨z, L.mem_domain i z hz⟩, hz, rfl⟩⟩
    rintro ⟨w, hw, rfl⟩
    exact hw
  exact this ▸ isCompact_radius_le _

theorem isClosed_core (i : ι) : IsClosed (L.core i) := (L.isCompact_core i).isClosed

theorem eq_of_mem_core {i j : ι} {x : c.total} (hi : x ∈ L.core i) (hj : x ∈ L.core j) : i = j := by
  obtain ⟨z, hz, rfl⟩ := hi
  obtain ⟨w, hw, h⟩ := hj
  exact (L.disjoint j i w z hw hz h).symm

def drop (i : ι) (x : c.total) : ℝ :=
  open Classical in
  if h : x ∈ range (L.chart i).toFun then bump L.ε (radius h.choose.1) else 0

theorem drop_apply (i : ι) (z : (L.chart i).domain) :
    L.drop i ((L.chart i).toFun z) = bump L.ε (radius z.1) := by
  have h : (L.chart i).toFun z ∈ range (L.chart i).toFun := mem_range_self z
  rw [drop, dite_eq_left h,
    (L.chart i).isSmoothOpenEmbedding.isOpenEmbedding.injective h.choose_spec]

theorem drop_eq_zero {i : ι} {x : c.total} (hx : x ∉ L.core i) : L.drop i x = 0 := by
  by_cases h : x ∈ range (L.chart i).toFun
  · obtain ⟨z, rfl⟩ := h
    rw [drop_apply]
    exact bump_eq_zero L.pos (le_of_not_ge fun hz => hx ⟨z, hz, rfl⟩)
  · rw [drop, dite_eq_right h]

theorem drop_nonneg (i : ι) (x : c.total) : 0 ≤ L.drop i x := by
  rw [drop]
  split
  · exact bump_nonneg L.pos _
  · exact le_rfl

theorem contMDiff_drop (i : ι) : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ (L.drop i) := by
  intro x
  by_cases h : x ∈ range (L.chart i).toFun
  · obtain ⟨z, rfl⟩ := h
    have hd := (L.chart i).isSmoothOpenEmbedding.isLocalDiffeomorph z
    have hs : ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ) ∞
        (fun y => bump L.ε (radius (hd.localInverse y).1)) ((L.chart i).toFun z) :=
      ((contDiff_bump L.ε).comp contDiff_radius).contMDiff.contMDiffAt.comp _
        (contMDiff_subtype_val.contMDiffAt.comp _ hd.contMDiffAt_localInverse)
    refine hs.congr_of_eventuallyEq ?_
    filter_upwards [hd.localInverse_eventuallyEq_right] with y hy
    conv_lhs => rw [show y = (L.chart i).toFun (hd.localInverse y) from hy.symm]
    exact L.drop_apply i _
  · have hx : x ∉ L.core i := fun hx => h (image_subset_range _ _ hx)
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(L.isClosed_core i).isOpen_compl.mem_nhds hx] with y hy
    exact L.drop_eq_zero hy

variable [Fintype ι]

def lowered (x : c.total) : ℝ := f x - ∑ i, L.drop i x

theorem contMDiff_lowered : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ L.lowered := by
  have h : ∀ s : Finset ι, ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞
      fun x => ∑ i ∈ s, L.drop i x := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using contMDiff_const
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (L.contMDiff_drop i).add ih
  exact f.contMDiff.sub (h _)

theorem lowered_le (x : c.total) : L.lowered x ≤ f x :=
  sub_le_self _ (Finset.sum_nonneg fun i _ => L.drop_nonneg i x)

theorem lowered_eq {x : c.total} (hx : ∀ i, x ∉ L.core i) : L.lowered x = f x := by
  rw [lowered, Finset.sum_eq_zero fun i _ => L.drop_eq_zero (hx i), sub_zero]

theorem lowered_eq_sub {i : ι} {x : c.total} (hx : ∀ j, j ≠ i → x ∉ L.core j) :
    L.lowered x = f x - L.drop i x := by
  rw [lowered, Finset.sum_eq_single i (fun j _ hj => L.drop_eq_zero (hx j hj)) (by simp)]

omit [Fintype ι] in
theorem value_chart (i : ι) (z : (L.chart i).domain) :
    f ((L.chart i).toFun z) = level - ‖z.1.1‖ ^ 2 + ‖z.1.2‖ ^ 2 := by
  rw [(L.chart i).value, L.value_point]

omit [Fintype ι] in
theorem value_mem_of_mem_core {i : ι} {x : c.total} (hx : x ∈ L.core i) :
    f x ∈ Icc (level - 2 * L.ε) (level + L.ε) := by
  obtain ⟨z, hz, rfl⟩ := hx
  rw [L.value_chart]
  change ‖z.1.1‖ ^ 2 + 2 * ‖z.1.2‖ ^ 2 ≤ 2 * L.ε at hz
  have := sq_nonneg ‖z.1.1‖
  have := sq_nonneg ‖z.1.2‖
  constructor <;> linarith

theorem lowered_eq_of_value {x : c.total} (hx : f x ∉ Icc (level - 2 * L.ε) (level + L.ε)) :
    L.lowered x = f x :=
  L.lowered_eq fun _ h => hx (L.value_mem_of_mem_core h)

theorem lowered_lt_iff (x : c.total) : L.lowered x < level + L.ε ↔ f x < level + L.ε := by
  refine ⟨fun h => ?_, (L.lowered_le x).trans_lt⟩
  by_cases hd : ∀ i, L.drop i x = 0
  · rwa [lowered, Finset.sum_eq_zero fun i _ => hd i, sub_zero] at h
  obtain ⟨i, hi⟩ := not_forall.1 hd
  have hr : x ∈ range (L.chart i).toFun := by
    by_contra hr
    exact hi (by rw [drop, dite_eq_right hr])
  obtain ⟨z, rfl⟩ := hr
  rw [L.drop_apply] at hi
  have hz : radius z.1 < 2 * L.ε := lt_of_not_ge fun hz => hi (bump_eq_zero L.pos hz)
  change ‖z.1.1‖ ^ 2 + 2 * ‖z.1.2‖ ^ 2 < 2 * L.ε at hz
  rw [L.value_chart]
  have := sq_nonneg ‖z.1.1‖
  linarith

theorem lowered_point (i : ι) : L.lowered (L.point i) < level - L.ε := by
  have h0 : (L.chart i).toFun ⟨0, (L.chart i).zero_mem⟩ = L.point i := (L.chart i).apply_zero
  have hr : radius (0 : Model k (L.chart i).index) = 0 := by simp [radius]
  have hmem : L.point i ∈ L.core i :=
    ⟨⟨0, (L.chart i).zero_mem⟩, by
      change radius (0 : Model k (L.chart i).index) ≤ 2 * L.ε
      rw [hr]
      linarith [L.pos], h0⟩
  rw [L.lowered_eq_sub fun j hj h => hj (L.eq_of_mem_core h hmem), L.value_point]
  have : L.drop i (L.point i) = bump L.ε 0 := by
    rw [← h0, L.drop_apply]
    exact congrArg _ hr
  rw [this]
  linarith [lt_bump_zero L.pos]

theorem mfderiv_lowered_pos {x : c.total} (hx : x ∉ f.criticalPoints) :
    (0 : ℝ) < mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) L.lowered x (ξ.toFun x) := by
  by_cases hcore : ∀ i, x ∉ L.core i
  · have h : L.lowered =ᶠ[𝓝 x] f := by
      have : ∀ᶠ y in 𝓝 x, ∀ i, y ∉ L.core i :=
        eventually_all.2 fun i => (L.isClosed_core i).isOpen_compl.mem_nhds (hcore i)
      filter_upwards [this] with y hy
      exact L.lowered_eq hy
    rw [h.mfderiv_eq]
    exact ξ.pos x hx
  obtain ⟨i, hi⟩ := not_forall_not.1 hcore
  have hne : ∀ᶠ y in 𝓝 x, ∀ j, j ≠ i → y ∉ L.core j :=
    eventually_all.2 fun j => by
      by_cases hj : j = i
      · exact Eventually.of_forall fun _ h => (h hj).elim
      have hxj : x ∉ L.core j := fun h => hj (L.eq_of_mem_core h hi)
      filter_upwards [(L.isClosed_core j).isOpen_compl.mem_nhds hxj] with y hy _
      exact hy
  obtain ⟨z, hz, rfl⟩ := hi
  set Φ : Model k (L.chart i).index → ℝ := fun w =>
    level - ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 - bump L.ε (radius w) with hΦ
  have hcomp : L.lowered ∘ (L.chart i).toFun =ᶠ[𝓝 z] Φ ∘ Subtype.val := by
    filter_upwards [(L.chart i).isSmoothOpenEmbedding.isOpenEmbedding.continuous.continuousAt.eventually
      hne] with w hw
    rw [comp_apply, L.lowered_eq_sub hw, L.value_chart, L.drop_apply]
    rfl
  set v : Model k (L.chart i).index := (-z.1.1, z.1.2) with hv
  have h₁ : HasFDerivAt (fun w : Model k (L.chart i).index => ‖w.1‖ ^ 2)
      (2 • (innerSL ℝ z.1.1).comp (ContinuousLinearMap.fst ℝ _ _)) z.1 :=
    (hasFDerivAt_fst (p := z.1)).norm_sq
  have h₂ : HasFDerivAt (fun w : Model k (L.chart i).index => ‖w.2‖ ^ 2)
      (2 • (innerSL ℝ z.1.2).comp (ContinuousLinearMap.snd ℝ _ _)) z.1 :=
    (hasFDerivAt_snd (p := z.1)).norm_sq
  have h₃ := (hasDerivAt_bump L.ε (radius z.1)).comp_hasFDerivAt z.1
    (h₁.add (h₂.const_mul 2))
  have hD := (((hasFDerivAt_const level z.1).sub h₁).add h₂).sub h₃
  have hpos : (0 : ℝ) < fderiv ℝ Φ z.1 v := by
    rw [show fderiv ℝ Φ z.1 = _ from hD.fderiv]
    have hzne : z.1.1 ≠ 0 ∨ z.1.2 ≠ 0 := by
      by_contra h
      rw [not_or, not_not, not_not] at h
      have hz0 : z = ⟨0, (L.chart i).zero_mem⟩ := Subtype.ext (Prod.ext h.1 h.2)
      exact hx (by rw [hz0, (L.chart i).apply_zero]; exact L.critical i)
    have e₁ : (innerSL ℝ z.1.1) (-z.1.1) = -‖z.1.1‖ ^ 2 := by
      rw [map_neg, innerSL_apply_apply, real_inner_self_eq_norm_sq]
    have e₂ : (innerSL ℝ z.1.2) z.1.2 = ‖z.1.2‖ ^ 2 := by
      rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
    simp only [hv, sub_apply, add_apply,
      zero_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', e₁, e₂, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    have hθ := slope_le L.ε (radius z.1)
    have hθ' := slope_nonneg L.ε (radius z.1)
    have hsum : 0 < ‖z.1.1‖ ^ 2 + ‖z.1.2‖ ^ 2 := by
      rcases hzne with h | h
      · exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.2 h) 2) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (norm_pos_iff.2 h) 2)
    nlinarith [sq_nonneg ‖z.1.1‖, sq_nonneg ‖z.1.2‖]
  have hF : MDifferentiableAt (cobordismModel (k + 1)) 𝓘(ℝ) L.lowered ((L.chart i).toFun z) :=
    (L.contMDiff_lowered _).mdifferentiableAt (by simp)
  have he : MDifferentiableAt 𝓘(ℝ, Model k (L.chart i).index) (cobordismModel (k + 1)) (L.chart i).toFun z :=
    ((L.chart i).isSmoothOpenEmbedding.isLocalDiffeomorph z).mdifferentiableAt (by simp)
  have hΦd : DifferentiableAt ℝ Φ z.1 := hD.differentiableAt
  have h₄ := hF.hasMFDerivAt.comp z he.hasMFDerivAt
  have h₅ := hΦd.hasFDerivAt.hasMFDerivAt.comp z (RelativeCobordism.MorseFunction.GradientLikeField.hasMFDerivAt_opens_val (L.chart i).domain z)
  have h₆ := hasMFDerivAt_unique h₄ (h₅.congr_of_eventuallyEq hcomp)
  rw [← (L.chart i).field z]
  have h₇ := DFunLike.congr_fun h₆ v
  exact hpos.trans_eq h₇.symm

end LevelCharts

end Novikov.SmoothCobordism.HandleHomology
