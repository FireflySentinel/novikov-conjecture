module

public import Novikov.SmoothCobordism.HandleSlide.Modify
public import Novikov.SmoothCobordism.HandleSlide.Curves
public import Novikov.SmoothCobordism.HandleSlide.Tubes
public import Novikov.SmoothCobordism.Slide.Ordered
public import Novikov.SmoothCobordism.Level.Sphere
public import Mathlib.Geometry.Manifold.IntegralCurve.Transform

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Real
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.HandleSlide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange

universe u

variable {n : ℕ} {V V' : CompactManifold.{u} (manifoldModel (n + 1 + 1))}
  {B : CompactManifold.{u} (closedModel (n + 1))} {c : RelativeCobordism V V' B}
  {f : c.MorseFunction} {ξ : f.GradientLikeField} {a : ℝ} {p m : ℕ} (S : Setup ξ a p m)

def leftTarget (p m : ℕ) : Set (Model p m) :=
  {u | -(3 * π / 2) < u.1 ∧ u.1 < π / 2 ∧ leftBack u ∈ HandleSlide.box (p + 1) m}

def rightTarget (p m : ℕ) : Set (Model p m) :=
  {u | -(π / 2) < u.1 ∧ u.1 < 3 * π / 2 ∧ rightBack u ∈ HandleSlide.box p (m + 1)}

theorem isOpen_leftTarget : IsOpen (leftTarget p m) :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_box _ _).preimage contDiff_leftBack.continuous))

theorem isOpen_rightTarget : IsOpen (rightTarget p m) :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_box _ _).preimage contDiff_rightBack.continuous))

theorem leftMap_mem_leftTarget
    {z : EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin m)}
    (hz : z ∈ HandleSlide.box (p + 1) m) : leftMap z ∈ leftTarget p m := by
  have h₃ := pi_gt_three
  have hu := (core_leftMap hz).1
  have h := leftInv_mem_small hu
  refine ⟨?_, ?_, ?_⟩
  · change -(3 * π / 2) < leftInv (z.1 0)
    linarith [h.1]
  · change leftInv (z.1 0) < π / 2
    linarith [h.2]
  · rw [leftBack_leftMap (hu.trans (by norm_num))]
    exact hz

theorem rightMap_mem_rightTarget
    {z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin (m + 1))}
    (hz : z ∈ HandleSlide.box p (m + 1)) : rightMap z ∈ rightTarget p m := by
  have h₃ := pi_gt_three
  have hu := (core_rightMap hz).1
  have h := leftInv_mem_small (u := -z.2 0) (by rwa [abs_neg])
  refine ⟨?_, ?_, ?_⟩
  · change -(π / 2) < -leftInv (-z.2 0)
    linarith [h.2]
  · change -leftInv (-z.2 0) < 3 * π / 2
    linarith [h.1]
  · rw [rightBack_rightMap (hu.trans (by norm_num))]
    exact hz

theorem exists_topChart : ∃ D : S.morse.CriticalChart S.newField S.top, D.index = p + 1 := by
  have hd := S.dim
  have h := S.exists_criticalChart (i := p + 1) (j := m) (by omega) (by omega) S.newField rfl
    leftMap leftBack (leftTarget p m) isOpen_leftTarget
    (fun z hz => (contDiffAt_leftMap (lt_of_le_of_lt (core_leftMap hz).1
      (by norm_num))).contDiffWithinAt)
    contDiff_leftBack.contDiffOn (fun z hz => leftMap_mem_leftTarget hz) (fun u hu => hu.2.2)
    (fun z hz => leftBack_leftMap ((core_leftMap hz).1.trans (by norm_num)))
    (fun u hu => leftMap_leftBack hu.1.le hu.2.1.le) (fun z hz => (core_leftMap hz).2)
    (fun z hz => by
      have h₀ := zero_mem_box (p + 1) m
      rw [value_leftMap ((core_leftMap hz).1.trans (by norm_num)) (core_leftMap hz).2.1
          (core_leftMap hz).2.2,
        value_leftMap ((core_leftMap h₀).1.trans (by norm_num)) (core_leftMap h₀).2.1
          (core_leftMap h₀).2.2]
      simp)
    (fun z hz => fderiv_leftMap_field hz)
  rw [leftMap_zero] at h
  exact h

theorem exists_bottomChart : ∃ D : S.morse.CriticalChart S.newField S.bottom, D.index = p := by
  have hd := S.dim
  have h := S.exists_criticalChart (i := p) (j := m + 1) (by omega) (by omega) S.newField rfl
    rightMap rightBack (rightTarget p m) isOpen_rightTarget
    (fun z hz => (contDiffAt_rightMap (lt_of_le_of_lt (core_rightMap hz).1
      (by norm_num))).contDiffWithinAt)
    contDiff_rightBack.contDiffOn (fun z hz => rightMap_mem_rightTarget hz) (fun u hu => hu.2.2)
    (fun z hz => rightBack_rightMap ((core_rightMap hz).1.trans (by norm_num)))
    (fun u hu => rightMap_rightBack hu.1.le hu.2.1.le) (fun z hz => (core_rightMap hz).2)
    (fun z hz => by
      have h₀ := zero_mem_box p (m + 1)
      rw [value_rightMap ((core_rightMap hz).1.trans (by norm_num)) (core_rightMap hz).2.1
          (core_rightMap hz).2.2,
        value_rightMap ((core_rightMap h₀).1.trans (by norm_num)) (core_rightMap h₀).2.1
          (core_rightMap h₀).2.2]
      simp)
    (fun z hz => fderiv_rightMap_field hz)
  rw [rightMap_zero] at h
  exact h

def Setup.gradient : S.morse.GradientLikeField where
  toFun := S.newField
  contMDiff := S.contMDiff_newField
  pos := S.pos_newField
  criticalChart r hr := by
    rw [S.criticalPoints_morse] at hr
    rcases hr with hr | rfl | rfl
    · obtain ⟨C⟩ := ξ.criticalChart r hr
      have hrc := S.notMem_core_of_mem_criticalPoints hr
      obtain ⟨D, -⟩ := Cancel.restrictChart (g := S.morse) (X' := S.newField) C
        S.isClosed_core.isOpen_compl hrc (fun _ hy => S.newValue_of_notMem_core hy)
        fun _ hy => S.newField_of_notMem_core hy
      exact ⟨D⟩
    · obtain ⟨D, -⟩ := exists_topChart S
      exact ⟨D⟩
    · obtain ⟨D, -⟩ := exists_bottomChart S
      exact ⟨D⟩
  side b t := by
    have h : c.side (b, t) ∉ S.core := fun h =>
      S.side_notMem_target b t (S.core_subset_target h)
    obtain ⟨v, hv, hfield⟩ := ξ.side b t
    exact ⟨v, hv, (S.newField_of_notMem_core h).trans hfield⟩

theorem Setup.top_mem_criticalPoints : S.top ∈ S.morse.criticalPoints := by
  rw [S.criticalPoints_morse]
  exact Or.inr (Or.inl rfl)

theorem Setup.bottom_mem_criticalPoints : S.bottom ∈ S.morse.criticalPoints := by
  rw [S.criticalPoints_morse]
  exact Or.inr (Or.inr rfl)

theorem Setup.old_mem_criticalPoints {r : c.total} (hr : r ∈ f.criticalPoints) :
    r ∈ S.morse.criticalPoints := by
  rw [S.criticalPoints_morse]
  exact Or.inl hr

theorem Setup.index_top : S.gradient.index S.top S.top_mem_criticalPoints = p + 1 := by
  obtain ⟨D, hD⟩ := exists_topChart S
  exact (Cancel.index_eq_of_chart S.gradient D S.top_mem_criticalPoints).trans hD

theorem Setup.index_bottom : S.gradient.index S.bottom S.bottom_mem_criticalPoints = p := by
  obtain ⟨D, hD⟩ := exists_bottomChart S
  exact (Cancel.index_eq_of_chart S.gradient D S.bottom_mem_criticalPoints).trans hD

theorem Setup.index_old {r : c.total} (hr : r ∈ f.criticalPoints) :
    S.gradient.index r (S.old_mem_criticalPoints hr) = ξ.index r hr :=
  Cancel.index_eq_of_eqOn ξ S.gradient hr (S.old_mem_criticalPoints hr)
    S.isClosed_core.isOpen_compl (S.notMem_core_of_mem_criticalPoints hr)
    (fun _ hy => S.newValue_of_notMem_core hy) fun _ hy => S.newField_of_notMem_core hy

theorem Setup.mem_criticalOfIndex_iff (r : c.total) (l : ℕ) :
    r ∈ S.gradient.criticalOfIndex l ↔
      r ∈ ξ.criticalOfIndex l ∨ r = S.top ∧ l = p + 1 ∨ r = S.bottom ∧ l = p := by
  constructor
  · rintro ⟨hr, h⟩
    have hr' := hr
    rw [S.criticalPoints_morse] at hr'
    rcases hr' with h' | rfl | rfl
    · exact Or.inl ⟨h', (S.index_old h').symm.trans h⟩
    · exact Or.inr (Or.inl ⟨rfl, h.symm.trans S.index_top⟩)
    · exact Or.inr (Or.inr ⟨rfl, h.symm.trans S.index_bottom⟩)
  · rintro (⟨hr, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨S.old_mem_criticalPoints hr, (S.index_old hr).trans h⟩
    · exact ⟨S.top_mem_criticalPoints, S.index_top⟩
    · exact ⟨S.bottom_mem_criticalPoints, S.index_bottom⟩

structure Setup.Avoids : Prop where
  level : a ∈ Ioo (0 : ℝ) 1
  regular : ∀ r ∈ f.criticalPoints, f r ≠ a
  avoid : ∀ u ∈ S.box.chart.source, ∀ r ∈ f.criticalPoints,
    S.box.chart (0, u.2) ∉ ξ.leftHandSet r ∧ S.box.chart (0, u.2) ∉ ξ.rightHandSet r

variable {S}

theorem Setup.zero_mem_source {u : Model p m} (hu : u ∈ S.box.chart.source) :
    ((0, u.2) : Model p m) ∈ S.box.chart.source := by
  refine (S.mem_source_iff _).2 ⟨?_, ((S.mem_source_iff u).1 hu).2⟩
  change |(0 : ℝ)| < S.radius
  rw [abs_zero]
  exact lt_of_lt_of_le bigRadius_pos S.le_radius

theorem tendsto_flow_flow_atBot_iff (η : f.GradientLikeField) (s : ℝ) (x r : c.total) :
    Tendsto (fun t => flow η t (flow η s x)) atBot (𝓝 r) ↔
      Tendsto (fun t => flow η t x) atBot (𝓝 r) := by
  have h₁ : (fun t => flow η t (flow η s x)) = (fun t => flow η t x) ∘ fun t => t + s :=
    funext fun t => flow_flow η t s x
  rw [h₁]
  constructor
  · intro h
    refine (h.comp (tendsto_atBot_add_const_right _ (-s) tendsto_id)).congr fun t => ?_
    change flow η (t + -s + s) x = flow η t x
    rw [neg_add_cancel_right]
  · exact fun h => h.comp (tendsto_atBot_add_const_right _ s tendsto_id)

theorem Setup.notMem_hand (H : S.Avoids) {y : c.total} (hy : y ∈ S.box.chart.target)
    {r : c.total} (hr : r ∈ f.criticalPoints) :
    y ∉ ξ.leftHandSet r ∧ y ∉ ξ.rightHandSet r := by
  set u := S.box.chart.symm y with hud
  have hu : u ∈ S.box.chart.source := S.symm_mem hy
  have hy' : S.box.chart u = y := S.apply_symm hy
  obtain ⟨τ, hτ⟩ := S.box.orbit u hu
  set z := S.box.chart (0, u.2) with hz
  have hzv : f z = a := by
    rw [hz, S.box.value _ (Setup.zero_mem_source hu), mul_zero, add_zero]
  have hzI : f z ∈ Ioo (0 : ℝ) 1 := hzv ▸ H.level
  have hyI : f y ∈ Ioo (0 : ℝ) 1 := (S.value_mem_Ioo hy).2
  have hyz : y = flow ξ τ z := hy'.symm.trans hτ
  obtain ⟨h₁, h₂⟩ := H.avoid u hu r hr
  refine ⟨fun h => h₁ ?_, fun h => h₂ ?_⟩
  · rw [mem_leftHandSet_iff ξ hzI hr]
    rw [mem_leftHandSet_iff ξ hyI hr, hyz] at h
    exact (Level.tendsto_flow_flow_iff ξ τ z r).1 h
  · rw [mem_rightHandSet_iff ξ hzI hr]
    rw [mem_rightHandSet_iff ξ hyI hr, hyz] at h
    exact (tendsto_flow_flow_atBot_iff ξ τ z r).1 h

theorem isMIntegralCurveOn_congr_field {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ModelProd (ManifoldHalfSpace (n + 1 + 1)) (EuclideanHalfSpace 1)) M]
    {v w : Π x : M, TangentSpace (cobordismModel (n + 1 + 1)) x} {γ : ℝ → M} {s : Set ℝ}
    (h : IsMIntegralCurveOn γ v s) (heq : ∀ t ∈ s, w (γ t) = v (γ t)) :
    IsMIntegralCurveOn γ w s := fun t ht => by
  rw [heq t ht]
  exact h t ht

theorem Setup.leftHandSet_old (H : S.Avoids) {r : c.total} (hr : r ∈ f.criticalPoints) :
    S.gradient.leftHandSet r = ξ.leftHandSet r := by
  have hshift : ∀ {v : Π x : c.total, TangentSpace (cobordismModel (n + 1 + 1)) x}
      {γ : ℝ → c.total} {d : ℝ}, 0 ≤ d → IsMIntegralCurveOn γ v (Ici 0) →
      IsMIntegralCurveOn (γ ∘ fun t => t + d) v (Ici 0) := by
    intro v γ d hd h
    exact (h.comp_add d).mono fun t ht => add_nonneg ht hd
  have htend : ∀ {γ : ℝ → c.total} (d : ℝ), Tendsto γ atTop (𝓝 r) →
      Tendsto (γ ∘ fun t => t + d) atTop (𝓝 r) := fun d h =>
    h.comp (tendsto_atTop_add_const_right _ d tendsto_id)
  have hrc := S.notMem_core_of_mem_criticalPoints hr
  refine Set.ext fun x => ⟨?_, ?_⟩
  swap
  · rintro ⟨γ, h0, hγ, hlim⟩
    refine ⟨γ, h0, isMIntegralCurveOn_congr_field hγ fun t ht => ?_, hlim⟩
    refine S.newField_of_notMem_core fun hc => (S.notMem_hand H (S.core_subset_target hc) hr).1 ?_
    exact ⟨γ ∘ fun s => s + t, by simp, hshift ht hγ, htend t hlim⟩
  rintro ⟨γ, h0, hγ, hlim⟩
  have hout : ∀ d, 0 ≤ d → (∀ t, d ≤ t → γ t ∉ S.core) → γ d ∈ ξ.leftHandSet r := by
    intro d hd h
    refine ⟨γ ∘ fun s => s + d, by simp, ?_, htend d hlim⟩
    refine isMIntegralCurveOn_congr_field (hshift hd hγ) fun t ht => ?_
    exact (S.newField_of_notMem_core (h _ (le_add_of_nonneg_left ht))).symm
  have hnever : ∀ t, 0 ≤ t → γ t ∉ S.core := by
    intro t₀ ht₀ hc₀
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually
      (S.isClosed_core.isOpen_compl.mem_nhds hrc))
    have hγc : ContinuousOn γ (Ici 0) := fun t ht => (hγ t ht).continuousWithinAt
    set K : Set ℝ := Icc 0 (max T t₀) ∩ γ ⁻¹' S.core with hK
    have hKc : IsCompact K := by
      refine isCompact_Icc.of_isClosed_subset ?_ inter_subset_left
      exact (hγc.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc
        S.isClosed_core
    obtain ⟨t₁, ht₁, hmax⟩ := hKc.exists_isGreatest ⟨t₀, ⟨ht₀, le_max_right _ _⟩, hc₀⟩
    have hafter : ∀ t, t₁ < t → γ t ∉ S.core := by
      intro t ht hc
      rcases le_or_gt t (max T t₀) with h | h
      · exact (hmax ⟨⟨ht₁.1.1.trans ht.le, h⟩, hc⟩).not_gt ht
      · exact hT t ((le_max_left _ _).trans h.le) hc
    have htgt : ∀ᶠ t in 𝓝[Ioi t₁] t₁, γ t ∈ S.box.chart.target := by
      have h₁ : ContinuousWithinAt γ (Ioi t₁) t₁ :=
        (hγc t₁ ht₁.1.1).mono fun t ht => ht₁.1.1.trans (le_of_lt ht)
      exact h₁.tendsto.eventually
        (S.box.chart.open_target.mem_nhds (S.core_subset_target ht₁.2))
    obtain ⟨t, htt, ht⟩ := (htgt.and self_mem_nhdsWithin).exists
    have ht0 : 0 ≤ t := ht₁.1.1.trans (le_of_lt ht)
    exact (S.notMem_hand H htt hr).1
      (hout t ht0 fun s hs => hafter s (lt_of_lt_of_le ht hs))
  have h := hout 0 le_rfl hnever
  rwa [h0] at h

theorem Setup.rightHandSet_old (H : S.Avoids) {r : c.total} (hr : r ∈ f.criticalPoints) :
    S.gradient.rightHandSet r = ξ.rightHandSet r := by
  have hshift : ∀ {v : Π x : c.total, TangentSpace (cobordismModel (n + 1 + 1)) x}
      {γ : ℝ → c.total} {d : ℝ}, d ≤ 0 → IsMIntegralCurveOn γ v (Iic 0) →
      IsMIntegralCurveOn (γ ∘ fun t => t + d) v (Iic 0) := by
    intro v γ d hd h
    exact (h.comp_add d).mono fun t ht => add_nonpos ht hd
  have htend : ∀ {γ : ℝ → c.total} (d : ℝ), Tendsto γ atBot (𝓝 r) →
      Tendsto (γ ∘ fun t => t + d) atBot (𝓝 r) := fun d h =>
    h.comp (tendsto_atBot_add_const_right _ d tendsto_id)
  have hrc := S.notMem_core_of_mem_criticalPoints hr
  refine Set.ext fun x => ⟨?_, ?_⟩
  swap
  · rintro ⟨γ, h0, hγ, hlim⟩
    refine ⟨γ, h0, isMIntegralCurveOn_congr_field hγ fun t ht => ?_, hlim⟩
    refine S.newField_of_notMem_core fun hc => (S.notMem_hand H (S.core_subset_target hc) hr).2 ?_
    exact ⟨γ ∘ fun s => s + t, by simp, hshift ht hγ, htend t hlim⟩
  rintro ⟨γ, h0, hγ, hlim⟩
  have hout : ∀ d, d ≤ 0 → (∀ t, t ≤ d → γ t ∉ S.core) → γ d ∈ ξ.rightHandSet r := by
    intro d hd h
    refine ⟨γ ∘ fun s => s + d, by simp, ?_, htend d hlim⟩
    refine isMIntegralCurveOn_congr_field (hshift hd hγ) fun t ht => ?_
    exact (S.newField_of_notMem_core (h _ (add_le_of_nonpos_left ht))).symm
  have hnever : ∀ t, t ≤ 0 → γ t ∉ S.core := by
    intro t₀ ht₀ hc₀
    obtain ⟨T, hT⟩ := eventually_atBot.1 (hlim.eventually
      (S.isClosed_core.isOpen_compl.mem_nhds hrc))
    have hγc : ContinuousOn γ (Iic 0) := fun t ht => (hγ t ht).continuousWithinAt
    set K : Set ℝ := Icc (min T t₀) 0 ∩ γ ⁻¹' S.core with hK
    have hKc : IsCompact K := by
      refine isCompact_Icc.of_isClosed_subset ?_ inter_subset_left
      exact (hγc.mono Icc_subset_Iic_self).preimage_isClosed_of_isClosed isClosed_Icc
        S.isClosed_core
    obtain ⟨t₁, ht₁, hmin⟩ := hKc.exists_isLeast ⟨t₀, ⟨min_le_right _ _, ht₀⟩, hc₀⟩
    have hbefore : ∀ t, t < t₁ → γ t ∉ S.core := by
      intro t ht hc
      rcases le_or_gt (min T t₀) t with h | h
      · exact (hmin ⟨⟨h, ht.le.trans ht₁.1.2⟩, hc⟩).not_gt ht
      · exact hT t (h.le.trans (min_le_left _ _)) hc
    have htgt : ∀ᶠ t in 𝓝[Iio t₁] t₁, γ t ∈ S.box.chart.target := by
      have h₁ : ContinuousWithinAt γ (Iio t₁) t₁ :=
        (hγc t₁ ht₁.1.2).mono fun t ht => (le_of_lt ht).trans ht₁.1.2
      exact h₁.tendsto.eventually
        (S.box.chart.open_target.mem_nhds (S.core_subset_target ht₁.2))
    obtain ⟨t, htt, ht⟩ := (htgt.and self_mem_nhdsWithin).exists
    have ht0 : t ≤ 0 := (le_of_lt ht).trans ht₁.1.2
    exact (S.notMem_hand H htt hr).2
      (hout t ht0 fun s hs => hbefore s (lt_of_le_of_lt hs ht))
  have h := hout 0 le_rfl hnever
  rwa [h0] at h

theorem Setup.regular_morse (H : S.Avoids) : ∀ r ∈ S.morse.criticalPoints, S.morse r ≠ a := by
  intro r hr
  rw [S.criticalPoints_morse] at hr
  have hε := S.box.scale_pos
  rcases hr with hr | rfl | rfl
  · change S.newValue r ≠ a
    rw [S.newValue_of_notMem_core (S.notMem_core_of_mem_criticalPoints hr)]
    exact H.regular r hr
  · change S.newValue S.top ≠ a
    rw [S.newValue_top]
    exact (lt_add_of_pos_right a hε).ne'
  · change S.newValue S.bottom ≠ a
    rw [S.newValue_bottom]
    exact (sub_lt_self a hε).ne

theorem Setup.isOrdered_gradient (H : S.Avoids) (hξ : ξ.IsOrdered) : S.gradient.IsOrdered := by
  intro l k r s hr hs hrs ⟨x, hxr, hxs⟩
  have hε := S.box.scale_pos
  have hrc : r ∈ S.morse.criticalPoints := hr.1
  have hsc : s ∈ S.morse.criticalPoints := hs.1
  have hxI : S.morse x ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨γ, h0, hγ, hlim⟩ := hxr
    obtain ⟨δ, h0', hδ, hlim'⟩ := hxs
    have h₁ := S.gradient.le_apply_of_mem_rightHandSet hγ hlim le_rfl
    have h₂ := S.gradient.apply_le_of_mem_leftHandSet hδ hlim' le_rfl
    rw [h0] at h₁
    rw [h0'] at h₂
    exact ⟨lt_of_lt_of_le (mem_Ioo_of_mem_criticalPoints hrc).1 h₁,
      lt_of_le_of_lt h₂ (mem_Ioo_of_mem_criticalPoints hsc).2⟩
  have hold : ∀ {t : c.total} {j : ℕ}, t ∈ f.criticalPoints → t ∈ S.gradient.criticalOfIndex j →
      t ∈ ξ.criticalOfIndex j := by
    intro t j ht h
    rcases (S.mem_criticalOfIndex_iff t j).1 h with h | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact h
    · exact absurd ht S.top_notMem
    · exact absurd ht S.bottom_notMem
  have hnew : ∀ t : c.total, t = S.top ∨ t = S.bottom → t ∈ S.box.chart.target := by
    rintro t (rfl | rfl)
    · exact S.core_subset_target S.top_mem_core
    · exact S.core_subset_target S.bottom_mem_core
  have hsplit : ∀ t ∈ S.morse.criticalPoints, t ∈ f.criticalPoints ∨ t = S.top ∨ t = S.bottom := by
    intro t ht
    rw [S.criticalPoints_morse] at ht
    exact ht
  rcases hsplit r hrc with hr0 | hr1
  · rcases hsplit s hsc with hs0 | hs1
    · rw [S.rightHandSet_old H hr0] at hxr
      rw [S.leftHandSet_old H hs0] at hxs
      exact hξ l k r s (hold hr0 hr) (hold hs0 hs) hrs ⟨x, hxr, hxs⟩
    · exfalso
      have hlim := (mem_leftHandSet_iff S.gradient hxI hsc).1 hxs
      obtain ⟨t, ht⟩ := (hlim.eventually
        (S.box.chart.open_target.mem_nhds (hnew s hs1))).exists
      set y := flow S.gradient t x with hy
      have hyI : S.morse y ∈ Ioo (0 : ℝ) 1 := value_flow_mem_Ioo S.gradient hxI t
      have hyr : y ∈ S.gradient.rightHandSet r := by
        rw [mem_rightHandSet_iff S.gradient hyI hrc, hy, tendsto_flow_flow_atBot_iff]
        exact (mem_rightHandSet_iff S.gradient hxI hrc).1 hxr
      rw [S.rightHandSet_old H hr0] at hyr
      exact (S.notMem_hand H ht hr0).2 hyr
  · rcases hsplit s hsc with hs0 | hs1
    · exfalso
      have hlim := (mem_rightHandSet_iff S.gradient hxI hrc).1 hxr
      obtain ⟨t, ht⟩ := (hlim.eventually
        (S.box.chart.open_target.mem_nhds (hnew r hr1))).exists
      set y := flow S.gradient t x with hy
      have hyI : S.morse y ∈ Ioo (0 : ℝ) 1 := value_flow_mem_Ioo S.gradient hxI t
      have hys : y ∈ S.gradient.leftHandSet s := by
        rw [mem_leftHandSet_iff S.gradient hyI hsc, hy, Level.tendsto_flow_flow_iff]
        exact (mem_leftHandSet_iff S.gradient hxI hsc).1 hxs
      rw [S.leftHandSet_old H hs0] at hys
      exact (S.notMem_hand H ht hs0).1 hys
    · have hidx : ∀ {t : c.total} {j : ℕ}, t ∈ S.gradient.criticalOfIndex j →
          t = S.top ∨ t = S.bottom → t = S.top ∧ j = p + 1 ∨ t = S.bottom ∧ j = p := by
        intro t j h ht
        rcases (S.mem_criticalOfIndex_iff t j).1 h with h' | h' | h'
        · rcases ht with rfl | rfl
          · exact absurd h'.1 S.top_notMem
          · exact absurd h'.1 S.bottom_notMem
        · exact Or.inl h'
        · exact Or.inr h'
      rcases hidx hr hr1 with ⟨hr2, rfl⟩ | ⟨hr2, rfl⟩ <;>
        rcases hidx hs hs1 with ⟨hs2, rfl⟩ | ⟨hs2, rfl⟩
      · exact absurd (hr2.trans hs2.symm) hrs
      · exfalso
        obtain ⟨γ, h0, hγ, hlim⟩ := hxr
        obtain ⟨δ, h0', hδ, hlim'⟩ := hxs
        have h₁ := S.gradient.le_apply_of_mem_rightHandSet hγ hlim le_rfl
        have h₂ := S.gradient.apply_le_of_mem_leftHandSet hδ hlim' le_rfl
        rw [h0, hr2] at h₁
        rw [h0', hs2] at h₂
        change S.newValue S.top ≤ S.newValue x at h₁
        change S.newValue x ≤ S.newValue S.bottom at h₂
        rw [S.newValue_top] at h₁
        rw [S.newValue_bottom] at h₂
        linarith
      · exact Nat.lt_succ_self _
      · exact absurd (hr2.trans hs2.symm) hrs

variable (S)

theorem Setup.isMIntegralCurveOn_model {γ : ℝ → Model p m} {s : Set ℝ}
    (h : ∀ t ∈ s, (|(γ t).1| ≤ 7 / 2 ∧ sqr (γ t) ≤ 4) ∧
      HasDerivAt γ (HandleSlide.field (γ t)) t) :
    IsMIntegralCurveOn (S.box.chart ∘ γ) S.gradient.toFun s := by
  intro t ht
  obtain ⟨⟨hx, hsq⟩, hd⟩ := h t ht
  have hu := S.mem_source_of_core hx hsq
  have h₁ := (S.mdifferentiableAt_chart hu).hasMFDerivAt.comp t hd.hasFDerivAt.hasMFDerivAt
  refine (h₁.congr_mfderiv ?_).hasMFDerivWithinAt
  refine ContinuousLinearMap.ext_ring ?_
  change S.derivative (γ t) ((1 : ℝ) • HandleSlide.field (γ t)) =
    (1 : ℝ) • (show cobordismSpace (n + 1 + 1) from S.newField (S.box.chart (γ t)))
  rw [one_smul, one_smul, S.newField_apply hu]
  have h₂ : S.factor (γ t) = 1 := by
    rw [Setup.factor, cut_of_core hx hsq, sub_self, zero_mul, add_zero]
  rw [Setup.push, h₂, one_smul]

theorem Setup.exists_flow_of_curve {α : ℝ → c.total} {s : ℝ} (hs : 0 ≤ s)
    (hα : IsMIntegralCurveOn α S.gradient.toFun (Icc 0 s))
    (hv : ∀ t ∈ Icc 0 s, S.morse (α t) ∈ Ioo (0 : ℝ) 1) :
    ∃ τ, α s = flow S.gradient τ (α 0) := by
  set clamp : ℝ → ℝ := fun t => max 0 (min t s) with hclamp
  have hcl : ∀ t, clamp t ∈ Icc 0 s := fun t =>
    ⟨le_max_left _ _, max_le hs (min_le_right _ _)⟩
  set g : ℝ → ℝ := fun t => (Rearrange.speed (S.morse (α (clamp t))))⁻¹ with hg
  have hαc : ContinuousOn α (Icc 0 s) := fun t ht => (hα t ht).continuousWithinAt
  have hcc : Continuous fun t => α (clamp t) :=
    hαc.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hcl
  have hgc : Continuous g :=
    (Rearrange.contDiff_speed.continuous.comp (S.morse.contMDiff.continuous.comp hcc)).inv₀
      fun t => (Rearrange.speed_pos (hv _ (hcl t))).ne'
  refine ⟨_, flow_eq_of_isMIntegralCurveOn_smul S.gradient (h := g) hgc hs fun t ht => ?_⟩
  have htc : clamp t = t := by
    rw [hclamp]
    change max 0 (min t s) = t
    rw [min_eq_left ht.2, max_eq_right ht.1]
  have he : g t • Rearrange.field S.gradient (α t) = S.gradient.toFun (α t) := by
    change (Rearrange.speed (S.morse (α (clamp t))))⁻¹ •
      (Rearrange.speed (S.morse (α t)) • S.gradient.toFun (α t)) = _
    rw [htc, smul_smul, inv_mul_cancel₀ (Rearrange.speed_pos (hv t ht)).ne', one_smul]
  rw [he]
  exact hα t ht

theorem Setup.value_leftSphere {u : EuclideanSpace ℝ (Fin (p + 1))} (hu : ‖u‖ = 1) :
    S.morse (S.box.chart (leftMap (u, 0))) = a ∧ leftMap (u, 0) ∈ S.box.chart.source ∧
      |(leftMap ((u, 0) : _ × EuclideanSpace ℝ (Fin m))).1| ≤ 7 / 2 ∧
      sqr (leftMap ((u, 0) : _ × EuclideanSpace ℝ (Fin m))) ≤ 4 := by
  have h₃ := pi_gt_three
  have h₄ := pi_lt_d2
  have h := leftTube_spec (b := m) u hu 0
  rw [leftTube_zero] at h
  obtain ⟨⟨h₁, h₂, hsq, -⟩, hv, -⟩ := h
  have hx : |(leftMap ((u, 0) : _ × EuclideanSpace ℝ (Fin m))).1| ≤ 7 / 2 :=
    abs_le.2 ⟨h₁.le, by linarith⟩
  have hsrc := S.mem_source_of_core hx hsq.le
  refine ⟨?_, hsrc, hx, hsq.le⟩
  change S.newValue (S.box.chart (leftMap (u, 0))) = a
  rw [S.newValue_apply hsrc, hv, mul_zero, add_zero]

theorem Setup.value_rightSphere {u : EuclideanSpace ℝ (Fin (m + 1))} (hu : ‖u‖ = 1) :
    S.morse (S.box.chart (rightMap (0, u))) = a ∧ rightMap (0, u) ∈ S.box.chart.source ∧
      |(rightMap ((0, u) : EuclideanSpace ℝ (Fin p) × _)).1| ≤ 7 / 2 ∧
      sqr (rightMap ((0, u) : EuclideanSpace ℝ (Fin p) × _)) ≤ 4 := by
  have h₃ := pi_gt_three
  have h₄ := pi_lt_d2
  have h := rightTube_spec (a := p) u hu 0
  rw [rightTube_zero] at h
  obtain ⟨⟨h₁, h₂, hsq, -⟩, hv, -⟩ := h
  have hx : |(rightMap ((0, u) : EuclideanSpace ℝ (Fin p) × _)).1| ≤ 7 / 2 :=
    abs_le.2 ⟨by linarith, h₂.le⟩
  have hsrc := S.mem_source_of_core hx hsq.le
  refine ⟨?_, hsrc, hx, hsq.le⟩
  change S.newValue (S.box.chart (rightMap (0, u))) = a
  rw [S.newValue_apply hsrc, hv, mul_zero, add_zero]

theorem Setup.leftSphere_mem {u : EuclideanSpace ℝ (Fin (p + 1))} (hu : ‖u‖ = 1) :
    S.box.chart (leftMap (u, 0)) ∈ S.gradient.leftHandSet S.top := by
  obtain ⟨γ, h0, hγ, hlim⟩ := exists_forward_curve_left (b := m) u hu
  refine ⟨S.box.chart ∘ γ, by rw [comp_apply, h0],
    S.isMIntegralCurveOn_model fun t ht => hγ t ht, ?_⟩
  exact (S.isLocalDiffeomorphAt S.pointLeft_mem_source).contMDiffAt.continuousAt.tendsto.comp
    hlim

theorem Setup.rightSphere_mem {u : EuclideanSpace ℝ (Fin (m + 1))} (hu : ‖u‖ = 1) :
    S.box.chart (rightMap (0, u)) ∈ S.gradient.rightHandSet S.bottom := by
  obtain ⟨γ, h0, hγ, hlim⟩ := exists_backward_curve_right (a := p) u hu
  refine ⟨S.box.chart ∘ γ, by rw [comp_apply, h0],
    S.isMIntegralCurveOn_model fun t ht => hγ t ht, ?_⟩
  exact (S.isLocalDiffeomorphAt S.pointRight_mem_source).contMDiffAt.continuousAt.tendsto.comp
    hlim

theorem Setup.hasDerivAt_coordinates {d e : ℕ}
    (μ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin e) → Model p m)
    (ν : Model p m → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin e))
    (hν : ContDiff ℝ ∞ ν)
    (hμ : ∀ z ∈ HandleSlide.box d e, DifferentiableAt ℝ μ z)
    (hνμ : ∀ z ∈ HandleSlide.box d e, ν (μ z) = z)
    (hcore : ∀ z ∈ HandleSlide.box d e, |(μ z).1| ≤ 7 / 2 ∧ sqr (μ z) ≤ 4)
    (hfield : ∀ z ∈ HandleSlide.box d e, fderiv ℝ μ z (-z.1, z.2) = HandleSlide.field (μ z))
    {T : Set (Model p m)} (hμν : ∀ u ∈ T, μ (ν u) = u) (hνT : ∀ u ∈ T, ν u ∈ HandleSlide.box d e)
    (y : c.total) (t : ℝ) (hy : flow S.gradient t y ∈ S.box.chart.target)
    (hT : S.box.chart.symm (flow S.gradient t y) ∈ T) :
    HasDerivAt (fun s => ν (S.box.chart.symm (flow S.gradient s y)))
      (Rearrange.speed (S.morse (flow S.gradient t y)) •
        (-(ν (S.box.chart.symm (flow S.gradient t y))).1,
          (ν (S.box.chart.symm (flow S.gradient t y))).2)) t := by
  set I := cobordismModel (n + 1 + 1) with hI
  set y₁ := flow S.gradient t y with hy₁
  set u := S.box.chart.symm y₁ with hu
  set w := ν u with hw
  have hus : u ∈ S.box.chart.source := S.symm_mem hy
  have hwb : w ∈ HandleSlide.box d e := hνT u hT
  have hμw : μ w = u := hμν u hT
  have hy₁u : S.box.chart u = y₁ := S.apply_symm hy
  set K : c.total → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin e) :=
    fun z => ν (S.box.chart.symm z) with hK
  have hKd : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin e)) K
      y₁ := by
    have h₁ : MDifferentiableAt I 𝓘(ℝ, Model p m) S.box.chart.symm y₁ :=
      (S.box.chart.contMDiffOn_invFun.contMDiffAt
        (S.box.chart.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
    exact ((hν.differentiable (by simp)) _).mdifferentiableAt.comp y₁ h₁
  set M : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin e) → c.total :=
    fun z => S.box.chart (μ z) with hM
  have hMd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin e)) I M w :=
    MDifferentiableAt.comp (g := S.box.chart) w
      (hμw.symm ▸ S.mdifferentiableAt_chart hus) (hμ w hwb).mdifferentiableAt
  have hMw : M w = y₁ := by
    change S.box.chart (μ w) = y₁
    rw [hμw, hy₁u]
  have hid : (K ∘ M) =ᶠ[𝓝 w] id := by
    filter_upwards [(isOpen_box d e).mem_nhds hwb] with z hz
    change ν (S.box.chart.symm (S.box.chart (μ z))) = z
    rw [S.symm_apply (S.mem_source_of_core (hcore z hz).1 (hcore z hz).2), hνμ z hz]
  have hcomp := (hMw.symm ▸ hKd.hasMFDerivAt).comp w hMd.hasMFDerivAt
  have hD : ∀ v, mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin e)) K (M w)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin e)) I M w v) = v := by
    intro v
    have h := hcomp.mfderiv
    rw [hid.mfderiv_eq, mfderiv_id] at h
    exact (DFunLike.congr_fun h v).symm
  have hMv : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin e)) I M w
      (-w.1, w.2) = (show cobordismSpace (n + 1 + 1) from S.newField (S.box.chart u)) := by
    have h₁ := mfderiv_comp w (I' := 𝓘(ℝ, Model p m)) (g := S.box.chart) (f := μ)
      (hμw.symm ▸ S.mdifferentiableAt_chart hus) (hμ w hwb).mdifferentiableAt
    rw [show M = S.box.chart ∘ μ from rfl, h₁, mfderiv_eq_fderiv]
    change mfderiv 𝓘(ℝ, Model p m) I S.box.chart (μ w) (fderiv ℝ μ w (-w.1, w.2)) = _
    rw [hfield w hwb, hμw, S.newField_apply hus]
    have h₂ : S.factor u = 1 := by
      have h₃ := hcore w hwb
      rw [hμw] at h₃
      rw [Setup.factor, cut_of_core h₃.1 h₃.2, sub_self, zero_mul, add_zero]
    rw [Setup.push, h₂, one_smul]
    rfl
  have hflow := isMIntegralCurve_flow S.gradient y t
  have h := hKd.hasMFDerivAt.comp t hflow
  have h' : HasFDerivAt (𝕜 := ℝ) (fun s => K (flow S.gradient s y))
      (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin e) from
        (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin e)) K y₁).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (Rearrange.field S.gradient y₁))) t :=
    hasMFDerivAt_iff_hasFDerivAt.mp h
  refine h'.hasDerivAt.congr_deriv ?_
  have he : (show cobordismSpace (n + 1 + 1) from Rearrange.field S.gradient y₁) =
      Rearrange.speed (S.morse y₁) •
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin e)) I M w (-w.1, w.2) := by
    rw [hMv, hy₁u]
    rfl
  change (show EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin e) from
    mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin e)) K y₁
      ((1 : ℝ) • Rearrange.field S.gradient y₁)) = Rearrange.speed (S.morse y₁) • (-w.1, w.2)
  rw [one_smul]
  have hD' := hD (-w.1, w.2)
  rw [hMw] at hD'
  refine (congrArg (fun z => (show EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin e) from
    mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin e)) K y₁ z)) he).trans ?_
  exact (map_smul (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin e)) K y₁)
    _ _).trans (congrArg _ hD')

theorem Setup.exists_eq_leftSphere (H : S.Avoids) {y : c.total} (hy : S.morse y = a)
    (hmem : y ∈ S.gradient.leftHandSet S.top) :
    ∃ u : EuclideanSpace ℝ (Fin (p + 1)), ‖u‖ = 1 ∧ y = S.box.chart (leftMap (u, 0)) := by
  have h₃ := pi_gt_three
  have hε := S.box.scale_pos
  have hyI : S.morse y ∈ Ioo (0 : ℝ) 1 := by
    rw [hy]
    exact H.level
  have hlim := (mem_leftHandSet_iff S.gradient hyI S.top_mem_criticalPoints).1 hmem
  set N : Set c.total := S.box.chart.target ∩ S.box.chart.symm ⁻¹' leftTarget p m with hN
  have hNo : IsOpen N :=
    S.box.chart.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage S.box.chart.open_target
      isOpen_leftTarget
  have h0T : (pointLeft : Model p m) ∈ leftTarget p m := by
    rw [← leftMap_zero]
    exact leftMap_mem_leftTarget (zero_mem_box _ _)
  have hsymm : S.box.chart.symm S.top = pointLeft := S.symm_apply S.pointLeft_mem_source
  have htopN : S.top ∈ N := ⟨S.core_subset_target S.top_mem_core, by
    rw [mem_preimage, hsymm]
    exact h0T⟩
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (hlim.eventually (hNo.mem_nhds htopN))
  set w : ℝ → EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin m) :=
    fun t => leftBack (S.box.chart.symm (flow S.gradient t y)) with hw
  have hwd : ∀ t, t₀ ≤ t → HasDerivAt w
      (Rearrange.speed (S.morse (flow S.gradient t y)) • (-(w t).1, (w t).2)) t := by
    intro t ht
    exact S.hasDerivAt_coordinates leftMap leftBack contDiff_leftBack
      (fun z hz => (contDiffAt_leftMap (lt_of_le_of_lt (core_leftMap hz).1
        (by norm_num))).differentiableAt (by simp))
      (fun z hz => leftBack_leftMap ((core_leftMap hz).1.trans (by norm_num)))
      (fun z hz => (core_leftMap hz).2) (fun z hz => fderiv_leftMap_field hz)
      (T := leftTarget p m) (fun u hu => leftMap_leftBack hu.1.le hu.2.1.le) (fun u hu => hu.2.2)
      y t (ht₀ t ht).1 (ht₀ t ht).2
  have hwlim : Tendsto w atTop (𝓝 0) := by
    have h₁ : ContinuousAt (fun z => leftBack (S.box.chart.symm z)) S.top :=
      contDiff_leftBack.continuous.continuousAt.comp
        (S.box.chart.contMDiffOn_invFun.continuousOn.continuousAt
          (S.box.chart.open_target.mem_nhds htopN.1))
    have h₂ : leftBack (S.box.chart.symm S.top) = (0 : EuclideanSpace ℝ (Fin (p + 1)) ×
        EuclideanSpace ℝ (Fin m)) := by
      rw [hsymm, ← leftMap_zero,
        leftBack_leftMap (p := 0) (by norm_num)]
    have h₄ := h₁.tendsto.comp hlim
    rwa [h₂] at h₄
  have hsq : ∀ t, t₀ ≤ t → HasDerivAt (fun s => ‖(w s).2‖ ^ 2)
      (2 * Rearrange.speed (S.morse (flow S.gradient t y)) * ‖(w t).2‖ ^ 2) t := by
    intro t ht
    have h₂ : HasDerivAt (fun s => (w s).2)
        (Rearrange.speed (S.morse (flow S.gradient t y)) • (w t).2) t :=
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (p + 1)))
        (EuclideanSpace ℝ (Fin m))).hasFDerivAt.comp_hasDerivAt t (hwd t ht)
    have h := h₂.norm_sq
    refine h.congr_deriv ?_
    change 2 * inner ℝ (w t).2 (Rearrange.speed (S.morse (flow S.gradient t y)) • (w t).2) = _
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hz2 : (w t₀).2 = 0 := by
    have hmono : MonotoneOn (fun s => ‖(w s).2‖ ^ 2) (Ici t₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici _)
        (fun t ht => (hsq t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hsq t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        fun t ht => ?_
      rw [(hsq t (interior_subset ht)).deriv]
      have h₁ := (Rearrange.speed_pos (value_flow_mem_Ioo S.gradient hyI t)).le
      positivity
    have hl : Tendsto (fun s => ‖(w s).2‖ ^ 2) atTop (𝓝 0) := by
      have h := (hwlim.snd_nhds.norm.pow 2)
      simpa using h
    have h₁ : ‖(w t₀).2‖ ^ 2 ≤ 0 :=
      ge_of_tendsto hl ((eventually_ge_atTop t₀).mono fun t ht =>
        hmono self_mem_Ici ht ht)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₁ (sq_nonneg _)))
  have hN₀ := ht₀ t₀ le_rfl
  have hwb : w t₀ ∈ HandleSlide.box (p + 1) m := hN₀.2.2.2
  have hback : leftMap (w t₀) = S.box.chart.symm (flow S.gradient t₀ y) :=
    leftMap_leftBack hN₀.2.1.le hN₀.2.2.1.le
  have hflow₀ : flow S.gradient t₀ y = S.box.chart (leftMap (w t₀)) := by
    rw [hback, S.apply_symm hN₀.1]
  have hz1 : (w t₀).1 ≠ 0 := by
    intro h0
    have h₁ : w t₀ = 0 := Prod.ext h0 hz2
    rw [h₁, leftMap_zero] at hflow₀
    have h₂ : y = S.top := by
      have h₄ := flow_neg_flow S.gradient t₀ y
      rw [hflow₀] at h₄
      exact h₄.symm.trans (flow_criticalPoint S.gradient S.top_mem_criticalPoints _)
    rw [h₂] at hy
    change S.newValue S.top = a at hy
    rw [S.newValue_top] at hy
    linarith
  obtain ⟨u, hu, s, hs, γ, hγ0, hγs, hγ⟩ := exists_curve_to_left (b := m) hz1
    (mem_box_iff.1 hwb).1
  have hcurve := S.isMIntegralCurveOn_model hγ
  have hval : ∀ t ∈ Icc 0 s, S.morse ((S.box.chart ∘ γ) t) ∈ Ioo (0 : ℝ) 1 := by
    intro t ht
    obtain ⟨⟨hx, hsq'⟩, -⟩ := hγ t ht
    exact (S.value_mem_Ioo (S.map_mem (S.mem_source_of_core hx hsq'))).1
  obtain ⟨τ, hτ⟩ := S.exists_flow_of_curve hs hcurve hval
  have hws : leftMap ((w t₀).1, (0 : EuclideanSpace ℝ (Fin m))) = leftMap (w t₀) :=
    congrArg leftMap (Prod.ext rfl hz2.symm)
  rw [comp_apply, comp_apply, hγ0, hγs, hws, ← hflow₀] at hτ
  set z := S.box.chart (leftMap (u, 0)) with hz
  have hzv : S.morse z = a := (S.value_leftSphere hu).1
  have hyz : y = flow S.gradient (-t₀ + τ) z := by
    rw [← flow_flow, ← hτ, flow_neg_flow]
  have hzc : z ∉ S.morse.criticalPoints := fun h => S.regular_morse H z h hzv
  have h0 : -t₀ + τ = 0 := by
    refine (strictMono_value_flow S.gradient (show S.morse z ∈ Ioo (0 : ℝ) 1 by
      rw [hzv]
      exact H.level) hzc).injective ?_
    rw [← hyz, flow_zero, hy, hzv]
  refine ⟨u, hu, ?_⟩
  rw [h0, flow_zero] at hyz
  exact hyz

theorem Setup.exists_eq_rightSphere (H : S.Avoids) {y : c.total} (hy : S.morse y = a)
    (hmem : y ∈ S.gradient.rightHandSet S.bottom) :
    ∃ u : EuclideanSpace ℝ (Fin (m + 1)), ‖u‖ = 1 ∧ y = S.box.chart (rightMap (0, u)) := by
  have h₃ := pi_gt_three
  have hε := S.box.scale_pos
  have hyI : S.morse y ∈ Ioo (0 : ℝ) 1 := by
    rw [hy]
    exact H.level
  have hlim := (mem_rightHandSet_iff S.gradient hyI S.bottom_mem_criticalPoints).1 hmem
  set N : Set c.total := S.box.chart.target ∩ S.box.chart.symm ⁻¹' rightTarget p m with hN
  have hNo : IsOpen N :=
    S.box.chart.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage S.box.chart.open_target
      isOpen_rightTarget
  have h0T : (pointRight : Model p m) ∈ rightTarget p m := by
    rw [← rightMap_zero]
    exact rightMap_mem_rightTarget (zero_mem_box _ _)
  have hsymm : S.box.chart.symm S.bottom = pointRight := S.symm_apply S.pointRight_mem_source
  have hbN : S.bottom ∈ N := ⟨S.core_subset_target S.bottom_mem_core, by
    rw [mem_preimage, hsymm]
    exact h0T⟩
  obtain ⟨t₀, ht₀⟩ := eventually_atBot.1 (hlim.eventually (hNo.mem_nhds hbN))
  set w : ℝ → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin (m + 1)) :=
    fun t => rightBack (S.box.chart.symm (flow S.gradient t y)) with hw
  have hwd : ∀ t, t ≤ t₀ → HasDerivAt w
      (Rearrange.speed (S.morse (flow S.gradient t y)) • (-(w t).1, (w t).2)) t := by
    intro t ht
    exact S.hasDerivAt_coordinates rightMap rightBack contDiff_rightBack
      (fun z hz => (contDiffAt_rightMap (lt_of_le_of_lt (core_rightMap hz).1
        (by norm_num))).differentiableAt (by simp))
      (fun z hz => rightBack_rightMap ((core_rightMap hz).1.trans (by norm_num)))
      (fun z hz => (core_rightMap hz).2) (fun z hz => fderiv_rightMap_field hz)
      (T := rightTarget p m) (fun u hu => rightMap_rightBack hu.1.le hu.2.1.le)
      (fun u hu => hu.2.2) y t (ht₀ t ht).1 (ht₀ t ht).2
  have hwlim : Tendsto w atBot (𝓝 0) := by
    have h₁ : ContinuousAt (fun z => rightBack (S.box.chart.symm z)) S.bottom :=
      contDiff_rightBack.continuous.continuousAt.comp
        (S.box.chart.contMDiffOn_invFun.continuousOn.continuousAt
          (S.box.chart.open_target.mem_nhds hbN.1))
    have h₂ : rightBack (S.box.chart.symm S.bottom) = (0 : EuclideanSpace ℝ (Fin p) ×
        EuclideanSpace ℝ (Fin (m + 1))) := by
      rw [hsymm, ← rightMap_zero,
        rightBack_rightMap (p := 0) (by norm_num)]
    have h₄ := h₁.tendsto.comp hlim
    rwa [h₂] at h₄
  have hsq : ∀ t, t ≤ t₀ → HasDerivAt (fun s => ‖(w s).1‖ ^ 2)
      (-(2 * Rearrange.speed (S.morse (flow S.gradient t y)) * ‖(w t).1‖ ^ 2)) t := by
    intro t ht
    have h₂ : HasDerivAt (fun s => (w s).1)
        (Rearrange.speed (S.morse (flow S.gradient t y)) • -(w t).1) t :=
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin p))
        (EuclideanSpace ℝ (Fin (m + 1)))).hasFDerivAt.comp_hasDerivAt t (hwd t ht)
    have h := h₂.norm_sq
    refine h.congr_deriv ?_
    change 2 * inner ℝ (w t).1 (Rearrange.speed (S.morse (flow S.gradient t y)) • -(w t).1) = _
    rw [real_inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq]
    ring
  have hz1 : (w t₀).1 = 0 := by
    have hanti : AntitoneOn (fun s => ‖(w s).1‖ ^ 2) (Iic t₀) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic _)
        (fun t ht => (hsq t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hsq t (interior_subset (s := Iic t₀) ht)).differentiableAt.differentiableWithinAt)
        fun t ht => ?_
      rw [(hsq t (interior_subset (s := Iic t₀) ht)).deriv, neg_nonpos]
      have h₁ := (Rearrange.speed_pos (value_flow_mem_Ioo S.gradient hyI t)).le
      positivity
    have hl : Tendsto (fun s => ‖(w s).1‖ ^ 2) atBot (𝓝 0) := by
      have h := (hwlim.fst_nhds.norm.pow 2)
      simpa using h
    have h₁ : ‖(w t₀).1‖ ^ 2 ≤ 0 :=
      ge_of_tendsto hl ((eventually_le_atBot t₀).mono fun t ht =>
        hanti ht self_mem_Iic ht)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₁ (sq_nonneg _)))
  have hN₀ := ht₀ t₀ le_rfl
  have hwb : w t₀ ∈ HandleSlide.box p (m + 1) := hN₀.2.2.2
  have hback : rightMap (w t₀) = S.box.chart.symm (flow S.gradient t₀ y) :=
    rightMap_rightBack hN₀.2.1.le hN₀.2.2.1.le
  have hflow₀ : flow S.gradient t₀ y = S.box.chart (rightMap (w t₀)) := by
    rw [hback, S.apply_symm hN₀.1]
  have hz2 : (w t₀).2 ≠ 0 := by
    intro h0
    have h₁ : w t₀ = 0 := Prod.ext hz1 h0
    rw [h₁, rightMap_zero] at hflow₀
    have h₂ : y = S.bottom := by
      have h₄ := flow_neg_flow S.gradient t₀ y
      rw [hflow₀] at h₄
      exact h₄.symm.trans (flow_criticalPoint S.gradient S.bottom_mem_criticalPoints _)
    rw [h₂] at hy
    change S.newValue S.bottom = a at hy
    rw [S.newValue_bottom] at hy
    linarith
  obtain ⟨u, hu, s, hs, γ, hγ0, hγs, hγ⟩ := exists_curve_to_right (a := p) hz2
    (mem_box_iff.1 hwb).2
  set δ : ℝ → Model p m := fun t => γ (t + -s) with hδ
  have hδd : ∀ t ∈ Icc 0 s, (|(δ t).1| ≤ 7 / 2 ∧ sqr (δ t) ≤ 4) ∧
      HasDerivAt δ (HandleSlide.field (δ t)) t := by
    intro t ht
    have h := hγ (t + -s) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨h.1, h.2.comp_add_const t (-s)⟩
  have hcurve := S.isMIntegralCurveOn_model hδd
  have hval : ∀ t ∈ Icc 0 s, S.morse ((S.box.chart ∘ δ) t) ∈ Ioo (0 : ℝ) 1 := by
    intro t ht
    obtain ⟨⟨hx, hsq'⟩, -⟩ := hδd t ht
    exact (S.value_mem_Ioo (S.map_mem (S.mem_source_of_core hx hsq'))).1
  obtain ⟨τ, hτ⟩ := S.exists_flow_of_curve hs hcurve hval
  have hws : rightMap ((0 : EuclideanSpace ℝ (Fin p)), (w t₀).2) = rightMap (w t₀) :=
    congrArg rightMap (Prod.ext hz1.symm rfl)
  have hδs : δ s = rightMap (0, u) := by
    rw [hδ]
    change γ (s + -s) = _
    rw [add_neg_cancel, hγ0]
  have hδ0 : δ 0 = rightMap (0, (w t₀).2) := by
    rw [hδ]
    change γ (0 + -s) = _
    rw [zero_add, hγs]
  rw [comp_apply, comp_apply, hδs, hδ0, hws, ← hflow₀, flow_flow] at hτ
  set z := S.box.chart (rightMap (0, u)) with hz
  have hzv : S.morse z = a := (S.value_rightSphere hu).1
  have hyc : y ∉ S.morse.criticalPoints := fun h => S.regular_morse H y h hy
  have h0 : τ + t₀ = 0 := by
    refine (strictMono_value_flow S.gradient hyI hyc).injective ?_
    rw [← hτ, flow_zero, hy, hzv]
  refine ⟨u, hu, ?_⟩
  rw [h0, flow_zero] at hτ
  exact hτ.symm

end Novikov.SmoothCobordism.HandleSlide
