module

public import Novikov.WallSurgery.Tori.CornerCobordismMain

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric Complex
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.SmoothCobordism (closedModel cobordismModel CompactManifold
  BoundaryParametrization RelativeCobordism IsCorner IsSmoothOpenEmbedding)

theorem exists_smooth_local_inverse {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {s₀ : ℝ}
    (hd : deriv φ s₀ ≠ 0) : ∃ g : ℝ → ℝ, g (φ s₀) = s₀ ∧
      (∀ᶠ s in 𝓝 s₀, g (φ s) = s) ∧ ∀ᶠ t in 𝓝 (φ s₀), ContDiffAt ℝ ∞ g t ∧ φ (g t) = t := by
  have h : ∀ s, HasDerivAt φ (deriv φ s) s := fun s => (hφ.differentiable (by simp) s).hasDerivAt
  have f := (h s₀).hasFDerivAt_equiv hd
  have c : ContDiffAt ℝ ∞ φ s₀ := hφ.contDiffAt
  have n : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set e := c.toOpenPartialHomeomorph φ f n with he
  have coe : ⇑e = φ := c.toOpenPartialHomeomorph_coe f n
  have m : s₀ ∈ e.source := c.mem_toOpenPartialHomeomorph_source f n
  have mt : φ s₀ ∈ e.target := by
    rw [← coe]
    exact e.map_source m
  have inv : e.symm (φ s₀) = s₀ := by
    rw [← coe]
    exact e.left_inv m
  refine ⟨e.symm, inv, ?_, ?_⟩
  · have l := e.eventually_left_inverse m
    rwa [coe] at l
  have dc : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have nz : ∀ᶠ t in 𝓝 (φ s₀), deriv φ (e.symm t) ≠ 0 := by
    have c₁ := (e.continuousAt_symm mt).tendsto
    rw [inv] at c₁
    exact (dc.continuousAt.tendsto.comp c₁).eventually_ne hd
  filter_upwards [e.open_target.mem_nhds mt, nz] with t ht hn
  refine ⟨?_, ?_⟩
  · refine e.contDiffAt_symm_deriv hn ht ?_ ?_
    · rw [coe]
      exact h _
    · rw [coe]
      exact hφ.contDiffAt
  · have r := e.right_inv ht
    rwa [coe] at r

theorem isLocalDiffeomorphAt_halfProfile {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (nn : ∀ h : EuclideanHalfSpace 1, 0 ≤ φ (halfValue h)) {h₀ : EuclideanHalfSpace 1}
    (pos : 0 < halfValue h₀) (hd : deriv φ (halfValue h₀) ≠ 0) :
    IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞
      (fun h => HomotopySphere.halfLine (φ (halfValue h)) (nn h)) h₀ := by
  obtain ⟨g, gx, gl, gr⟩ := exists_smooth_local_inverse hφ hd
  set k : EuclideanHalfSpace 1 → EuclideanHalfSpace 1 := fun z =>
    HomotopySphere.halfLine (max (g (halfValue z)) 0) (le_max_right _ _) with hk
  set f : EuclideanHalfSpace 1 → EuclideanHalfSpace 1 := fun h =>
    HomotopySphere.halfLine (φ (halfValue h)) (nn h) with hf
  have fs : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ f := fun h =>
    contMDiffAt_halfLine_comp nn
      (hφ.contMDiff.contMDiffAt.comp h contMDiff_halfValue.contMDiffAt)
  have gs : ContDiffAt ℝ ∞ g (φ (halfValue h₀)) := gr.self_of_nhds.1
  have gpos : ∀ᶠ t in 𝓝 (φ (halfValue h₀)), 0 < g t := by
    refine gs.continuousAt.eventually_mem (Ioi_mem_nhds ?_)
    rw [gx]
    exact pos
  have cv : Tendsto halfValue (𝓝 (f h₀)) (𝓝 (φ (halfValue h₀))) :=
    continuous_halfValue.continuousAt
  have near : ∀ᶠ z in 𝓝 (f h₀), 0 < g (halfValue z) ∧ ContDiffAt ℝ ∞ g (halfValue z) ∧
      φ (g (halfValue z)) = halfValue z := by
    filter_upwards [cv.eventually gpos, cv.eventually gr] with z a b
    exact ⟨a, b.1, b.2⟩
  have ks : ∀ᶠ z in 𝓝 (f h₀), ContMDiffAt (𝓡∂ 1) (𝓡∂ 1) ∞ k z := by
    filter_upwards [near.eventually_nhds] with z hz
    have a := hz.self_of_nhds
    refine contMDiffAt_halfLine' ?_
    have s : ContMDiffAt (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (fun u => g (halfValue u)) z :=
      a.2.1.contMDiffAt.comp z contMDiff_halfValue.contMDiffAt
    refine s.congr_of_eventuallyEq (hz.mono fun u hu => ?_)
    change max (g (halfValue u)) 0 = g (halfValue u)
    exact max_eq_left hu.1.le
  refine isLocalDiffeomorphAt_of_germ (g := k) (Eventually.of_forall fun h => fs h) ks ?_ ?_
  · have l : ∀ᶠ h in 𝓝 h₀, g (φ (halfValue h)) = halfValue h :=
      continuous_halfValue.continuousAt.eventually gl
    filter_upwards [l] with h hh
    refine Eq.trans ?_ (halfLine_halfValue h)
    change HomotopySphere.halfLine (max (g (φ (halfValue h))) 0) _ = _
    congr 1
    rw [hh, max_eq_left (halfValue_nonneg h)]
  · filter_upwards [near] with z hz
    refine Eq.trans ?_ (halfLine_halfValue z)
    change HomotopySphere.halfLine (φ (max (g (halfValue z)) 0)) _ = _
    congr 1
    rw [max_eq_left hz.1.le, hz.2.2]

section Shrink

variable {p : ℕ} {B : CompactManifold.{0} (closedModel p)}
  {V : CompactManifold.{0} (manifoldModel (p + 1))}

structure IsShrinkProfile (φ : ℝ → ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ s → 0 ≤ φ s
  lt : ∀ s, 0 ≤ s → s < 1 / 4 → φ s < 1 / 4
  eq_self : ∀ s, 3 / 16 ≤ s → φ s = s

theorem isShrinkProfile_shrinkProfile : IsShrinkProfile shrinkProfile :=
  ⟨fun s hs => le_trans (by norm_num) (le_shrinkProfile hs),
    fun _ hs h => shrinkProfile_lt hs h (by norm_num), fun _ => shrinkProfile_of_ge⟩

def shrinkHalf (φ : ℝ → ℝ) (hφ : IsShrinkProfile φ) (x : B × EuclideanHalfSpace 1) :
    B × EuclideanHalfSpace 1 :=
  (x.1, HomotopySphere.halfLine (φ (halfValue x.2)) (hφ.nonneg _ (halfValue_nonneg _)))

def collarRegion (B : CompactManifold.{0} (closedModel p)) (c : ℝ) :
    Set (B × EuclideanHalfSpace 1) :=
  {x | halfValue x.2 < c}

open Classical in
def shrinkMap (κ : B × EuclideanHalfSpace 1 → V) (φ : ℝ → ℝ) (hφ : IsShrinkProfile φ) (q : V) :
    V :=
  if h : q ∈ κ '' collarRegion B (1 / 4) then κ (shrinkHalf φ hφ h.choose) else q

variable {κ : B × EuclideanHalfSpace 1 → V}
  (κl : ∀ x : B × EuclideanHalfSpace 1, x.2.1 0 < 1 / 2 →
    IsLocalDiffeomorphAt ((closedModel p).prod (𝓡∂ 1)) (manifoldModel (p + 1)) ∞ κ x)
  (κi : InjOn κ {x | x.2.1 0 < 1 / 2})

theorem shrinkMap_off {φ : ℝ → ℝ} {hφ : IsShrinkProfile φ} {q : V}
    (h : q ∉ κ '' collarRegion B (1 / 4)) : shrinkMap κ φ hφ q = q :=
  dite_eq_right h

include κi in
theorem shrinkMap_collar {φ : ℝ → ℝ} (hφ : IsShrinkProfile φ) {x : B × EuclideanHalfSpace 1}
    (hx : halfValue x.2 < 1 / 2) : shrinkMap κ φ hφ (κ x) = κ (shrinkHalf φ hφ x) := by
  have half : ∀ y : B × EuclideanHalfSpace 1, halfValue y.2 < 1 / 4 → halfValue y.2 < 1 / 2 :=
    fun y hy => hy.trans (by norm_num)
  by_cases h : κ x ∈ κ '' collarRegion B (1 / 4)
  · have e : h.choose = x := κi (half _ h.choose_spec.1) hx h.choose_spec.2
    exact (dite_eq_left h).trans (congrArg (fun y => κ (shrinkHalf φ hφ y)) e)
  rw [shrinkMap_off h]
  have big : 1 / 4 ≤ halfValue x.2 := not_lt.1 fun c => h ⟨x, c, rfl⟩
  refine congrArg κ (Prod.ext rfl ?_)
  change x.2 = HomotopySphere.halfLine (φ (halfValue x.2)) _
  refine (halfLine_halfValue x.2).symm.trans ?_
  congr 1
  exact (hφ.eq_self _ (le_trans (by norm_num) big)).symm

include κl in
theorem continuousOn_collarMap : ContinuousOn κ {x | halfValue x.2 < 1 / 2} :=
  fun x hx => (κl x hx).contMDiffAt.continuousAt.continuousWithinAt

include κl in
theorem isClosed_collarCore : IsClosed (κ '' {x | halfValue x.2 ≤ 3 / 16}) := by
  have c : IsCompact {h : EuclideanHalfSpace 1 | halfValue h ≤ 3 / 16} := by
    set d : NNReal := ⟨3 / 16, by norm_num⟩ with hd
    have t : IsCompact (HomotopySphere.halfLineHomeomorph '' (Iic d)) := by
      refine IsCompact.image ?_ HomotopySphere.halfLineHomeomorph.continuous
      rw [← Icc_bot]
      exact isCompact_Icc
    refine t.of_isClosed_subset (isClosed_le continuous_halfValue continuous_const) fun h hh => ?_
    refine ⟨⟨halfValue h, halfValue_nonneg h⟩, ?_, halfLine_halfValue h⟩
    exact hh
  have e : {x : B × EuclideanHalfSpace 1 | halfValue x.2 ≤ 3 / 16} =
      univ ×ˢ {h | halfValue h ≤ 3 / 16} := by
    ext x
    simp
  refine IsCompact.isClosed ?_
  rw [e]
  refine (isCompact_univ.prod c).image_of_continuousOn
    ((continuousOn_collarMap κl).mono fun x hx => ?_)
  change halfValue x.2 < 1 / 2
  exact lt_of_le_of_lt (show halfValue x.2 ≤ 3 / 16 from hx.2) (by norm_num)

include κl κi in
theorem shrinkMap_eventually {φ : ℝ → ℝ} (hφ : IsShrinkProfile φ) {q : V}
    (hq : q ∉ κ '' {x | halfValue x.2 ≤ 3 / 16}) : ∀ᶠ z in 𝓝 q, shrinkMap κ φ hφ z = z := by
  filter_upwards [(isClosed_collarCore κl).isOpen_compl.mem_nhds hq] with z hz
  by_cases h : z ∈ κ '' collarRegion B (1 / 4)
  · obtain ⟨x, hx, rfl⟩ := h
    have big : 3 / 16 < halfValue x.2 := not_le.1 fun c => hz ⟨x, c, rfl⟩
    rw [shrinkMap_collar κi hφ (lt_trans hx (by norm_num))]
    refine congrArg κ (Prod.ext rfl ?_)
    change HomotopySphere.halfLine (φ (halfValue x.2)) _ = x.2
    refine Eq.trans ?_ (halfLine_halfValue x.2)
    congr 1
    exact hφ.eq_self _ big.le
  · exact shrinkMap_off h

include κl in
theorem eventually_collar {x : B × EuclideanHalfSpace 1} (hx : halfValue x.2 < 1 / 2) :
    ∃ inv : V → B × EuclideanHalfSpace 1,
      ContMDiffAt (manifoldModel (p + 1)) ((closedModel p).prod (𝓡∂ 1)) ∞ inv (κ x) ∧
      inv (κ x) = x ∧ (∀ᶠ z in 𝓝 (κ x), κ (inv z) = z ∧ halfValue (inv z).2 < 1 / 2) ∧
      ∀ᶠ z in 𝓝 (κ x),
        ContMDiffAt (manifoldModel (p + 1)) ((closedModel p).prod (𝓡∂ 1)) ∞ inv z := by
  have h := κl x hx
  have e : h.localInverse (κ x) = x := h.localInverse_eventuallyEq_left.self_of_nhds
  have sm : ∀ᶠ z in 𝓝 (κ x),
      ContMDiffAt (manifoldModel (p + 1)) ((closedModel p).prod (𝓡∂ 1)) ∞ h.localInverse z := by
    filter_upwards [h.localInverse.open_source.mem_nhds h.localInverse_mem_source] with z hz
    exact h.localInverse.contMDiffOn_toFun.contMDiffAt (h.localInverse.open_source.mem_nhds hz)
  refine ⟨h.localInverse, h.contMDiffAt_localInverse, e, ?_, sm⟩
  refine h.localInverse_eventuallyEq_right.and ?_
  have c : Tendsto (fun z => halfValue (h.localInverse z).2) (𝓝 (κ x)) (𝓝 (halfValue x.2)) := by
    have t := h.contMDiffAt_localInverse.continuousAt.tendsto
    rw [e] at t
    exact (continuous_halfValue.comp continuous_snd).continuousAt.tendsto.comp t
  exact c.eventually (Iio_mem_nhds hx)

include κl κi in
theorem contMDiff_shrinkMap {φ : ℝ → ℝ} (hφ : IsShrinkProfile φ) (hs : ContDiff ℝ ∞ φ) :
    ContMDiff (manifoldModel (p + 1)) (manifoldModel (p + 1)) ∞ (shrinkMap κ φ hφ) := by
  intro q
  by_cases hq : q ∈ κ '' {x | halfValue x.2 ≤ 3 / 16}
  swap
  · exact contMDiffAt_id.congr_of_eventuallyEq (shrinkMap_eventually κl κi hφ hq)
  obtain ⟨x, hx, rfl⟩ := hq
  have x2 : halfValue x.2 < 1 / 2 := lt_of_le_of_lt hx (by norm_num)
  obtain ⟨inv, is, ix, ev, -⟩ := eventually_collar κl x2
  have m : ContMDiffAt ((closedModel p).prod (𝓡∂ 1)) ((closedModel p).prod (𝓡∂ 1)) ∞
      (shrinkHalf (B := B) φ hφ) x := by
    refine contMDiffAt_fst.prodMk (contMDiffAt_halfLine_comp
      (fun y : B × EuclideanHalfSpace 1 => hφ.nonneg _ (halfValue_nonneg y.2)) ?_)
    exact hs.contMDiff.contMDiffAt.comp x (contMDiff_halfValue.contMDiffAt.comp x contMDiffAt_snd)
  have small : halfValue (shrinkHalf (B := B) φ hφ x).2 < 1 / 2 := by
    change φ (halfValue x.2) < 1 / 2
    exact (hφ.lt _ (halfValue_nonneg _) (lt_of_le_of_lt hx (by norm_num))).trans (by norm_num)
  have outer : ContMDiffAt (manifoldModel (p + 1)) (manifoldModel (p + 1)) ∞
      (fun z => κ (shrinkHalf φ hφ (inv z))) (κ x) := by
    have a := (κl _ small).contMDiffAt.comp x m
    rw [← ix] at a
    have b := a.comp (κ x) is
    exact b
  refine outer.congr_of_eventuallyEq (ev.mono fun z hz => ?_)
  conv_lhs => rw [← hz.1]
  exact shrinkMap_collar κi hφ hz.2

include κl κi in
theorem continuous_shrinkFamily (φ : unitInterval → ℝ → ℝ) (hφ : ∀ τ, IsShrinkProfile (φ τ))
    (hc : Continuous fun q : unitInterval × ℝ => φ q.1 q.2) :
    Continuous fun q : unitInterval × V => shrinkMap κ (φ q.1) (hφ q.1) q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨τ, q⟩ => ?_
  by_cases hq : q ∈ κ '' {x | halfValue x.2 ≤ 3 / 16}
  swap
  · refine continuous_snd.continuousAt.congr ?_
    have o : ∀ᶠ z in 𝓝 q, z ∈ (κ '' {x | halfValue x.2 ≤ 3 / 16})ᶜ :=
      (isClosed_collarCore κl).isOpen_compl.mem_nhds hq
    filter_upwards [continuous_snd.continuousAt.eventually o] with z hz
    exact (shrinkMap_eventually κl κi (hφ z.1) hz).self_of_nhds.symm
  obtain ⟨x, hx, rfl⟩ := hq
  have x2 : halfValue x.2 < 1 / 2 := lt_of_le_of_lt hx (by norm_num)
  obtain ⟨inv, is, ix, ev, -⟩ := eventually_collar κl x2
  have joint : Continuous fun q : unitInterval × (B × EuclideanHalfSpace 1) =>
      shrinkHalf (φ q.1) (hφ q.1) q.2 := by
    refine (continuous_fst.comp continuous_snd).prodMk ?_
    have v : Continuous fun q : unitInterval × (B × EuclideanHalfSpace 1) =>
        φ q.1 (halfValue q.2.2) :=
      hc.comp (continuous_fst.prodMk
        (continuous_halfValue.comp (continuous_snd.comp continuous_snd)))
    exact Continuous.subtype_mk ((PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp
      (continuous_pi fun _ => v)) _
  have small : halfValue (shrinkHalf (B := B) (φ τ) (hφ τ) x).2 < 1 / 2 := by
    change φ τ (halfValue x.2) < 1 / 2
    exact ((hφ τ).lt _ (halfValue_nonneg _) (lt_of_le_of_lt hx (by norm_num))).trans
      (by norm_num)
  have li : ContinuousAt (fun q : unitInterval × V => (q.1, inv q.2)) (τ, κ x) :=
    continuous_fst.continuousAt.prodMk (ContinuousAt.comp_of_eq is.continuousAt
      continuous_snd.continuousAt rfl)
  have main : ContinuousAt (fun q : unitInterval × V =>
      κ (shrinkHalf (φ q.1) (hφ q.1) (inv q.2))) (τ, κ x) := by
    refine ContinuousAt.comp ?_ (joint.continuousAt.comp li)
    change ContinuousAt κ (shrinkHalf (φ τ) (hφ τ) (inv (κ x)))
    rw [ix]
    exact (κl _ small).contMDiffAt.continuousAt
  refine main.congr ?_
  filter_upwards [continuous_snd.continuousAt.eventually ev] with z hz
  conv_rhs => rw [← hz.1]
  exact (shrinkMap_collar κi (hφ z.1) hz.2).symm

include κi in
theorem injective_shrinkMap : Injective (shrinkMap κ shrinkProfile isShrinkProfile_shrinkProfile) := by
  set E := shrinkMap κ shrinkProfile isShrinkProfile_shrinkProfile with hE
  have image : ∀ x ∈ collarRegion B (1 / 4),
      E (κ x) = κ (shrinkHalf shrinkProfile isShrinkProfile_shrinkProfile x) ∧
        halfValue (shrinkHalf (B := B) shrinkProfile isShrinkProfile_shrinkProfile x).2 < 1 / 4 :=
    fun x hx => ⟨shrinkMap_collar κi _ (lt_trans hx (by norm_num)),
      shrinkProfile_lt (halfValue_nonneg _) hx (by norm_num)⟩
  have mixed : ∀ x ∈ collarRegion B (1 / 4), ∀ z ∉ κ '' collarRegion B (1 / 4),
      E (κ x) ≠ E z := fun x hx z hz e => by
    rw [(image x hx).1, hE, shrinkMap_off hz] at e
    exact hz ⟨_, (image x hx).2, e⟩
  intro a b h
  by_cases ha : a ∈ κ '' collarRegion B (1 / 4)
  · obtain ⟨x, hx, rfl⟩ := ha
    by_cases hb : b ∈ κ '' collarRegion B (1 / 4)
    · obtain ⟨z, hz, rfl⟩ := hb
      rw [(image x hx).1, (image z hz).1] at h
      have e := κi (lt_trans (image x hx).2 (by norm_num))
        (lt_trans (image z hz).2 (by norm_num)) h
      have s : shrinkProfile (halfValue x.2) = shrinkProfile (halfValue z.2) :=
        congrArg (fun y : B × EuclideanHalfSpace 1 => halfValue y.2) e
      have s' := strictMonoOn_shrinkProfile.injOn (halfValue_nonneg x.2) (halfValue_nonneg z.2) s
      refine congrArg κ (Prod.ext (congrArg Prod.fst e :) ?_)
      rw [← halfLine_halfValue x.2, ← halfLine_halfValue z.2]
      congr 1
    · exact (mixed x hx b hb h).elim
  · by_cases hb : b ∈ κ '' collarRegion B (1 / 4)
    · obtain ⟨z, hz, rfl⟩ := hb
      exact (mixed z hz a ha h.symm).elim
    · rwa [hE, shrinkMap_off ha, shrinkMap_off hb] at h

include κi in
theorem shrinkMap_notMem (q : V) {x : B × EuclideanHalfSpace 1} (hx : halfValue x.2 < 1 / 32) :
    shrinkMap κ shrinkProfile isShrinkProfile_shrinkProfile q ≠ κ x := by
  intro e
  have x2 : halfValue x.2 < 1 / 2 := hx.trans (by norm_num)
  by_cases hq : q ∈ κ '' collarRegion B (1 / 4)
  · obtain ⟨z, hz, rfl⟩ := hq
    rw [shrinkMap_collar κi _ (lt_trans hz (by norm_num))] at e
    have small : halfValue (shrinkHalf (B := B) shrinkProfile isShrinkProfile_shrinkProfile z).2 <
        1 / 4 := shrinkProfile_lt (halfValue_nonneg _) hz (by norm_num)
    have h := κi (lt_trans small (by norm_num)) x2 e
    have s : shrinkProfile (halfValue z.2) = halfValue x.2 :=
      congrArg (fun y : B × EuclideanHalfSpace 1 => halfValue y.2) h
    have := le_shrinkProfile (halfValue_nonneg z.2)
    linarith
  · rw [shrinkMap_off hq] at e
    exact hq ⟨x, lt_trans hx (by norm_num), e.symm⟩

include κi in
theorem exists_shrinkMap_eq {q : V} (hq : ∀ x : B × EuclideanHalfSpace 1,
    halfValue x.2 < 1 / 32 → κ x ≠ q) :
    ∃ z, shrinkMap κ shrinkProfile isShrinkProfile_shrinkProfile z = q := by
  by_cases h : q ∈ κ '' collarRegion B (1 / 4)
  swap
  · exact ⟨q, shrinkMap_off h⟩
  obtain ⟨x, hx, rfl⟩ := h
  have low : 1 / 32 ≤ halfValue x.2 := not_lt.1 fun c => hq x c rfl
  have ivt := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 4)
    contDiff_shrinkProfile.continuous.continuousOn
  rw [shrinkProfile_zero, shrinkProfile_of_ge (by norm_num : (3 / 16 : ℝ) ≤ 1 / 4)] at ivt
  obtain ⟨s, hs, es⟩ := ivt ⟨low, le_of_lt hx⟩
  have s4 : s < 1 / 4 := by
    refine hs.2.lt_of_ne fun c => ?_
    rw [c, shrinkProfile_of_ge (by norm_num)] at es
    exact (ne_of_lt hx) es.symm
  set z : B × EuclideanHalfSpace 1 := (x.1, HomotopySphere.halfLine s hs.1) with hz
  refine ⟨κ z, ?_⟩
  rw [shrinkMap_collar κi _ (show halfValue z.2 < 1 / 2 from s4.trans (by norm_num))]
  refine congrArg κ (Prod.ext rfl ?_)
  change HomotopySphere.halfLine (shrinkProfile s) _ = x.2
  refine Eq.trans ?_ (halfLine_halfValue x.2)
  congr 1

include κl κi in
theorem homotopic_shrinkMap :
    (ContinuousMap.id V).Homotopic ⟨shrinkMap κ shrinkProfile isShrinkProfile_shrinkProfile,
      (contMDiff_shrinkMap κl κi _ contDiff_shrinkProfile).continuous⟩ := by
  set φ : unitInterval → ℝ → ℝ := fun τ s => (1 - (τ : ℝ)) * s + (τ : ℝ) * shrinkProfile s with hφ
  have prof : ∀ τ, IsShrinkProfile (φ τ) := fun τ => by
    have h := isShrinkProfile_shrinkProfile
    refine ⟨fun s hs => ?_, fun s hs hs' => ?_, fun s hs => ?_⟩
    · exact add_nonneg (mul_nonneg (sub_nonneg.2 τ.2.2) hs) (mul_nonneg τ.2.1 (h.nonneg s hs))
    · exact (convex_Iio (1 / 4 : ℝ)) hs' (h.lt s hs hs') (sub_nonneg.2 τ.2.2) τ.2.1
        (sub_add_cancel 1 (τ : ℝ))
    · change (1 - (τ : ℝ)) * s + (τ : ℝ) * shrinkProfile s = s
      rw [h.eq_self s hs]
      ring
  have c : Continuous fun q : unitInterval × ℝ => φ q.1 q.2 :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_snd).add
      ((continuous_subtype_val.comp continuous_fst).mul
        (contDiff_shrinkProfile.continuous.comp continuous_snd))
  have value : ∀ (ψ ψ' : ℝ → ℝ) (h : IsShrinkProfile ψ) (h' : IsShrinkProfile ψ'), ψ = ψ' →
      ∀ q, shrinkMap κ ψ h q = shrinkMap κ ψ' h' q := by
    rintro ψ _ h h' rfl q
    rfl
  refine ⟨{ toFun := fun q => shrinkMap κ (φ q.1) (prof q.1) q.2
            continuous_toFun := continuous_shrinkFamily κl κi φ prof c
            map_zero_left := fun q => ?_
            map_one_left := fun q => ?_ }⟩
  · change shrinkMap κ (φ 0) (prof 0) q = q
    have e : φ 0 = id := funext fun s => by
      change (1 - (0 : ℝ)) * s + (0 : ℝ) * shrinkProfile s = s
      ring
    by_cases h : q ∈ κ '' collarRegion B (1 / 4)
    · obtain ⟨x, hx, rfl⟩ := h
      rw [shrinkMap_collar κi _ (lt_trans hx (by norm_num))]
      refine congrArg κ (Prod.ext rfl ?_)
      change HomotopySphere.halfLine (φ 0 (halfValue x.2)) _ = x.2
      refine Eq.trans ?_ (halfLine_halfValue x.2)
      congr 1
      exact congrFun e _
    · exact shrinkMap_off h
  · change shrinkMap κ (φ 1) (prof 1) q = shrinkMap κ shrinkProfile _ q
    refine value _ _ _ _ (funext fun s => ?_) q
    change (1 - (1 : ℝ)) * s + (1 : ℝ) * shrinkProfile s = shrinkProfile s
    ring

include κl κi in
theorem isLocalDiffeomorphAt_shrinkMap {q : V}
    (hq : ∀ x : B × EuclideanHalfSpace 1, halfValue x.2 = 0 → κ x ≠ q) :
    IsLocalDiffeomorphAt (manifoldModel (p + 1)) (manifoldModel (p + 1)) ∞
      (shrinkMap κ shrinkProfile isShrinkProfile_shrinkProfile) q := by
  set E := shrinkMap κ shrinkProfile isShrinkProfile_shrinkProfile with hE
  by_cases h : q ∈ κ '' {x | halfValue x.2 ≤ 3 / 16}
  swap
  · have ev := shrinkMap_eventually κl κi isShrinkProfile_shrinkProfile h
    refine isLocalDiffeomorphAt_of_germ (g := id)
      (Eventually.of_forall fun z => contMDiff_shrinkMap κl κi _ contDiff_shrinkProfile z)
      (Eventually.of_forall fun z => contMDiffAt_id) ev ?_
    have e : E q = q := ev.self_of_nhds
    rw [e]
    exact ev
  obtain ⟨x, hx, rfl⟩ := h
  have x2 : halfValue x.2 < 1 / 2 := lt_of_le_of_lt hx (by norm_num)
  have pos : 0 < halfValue x.2 :=
    (halfValue_nonneg x.2).lt_of_ne fun c => hq x c.symm rfl
  set y := shrinkHalf (B := B) shrinkProfile isShrinkProfile_shrinkProfile x with hy
  have y2 : halfValue y.2 < 1 / 2 :=
    (shrinkProfile_lt (halfValue_nonneg _) (lt_of_le_of_lt hx (by norm_num : (3 / 16 : ℝ) < 1 / 4))
      (by norm_num)).trans (by norm_num)
  have m : IsLocalDiffeomorphAt ((closedModel p).prod (𝓡∂ 1)) ((closedModel p).prod (𝓡∂ 1)) ∞
      (Prod.map (id : B → B) fun h => HomotopySphere.halfLine (shrinkProfile (halfValue h))
        (isShrinkProfile_shrinkProfile.nonneg _ (halfValue_nonneg h))) x :=
    Normal.isLocalDiffeomorphAt_prodMap
      ((Diffeomorph.refl (closedModel p) B ∞).isLocalDiffeomorph x.1)
      (isLocalDiffeomorphAt_halfProfile contDiff_shrinkProfile _ pos
        (deriv_shrinkProfile_pos pos).ne')
  obtain ⟨inv, is, ix, ev, -⟩ := eventually_collar κl x2
  obtain ⟨inv', is', ix', ev', sm'⟩ := eventually_collar κl y2
  have Ex : E (κ x) = κ y := shrinkMap_collar κi _ x2
  have inner := m.contMDiffAt_localInverse
  have ml := m.localInverse_eventuallyEq_left
  have mr := m.localInverse_eventuallyEq_right
  set minv := m.localInverse with hm
  have mx : minv y = x := ml.self_of_nhds
  set k : V → V := fun z => κ (minv (inv' z)) with hk
  have ky : ∀ᶠ z in 𝓝 (κ y), ContMDiffAt (manifoldModel (p + 1)) (manifoldModel (p + 1)) ∞ k z := by
    have cinv : Tendsto inv' (𝓝 (κ y)) (𝓝 y) := by
      have t := is'.continuousAt.tendsto
      rwa [ix'] at t
    have ys : y ∈ minv.source := m.localInverse_mem_source
    have ms : ∀ᶠ w in 𝓝 y, w ∈ minv.source := minv.open_source.mem_nhds ys
    have cm : Tendsto (fun z => minv (inv' z)) (𝓝 (κ y)) (𝓝 x) := by
      have t := inner.continuousAt.tendsto
      change Tendsto minv (𝓝 y) (𝓝 (minv y)) at t
      rw [mx] at t
      exact t.comp cinv
    have c2 : ∀ᶠ z in 𝓝 (κ y), halfValue (minv (inv' z)).2 < 1 / 2 :=
      cm.eventually ((continuous_halfValue.comp continuous_snd).continuousAt.eventually
        (Iio_mem_nhds x2))
    filter_upwards [sm', cinv.eventually ms, c2] with z a b c
    have mi : ContMDiffAt ((closedModel p).prod (𝓡∂ 1)) ((closedModel p).prod (𝓡∂ 1)) ∞ minv
        (inv' z) := minv.contMDiffOn_toFun.contMDiffAt (minv.open_source.mem_nhds b)
    exact ((κl _ c).contMDiffAt.comp (inv' z) mi).comp z a
  have small : ∀ᶠ z in 𝓝 (κ x), halfValue (inv z).2 < 1 / 2 := ev.mono fun z hz => hz.2
  refine isLocalDiffeomorphAt_of_germ (g := k)
    (Eventually.of_forall fun z => contMDiff_shrinkMap κl κi _ contDiff_shrinkProfile z)
    (Ex.symm ▸ ky) ?_ ?_
  · have cinv : Tendsto inv (𝓝 (κ x)) (𝓝 x) := by
      have t := is.continuousAt.tendsto
      rwa [ix] at t
    have cy : Tendsto (fun z => Prod.map (id : B → B) (fun h =>
        HomotopySphere.halfLine (shrinkProfile (halfValue h))
          (isShrinkProfile_shrinkProfile.nonneg _ (halfValue_nonneg h))) (inv z))
        (𝓝 (κ x)) (𝓝 y) := m.contMDiffAt.continuousAt.tendsto.comp cinv
    have back : ∀ᶠ w in 𝓝 y, κ (inv' (κ w)) = κ w ∧ inv' (κ w) = w := by
      have t : ContinuousAt κ y := (κl y y2).contMDiffAt.continuousAt
      have c : ∀ᶠ w in 𝓝 y, halfValue w.2 < 1 / 2 :=
        (continuous_halfValue.comp continuous_snd).continuousAt.eventually (Iio_mem_nhds y2)
      filter_upwards [t.eventually ev', c] with w a b
      exact ⟨a.1, κi a.2 b a.1⟩
    filter_upwards [ev, cinv.eventually ml, cy.eventually back] with z a b c
    have Ez : E z = κ (shrinkHalf shrinkProfile isShrinkProfile_shrinkProfile (inv z)) := by
      conv_lhs => rw [← a.1]
      exact shrinkMap_collar κi _ a.2
    change κ (minv (inv' (E z))) = z
    rw [Ez]
    have c' : inv' (κ (shrinkHalf shrinkProfile isShrinkProfile_shrinkProfile (inv z))) =
        shrinkHalf shrinkProfile isShrinkProfile_shrinkProfile (inv z) := c.2
    have b' : minv (shrinkHalf shrinkProfile isShrinkProfile_shrinkProfile (inv z)) = inv z := b
    rw [c', b', a.1]
  · rw [Ex]
    have cinv : Tendsto inv' (𝓝 (κ y)) (𝓝 y) := by
      have t := is'.continuousAt.tendsto
      rwa [ix'] at t
    have cm : Tendsto (fun z => minv (inv' z)) (𝓝 (κ y)) (𝓝 x) := by
      have t := inner.continuousAt.tendsto
      change Tendsto minv (𝓝 y) (𝓝 (minv y)) at t
      rw [mx] at t
      exact t.comp cinv
    have c2 : ∀ᶠ z in 𝓝 (κ y), halfValue (minv (inv' z)).2 < 1 / 2 :=
      cm.eventually ((continuous_halfValue.comp continuous_snd).continuousAt.eventually
        (Iio_mem_nhds x2))
    filter_upwards [ev', cinv.eventually mr, c2] with z a b c
    change E (κ (minv (inv' z))) = z
    rw [hE, shrinkMap_collar κi _ c]
    refine Eq.trans ?_ a.1
    exact congrArg κ b

end Shrink

end Novikov.WallSurgery.Tori
