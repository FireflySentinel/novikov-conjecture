module

public import Novikov.WallSurgery.Tori.CornerIntroduction

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric Complex
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.SmoothCobordism (closedModel cobordismModel CompactManifold
  BoundaryParametrization RelativeCobordism IsCorner IsSmoothOpenEmbedding)
open _root_.Novikov.HomotopySphere (exists_collar)
open _root_.Novikov.Cap (standardCorner)

namespace CornerData

variable {p : ℕ} (D : CornerData p)

theorem collar_exists : ∃ c : D.B₁ × EuclideanHalfSpace 1 → D.Q,
    IsSmoothOpenEmbedding ((closedModel (p + 1)).prod (𝓡∂ 1)) (manifoldModel (p + 2)) c ∧
      ∀ x, c (x, HomotopySphere.halfLine 0 le_rfl) = D.β x := by
  rcases isEmpty_or_nonempty D.B₁ with h | h
  · refine ⟨fun x => isEmptyElim x.1, ⟨?_, fun x => isEmptyElim x.1⟩, fun x => isEmptyElim x⟩
    exact Topology.IsOpenEmbedding.of_isEmpty _
  · exact exists_collar D.β.isSmoothEmbedding D.β.range_eq.le

def collar : D.B₁ × EuclideanHalfSpace 1 → D.Q := D.collar_exists.choose

theorem isOpenEmbedding_collar : IsOpenEmbedding D.collar :=
  D.collar_exists.choose_spec.1.isOpenEmbedding

theorem isLocalDiffeomorph_collar : IsLocalDiffeomorph ((closedModel (p + 1)).prod (𝓡∂ 1))
    (manifoldModel (p + 2)) ∞ D.collar := D.collar_exists.choose_spec.1.isLocalDiffeomorph

theorem collar_zero (x : D.B₁) : D.collar (x, HomotopySphere.halfLine 0 le_rfl) = D.β x :=
  D.collar_exists.choose_spec.2 x

theorem collar_of_halfValue {x : D.B₁ × EuclideanHalfSpace 1} (h : halfValue x.2 = 0) :
    D.collar x = D.β x.1 := by
  have e : x.2 = HomotopySphere.halfLine 0 le_rfl := by
    rw [← halfLine_halfValue x.2]
    simp only [h]
  rw [← D.collar_zero, ← e]

theorem collar_mem_boundary (x : D.B₁ × EuclideanHalfSpace 1) :
    D.collar x ∈ (manifoldModel (p + 2)).boundary D.Q ↔ halfValue x.2 = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← D.β.range_eq] at h
    obtain ⟨b, hb⟩ := h
    change D.β b = D.collar x at hb
    rw [← D.collar_zero] at hb
    have e := D.isOpenEmbedding_collar.injective hb
    rw [← (Prod.ext_iff.1 e).2]
    rfl
  · rw [D.collar_of_halfValue h, ← D.β.range_eq]
    exact mem_range_self _

def offset (s : Bool) : ℝ := cond s (1 / 32) (-(1 / 32))

theorem abs_offset (s : Bool) : |offset s| = 1 / 32 := by
  cases s <;> simp [offset]

theorem abs_lt_half_of_near {s : Bool} {σ : ℝ} (h : |σ - offset s| ≤ 1 / 64) : |σ| < 1 / 2 := by
  have := abs_offset s
  have := abs_sub_abs_le_abs_sub σ (offset s)
  linarith

theorem continuousOn_Φ : ContinuousOn D.Φ {x | |x.2| < 1 / 2} :=
  fun x hx => (D.Φ_local x hx).contMDiffAt.continuousAt.continuousWithinAt

theorem isOpen_band : IsOpen {x : D.B × ℝ | |x.2| < 1 / 2} :=
  isOpen_lt continuous_snd.abs continuous_const

theorem isOpenMap_band : IsOpenMap ({x : D.B × ℝ | |x.2| < 1 / 2}.domRestrict D.Φ) := by
  refine isOpenMap_iff_nhds_le.2 fun x => ?_
  obtain ⟨Ψ, hx, he⟩ := Normal.exists_partialDiffeomorph (D.Φ_local x.1 x.2)
  have h : 𝓝 (D.Φ x.1) ≤ Filter.map D.Φ (𝓝 x.1) := by
    have e : D.Φ =ᶠ[𝓝 x.1] Ψ.toOpenPartialHomeomorph :=
      he.eventuallyEq_of_mem (Ψ.open_source.mem_nhds hx)
    rw [Filter.map_congr e, Ψ.toOpenPartialHomeomorph.map_nhds_eq hx, ← e.self_of_nhds]
  have s : Filter.map (Subtype.val : {x : D.B × ℝ | |x.2| < 1 / 2} → D.B × ℝ) (𝓝 x) = 𝓝 x.1 :=
    D.isOpen_band.isOpenEmbedding_subtypeVal.map_nhds_eq x
  calc 𝓝 ({x : D.B × ℝ | |x.2| < 1 / 2}.domRestrict D.Φ x) = 𝓝 (D.Φ x.1) := rfl
    _ ≤ Filter.map D.Φ (𝓝 x.1) := h
    _ = Filter.map ({x : D.B × ℝ | |x.2| < 1 / 2}.domRestrict D.Φ) (𝓝 x) := by
        rw [← s, Filter.map_map]
        rfl

def bandHomeo [Nonempty D.B] : OpenPartialHomeomorph (D.B × ℝ) D.B₁ :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    (D.Φ_inj.toPartialEquiv D.Φ {x | |x.2| < 1 / 2}) D.continuousOn_Φ D.isOpenMap_band
    D.isOpen_band

def collarHomeo [Nonempty D.B₁] : OpenPartialHomeomorph (D.B₁ × EuclideanHalfSpace 1) D.Q :=
  D.isOpenEmbedding_collar.toOpenPartialHomeomorph D.collar

def cornerDomain (b₀ : D.B) : Set (CornerModel p) :=
  {h | Fin.tail h.1.1 ∈ (chartAt (Fin p → ℝ) b₀).target ∧
    h.1.1 0 ^ 2 + halfValue h.2 ^ 2 < 1 / 64}

def cornerBase (b₀ : D.B) (s : Bool) (h : CornerModel p) : D.B × ℝ :=
  ((chartAt (Fin p → ℝ) b₀).symm (Fin.tail h.1.1), offset s + h.1.1 0 ^ 2 - halfValue h.2 ^ 2)

theorem cornerDepth_nonneg (h : CornerModel p) : 0 ≤ 2 * h.1.1 0 * halfValue h.2 :=
  mul_nonneg (mul_nonneg zero_le_two (halfSpace_nonneg h.1)) (halfValue_nonneg h.2)

def cornerMap (b₀ : D.B) (s : Bool) (h : CornerModel p) : D.Q :=
  D.collar (D.Φ (D.cornerBase b₀ s h),
    HomotopySphere.halfLine (2 * h.1.1 0 * halfValue h.2) (cornerDepth_nonneg h))

theorem continuous_cornerFirst : Continuous fun h : CornerModel p => h.1.1 0 :=
  (continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst)

theorem continuous_cornerTail : Continuous fun h : CornerModel p => Fin.tail h.1.1 :=
  (tailCLM p).continuous.comp (continuous_subtype_val.comp continuous_fst)

theorem continuous_cornerSecond : Continuous fun h : CornerModel p => halfValue h.2 :=
  continuous_halfValue.comp continuous_snd

theorem isOpen_cornerDomain (b₀ : D.B) : IsOpen (D.cornerDomain b₀) :=
  ((chartAt (Fin p → ℝ) b₀).open_target.preimage continuous_cornerTail).inter
    (isOpen_lt ((continuous_cornerFirst.pow 2).add (continuous_cornerSecond.pow 2))
      continuous_const)

theorem cornerBase_band {b₀ : D.B} {s : Bool} {h : CornerModel p} (hh : h ∈ D.cornerDomain b₀) :
    |(D.cornerBase b₀ s h).2| < 1 / 2 := by
  refine abs_lt_half_of_near (s := s) ?_
  change |offset s + h.1.1 0 ^ 2 - halfValue h.2 ^ 2 - offset s| ≤ 1 / 64
  have h₁ := hh.2
  have h₂ := sq_nonneg (h.1.1 0)
  have h₃ := sq_nonneg (halfValue h.2)
  rw [abs_le]
  constructor <;> linarith

theorem contMDiffAt_cornerBase {b₀ : D.B} (s : Bool) {h : CornerModel p}
    (hh : h ∈ D.cornerDomain b₀) :
    ContMDiffAt (cobordismModel (p + 1)) ((closedModel p).prod 𝓘(ℝ, ℝ)) ∞
      (D.cornerBase b₀ s) h := by
  have c : ContMDiffOn (closedModel p) (closedModel p) ∞ (chartAt (Fin p → ℝ) b₀).symm
      (chartAt (Fin p → ℝ) b₀).target := contMDiffOn_chart_symm
  refine ContMDiffAt.prodMk ?_ ?_
  · exact (c.contMDiffAt ((chartAt (Fin p → ℝ) b₀).open_target.mem_nhds hh.1)).comp h
      (contMDiffAt_cornerTail h)
  · have d : ContMDiffAt (cobordismModel (p + 1)) 𝓘(ℝ, ℝ) ∞
        (fun u : CornerModel p => halfValue u.2) h := contMDiffAt_cornerDepth h
    exact ((contMDiffAt_const (c := offset s)).add ((contMDiffAt_cornerFirst h).pow 2)).sub
      (d.pow 2)

theorem contMDiffAt_cornerMap {b₀ : D.B} (s : Bool) {h : CornerModel p}
    (hh : h ∈ D.cornerDomain b₀) :
    ContMDiffAt (cobordismModel (p + 1)) (manifoldModel (p + 2)) ∞ (D.cornerMap b₀ s) h := by
  have d : ContMDiffAt (cobordismModel (p + 1)) 𝓘(ℝ, ℝ) ∞
      (fun u : CornerModel p => halfValue u.2) h := contMDiffAt_cornerDepth h
  have a : ContMDiffAt (cobordismModel (p + 1)) (closedModel (p + 1)) ∞
      (fun u => D.Φ (D.cornerBase b₀ s u)) h :=
    (D.Φ_local _ (D.cornerBase_band hh)).contMDiffAt.comp h (D.contMDiffAt_cornerBase s hh)
  have b : ContMDiffAt (cobordismModel (p + 1)) (𝓡∂ 1) ∞ (fun u : CornerModel p =>
      HomotopySphere.halfLine (2 * u.1.1 0 * halfValue u.2) (cornerDepth_nonneg u)) h :=
    contMDiffAt_halfLine_comp cornerDepth_nonneg
      (((contMDiffAt_const (c := (2 : ℝ))).mul (contMDiffAt_cornerFirst h)).mul d)
  exact (D.isLocalDiffeomorph_collar _).contMDiffAt.comp h (a.prodMk b)

def cornerInverseRoot (s : Bool) (z : D.B₁ × EuclideanHalfSpace 1) (w : D.B × ℝ) : ℂ :=
  cornerRoot (w.2 - offset s) (halfValue z.2)

def cornerInverse [Nonempty D.B] [Nonempty D.B₁] (b₀ : D.B) (s : Bool) (q : D.Q) :
    CornerModel p :=
  let z := D.collarHomeo.symm q
  let w := D.bandHomeo.symm z.1
  cornerPt
    (halfPointCons (D.cornerInverseRoot s z w).re
      (cornerRoot_nonneg _ (halfValue_nonneg z.2)).1 (chartAt (Fin p → ℝ) b₀ w.1))
    (HomotopySphere.halfLine (D.cornerInverseRoot s z w).im
      (cornerRoot_nonneg _ (halfValue_nonneg z.2)).2)

def cornerTarget [Nonempty D.B] [Nonempty D.B₁] (b₀ : D.B) (s : Bool) : Set D.Q :=
  D.collarHomeo.target ∩ D.collarHomeo.symm ⁻¹' (Prod.fst ⁻¹' D.bandHomeo.target) ∩
    (fun q => (D.bandHomeo.symm (D.collarHomeo.symm q).1, halfValue (D.collarHomeo.symm q).2)) ⁻¹'
      {u | u.1.1 ∈ (chartAt (Fin p → ℝ) b₀).source ∧
        (u.1.2 - offset s) ^ 2 + u.2 ^ 2 < (1 / 64) ^ 2}

theorem continuousOn_cornerData [Nonempty D.B] [Nonempty D.B₁] :
    ContinuousOn
      (fun q => (D.bandHomeo.symm (D.collarHomeo.symm q).1, halfValue (D.collarHomeo.symm q).2))
      (D.collarHomeo.target ∩ D.collarHomeo.symm ⁻¹' (Prod.fst ⁻¹' D.bandHomeo.target)) := by
  have z : ContinuousOn D.collarHomeo.symm
      (D.collarHomeo.target ∩ D.collarHomeo.symm ⁻¹' (Prod.fst ⁻¹' D.bandHomeo.target)) :=
    D.collarHomeo.continuousOn_symm.mono inter_subset_left
  exact (D.bandHomeo.continuousOn_symm.comp (continuous_fst.comp_continuousOn z)
    fun q hq => hq.2).prodMk ((continuous_halfValue.comp continuous_snd).comp_continuousOn z)

theorem isOpen_cornerTarget [Nonempty D.B] [Nonempty D.B₁] (b₀ : D.B) (s : Bool) :
    IsOpen (D.cornerTarget b₀ s) := by
  have o : IsOpen (D.collarHomeo.target ∩
      D.collarHomeo.symm ⁻¹' (Prod.fst ⁻¹' D.bandHomeo.target)) :=
    D.collarHomeo.isOpen_inter_preimage_symm (D.bandHomeo.open_target.preimage continuous_fst)
  refine D.continuousOn_cornerData.isOpen_inter_preimage o ?_
  have c : Continuous fun u : (D.B × ℝ) × ℝ => (u.1.2 - offset s) ^ 2 + u.2 ^ 2 :=
    (((continuous_snd.comp continuous_fst).sub continuous_const).pow 2).add (continuous_snd.pow 2)
  exact ((chartAt (Fin p → ℝ) b₀).open_source.preimage
    (continuous_fst.comp continuous_fst)).inter (isOpen_lt c continuous_const)

theorem cornerData_cornerMap [Nonempty D.B] [Nonempty D.B₁] {b₀ : D.B} {s : Bool}
    {h : CornerModel p} (hh : h ∈ D.cornerDomain b₀) :
    D.cornerMap b₀ s h ∈ D.collarHomeo.target ∧
      D.collarHomeo.symm (D.cornerMap b₀ s h) = (D.Φ (D.cornerBase b₀ s h),
        HomotopySphere.halfLine (2 * h.1.1 0 * halfValue h.2) (cornerDepth_nonneg h)) ∧
      D.Φ (D.cornerBase b₀ s h) ∈ D.bandHomeo.target ∧
      D.bandHomeo.symm (D.Φ (D.cornerBase b₀ s h)) = D.cornerBase b₀ s h := by
  have m : D.cornerBase b₀ s h ∈ D.bandHomeo.source := D.cornerBase_band hh
  refine ⟨?_, ?_, D.bandHomeo.map_source m, D.bandHomeo.left_inv m⟩
  · exact D.collarHomeo.map_source (mem_univ _)
  · exact D.collarHomeo.left_inv (mem_univ _)

theorem cornerMap_mem_target [Nonempty D.B] [Nonempty D.B₁] {b₀ : D.B} {s : Bool}
    {h : CornerModel p} (hh : h ∈ D.cornerDomain b₀) :
    D.cornerMap b₀ s h ∈ D.cornerTarget b₀ s := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := D.cornerData_cornerMap (s := s) hh
  refine ⟨⟨h₁, ?_⟩, ?_⟩
  · change (D.collarHomeo.symm (D.cornerMap b₀ s h)).1 ∈ D.bandHomeo.target
    rw [h₂]
    exact h₃
  · change (D.bandHomeo.symm (D.collarHomeo.symm (D.cornerMap b₀ s h)).1).1 ∈
        (chartAt (Fin p → ℝ) b₀).source ∧
      ((D.bandHomeo.symm (D.collarHomeo.symm (D.cornerMap b₀ s h)).1).2 - offset s) ^ 2 +
        halfValue (D.collarHomeo.symm (D.cornerMap b₀ s h)).2 ^ 2 < (1 / 64) ^ 2
    rw [h₂]
    dsimp only
    rw [h₄]
    refine ⟨(chartAt (Fin p → ℝ) b₀).map_target hh.1, ?_⟩
    change (offset s + h.1.1 0 ^ 2 - halfValue h.2 ^ 2 - offset s) ^ 2 +
      (2 * h.1.1 0 * halfValue h.2) ^ 2 < (1 / 64) ^ 2
    have e : (offset s + h.1.1 0 ^ 2 - halfValue h.2 ^ 2 - offset s) ^ 2 +
        (2 * h.1.1 0 * halfValue h.2) ^ 2 = (h.1.1 0 ^ 2 + halfValue h.2 ^ 2) ^ 2 := by ring
    rw [e]
    exact pow_lt_pow_left₀ hh.2 (add_nonneg (sq_nonneg _) (sq_nonneg _)) two_ne_zero

theorem cornerInverse_cornerMap [Nonempty D.B] [Nonempty D.B₁] {b₀ : D.B} {s : Bool}
    {h : CornerModel p} (hh : h ∈ D.cornerDomain b₀) :
    D.cornerInverse b₀ s (D.cornerMap b₀ s h) = h := by
  obtain ⟨-, h₂, -, h₄⟩ := D.cornerData_cornerMap (s := s) hh
  have r : D.cornerInverseRoot s (D.collarHomeo.symm (D.cornerMap b₀ s h))
      (D.bandHomeo.symm (D.collarHomeo.symm (D.cornerMap b₀ s h)).1) =
      (h.1.1 0 : ℂ) + halfValue h.2 * I := by
    rw [h₂]
    dsimp only
    rw [h₄]
    refine cornerRoot_of_sq (halfSpace_nonneg h.1) (halfValue_nonneg h.2)
      (cornerDepth_nonneg h) ?_ rfl
    change _ = offset s + h.1.1 0 ^ 2 - halfValue h.2 ^ 2 - offset s
    ring
  have w : D.bandHomeo.symm (D.collarHomeo.symm (D.cornerMap b₀ s h)).1 =
      D.cornerBase b₀ s h := by
    rw [h₂]
    exact h₄
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext (PiLp.ext fun i => ?_))
  · change Fin.cons (D.cornerInverseRoot s _ _).re
      (chartAt (Fin p → ℝ) b₀ (D.bandHomeo.symm _).1) = h.1.1
    rw [r, w]
    have e : ((h.1.1 0 : ℂ) + halfValue h.2 * I).re = h.1.1 0 := by simp
    rw [e]
    change Fin.cons (h.1.1 0) (chartAt (Fin p → ℝ) b₀
      ((chartAt (Fin p → ℝ) b₀).symm (Fin.tail h.1.1))) = h.1.1
    rw [(chartAt (Fin p → ℝ) b₀).right_inv hh.1]
    exact Fin.cons_self_tail h.1.1
  · rw [Subsingleton.elim i 0]
    change (D.cornerInverseRoot s _ _).im = halfValue h.2
    rw [r]
    simp

theorem cornerInverse_mem [Nonempty D.B] [Nonempty D.B₁] {b₀ : D.B} {s : Bool} {q : D.Q}
    (hq : q ∈ D.cornerTarget b₀ s) :
    D.cornerInverse b₀ s q ∈ D.cornerDomain b₀ ∧
      D.cornerMap b₀ s (D.cornerInverse b₀ s q) = q := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hq
  set z := D.collarHomeo.symm q with hz
  set w := D.bandHomeo.symm z.1 with hw
  have wz : D.Φ w = z.1 := D.bandHomeo.right_inv h₂
  have zq : D.collar z = q := D.collarHomeo.right_inv h₁
  set rt := D.cornerInverseRoot s z w with hrt
  obtain ⟨sq₁, sq₂⟩ := cornerRoot_re_sq_sub (w.2 - offset s) (halfValue z.2)
  change rt.re ^ 2 - rt.im ^ 2 = w.2 - offset s at sq₁
  change 2 * rt.re * rt.im = halfValue z.2 at sq₂
  have small : rt.re ^ 2 + rt.im ^ 2 < 1 / 64 := by
    have e : (rt.re ^ 2 + rt.im ^ 2) ^ 2 = (w.2 - offset s) ^ 2 + halfValue z.2 ^ 2 := by
      rw [← sq₁, ← sq₂]
      ring
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [e]
    exact h₄
  have tl : Fin.tail (D.cornerInverse b₀ s q).1.1 = chartAt (Fin p → ℝ) b₀ w.1 := by
    change Fin.tail (Fin.cons (α := fun _ => ℝ) rt.re (chartAt (Fin p → ℝ) b₀ w.1)) = _
    exact Fin.tail_cons (α := fun _ => ℝ) _ _
  refine ⟨⟨?_, small⟩, ?_⟩
  · rw [tl]
    exact (chartAt (Fin p → ℝ) b₀).map_source h₃
  · have base : D.cornerBase b₀ s (D.cornerInverse b₀ s q) = w := by
      refine Prod.ext ?_ ?_
      · change (chartAt (Fin p → ℝ) b₀).symm (Fin.tail (D.cornerInverse b₀ s q).1.1) = w.1
        rw [tl]
        exact (chartAt (Fin p → ℝ) b₀).left_inv h₃
      · change offset s + rt.re ^ 2 - rt.im ^ 2 = w.2
        linarith
    have depth : HomotopySphere.halfLine
        (2 * (D.cornerInverse b₀ s q).1.1 0 * halfValue (D.cornerInverse b₀ s q).2)
        (cornerDepth_nonneg _) = z.2 := by
      rw [← halfLine_halfValue z.2]
      congr 1
    change D.collar (D.Φ (D.cornerBase b₀ s (D.cornerInverse b₀ s q)), _) = q
    rw [base, depth, wz]
    exact zq

def cornerHomeo [Nonempty D.B] [Nonempty D.B₁] (b₀ : D.B) (s : Bool) :
    OpenPartialHomeomorph (CornerModel p) D.Q where
  toFun := D.cornerMap b₀ s
  invFun := D.cornerInverse b₀ s
  source := D.cornerDomain b₀
  target := D.cornerTarget b₀ s
  map_source' _ h := D.cornerMap_mem_target h
  map_target' _ h := (D.cornerInverse_mem h).1
  left_inv' _ h := D.cornerInverse_cornerMap h
  right_inv' _ h := (D.cornerInverse_mem h).2
  open_source := D.isOpen_cornerDomain b₀
  open_target := D.isOpen_cornerTarget b₀ s
  continuousOn_toFun := fun _ h =>
    (D.contMDiffAt_cornerMap s h).continuousAt.continuousWithinAt
  continuousOn_invFun := by
    have d : ContinuousOn
        (fun q => (D.bandHomeo.symm (D.collarHomeo.symm q).1,
          halfValue (D.collarHomeo.symm q).2)) (D.cornerTarget b₀ s) :=
      D.continuousOn_cornerData.mono inter_subset_left
    have root : ContinuousOn (fun q => D.cornerInverseRoot s (D.collarHomeo.symm q)
        (D.bandHomeo.symm (D.collarHomeo.symm q).1)) (D.cornerTarget b₀ s) := by
      have a : ContinuousOn (fun q => ((D.bandHomeo.symm (D.collarHomeo.symm q).1).2 - offset s,
          halfValue (D.collarHomeo.symm q).2)) (D.cornerTarget b₀ s) :=
        ((continuous_snd.comp_continuousOn (continuous_fst.comp_continuousOn d)).sub
          continuousOn_const).prodMk (continuous_snd.comp_continuousOn d)
      exact continuousOn_cornerRoot.comp a fun q _ => halfValue_nonneg _
    have chart : ContinuousOn (fun q => chartAt (Fin p → ℝ) b₀
        (D.bandHomeo.symm (D.collarHomeo.symm q).1).1) (D.cornerTarget b₀ s) :=
      (chartAt (Fin p → ℝ) b₀).continuousOn.comp
        (continuous_fst.comp_continuousOn (continuous_fst.comp_continuousOn d))
        fun q hq => hq.2.1
    refine ContinuousOn.prodMk ?_ ?_
    · refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
      exact ContinuousOn.finCons (continuous_re.comp_continuousOn root) chart
    · refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp_continuousOn ?_
      exact continuousOn_pi.2 fun _ => continuous_im.comp_continuousOn root

theorem contMDiffAt_cornerInverse [Nonempty D.B] [Nonempty D.B₁] {b₀ : D.B} {s : Bool}
    {q : D.Q} (hq : q ∈ D.cornerTarget b₀ s)
    (off : (D.cornerInverse b₀ s q).1.1 0 ≠ 0 ∨ halfValue (D.cornerInverse b₀ s q).2 ≠ 0) :
    ContMDiffAt (manifoldModel (p + 2)) (cobordismModel (p + 1)) ∞ (D.cornerInverse b₀ s) q := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := id hq
  have z : ContMDiffAt (manifoldModel (p + 2)) ((closedModel (p + 1)).prod (𝓡∂ 1)) ∞
      D.collarHomeo.symm q := by
    have h := D.isLocalDiffeomorph_collar (D.collarHomeo.symm q)
    have e : D.collar (D.collarHomeo.symm q) = q := D.collarHomeo.right_inv h₁
    have s := h.contMDiffAt_localInverse
    rw [e] at s
    refine s.congr_of_eventuallyEq ?_
    have ev := h.localInverse_eventuallyEq_right
    rw [e] at ev
    filter_upwards [ev, D.collarHomeo.open_target.mem_nhds h₁] with y hy hy'
    change D.collar (h.localInverse y) = y at hy
    exact D.isOpenEmbedding_collar.injective ((D.collarHomeo.right_inv hy').trans hy.symm)
  have w : ContMDiffAt (closedModel (p + 1)) ((closedModel p).prod 𝓘(ℝ, ℝ)) ∞
      D.bandHomeo.symm (D.collarHomeo.symm q).1 := by
    set x := D.bandHomeo.symm (D.collarHomeo.symm q).1 with hx
    have xs : x ∈ D.bandHomeo.source := D.bandHomeo.map_target h₂
    have h := D.Φ_local x xs
    have e : D.Φ x = (D.collarHomeo.symm q).1 := D.bandHomeo.right_inv h₂
    have s := h.contMDiffAt_localInverse
    rw [e] at s
    refine s.congr_of_eventuallyEq ?_
    have ev := h.localInverse_eventuallyEq_right
    rw [e] at ev
    have back : h.localInverse (D.collarHomeo.symm q).1 = x := by
      have := h.localInverse_eventuallyEq_left.self_of_nhds
      change h.localInverse (D.Φ x) = x at this
      rwa [e] at this
    have near : ∀ᶠ y in 𝓝 (D.collarHomeo.symm q).1, h.localInverse y ∈ D.bandHomeo.source := by
      refine s.continuousAt.eventually_mem (D.isOpen_band.mem_nhds ?_)
      rw [back]
      exact xs
    filter_upwards [ev, near, D.bandHomeo.open_target.mem_nhds h₂] with y hy hn ht
    change D.Φ (h.localInverse y) = y at hy
    exact D.Φ_inj (D.bandHomeo.map_target ht) hn ((D.bandHomeo.right_inv ht).trans hy.symm)
  have wq := w.comp q (contMDiffAt_fst.comp q z)
  have rq : ContMDiffAt (manifoldModel (p + 2)) 𝓘(ℝ, ℝ) ∞
      (fun y => halfValue (D.collarHomeo.symm y).2) q :=
    contMDiff_halfValue.contMDiffAt.comp q (contMDiffAt_snd.comp q z)
  have root : ContMDiffAt (manifoldModel (p + 2)) 𝓘(ℝ, ℂ) ∞
      (fun y => D.cornerInverseRoot s (D.collarHomeo.symm y)
        (D.bandHomeo.symm (D.collarHomeo.symm y).1)) q := by
    have a : ContMDiffAt (manifoldModel (p + 2)) 𝓘(ℝ, ℝ × ℝ) ∞
        (fun y => ((D.bandHomeo.symm (D.collarHomeo.symm y).1).2 - offset s,
          halfValue (D.collarHomeo.symm y).2)) q :=
      ((contMDiffAt_snd.comp q wq).sub contMDiffAt_const).prodMk_space rq
    refine (contDiffAt_cornerRoot ?_).contMDiffAt.comp q a
    change 0 < halfValue (D.collarHomeo.symm q).2 ∨
      (D.bandHomeo.symm (D.collarHomeo.symm q).1).2 - offset s ≠ 0
    by_contra none
    push Not at none
    have r0 : halfValue (D.collarHomeo.symm q).2 = 0 :=
      le_antisymm none.1 (halfValue_nonneg _)
    have zero : D.cornerInverseRoot s (D.collarHomeo.symm q)
        (D.bandHomeo.symm (D.collarHomeo.symm q).1) = 0 := by
      rw [cornerInverseRoot, r0, none.2]
      have h := cornerRoot_of_sq (x := 0) (y := 0) (σ := 0) (r := 0) le_rfl le_rfl le_rfl
        (by ring) (by ring)
      rw [h]
      simp
    rcases off with off | off
    · exact off (congrArg Complex.re zero)
    · exact off (congrArg Complex.im zero)
  have c : ContMDiffAt (closedModel p) 𝓘(ℝ, Fin p → ℝ) ∞ (chartAt (Fin p → ℝ) b₀)
      (D.bandHomeo.symm (D.collarHomeo.symm q).1).1 :=
    contMDiffOn_chart.contMDiffAt ((chartAt (Fin p → ℝ) b₀).open_source.mem_nhds h₃)
  have chart : ContMDiffAt (manifoldModel (p + 2)) 𝓘(ℝ, Fin p → ℝ) ∞
      (fun y => chartAt (Fin p → ℝ) b₀ (D.bandHomeo.symm (D.collarHomeo.symm y).1).1) q := by
    have f := (contMDiffAt_fst (I := closedModel p) (J := 𝓘(ℝ, ℝ))
      (p := D.bandHomeo.symm (D.collarHomeo.symm q).1)).comp q wq
    exact c.comp q f
  have re := Complex.reCLM.contMDiff.contMDiffAt.comp q root
  have im := Complex.imCLM.contMDiff.contMDiffAt.comp q root
  refine contMDiffAt_cornerMk (contMDiffAt_halfPointCons (fun y => ?_) re chart)
    (contMDiffAt_halfLine_comp (fun y => ?_) im)
  · exact (cornerRoot_nonneg _ (halfValue_nonneg _)).1
  · exact (cornerRoot_nonneg _ (halfValue_nonneg _)).2

theorem isLocalDiffeomorphAt_cornerMap {b₀ : D.B} {s : Bool} {h : CornerModel p}
    (hh : h ∈ D.cornerDomain b₀) (off : h.1.1 0 ≠ 0 ∨ halfValue h.2 ≠ 0) :
    IsLocalDiffeomorphAt (cobordismModel (p + 1)) (manifoldModel (p + 2)) ∞
      (D.cornerMap b₀ s) h := by
  have : Nonempty D.B := ⟨b₀⟩
  have : Nonempty D.B₁ := ⟨D.Φ (b₀, 0)⟩
  have inv : D.cornerInverse b₀ s (D.cornerMap b₀ s h) = h := D.cornerInverse_cornerMap hh
  have m : D.cornerMap b₀ s h ∈ D.cornerTarget b₀ s := D.cornerMap_mem_target hh
  refine isLocalDiffeomorphAt_of_germ (g := D.cornerInverse b₀ s) ?_ ?_ ?_ ?_
  · filter_upwards [(D.isOpen_cornerDomain b₀).mem_nhds hh] with y hy
    exact D.contMDiffAt_cornerMap s hy
  · have c : ContinuousAt (D.cornerInverse b₀ s) (D.cornerMap b₀ s h) :=
      (D.cornerHomeo b₀ s).continuousAt_symm m
    have o : IsOpen {u : CornerModel p | u.1.1 0 ≠ 0 ∨ halfValue u.2 ≠ 0} :=
      (isOpen_ne_fun continuous_cornerFirst continuous_const).union
        (isOpen_ne_fun continuous_cornerSecond continuous_const)
    have ev : ∀ᶠ y in 𝓝 (D.cornerMap b₀ s h), (D.cornerInverse b₀ s y).1.1 0 ≠ 0 ∨
        halfValue (D.cornerInverse b₀ s y).2 ≠ 0 :=
      c.eventually_mem (o.mem_nhds (inv.symm ▸ off))
    filter_upwards [(D.isOpen_cornerTarget b₀ s).mem_nhds m, ev] with y hy hy'
    exact D.contMDiffAt_cornerInverse hy hy'
  · filter_upwards [(D.isOpen_cornerDomain b₀).mem_nhds hh] with y hy
    exact D.cornerInverse_cornerMap hy
  · filter_upwards [(D.isOpen_cornerTarget b₀ s).mem_nhds m] with y hy
    exact (D.cornerInverse_mem hy).2

theorem isOpenEmbedding_cornerMap (b₀ : D.B) (s : Bool) :
    IsOpenEmbedding fun h : (⟨D.cornerDomain b₀, D.isOpen_cornerDomain b₀⟩ :
      Opens (CornerModel p)) => D.cornerMap b₀ s h.1 := by
  have : Nonempty D.B := ⟨b₀⟩
  have : Nonempty D.B₁ := ⟨D.Φ (b₀, 0)⟩
  exact (D.cornerHomeo b₀ s).isOpenEmbedding_restrict

def cornerSet : Set D.Q := D.β '' (D.Φ '' (univ ×ˢ {-(1 / 32), 1 / 32}))

theorem isClosed_cornerSet : IsClosed D.cornerSet := by
  have two : IsCompact ({-(1 / 32), 1 / 32} : Set ℝ) := (finite_singleton _).insert _ |>.isCompact
  have c : ContinuousOn D.Φ (univ ×ˢ {-(1 / 32), 1 / 32}) := by
    refine D.continuousOn_Φ.mono fun x hx => ?_
    change |x.2| < 1 / 2
    rcases hx.2 with h | h
    · rw [h, abs_neg, abs_of_pos] <;> norm_num
    · rw [mem_singleton_iff.1 h, abs_of_pos] <;> norm_num
  exact (((isCompact_univ.prod two).image_of_continuousOn c).image
    D.β.isSmoothEmbedding.isEmbedding.continuous).isClosed

theorem offset_mem (s : Bool) : offset s ∈ ({-(1 / 32), 1 / 32} : Set ℝ) := by
  cases s <;> simp [offset]

theorem eq_of_cornerMap_mem_cornerSet {b₀ : D.B} {s : Bool} {h : CornerModel p}
    (hh : h ∈ D.cornerDomain b₀) (hm : D.cornerMap b₀ s h ∈ D.cornerSet) :
    h.1.1 0 = 0 ∧ halfValue h.2 = 0 := by
  obtain ⟨u, ⟨x, hx, rfl⟩, e⟩ := hm
  rw [← D.collar_zero] at e
  have e' := D.isOpenEmbedding_collar.injective e
  have d : 0 = 2 * h.1.1 0 * halfValue h.2 :=
    congrArg (fun z : D.B₁ × EuclideanHalfSpace 1 => halfValue z.2) e'
  have xb : |x.2| < 1 / 2 := by
    rcases hx.2 with g | g
    · rw [g, abs_neg, abs_of_pos] <;> norm_num
    · rw [mem_singleton_iff.1 g, abs_of_pos] <;> norm_num
  have b : x = D.cornerBase b₀ s h :=
    D.Φ_inj xb (D.cornerBase_band hh) (congrArg Prod.fst e')
  have σ : x.2 = offset s + h.1.1 0 ^ 2 - halfValue h.2 ^ 2 := congrArg Prod.snd b
  have small := hh.2
  have sq : h.1.1 0 ^ 2 - halfValue h.2 ^ 2 = 0 := by
    have h₁ := sq_nonneg (h.1.1 0)
    have h₂ := sq_nonneg (halfValue h.2)
    have h₃ : x.2 = -(1 / 32) ∨ x.2 = 1 / 32 := hx.2
    cases s <;> simp only [offset, Bool.cond_true, Bool.cond_false] at σ <;> rcases h₃ with g | g <;> linarith
  have prod : h.1.1 0 * halfValue h.2 = 0 := by linarith
  rcases mul_eq_zero.1 prod with g | g
  · rw [g] at sq ⊢
    exact ⟨rfl, pow_eq_zero_iff two_ne_zero |>.1 (by linarith)⟩
  · rw [g] at sq ⊢
    exact ⟨pow_eq_zero_iff two_ne_zero |>.1 (by linarith), rfl⟩

def regularChart (x : D.Q) : OpenPartialHomeomorph D.Q (CornerModel p) :=
  (chartAt (ManifoldHalfSpace (p + 2)) x).trans (standardCorner p)

theorem mem_regularChart_source (x : D.Q) : x ∈ (D.regularChart x).source :=
  ⟨mem_chart_source _ x, mem_univ _⟩

theorem isLocalDiffeomorphAt_chart (x q : D.Q)
    (hq : q ∈ (chartAt (ManifoldHalfSpace (p + 2)) x).source) :
    IsLocalDiffeomorphAt (manifoldModel (p + 2)) (manifoldModel (p + 2)) ∞
      (chartAt (ManifoldHalfSpace (p + 2)) x) q := by
  set e := chartAt (ManifoldHalfSpace (p + 2)) x with he
  have a : ContMDiffOn (manifoldModel (p + 2)) (manifoldModel (p + 2)) ∞ e e.source :=
    contMDiffOn_chart
  have b : ContMDiffOn (manifoldModel (p + 2)) (manifoldModel (p + 2)) ∞ e.symm e.target :=
    contMDiffOn_chart_symm
  refine isLocalDiffeomorphAt_of_germ (g := e.symm) ?_ ?_ ?_ ?_
  · filter_upwards [e.open_source.mem_nhds hq] with y hy
    exact a.contMDiffAt (e.open_source.mem_nhds hy)
  · filter_upwards [e.open_target.mem_nhds (e.map_source hq)] with y hy
    exact b.contMDiffAt (e.open_target.mem_nhds hy)
  · filter_upwards [e.open_source.mem_nhds hq] with y hy
    exact e.left_inv hy
  · filter_upwards [e.open_target.mem_nhds (e.map_source hq)] with y hy
    exact e.right_inv hy

theorem isLocalDiffeomorphAt_regularChart (x q : D.Q) (hq : q ∈ (D.regularChart x).source) :
    IsLocalDiffeomorphAt (manifoldModel (p + 2)) (cobordismModel (p + 1)) ∞ (D.regularChart x)
      q :=
  IsLocalDiffeomorphAt.comp (K := cobordismModel (p + 1)) (P := CornerModel p)
    (D.isLocalDiffeomorphAt_chart x q hq.1) (isLocalDiffeomorphAt_standardCorner p _)

theorem isLocalDiffeomorphAt_regularChart_symm (x : D.Q) (h : CornerModel p)
    (hh : h ∈ (D.regularChart x).target) :
    IsLocalDiffeomorphAt (cobordismModel (p + 1)) (manifoldModel (p + 2)) ∞
      (D.regularChart x).symm h := by
  set a := D.regularChart x with ha
  have fwd : ∀ q ∈ a.source, IsLocalDiffeomorphAt (manifoldModel (p + 2)) (cobordismModel (p + 1))
      ∞ a q := D.isLocalDiffeomorphAt_regularChart x
  have back : ∀ y ∈ a.target,
      ContMDiffAt (cobordismModel (p + 1)) (manifoldModel (p + 2)) ∞ a.symm y := by
    intro y hy
    have q := a.map_target hy
    have l := fwd _ q
    have e : a (a.symm y) = y := a.right_inv hy
    have s := l.contMDiffAt_localInverse
    rw [e] at s
    refine s.congr_of_eventuallyEq ?_
    have ev := l.localInverse_eventuallyEq_right
    rw [e] at ev
    have inv : l.localInverse y = a.symm y := by
      have := l.localInverse_eventuallyEq_left.self_of_nhds
      change l.localInverse (a (a.symm y)) = a.symm y at this
      rwa [e] at this
    have near : ∀ᶠ z in 𝓝 y, l.localInverse z ∈ a.source := by
      refine s.continuousAt.eventually_mem (a.open_source.mem_nhds ?_)
      rw [inv]
      exact q
    filter_upwards [ev, near, a.open_target.mem_nhds hy] with z hz hn ht
    change a (l.localInverse z) = z at hz
    exact a.injOn (a.map_target ht) hn ((a.right_inv ht).trans hz.symm)
  refine isLocalDiffeomorphAt_of_germ (g := a) ?_ ?_ ?_ ?_
  · filter_upwards [a.open_target.mem_nhds hh] with y hy
    exact back y hy
  · filter_upwards [a.open_source.mem_nhds (a.map_target hh)] with q hq
    exact (fwd q hq).contMDiffAt
  · filter_upwards [a.open_target.mem_nhds hh] with y hy
    exact a.right_inv hy
  · filter_upwards [a.open_source.mem_nhds (a.map_target hh)] with q hq
    exact a.left_inv hq

abbrev Index : Type := {x : D.Q // x ∉ D.cornerSet} ⊕ (D.B × Bool)

def pieceOpens : D.Index → Opens (CornerModel p)
  | .inl x => ⟨(D.regularChart x.1).target ∩ (D.regularChart x.1).symm ⁻¹' D.cornerSetᶜ,
      (D.regularChart x.1).isOpen_inter_preimage_symm D.isClosed_cornerSet.isOpen_compl⟩
  | .inr c => ⟨D.cornerDomain c.1, D.isOpen_cornerDomain c.1⟩

def pieceFun : D.Index → CornerModel p → D.Q
  | .inl x => (D.regularChart x.1).symm
  | .inr c => D.cornerMap c.1 c.2

def pieceMap (i : D.Index) (h : D.pieceOpens i) : D.Q := D.pieceFun i h.1

theorem isOpenEmbedding_pieceMap (i : D.Index) : IsOpenEmbedding (D.pieceMap i) := by
  rcases i with x | c
  · have h := (D.regularChart x.1).symm.isOpenEmbedding_restrict
    have incl : IsOpenEmbedding (Set.inclusion (show (D.pieceOpens (.inl x) : Set _) ⊆
        (D.regularChart x.1).symm.source from inter_subset_left)) :=
      IsOpenEmbedding.inclusion _ (by
        exact (D.pieceOpens (.inl x)).isOpen.preimage continuous_subtype_val)
    exact h.comp incl
  · exact D.isOpenEmbedding_cornerMap c.1 c.2

theorem contMDiffAt_pieceFun (i : D.Index) {h : CornerModel p} (hh : h ∈ D.pieceOpens i) :
    ContMDiffAt (cobordismModel (p + 1)) (manifoldModel (p + 2)) ∞ (D.pieceFun i) h := by
  rcases i with x | c
  · exact (D.isLocalDiffeomorphAt_regularChart_symm x.1 h hh.1).contMDiffAt
  · exact D.contMDiffAt_cornerMap c.2 hh

theorem isLocalDiffeomorphAt_pieceFun (i : D.Index) {h : CornerModel p} (hh : h ∈ D.pieceOpens i)
    (off : D.pieceFun i h ∉ D.cornerSet) :
    IsLocalDiffeomorphAt (cobordismModel (p + 1)) (manifoldModel (p + 2)) ∞ (D.pieceFun i)
      h := by
  rcases i with x | c
  · exact D.isLocalDiffeomorphAt_regularChart_symm x.1 h hh.1
  refine D.isLocalDiffeomorphAt_cornerMap hh ?_
  by_contra none
  push Not at none
  refine off ?_
  change D.cornerMap c.1 c.2 h ∈ D.cornerSet
  have d : halfValue (HomotopySphere.halfLine (2 * h.1.1 0 * halfValue h.2)
      (cornerDepth_nonneg h)) = 0 := by
    change 2 * h.1.1 0 * halfValue h.2 = 0
    rw [none.1, mul_zero, zero_mul]
  rw [cornerMap, D.collar_of_halfValue d]
  refine mem_image_of_mem _ (mem_image_of_mem _ ⟨mem_univ _, ?_⟩)
  change offset c.2 + h.1.1 0 ^ 2 - halfValue h.2 ^ 2 ∈ _
  rw [none.1, none.2]
  norm_num
  exact offset_mem c.2

def cornerZero (b : D.B) : CornerModel p :=
  cornerPt (halfPointCons 0 le_rfl (chartAt (Fin p → ℝ) b b))
    (HomotopySphere.halfLine 0 le_rfl)

theorem cornerZero_first (b : D.B) : (D.cornerZero b).1.1 0 = 0 := rfl

theorem cornerZero_second (b : D.B) : halfValue (D.cornerZero b).2 = 0 := rfl

theorem cornerZero_tail (b : D.B) :
    Fin.tail (D.cornerZero b).1.1 = chartAt (Fin p → ℝ) b b :=
  Fin.tail_cons (α := fun _ => ℝ) _ _

theorem cornerZero_mem (b : D.B) : D.cornerZero b ∈ D.cornerDomain b := by
  refine ⟨?_, ?_⟩
  · rw [D.cornerZero_tail]
    exact mem_chart_target _ b
  · rw [D.cornerZero_first, D.cornerZero_second]
    norm_num

theorem cornerMap_cornerZero (b : D.B) (s : Bool) :
    D.cornerMap b s (D.cornerZero b) = D.β (D.Φ (b, offset s)) := by
  have d : halfValue (HomotopySphere.halfLine
      (2 * (D.cornerZero b).1.1 0 * halfValue (D.cornerZero b).2)
      (cornerDepth_nonneg _)) = 0 := by
    change 2 * (D.cornerZero b).1.1 0 * halfValue (D.cornerZero b).2 = 0
    rw [D.cornerZero_first, mul_zero, zero_mul]
  rw [cornerMap, D.collar_of_halfValue d]
  refine congrArg (fun x => D.β (D.Φ x)) (Prod.ext ?_ ?_)
  · change (chartAt (Fin p → ℝ) b).symm (Fin.tail (D.cornerZero b).1.1) = b
    rw [D.cornerZero_tail]
    exact (chartAt (Fin p → ℝ) b).left_inv (mem_chart_source _ b)
  · change offset s + (D.cornerZero b).1.1 0 ^ 2 - halfValue (D.cornerZero b).2 ^ 2 = offset s
    rw [D.cornerZero_first, D.cornerZero_second]
    ring

theorem cover_pieceMap (q : D.Q) : ∃ i, q ∈ range (D.pieceMap i) := by
  by_cases h : q ∈ D.cornerSet
  · obtain ⟨u, ⟨⟨b, σ⟩, hx, rfl⟩, rfl⟩ := h
    obtain ⟨s, hs⟩ : ∃ s, offset s = σ := by
      rcases hx.2 with g | g
      · exact ⟨false, g.symm⟩
      · exact ⟨true, (mem_singleton_iff.1 g).symm⟩
    refine ⟨.inr (b, s), ⟨D.cornerZero b, D.cornerZero_mem b⟩, ?_⟩
    change D.cornerMap b s (D.cornerZero b) = D.β (D.Φ (b, σ))
    rw [D.cornerMap_cornerZero, hs]
  · have m := D.mem_regularChart_source q
    have e : (D.regularChart q).symm (D.regularChart q q) = q := (D.regularChart q).left_inv m
    refine ⟨.inl ⟨q, h⟩, ⟨D.regularChart q q, (D.regularChart q).map_source m, ?_⟩, e⟩
    change (D.regularChart q).symm (D.regularChart q q) ∈ D.cornerSetᶜ
    rw [e]
    exact h

theorem exists_transition (i i' : D.Index) (x : D.pieceOpens i) (y : D.pieceOpens i')
    (e : D.pieceMap i x = D.pieceMap i' y) :
    ∃ g : D.pieceOpens i → D.pieceOpens i',
      ContMDiffAt (cobordismModel (p + 1)) (cobordismModel (p + 1)) ∞ g x ∧
        ∀ᶠ x' in 𝓝 x, D.pieceMap i' (g x') = D.pieceMap i x' := by
  have src : ContMDiffAt (cobordismModel (p + 1)) (manifoldModel (p + 2)) ∞ (D.pieceMap i) x :=
    (D.contMDiffAt_pieceFun i x.2).comp x contMDiff_subtype_val.contMDiffAt
  classical
  have lift : ∀ f : D.pieceOpens i → CornerModel p,
      ContMDiffAt (cobordismModel (p + 1)) (cobordismModel (p + 1)) ∞ f x → f x = y.1 →
      (∀ᶠ x' in 𝓝 x, f x' ∈ D.pieceOpens i' → D.pieceFun i' (f x') = D.pieceMap i x') →
      ∃ g : D.pieceOpens i → D.pieceOpens i',
        ContMDiffAt (cobordismModel (p + 1)) (cobordismModel (p + 1)) ∞ g x ∧
          ∀ᶠ x' in 𝓝 x, D.pieceMap i' (g x') = D.pieceMap i x' := by
    intro f fs fx fe
    set g : D.pieceOpens i → D.pieceOpens i' := fun x' =>
      if h : f x' ∈ D.pieceOpens i' then ⟨f x', h⟩ else y with hg
    have mem : ∀ᶠ x' in 𝓝 x, f x' ∈ D.pieceOpens i' :=
      fs.continuousAt.eventually_mem ((D.pieceOpens i').isOpen.mem_nhds (fx ▸ y.2))
    have val : ∀ᶠ x' in 𝓝 x, (g x').1 = f x' := mem.mono fun x' hx' =>
      congrArg Subtype.val (dite_eq_left hx')
    refine ⟨g, contMDiffAt_intoOpens _ (fs.congr_of_eventuallyEq val), ?_⟩
    filter_upwards [mem, val, fe] with x' h₁ h₂ h₃
    change D.pieceFun i' (g x').1 = _
    rw [h₂]
    exact h₃ h₁
  by_cases off : D.pieceMap i x ∈ D.cornerSet
  · rcases i with a | c
    · exact (x.2.2 off).elim
    rcases i' with a' | c'
    · exact (y.2.2 (show D.pieceFun (.inl a') y.1 ∈ D.cornerSet from
        (show D.pieceMap (.inr c) x = D.pieceFun (.inl a') y.1 from e) ▸ off)).elim
    have offy : D.cornerMap c'.1 c'.2 y.1 ∈ D.cornerSet :=
      (show D.cornerMap c.1 c.2 x.1 = D.cornerMap c'.1 c'.2 y.1 from e) ▸ off
    obtain ⟨x0, x1⟩ := D.eq_of_cornerMap_mem_cornerSet x.2 off
    obtain ⟨y0, y1⟩ := D.eq_of_cornerMap_mem_cornerSet y.2 offy
    have dx : halfValue (HomotopySphere.halfLine (2 * x.1.1.1 0 * halfValue x.1.2)
        (cornerDepth_nonneg _)) = 0 := by
      change 2 * x.1.1.1 0 * halfValue x.1.2 = 0
      rw [x0, mul_zero, zero_mul]
    have dy : halfValue (HomotopySphere.halfLine (2 * y.1.1.1 0 * halfValue y.1.2)
        (cornerDepth_nonneg _)) = 0 := by
      change 2 * y.1.1.1 0 * halfValue y.1.2 = 0
      rw [y0, mul_zero, zero_mul]
    have same : D.cornerBase c.1 c.2 x.1 = D.cornerBase c'.1 c'.2 y.1 := by
      have h : D.cornerMap c.1 c.2 x.1 = D.cornerMap c'.1 c'.2 y.1 := e
      rw [cornerMap, cornerMap, D.collar_of_halfValue dx, D.collar_of_halfValue dy] at h
      exact D.Φ_inj (D.cornerBase_band x.2) (D.cornerBase_band y.2)
        (D.β.isSmoothEmbedding.isEmbedding.injective h)
    have off₁ : offset c.2 = offset c'.2 := by
      have h := congrArg Prod.snd same
      change offset c.2 + x.1.1.1 0 ^ 2 - halfValue x.1.2 ^ 2 =
        offset c'.2 + y.1.1.1 0 ^ 2 - halfValue y.1.2 ^ 2 at h
      rw [x0, x1, y0, y1] at h
      linarith
    have base : (chartAt (Fin p → ℝ) c.1).symm (Fin.tail x.1.1.1) =
        (chartAt (Fin p → ℝ) c'.1).symm (Fin.tail y.1.1.1) := congrArg Prod.fst same
    set τ := chartAt (Fin p → ℝ) c.1 with hτ
    set τ' := chartAt (Fin p → ℝ) c'.1 with hτ'
    have xt : Fin.tail x.1.1.1 ∈ τ.target := x.2.1
    have ys : τ.symm (Fin.tail x.1.1.1) ∈ τ'.source := base ▸ τ'.map_target y.2.1
    set f : D.pieceOpens (.inr c) → CornerModel p := fun x' =>
      cornerPt (halfPointCons (x'.1.1.1 0) (halfSpace_nonneg x'.1.1)
        (τ' (τ.symm (Fin.tail x'.1.1.1)))) x'.1.2 with hf
    have v : ContMDiffAt (cobordismModel (p + 1)) (cobordismModel (p + 1)) ∞
        (Subtype.val : D.pieceOpens (.inr c) → CornerModel p) x :=
      contMDiff_subtype_val.contMDiffAt
    have trans : ContMDiffAt (closedModel p) (closedModel p) ∞ τ'
        (τ.symm (Fin.tail x.1.1.1)) :=
      contMDiffOn_chart.contMDiffAt (τ'.open_source.mem_nhds ys)
    have sym : ContMDiffAt (closedModel p) (closedModel p) ∞ τ.symm (Fin.tail x.1.1.1) :=
      contMDiffOn_chart_symm.contMDiffAt (τ.open_target.mem_nhds xt)
    have fs : ContMDiffAt (cobordismModel (p + 1)) (cobordismModel (p + 1)) ∞ f x := by
      have tl := (contMDiffAt_cornerTail x.1).comp x v
      have one := (contMDiffAt_cornerFirst x.1).comp x v
      have two := (contMDiffAt_cornerSnd x.1).comp x v
      have tail : ContMDiffAt (cobordismModel (p + 1)) 𝓘(ℝ, Fin p → ℝ) ∞
          (fun x' : D.pieceOpens (.inr c) => τ' (τ.symm (Fin.tail x'.1.1.1))) x :=
        ContMDiffAt.comp (I' := closedModel p) (M' := D.B) x trans
          (ContMDiffAt.comp (I' := closedModel p) (M' := Fin p → ℝ) x sym tl)
      exact contMDiffAt_cornerMk (contMDiffAt_halfPointCons _ one tail) two
    have fx : f x = y.1 := by
      have t : τ' (τ.symm (Fin.tail x.1.1.1)) = Fin.tail y.1.1.1 := by
        rw [base]
        exact τ'.right_inv y.2.1
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext (PiLp.ext fun j => ?_))
      · change Fin.cons (x.1.1.1 0) (τ' (τ.symm (Fin.tail x.1.1.1))) = y.1.1.1
        have z : x.1.1.1 0 = y.1.1.1 0 := x0.trans y0.symm
        rw [t, z]
        exact Fin.cons_self_tail y.1.1.1
      · rw [Subsingleton.elim j 0]
        change halfValue x.1.2 = halfValue y.1.2
        rw [x1, y1]
    refine lift f fs fx ?_
    have src' : ∀ᶠ x' : D.pieceOpens (.inr c) in 𝓝 x,
        τ.symm (Fin.tail x'.1.1.1) ∈ τ'.source := by
      have cont : ContinuousAt (fun x' : D.pieceOpens (.inr c) => τ.symm (Fin.tail x'.1.1.1)) x :=
        ContinuousAt.comp (f := fun x' : D.pieceOpens (.inr c) => Fin.tail x'.1.1.1) sym.continuousAt
          (continuous_cornerTail.comp continuous_subtype_val).continuousAt
      exact cont.eventually_mem (τ'.open_source.mem_nhds ys)
    filter_upwards [src'] with x' hx' _
    change D.cornerMap c'.1 c'.2 (f x') = D.cornerMap c.1 c.2 x'.1
    have b : D.cornerBase c'.1 c'.2 (f x') = D.cornerBase c.1 c.2 x'.1 := by
      refine Prod.ext ?_ ?_
      · change τ'.symm (Fin.tail (Fin.cons (α := fun _ => ℝ) (x'.1.1.1 0)
          (τ' (τ.symm (Fin.tail x'.1.1.1))))) = τ.symm (Fin.tail x'.1.1.1)
        rw [Fin.tail_cons]
        exact τ'.left_inv hx'
      · change offset c'.2 + x'.1.1.1 0 ^ 2 - halfValue x'.1.2 ^ 2 = offset c.2 +
          x'.1.1.1 0 ^ 2 - halfValue x'.1.2 ^ 2
        rw [off₁]
    change D.collar (D.Φ (D.cornerBase c'.1 c'.2 (f x')), _) =
      D.collar (D.Φ (D.cornerBase c.1 c.2 x'.1), _)
    rw [b]
    rfl
  · have offy : D.pieceFun i' y.1 ∉ D.cornerSet := by
      change D.pieceMap i' y ∉ D.cornerSet
      rw [← e]
      exact off
    obtain ⟨Ψ, hΨ, he⟩ := Normal.exists_partialDiffeomorph
      (D.isLocalDiffeomorphAt_pieceFun i' y.2 offy)
    have t : D.pieceMap i x ∈ Ψ.target := by
      rw [e]
      change D.pieceFun i' y.1 ∈ Ψ.target
      rw [he hΨ]
      exact Ψ.toPartialEquiv.map_source hΨ
    have fs : ContMDiffAt (cobordismModel (p + 1)) (cobordismModel (p + 1)) ∞
        (fun x' => Ψ.invFun (D.pieceMap i x')) x :=
      ContMDiffAt.comp (I' := manifoldModel (p + 2)) (M' := D.Q) x
        (Ψ.contMDiffOn_invFun.contMDiffAt (Ψ.open_target.mem_nhds t)) src
    have fx : Ψ.invFun (D.pieceMap i x) = y.1 := by
      rw [e]
      change Ψ.invFun (D.pieceFun i' y.1) = y.1
      rw [he hΨ]
      exact Ψ.toPartialEquiv.left_inv hΨ
    refine lift _ fs fx ?_
    have ev : ∀ᶠ x' in 𝓝 x, D.pieceMap i x' ∈ Ψ.target :=
      src.continuousAt.eventually_mem (Ψ.open_target.mem_nhds t)
    have sev : ∀ᶠ x' in 𝓝 x, Ψ.invFun (D.pieceMap i x') ∈ Ψ.source :=
      ev.mono fun x' hx' => Ψ.toPartialEquiv.map_target hx'
    filter_upwards [ev, sev] with x' h₁ h₂ _
    rw [he h₂]
    exact Ψ.toPartialEquiv.right_inv h₁

theorem exists_cornerManifold : ∃ (_ : ChartedSpace (CornerModel p) D.Q.carrier)
    (_ : IsManifold (cobordismModel (p + 1)) ∞ D.Q.carrier), ∀ i,
      IsLocalDiffeomorph (cobordismModel (p + 1)) (cobordismModel (p + 1)) ∞ (D.pieceMap i) :=
  exists_isManifold_of_family (I := cobordismModel (p + 1)) (X := D.Q.carrier)
    (M := fun i => D.pieceOpens i) D.pieceMap D.isOpenEmbedding_pieceMap D.cover_pieceMap
    D.exists_transition

end CornerData

end Novikov.WallSurgery.Tori
