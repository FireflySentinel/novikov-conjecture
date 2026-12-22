module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff NNReal

namespace Novikov.Cap

structure IsSmoothChart {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') {M N : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
    (e : OpenPartialHomeomorph M N) : Prop where
  smooth : ContMDiffOn I J ∞ e e.source
  smooth_symm : ContMDiffOn J I ∞ e.symm e.target

namespace IsSmoothChart

variable {E H E' H' E'' H'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {K : ModelWithCorners ℝ E'' H''}
  {M N O : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  [TopologicalSpace O] [ChartedSpace H'' O]

theorem trans {e : OpenPartialHomeomorph M N} {e' : OpenPartialHomeomorph N O}
    (h : IsSmoothChart I J e) (h' : IsSmoothChart J K e') : IsSmoothChart I K (e.trans e') where
  smooth := h'.smooth.comp (h.smooth.mono inter_subset_left) fun _ hx => hx.2
  smooth_symm := h.smooth_symm.comp (h'.smooth_symm.mono inter_subset_left) fun _ hx => hx.2

theorem symm {e : OpenPartialHomeomorph M N} (h : IsSmoothChart I J e) :
    IsSmoothChart J I e.symm :=
  ⟨h.smooth_symm, h.smooth⟩

theorem restrOpen {e : OpenPartialHomeomorph M N} (h : IsSmoothChart I J e) (s : Set M)
    (hs : IsOpen s) : IsSmoothChart I J (e.restrOpen s hs) :=
  ⟨h.smooth.mono inter_subset_left, h.smooth_symm.mono inter_subset_left⟩

theorem contMDiffAt {e : OpenPartialHomeomorph M N} (h : IsSmoothChart I J e) {x : M}
    (hx : x ∈ e.source) : ContMDiffAt I J ∞ e x :=
  h.smooth.contMDiffAt (e.open_source.mem_nhds hx)

theorem contMDiffAt_symm {e : OpenPartialHomeomorph M N} (h : IsSmoothChart I J e) {y : N}
    (hy : y ∈ e.target) : ContMDiffAt J I ∞ e.symm y :=
  h.smooth_symm.contMDiffAt (e.open_target.mem_nhds hy)

end IsSmoothChart

section Locally

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]

theorem exists_smoothChart_of_locally [Nonempty M] {f : M → N} {U : Set M} (hU : IsOpen U)
    (hinj : InjOn f U) (h : ∀ x ∈ U, ∃ e : OpenPartialHomeomorph M N,
      IsSmoothChart I J e ∧ x ∈ e.source ∧ f =ᶠ[𝓝 x] e) :
    ∃ e : OpenPartialHomeomorph M N, IsSmoothChart I J e ∧ e.source = U ∧ ⇑e = f := by
  have hcont : ContinuousOn f U := fun x hx => by
    obtain ⟨e, -, hxe, he⟩ := h x hx
    exact ((e.continuousAt hxe).congr he.symm).continuousWithinAt
  have hopen : IsOpenMap (U.domRestrict f) := by
    refine isOpenMap_iff_nhds_le.2 fun x => ?_
    obtain ⟨e, -, hxe, he⟩ := h x x.2
    have h1 : map (U.domRestrict f) (𝓝 x) = map f (𝓝 (x : M)) := by
      have e1 : U.domRestrict f = f ∘ Subtype.val := rfl
      rw [e1, ← map_map, map_nhds_subtype_coe_eq_nhds x.2 (hU.mem_nhds x.2)]
    rw [h1, map_congr he, e.map_nhds_eq hxe]
    exact le_of_eq (congrArg 𝓝 he.self_of_nhds)
  set g := OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv f U) hcont hopen hU
    with hg
  have hgf : ⇑g = f := rfl
  have hgs : g.source = U := rfl
  refine ⟨g, ⟨?_, ?_⟩, hgs, hgf⟩
  · intro x hx
    obtain ⟨e, he, hxe, hfe⟩ := h x hx
    exact ((he.contMDiffAt hxe).congr_of_eventuallyEq hfe).contMDiffWithinAt
  · intro y hy
    have hx : g.symm y ∈ U := g.map_target hy
    have hfx : f (g.symm y) = y := g.right_inv hy
    obtain ⟨e, he, hxe, hfe⟩ := h _ hx
    have hey : e (g.symm y) = y := hfe.self_of_nhds.symm.trans hfx
    have hyt : y ∈ e.target := hey ▸ e.map_source hxe
    have hsy : e.symm y = g.symm y := by
      conv_lhs => rw [← hey]
      exact e.left_inv hxe
    have hev : ∀ᶠ z in 𝓝 y, g.symm z = e.symm z := by
      have h1 : Tendsto e.symm (𝓝 y) (𝓝 (g.symm y)) := hsy ▸ (e.continuousAt_symm hyt).tendsto
      have h2 : ∀ᶠ x' in 𝓝 (g.symm y), x' ∈ U ∧ f x' = e x' :=
        Filter.Eventually.and (hU.mem_nhds hx) hfe
      filter_upwards [h1.eventually h2, e.open_target.mem_nhds hyt] with z hz hzt
      have h3 : g (e.symm z) = z := by
        rw [hgf, hz.2]
        exact e.right_inv hzt
      conv_lhs => rw [← h3]
      exact g.left_inv hz.1
    exact ((he.contMDiffAt_symm hyt).congr_of_eventuallyEq hev).contMDiffWithinAt

theorem exists_smoothChart_of_inverse {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N] [Nonempty M]
    {a : M → N} {b : N → M} {U : Set M} (hU : IsOpen U) (ha : ContMDiffOn I J ∞ a U)
    (h : ∀ x ∈ U, ContMDiffAt J I ∞ b (a x) ∧ b (a x) = x ∧ ∀ᶠ y in 𝓝 (a x), a (b y) = y) :
    ∃ e : OpenPartialHomeomorph M N, IsSmoothChart I J e ∧ e.source = U ∧ ⇑e = a := by
  have hcont : ContinuousOn a U := ha.continuousOn
  have hinj : InjOn a U := fun x hx y hy e => by
    rw [← (h x hx).2.1, e, (h y hy).2.1]
  have hpre : ∀ x ∈ U, ∀ s ∈ 𝓝 x, a '' s ∈ 𝓝 (a x) := by
    intro x hx s hs
    have h1 : ∀ᶠ y in 𝓝 (a x), b y ∈ s := by
      have := (h x hx).1.continuousAt.preimage_mem_nhds (t := s) (by rwa [(h x hx).2.1])
      exact this
    filter_upwards [h1, (h x hx).2.2] with y hy1 hy2
    exact ⟨b y, hy1, hy2⟩
  have hopen : IsOpenMap (U.domRestrict a) := by
    refine isOpenMap_iff_nhds_le.2 fun x => ?_
    have h1 : map (U.domRestrict a) (𝓝 x) = map a (𝓝 (x : M)) := by
      have e1 : U.domRestrict a = a ∘ Subtype.val := rfl
      rw [e1, ← map_map, map_nhds_subtype_coe_eq_nhds x.2 (hU.mem_nhds x.2)]
    rw [h1]
    intro t ht
    have h2 := hpre x x.2 (a ⁻¹' t) ht
    exact mem_of_superset h2 (image_preimage_subset _ _)
  set g := OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv a U) hcont hopen hU
    with hg
  have hga : ⇑g = a := rfl
  have hgs : g.source = U := rfl
  refine ⟨g, ⟨?_, ?_⟩, hgs, hga⟩
  · rw [hga, hgs]
    exact ha
  · intro y hy
    have hx : g.symm y ∈ U := g.map_target hy
    have hax : a (g.symm y) = y := g.right_inv hy
    obtain ⟨hb, hba, hab⟩ := h _ hx
    rw [hax] at hb hba hab
    have hbU : ∀ᶠ z in 𝓝 y, b z ∈ U :=
      hb.continuousAt.preimage_mem_nhds (hU.mem_nhds (hba.symm ▸ hx))
    have hev : ∀ᶠ z in 𝓝 y, g.symm z = b z := by
      filter_upwards [hab, hbU] with z hz hzU
      conv_lhs => rw [← hz]
      exact g.left_inv hzU
    exact (hb.congr_of_eventuallyEq hev).contMDiffWithinAt

theorem exists_smoothChart_of_contDiffAt {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] {g : F → F'} {x : F} {U : Set F}
    (hU : IsOpen U) (hx : x ∈ U) (hg : ContDiffOn ℝ ∞ g U) (L : F ≃L[ℝ] F')
    (hL : HasFDerivAt g (L : F →L[ℝ] F') x) :
    ∃ e : OpenPartialHomeomorph F F', IsSmoothChart 𝓘(ℝ, F) 𝓘(ℝ, F') e ∧ x ∈ e.source ∧
      e.source ⊆ U ∧ ⇑e = g := by
  have hgx : ContDiffAt ℝ ∞ g x := hg.contDiffAt (hU.mem_nhds hx)
  set e₀ := hgx.toOpenPartialHomeomorph g hL (by simp) with he₀
  have he₀g : ⇑e₀ = g := hgx.toOpenPartialHomeomorph_coe hL (by simp)
  have hx0 : x ∈ e₀.source := hgx.mem_toOpenPartialHomeomorph_source hL (by simp)
  have hinv : ∀ᶠ z in 𝓝 x, ∃ M : F ≃L[ℝ] F', HasFDerivAt g (M : F →L[ℝ] F') z := by
    have hc : ContinuousAt (fderiv ℝ g) x :=
      (hg.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt (hU.mem_nhds hx)
    have ho : IsOpen (range ((↑) : (F ≃L[ℝ] F') → F →L[ℝ] F')) := ContinuousLinearEquiv.isOpen
    have hm : fderiv ℝ g x ∈ range ((↑) : (F ≃L[ℝ] F') → F →L[ℝ] F') := ⟨L, hL.fderiv.symm⟩
    filter_upwards [hc.preimage_mem_nhds (ho.mem_nhds hm), hU.mem_nhds hx] with z hz hzU
    obtain ⟨M, hM⟩ := hz
    refine ⟨M, ?_⟩
    rw [hM]
    exact ((hg.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨V, hV, hVo, hxV⟩ := _root_.eventually_nhds_iff.1 hinv
  set e := e₀.restrOpen (U ∩ V) (hU.inter hVo) with he
  have hes : e.source = e₀.source ∩ (U ∩ V) := rfl
  have heg : ⇑e = g := he₀g
  refine ⟨e, ⟨?_, ?_⟩, ⟨hx0, hx, hxV⟩, fun z hz => hz.2.1, heg⟩
  · rw [heg]
    exact contMDiffOn_iff_contDiffOn.2 (hg.mono fun z hz => hz.2.1)
  · refine contMDiffOn_iff_contDiffOn.2 fun y hy => ?_
    have hz := e.map_target hy
    obtain ⟨M, hM⟩ := hV _ hz.2.2
    have hd : HasFDerivAt e (M : F →L[ℝ] F') (e.symm y) := by
      rw [heg]
      exact hM
    have hs : ContDiffAt ℝ ∞ e (e.symm y) := by
      rw [heg]
      exact hg.contDiffAt (hU.mem_nhds hz.2.1)
    exact (e.contDiffAt_symm hy hd hs).contDiffWithinAt

end Locally

section Push

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_diffeomorph_push {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ v : F, ‖v‖ < δ → ∃ h : F ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ F,
      (∀ x, r / 2 ≤ ‖x‖ → h x = x) ∧ h 0 = v := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have : HasContDiffBump F := inferInstance
  set φ : ContDiffBump (0 : F) := ⟨r / 4, r / 2, by positivity, by linarith⟩ with hφ
  have hφs : ContDiff ℝ ∞ φ := φ.contDiff
  obtain ⟨C, hC⟩ := hφs.lipschitzWith_of_hasCompactSupport φ.hasCompactSupport (by simp)
  refine ⟨(C + 1 : ℝ)⁻¹, by positivity, fun v hv => ?_⟩
  have hCv : (C : ℝ) * ‖v‖ < 1 := by
    have h1 : ‖v‖ * (C + 1) < 1 := by
      rw [← lt_div_iff₀ (by positivity), one_div]
      exact hv
    nlinarith [norm_nonneg v]
  set h : F → F := fun x => x + φ x • v with hh
  have hlip : ∀ x y, ‖φ x • v - φ y • v‖ ≤ (C : ℝ) * ‖v‖ * ‖x - y‖ := by
    intro x y
    rw [← sub_smul, norm_smul, mul_right_comm]
    have := hC.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm] at this
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  have hinj : Injective h := by
    intro x y hxy
    have h1 : x - y = -(φ x • v - φ y • v) := by
      have h2 : x + φ x • v - (y + φ y • v) = 0 := sub_eq_zero.2 hxy
      have h3 : x - y + (φ x • v - φ y • v) = 0 := by
        rw [show x - y + (φ x • v - φ y • v) = x + φ x • v - (y + φ y • v) by abel]
        exact h2
      exact eq_neg_of_add_eq_zero_left h3
    have h4 := hlip x y
    rw [← norm_neg, ← h1] at h4
    have h5 : ‖x - y‖ = 0 := by
      nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.1 (norm_eq_zero.1 h5)
  have hsurj : Surjective h := by
    intro y
    have hct : ContractingWith (C * ‖v‖₊) fun x => y - φ x • v := by
      refine ⟨by exact_mod_cast hCv, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev a b]
      push_cast
      exact hlip b a
    refine ⟨hct.fixedPoint _, ?_⟩
    have := hct.fixedPoint_isFixedPt
    change hct.fixedPoint _ + φ (hct.fixedPoint _) • v = y
    exact eq_sub_iff_add_eq.1 this.symm
  have hsm : ContDiff ℝ ∞ h := contDiff_id.add (hφs.smul contDiff_const)
  set e := Equiv.ofBijective h ⟨hinj, hsurj⟩ with he
  have hsymm : ContDiff ℝ ∞ e.symm := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    obtain ⟨x, rfl⟩ := hsurj y
    have hd : HasFDerivAt h (ContinuousLinearMap.id ℝ F +
        (fderiv ℝ φ x).smulRight v) x :=
      (hasFDerivAt_id x).add ((hφs.differentiable (by simp) x).hasFDerivAt.smul_const v)
    have hDinj : Injective (ContinuousLinearMap.id ℝ F + (fderiv ℝ φ x).smulRight v) := by
      refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
      have h1 : a = -(fderiv ℝ φ x a • v) := eq_neg_of_add_eq_zero_left ha
      have h2 : ‖fderiv ℝ φ x a‖ ≤ (C : ℝ) * ‖a‖ :=
        ((fderiv ℝ φ x).le_opNorm a).trans
          (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hC) (norm_nonneg _))
      have h3 : ‖a‖ ≤ (C : ℝ) * ‖v‖ * ‖a‖ := by
        conv_lhs => rw [h1]
        rw [norm_neg, norm_smul, mul_right_comm]
        exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      have h4 : ‖a‖ = 0 := by nlinarith [norm_nonneg a]
      exact norm_eq_zero.1 h4
    set L := (LinearEquiv.ofInjectiveEndo _ (show Injective
      ((ContinuousLinearMap.id ℝ F + (fderiv ℝ φ x).smulRight v : F →L[ℝ] F) : F →ₗ[ℝ] F)
      from hDinj)).toContinuousLinearEquiv with hL
    have hL' : HasFDerivAt h (L : F →L[ℝ] F) x := by
      have : (L : F →L[ℝ] F) = ContinuousLinearMap.id ℝ F + (fderiv ℝ φ x).smulRight v := by
        ext
        rfl
      rw [this]
      exact hd
    set eh : F ≃ₜ F := e.toHomeomorphOfContinuousOpen hsm.continuous (by
      refine isOpenMap_iff_nhds_le.2 fun z => ?_
      have hdz : HasStrictFDerivAt h (fderiv ℝ h z) z :=
        hsm.contDiffAt.hasStrictFDerivAt (by simp)
      have hz : HasFDerivAt h (ContinuousLinearMap.id ℝ F + (fderiv ℝ φ z).smulRight v) z :=
        (hasFDerivAt_id z).add ((hφs.differentiable (by simp) z).hasFDerivAt.smul_const v)
      have hinjz : Injective (fderiv ℝ h z) := by
        rw [hz.fderiv]
        refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
        have h1 : a = -(fderiv ℝ φ z a • v) := eq_neg_of_add_eq_zero_left ha
        have h2 : ‖fderiv ℝ φ z a‖ ≤ (C : ℝ) * ‖a‖ :=
          ((fderiv ℝ φ z).le_opNorm a).trans
            (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hC) (norm_nonneg _))
        have h3 : ‖a‖ ≤ (C : ℝ) * ‖v‖ * ‖a‖ := by
          conv_lhs => rw [h1]
          rw [norm_neg, norm_smul, mul_right_comm]
          exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        have h4 : ‖a‖ = 0 := by nlinarith [norm_nonneg a]
        exact norm_eq_zero.1 h4
      set Lz := (LinearEquiv.ofInjectiveEndo (fderiv ℝ h z : F →ₗ[ℝ] F)
        hinjz).toContinuousLinearEquiv
      have hs : HasStrictFDerivAt h (Lz : F →L[ℝ] F) z := by
        have : (Lz : F →L[ℝ] F) = fderiv ℝ h z := by
          ext
          rfl
        rw [this]
        exact hdz
      exact hs.map_nhds_eq_of_equiv.ge) with heh
    have hx : eh.symm (h x) = x := eh.symm_apply_apply x
    refine eh.toOpenPartialHomeomorph.contDiffAt_symm (f₀' := L) (mem_univ _) ?_ ?_
    · change HasFDerivAt h (L : F →L[ℝ] F) (eh.symm (h x))
      rw [hx]
      exact hL'
    · change ContDiffAt ℝ ∞ h (eh.symm (h x))
      exact hsm.contDiffAt
  refine ⟨{ toEquiv := e
            contMDiff_toFun := hsm.contMDiff
            contMDiff_invFun := hsymm.contMDiff }, fun x hx => ?_, ?_⟩
  · change x + φ x • v = x
    rw [φ.zero_of_le_dist (by simpa [hφ] using hx), zero_smul, add_zero]
  · change (0 : F) + φ 0 • v = v
    rw [φ.one_of_mem_closedBall (mem_closedBall_self (by simp [hφ]; positivity)), one_smul,
      zero_add]

end Push

section Homogeneity

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {P : Type*} [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ, F) ∞ P] [T2Space P]

def IsMovable (W : Set P) (p q : P) : Prop :=
  ∃ h : P ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ P, h p = q ∧
    ∃ K : Set P, IsCompact K ∧ K ⊆ W ∧ ∀ x ∉ K, h x = x

theorem eventually_isMovable {W : Set P} (hW : IsOpen W) {p : P} (hp : p ∈ W) :
    ∀ᶠ q in 𝓝 p, IsMovable (F := F) W p q := by
  classical
  set c := chartAt F p with hc
  have hpc : p ∈ c.source := mem_chart_source F p
  have hcm : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) ∞ P := IsManifold.chart_mem_maximalAtlas p
  have ho : IsOpen (c.target ∩ c.symm ⁻¹' W) := c.isOpen_inter_preimage_symm hW
  have hm : c p ∈ c.target ∩ c.symm ⁻¹' W :=
    ⟨c.map_source hpc, by
      change c.symm (c p) ∈ W
      rwa [c.left_inv hpc]⟩
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 ho (c p) hm
  obtain ⟨δ, hδ, hpush⟩ := exists_diffeomorph_push (F := F) hr
  have hev : ∀ᶠ q in 𝓝 p, q ∈ c.source ∧ ‖c q - c p‖ < δ := by
    refine Filter.Eventually.and (c.open_source.mem_nhds hpc) ?_
    have h : Tendsto (fun q => ‖c q - c p‖) (𝓝 p) (𝓝 0) := by
      have h1 : Tendsto (fun q => ‖c q - c p‖) (𝓝 p) (𝓝 ‖c p - c p‖) :=
        ((c.continuousAt hpc).sub_const (c p)).norm
      rwa [sub_self, norm_zero] at h1
    exact h.eventually (gt_mem_nhds hδ)
  filter_upwards [hev] with q hq
  obtain ⟨h, hfix, h0⟩ := hpush (c q - c p) hq.2
  set K : Set P := c.symm '' closedBall (c p) (r / 2) with hK
  have hcl : closedBall (c p) (r / 2) ⊆ c.target ∩ c.symm ⁻¹' W :=
    (closedBall_subset_ball (half_lt_self hr)).trans hsub
  have hKc : IsCompact K :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (c.continuousOn_symm.mono (hcl.trans inter_subset_left))
  have key : ∀ g : F ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ F, (∀ x, r / 2 ≤ ‖x‖ → g x = x) →
      ∃ G : P → P, (∀ x ∈ c.source, G x = c.symm (c p + g (c x - c p))) ∧
        (∀ x ∉ K, G x = x) ∧ ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ G ∧
        (∀ x ∈ c.source, c p + g (c x - c p) ∈ c.target) := by
    intro g hg
    have hmem : ∀ z ∈ c.target, c p + g (z - c p) ∈ c.target := by
      intro z hz
      by_cases h1 : ‖z - c p‖ < r / 2
      · have h2 : ‖g (z - c p)‖ < r / 2 := by
          by_contra h3
          have h4 : g (g (z - c p)) = g (z - c p) := hg _ (not_lt.1 h3)
          have h5 : g (z - c p) = z - c p := g.injective h4
          rw [h5] at h3
          exact h3 h1
        refine (hsub ?_).1
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        linarith
      · rw [hg _ (not_lt.1 h1), add_sub_cancel]
        exact hz
    set G : P → P := fun x => if x ∈ c.source then c.symm (c p + g (c x - c p)) else x with hG
    have hGs : ∀ x ∈ c.source, G x = c.symm (c p + g (c x - c p)) := fun x hx => ite_eq_left hx
    have hGK : ∀ x ∉ K, G x = x := by
      intro x hx
      by_cases hxs : x ∈ c.source
      · rw [hGs x hxs]
        have h1 : r / 2 ≤ ‖c x - c p‖ := by
          by_contra h2
          refine hx ⟨c x, ?_, c.left_inv hxs⟩
          rw [mem_closedBall, dist_eq_norm]
          exact (not_le.1 h2).le
        rw [hg _ h1, add_sub_cancel, c.left_inv hxs]
      · exact ite_eq_right hxs
    refine ⟨G, hGs, hGK, fun x => ?_, fun x hx => hmem _ (c.map_source hx)⟩
    by_cases hxs : x ∈ c.source
    · have h1 : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ c x :=
        contMDiffAt_of_mem_maximalAtlas hcm hxs
      have h2 : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ fun z => c p + g (z - c p) :=
        (contDiff_const.add ((contMDiff_iff_contDiff.1 g.contMDiff).comp
          (contDiff_id.sub contDiff_const))).contMDiff
      have h3 : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ c.symm (c p + g (c x - c p)) :=
        contMDiffAt_symm_of_mem_maximalAtlas hcm (hmem _ (c.map_source hxs))
      have h4 := h3.comp x (h2.contMDiffAt.comp x h1)
      refine h4.congr_of_eventuallyEq ?_
      filter_upwards [c.open_source.mem_nhds hxs] with z hz
      exact hGs z hz
    · have hxK : x ∉ K := by
        rintro ⟨z, hz, rfl⟩
        exact hxs (c.map_target (hcl hz).1)
      refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hxK] with z hz
      exact hGK z hz
  have hfix' : ∀ x, r / 2 ≤ ‖x‖ → h.symm x = x := fun x hx => by
    conv_lhs => rw [← hfix x hx]
    exact h.symm_apply_apply x
  obtain ⟨G, hG, hGK, hGs, hGm⟩ := key h hfix
  obtain ⟨G', hG', hGK', hGs', hGm'⟩ := key h.symm hfix'
  have inv : ∀ (g g' : F ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ F) (A B : P → P), (∀ z, g' (g z) = z) →
      (∀ x ∈ c.source, A x = c.symm (c p + g (c x - c p))) → (∀ x ∉ K, A x = x) →
      (∀ x ∈ c.source, c p + g (c x - c p) ∈ c.target) →
      (∀ x ∈ c.source, B x = c.symm (c p + g' (c x - c p))) → (∀ x ∉ K, B x = x) →
      ∀ x, B (A x) = x := by
    intro g g' A B hgg hA hAK hAm hB hBK x
    by_cases hxs : x ∈ c.source
    · rw [hA x hxs, hB _ (c.map_target (hAm x hxs)), c.right_inv (hAm x hxs),
        add_sub_cancel_left, hgg, add_sub_cancel, c.left_inv hxs]
    · have hxK : x ∉ K := by
        rintro ⟨z, hz, rfl⟩
        exact hxs (c.map_target (hcl hz).1)
      rw [hAK x hxK, hBK x hxK]
  refine ⟨{ toFun := G
            invFun := G'
            left_inv := inv h h.symm G G' h.symm_apply_apply hG hGK hGm hG' hGK'
            right_inv := inv h.symm h G' G h.apply_symm_apply hG' hGK' hGm' hG hGK
            contMDiff_toFun := hGs
            contMDiff_invFun := hGs' }, ?_, K, hKc, ?_, hGK⟩
  · change G p = q
    rw [hG p hpc, sub_self, h0, add_sub_cancel, c.left_inv hq.1]
  · rintro _ ⟨z, hz, rfl⟩
    exact (hcl hz).2

theorem isMovable_of_isPreconnected {W : Set P} (hW : IsOpen W) (hc : IsPreconnected W) {p q : P}
    (hp : p ∈ W) (hq : q ∈ W) : IsMovable (F := F) W p q := by
  have symm : ∀ a b : P, IsMovable (F := F) W a b → IsMovable (F := F) W b a := by
    rintro a b ⟨h, rfl, K, hK, hKW, hfix⟩
    refine ⟨h.symm, h.symm_apply_apply a, K, hK, hKW, fun x hx => ?_⟩
    conv_lhs => rw [← hfix x hx]
    exact h.symm_apply_apply x
  have trans : ∀ a b d : P, IsMovable (F := F) W a b → IsMovable (F := F) W b d →
      IsMovable (F := F) W a d := by
    rintro a b d ⟨h, rfl, K, hK, hKW, hfix⟩ ⟨h', rfl, K', hK', hKW', hfix'⟩
    refine ⟨h.trans h', rfl, K ∪ K', hK.union hK', union_subset hKW hKW', fun x hx => ?_⟩
    change h' (h x) = x
    rw [hfix x fun h => hx (Or.inl h), hfix' x fun h => hx (Or.inr h)]
  refine hc.induction₂ (IsMovable (F := F) W) (fun x hx => ?_) (fun x y z _ _ _ => trans x y z)
    (fun x y _ _ => symm x y) hp hq
  exact (eventually_isMovable hW hx).filter_mono nhdsWithin_le_nhds

end Homogeneity

end Novikov.Cap
