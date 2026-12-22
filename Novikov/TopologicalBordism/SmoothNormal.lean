module

public import Novikov.RegularZeroSet
public import Novikov.SmoothTubular
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

noncomputable section

open Set Function Module Filter Topology
open scoped ContDiff Topology Manifold

namespace Novikov.RegularSection

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {n k : ℕ}
  (S : RegularSection E V n k)

theorem exists_local_retraction (z : S.ZeroSet) :
    ∃ (O : Set E) (q : E → S.ZeroSet), IsOpen O ∧ z.1 ∈ O ∧
      (∀ y ∈ O, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) ∞ q y) ∧
      ∀ y : S.ZeroSet, y.1 ∈ O → q y.1 = y := by
  classical
  let T : E → S.fibre z × (Fin n → ℝ) := fun y => (0, (S.chartMap z y).2)
  have hT : Continuous T := continuous_const.prodMk
    ((S.complement z).continuous.comp (continuous_id.sub continuous_const))
  let O : Set E := (S.localChart z).source ∩ T ⁻¹' (S.localChart z).target
  let q : E → S.ZeroSet := fun y =>
    if h : T y ∈ (S.localChart z).target then
      ⟨(S.localChart z).symm (T y), S.symm_zero_mem z h⟩ else z
  have hO : IsOpen O := (S.localChart z).open_source.inter ((S.localChart z).open_target.preimage hT)
  have hzT : T z.1 = S.localChart z z.1 := (S.chartMap_of_zero z z).symm
  have hq (y : E) (h : T y ∈ (S.localChart z).target) : (q y).1 = (S.localChart z).symm (T y) := by
    change (dite _ _ _ : S.ZeroSet).1 = _
    rw [dite_eq_left h]
  refine ⟨O, q, hO, ⟨S.mem_localChart_source z, ?_⟩, fun y hy => ?_, fun y hy => ?_⟩
  · change T z.1 ∈ (S.localChart z).target
    rw [hzT]
    exact (S.localChart z).map_source (S.mem_localChart_source z)
  · refine S.contMDiffAt_of_val ?_
    have h1 : ContDiffAt ℝ ∞ T y := contDiffAt_const.prodMk
      ((S.complement z).contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun y => (S.localChart z).symm (T y)) y :=
      (S.contDiffAt_localChart_symm z hy.2).comp y h1
    refine (h2.congr_of_eventuallyEq ?_).contMDiffAt
    filter_upwards [hO.mem_nhds hy] with y' hy'
    exact hq y' hy'.2
  · have e : T y.1 = S.localChart z y.1 := (S.chartMap_of_zero z y).symm
    refine Subtype.ext ?_
    rw [hq y.1 hy.2, e, (S.localChart z).left_inv hy.1]

theorem exists_retraction [CompactSpace S.ZeroSet] :
    ∃ (W : Set E) (r : E → E), IsOpen W ∧ (∀ z : S.ZeroSet, z.1 ∈ W) ∧ W ⊆ S.domain ∧
      ContDiffOn ℝ ∞ r W ∧ (∀ y ∈ W, r y ∈ S.domain ∧ S.value (r y) = 0) ∧
      ∀ z : S.ZeroSet, r z.1 = z.1 := by
  classical
  rcases isEmpty_or_nonempty S.ZeroSet with h | h
  · exact ⟨∅, id, isOpen_empty, fun z => (h.false z).elim, empty_subset _, contDiffOn_empty,
      fun y hy => hy.elim, fun z => (h.false z).elim⟩
  obtain ⟨N, hN⟩ := exists_tubularEmbedding_forall S.ZeroSet (n := n)
  obtain ⟨T⟩ := hN N le_rfl
  choose O q hO hzO hq hqz using S.exists_local_retraction
  choose δ hδ hδO using fun z : S.ZeroSet =>
    Metric.nhds_basis_closedBall.mem_iff.mp ((hO z).mem_nhds (hzO z))
  have hZ : IsCompact (range (Subtype.val : S.ZeroSet → E)) :=
    isCompact_range continuous_subtype_val
  obtain ⟨t, ht⟩ := hZ.elim_finite_subcover (fun z : S.ZeroSet => Metric.ball z.1 (δ z / 2))
    (fun z => Metric.isOpen_ball) (by
      rintro _ ⟨z, rfl⟩
      exact mem_iUnion.mpr ⟨z, Metric.mem_ball_self (half_pos (hδ z))⟩)
  let φ (z : S.ZeroSet) : ContDiffBump z.1 := ⟨δ z / 2, δ z, half_pos (hδ z), half_lt_self (hδ z)⟩
  let e (z : S.ZeroSet) (y : E) : Fin N → ℝ := T.embed (q z y)
  have he (z : S.ZeroSet) (y : E) (hy : y ∈ O z) : ContDiffAt ℝ ∞ (e z) y :=
    ((T.contMDiff_embed (q z y)).comp y (hq z y hy)).contDiffAt
  have hterm (z : S.ZeroSet) : ContDiff ℝ ∞ fun y => φ z y • e z y := by
    refine contDiff_iff_contDiffAt.mpr fun y => ?_
    by_cases h1 : y ∈ tsupport (φ z : E → ℝ)
    · rw [(φ z).tsupport_eq] at h1
      exact (φ z).contDiff.contDiffAt.smul (he z y (hδO z h1))
    · refine (contDiffAt_const (c := (0 : Fin N → ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h1] with y' hy'
      rw [show φ z y' = 0 from hy', zero_smul]
  let σ : E → ℝ := fun y => ∑ z ∈ t, φ z y
  let τ : E → Fin N → ℝ := fun y => ∑ z ∈ t, φ z y • e z y
  let G : E → Fin N → ℝ := fun y => (σ y)⁻¹ • τ y
  have hσ : ContDiff ℝ ∞ σ := ContDiff.sum fun z _ => (φ z).contDiff
  have hτ : ContDiff ℝ ∞ τ := ContDiff.sum fun z _ => hterm z
  have hG : ContDiffOn ℝ ∞ G {y | 0 < σ y} :=
    (hσ.contDiffOn.inv fun y hy => ne_of_gt hy).smul hτ.contDiffOn
  have hσo : IsOpen {y | 0 < σ y} := isOpen_lt continuous_const hσ.continuous
  let W : Set E := ({y | 0 < σ y} ∩ G ⁻¹' T.neighbourhood) ∩ S.domain
  have hW : IsOpen W :=
    (hG.continuousOn.isOpen_inter_preimage hσo T.isOpen_neighbourhood).inter S.isOpen_domain
  have hZσ (z : S.ZeroSet) : 0 < σ z.1 := by
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (ht (mem_range_self z))
    refine Finset.sum_pos' (fun _ _ => (φ _).nonneg) ⟨i, hi, ?_⟩
    rw [(φ i).one_of_mem_closedBall (Metric.ball_subset_closedBall hzi)]
    exact one_pos
  have hGz (z : S.ZeroSet) : G z.1 = T.embed z := by
    have h1 : τ z.1 = σ z.1 • T.embed z := by
      change ∑ i ∈ t, φ i z.1 • e i z.1 = (∑ i ∈ t, φ i z.1) • T.embed z
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : φ i z.1 = 0
      · rw [h, zero_smul, zero_smul]
      · have h' : z.1 ∈ Function.support (φ i : E → ℝ) := h
        rw [(φ i).support_eq] at h'
        change _ • T.embed (q i z.1) = _
        rw [hqz i z (hδO i (Metric.ball_subset_closedBall h'))]
    change (σ z.1)⁻¹ • τ z.1 = _
    rw [h1, inv_smul_smul₀ (hZσ z).ne']
  have hpz (z : S.ZeroSet) : T.proj (T.embed z) = z := by
    refine T.isEmbedding.injective ?_
    rw [T.embed_proj _ (T.embed_mem_neighbourhood z), T.retraction_embed]
  refine ⟨W, fun y => (T.proj (G y)).1, hW, fun z => ⟨⟨hZσ z, ?_⟩, z.2.1⟩, inter_subset_right,
    ?_, fun y _ => (T.proj (G y)).2, fun z => ?_⟩
  · change G z.1 ∈ T.neighbourhood
    rw [hGz]
    exact T.embed_mem_neighbourhood z
  · have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) ∞ (T.proj ∘ G) W :=
      T.contMDiffOn_proj.comp (hG.contMDiffOn.mono fun y hy => hy.1.1) fun y hy => hy.1.2
    exact (S.contMDiff_val.comp_contMDiffOn h1).contDiffOn
  · change (T.proj (G z.1)).1 = z.1
    rw [hGz, hpz]

abbrev TotalSpace := {p : S.ZeroSet × V // S.projection p.1.1 p.2 = p.2}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
theorem continuous_zeroProjection : Continuous fun x : S.ZeroSet => S.projection x.1 :=
  S.contDiffOn_projection.continuousOn.comp_continuous continuous_subtype_val fun x => x.2.1

omit [FiniteDimensional ℝ V] in
theorem eq_zero_of_projection {P Q : V →L[ℝ] V} {v : V} (h : ‖P - Q‖ < 1) (hv : P v = v)
    (h0 : Q v = 0) : v = 0 := by
  by_contra c
  have h1 : (P - Q) v = v := by rw [_root_.sub_apply, hv, h0, sub_zero]
  have h2 := (P - Q).le_opNorm v
  rw [h1] at h2
  have h3 := mul_lt_mul_of_pos_right h (norm_pos_iff.mpr c)
  rw [one_mul] at h3
  exact absurd (h2.trans_lt h3) (lt_irrefl _)

def sheet (z : S.ZeroSet) : Set S.TotalSpace :=
  {p | p.1.1 ∈ (S.zeroChart z).source ∧ ‖S.projection p.1.1.1 - S.projection z.1‖ < 1}

theorem isOpen_sheet (z : S.ZeroSet) : IsOpen (S.sheet z) :=
  ((S.zeroChart z).open_source.preimage
    (continuous_fst.comp continuous_subtype_val)).inter
    (isOpen_lt ((S.continuous_zeroProjection.comp
      (continuous_fst.comp continuous_subtype_val)).sub continuous_const).norm continuous_const)

theorem exists_tube [CompactSpace S.ZeroSet] :
    ∃ (W : Set E) (r : E → E), IsOpen W ∧ (∀ z : S.ZeroSet, z.1 ∈ W) ∧ W ⊆ S.domain ∧
      ContinuousOn r W ∧ (∀ z : S.ZeroSet, r z.1 = z.1) ∧
      ∃ Φ : W → S.TotalSpace, IsOpenEmbedding Φ ∧
        ∀ y : W, (Φ y).1.1.1 = r y.1 ∧ (Φ y).1.2 = S.projection (r y.1) (S.value y.1) := by
  classical
  obtain ⟨W₀, r, hW₀, hZW, hWD, hr, hrZ, hrz⟩ := S.exists_retraction
  have hP (y : E) (hy : y ∈ W₀) :
      S.projection (r y) (S.projection (r y) (S.value y)) = S.projection (r y) (S.value y) :=
    DFunLike.congr_fun (S.projection_idem _ (hrZ y hy).1) (S.value y)
  let Φ : W₀ → S.TotalSpace := fun y =>
    ⟨(⟨r y.1, hrZ y.1 y.2⟩, S.projection (r y.1) (S.value y.1)), hP y.1 y.2⟩
  have hrc : Continuous fun y : W₀ => r y.1 := hr.continuousOn.domRestrict
  have hΦc : Continuous Φ := by
    refine Continuous.subtype_mk (Continuous.prodMk (hrc.subtype_mk _) ?_) _
    refine Continuous.clm_apply ?_ ?_
    · exact S.contDiffOn_projection.continuousOn.comp_continuous hrc fun y => (hrZ y.1 y.2).1
    · exact S.contDiffOn_value.continuousOn.comp_continuous continuous_subtype_val
        fun y => hWD y.2
  have hlocal (z : S.ZeroSet) : ∃ O : Set W₀, IsOpen O ∧ (⟨z.1, hZW z⟩ : W₀) ∈ O ∧ InjOn Φ O ∧
      ∀ O' ⊆ O, IsOpen O' → IsOpen (Φ '' O') := by
    let z₀ : W₀ := ⟨z.1, hZW z⟩
    have hval : S.value z.1 = 0 := z.2.2
    let Ψ : E → (Fin n → ℝ) × S.fibre z := fun y =>
      ((S.chartMap z (r y)).2, S.fibreMap z (S.projection (r y) (S.value y)))
    have hzW : W₀ ∈ 𝓝 z.1 := hW₀.mem_nhds (hZW z)
    have hrd : ContDiffAt ℝ ∞ r z.1 := hr.contDiffAt hzW
    have hvd : ContDiffAt ℝ ∞ S.value z.1 :=
      S.contDiffOn_value.contDiffAt (S.isOpen_domain.mem_nhds z.2.1)
    have hPd : ContDiffAt ℝ ∞ (fun y => S.projection (r y)) z.1 := by
      have h : ContDiffAt ℝ ∞ S.projection (r z.1) := by
        rw [hrz]
        exact S.contDiffOn_projection.contDiffAt (S.isOpen_domain.mem_nhds z.2.1)
      exact h.comp z.1 hrd
    have h1 : ContDiffAt ℝ ∞ (fun y => (S.chartMap z (r y)).2) z.1 :=
      (S.complement z).contDiff.contDiffAt.comp z.1 (hrd.sub contDiffAt_const)
    have h2 : ContDiffAt ℝ ∞ (fun y => S.fibreMap z (S.projection (r y) (S.value y))) z.1 :=
      (S.fibreMap z).contDiff.contDiffAt.comp z.1 (hPd.clm_apply hvd)
    have hΨ : ContDiffAt ℝ ∞ Ψ z.1 := h1.prodMk h2
    let dr := fderiv ℝ r z.1
    let D := fderiv ℝ (S.coordinate z) z.1
    let c := S.complement z
    have hdr : HasFDerivAt r dr z.1 := (hrd.differentiableAt (by simp)).hasFDerivAt
    have hd1 : HasFDerivAt (fun y => (S.chartMap z (r y)).2) (c.comp dr) z.1 :=
      c.hasFDerivAt.comp z.1 (hdr.sub_const z.1)
    have hdv : HasFDerivAt S.value (fderiv ℝ S.value z.1) z.1 :=
      (hvd.differentiableAt (by simp)).hasFDerivAt
    have hd2 : HasFDerivAt (fun y => S.fibreMap z (S.projection (r y) (S.value y))) D z.1 := by
      have h := (S.fibreMap z).hasFDerivAt.comp z.1
        (((hPd.differentiableAt (by simp)).hasFDerivAt).clm_apply hdv)
      have hD : HasFDerivAt (S.coordinate z) ((S.fibreMap z).comp (fderiv ℝ S.value z.1)) z.1 :=
        (S.fibreMap z).hasFDerivAt.comp z.1 hdv
      refine h.congr_fderiv ?_
      rw [show D = (S.fibreMap z).comp (fderiv ℝ S.value z.1) from hD.fderiv]
      refine ContinuousLinearMap.ext fun u => Subtype.ext ?_
      change S.projection z.1 (S.projection (r z.1) (fderiv ℝ S.value z.1 u) +
        fderiv ℝ (fun y => S.projection (r y)) z.1 u (S.value z.1)) =
        S.projection z.1 (fderiv ℝ S.value z.1 u)
      rw [hval, map_zero, add_zero, hrz]
      exact DFunLike.congr_fun (S.projection_idem _ z.2.1) _
    have hd : HasFDerivAt Ψ ((c.comp dr).prod D) z.1 := hd1.prodMk hd2
    have hzz : S.localChart z z.1 = (0, 0) := by
      change (S.coordinate z z.1, S.complement z (z.1 - z.1)) = (0, 0)
      rw [sub_self, map_zero]
      refine Prod.ext ?_ rfl
      change S.fibreMap z (S.value z.1) = 0
      rw [hval, map_zero]
    have h00 : ((0 : S.fibre z), (0 : Fin n → ℝ)) ∈ (S.localChart z).target :=
      hzz ▸ (S.localChart z).map_source (S.mem_localChart_source z)
    have hsz : (S.localChart z).symm (0, 0) = z.1 := by
      rw [← hzz, (S.localChart z).left_inv (S.mem_localChart_source z)]
    let J : (Fin n → ℝ) →L[ℝ] E :=
      ((S.centerEquiv z).symm : (S.fibre z × (Fin n → ℝ)) →L[ℝ] E).comp
        (ContinuousLinearMap.inr ℝ (S.fibre z) (Fin n → ℝ))
    have hg : HasFDerivAt (fun u => (S.localChart z).symm (0, u)) J 0 := by
      have h : HasFDerivAt (S.localChart z).symm
          ((S.centerEquiv z).symm : (S.fibre z × (Fin n → ℝ)) →L[ℝ] E) (0, 0) := by
        refine (S.localChart z).hasFDerivAt_symm h00 ?_
        rw [hsz]
        exact S.hasFDerivAt_chartMap z z.2.1
      exact h.comp (0 : Fin n → ℝ) (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : S.fibre z) 0)
    have hdrJ : dr.comp J = J := by
      have h1 : HasFDerivAt (fun u => r ((S.localChart z).symm (0, u))) (dr.comp J) 0 := by
        have h : HasFDerivAt r dr ((S.localChart z).symm (0, 0)) := by rwa [hsz]
        exact h.comp (0 : Fin n → ℝ) hg
      have h2 : HasFDerivAt (fun u => r ((S.localChart z).symm (0, u))) J 0 := by
        refine hg.congr_of_eventuallyEq ?_
        have hev : ∀ᶠ u in 𝓝 (0 : Fin n → ℝ),
            ((0 : S.fibre z), u) ∈ (S.localChart z).target :=
          ((S.localChart z).open_target.preimage (Continuous.prodMk_right _)).mem_nhds h00
        filter_upwards [hev] with u hu
        exact hrz ⟨_, S.symm_zero_mem z hu⟩
      exact h1.unique h2
    have hinj : Injective ((c.comp dr).prod D) := by
      refine (injective_iff_map_eq_zero _).mpr fun h hh => ?_
      have h1 : c (dr h) = 0 := congrArg Prod.fst hh
      have h2 : D h = 0 := congrArg Prod.snd hh
      have hce : S.centerEquiv z h = (D h, c h) := rfl
      have hJ : J (c h) = h := by
        change (S.centerEquiv z).symm (0, c h) = h
        rw [← h2, ← hce, ContinuousLinearEquiv.symm_apply_apply]
      have hdrh : dr h = h := by
        have e := DFunLike.congr_fun hdrJ (c h)
        change dr (J (c h)) = J (c h) at e
        rwa [hJ] at e
      rw [hdrh] at h1
      have h3 : S.centerEquiv z h = 0 := by
        rw [hce, h1, h2]
        rfl
      exact (S.centerEquiv z).injective (h3.trans (map_zero _).symm)
    have hdim : finrank ℝ E = finrank ℝ ((Fin n → ℝ) × S.fibre z) := by
      have hk : finrank ℝ (S.fibre z) = k := S.finrank_range z.1 z.2.1
      rw [finrank_prod, finrank_fin_fun, hk, S.finrank_domain]
    let L : E ≃L[ℝ] (Fin n → ℝ) × S.fibre z :=
      (LinearEquiv.ofBijective ((c.comp dr).prod D : E →ₗ[ℝ] (Fin n → ℝ) × S.fibre z)
        ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (f := ((c.comp dr).prod D : E →ₗ[ℝ] (Fin n → ℝ) × S.fibre z)) hdim).mp
            hinj⟩).toContinuousLinearEquiv
    have hdL : HasFDerivAt Ψ (L : E →L[ℝ] (Fin n → ℝ) × S.fibre z) z.1 := hd
    let ψ := hΨ.toOpenPartialHomeomorph Ψ (f' := L) hdL (by simp)
    have hψz : z.1 ∈ ψ.source := hΨ.mem_toOpenPartialHomeomorph_source hdL (by simp)
    let χ : S.TotalSpace → (Fin n → ℝ) × S.fibre z := fun p =>
      (S.zeroChart z p.1.1, S.fibreMap z p.1.2)
    have hχc : ContinuousOn χ (S.sheet z) := by
      refine ContinuousOn.prodMk ?_
        ((S.fibreMap z).continuous.comp (continuous_snd.comp continuous_subtype_val)).continuousOn
      exact (S.zeroChart z).continuousOn.comp
        (continuous_fst.comp continuous_subtype_val).continuousOn fun p hp => hp.1
    have hχi : InjOn χ (S.sheet z) := by
      intro p hp p' hp' e
      have e1 : p.1.1 = p'.1.1 := (S.zeroChart z).injOn hp.1 hp'.1 (congrArg Prod.fst e)
      refine Subtype.ext (Prod.ext e1 (sub_eq_zero.mp ?_))
      refine eq_zero_of_projection (P := S.projection p.1.1.1) (Q := S.projection z.1) hp.2 ?_ ?_
      · have h' : S.projection p.1.1.1 p'.1.2 = p'.1.2 := by
          rw [e1]
          exact p'.2
        rw [map_sub, p.2, h']
      · have h' : S.projection z.1 p.1.2 = S.projection z.1 p'.1.2 :=
          congrArg (fun a => (a.2 : V)) e
        rw [map_sub, h', sub_self]
    let O : Set W₀ := (Subtype.val ⁻¹' ψ.source) ∩ Φ ⁻¹' S.sheet z
    have hO : IsOpen O :=
      (ψ.open_source.preimage continuous_subtype_val).inter ((S.isOpen_sheet z).preimage hΦc)
    have hzΦ : (Φ z₀).1.1 = z := Subtype.ext (hrz z)
    have hzO : z₀ ∈ O := by
      refine ⟨hψz, ?_, ?_⟩
      · rw [hzΦ]
        exact S.mem_localChart_source z
      · rw [hzΦ, sub_self, norm_zero]
        exact one_pos
    have hχΦ (y : W₀) : χ (Φ y) = ψ y.1 := rfl
    have hΦi : InjOn Φ O := by
      intro y hy y' hy' e
      refine Subtype.ext (ψ.injOn hy.1 hy'.1 ?_)
      rw [← hχΦ, ← hχΦ, e]
    refine ⟨O, hO, hzO, hΦi, fun O' hO' hO'o => ?_⟩
    have himg : Φ '' O' = S.sheet z ∩ χ ⁻¹' (ψ '' (Subtype.val '' O')) := by
      ext p
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨(hO' hy).2, y.1, mem_image_of_mem _ hy, (hχΦ y).symm⟩
      · rintro ⟨hp, _, ⟨y, hy, rfl⟩, e⟩
        refine ⟨y, hy, hχi (hO' hy).2 hp ?_⟩
        rw [hχΦ]
        exact e
    rw [himg]
    refine hχc.isOpen_inter_preimage (S.isOpen_sheet z)
      (ψ.isOpen_image_of_subset_source (hW₀.isOpenMap_subtype_val _ hO'o) ?_)
    rintro _ ⟨y, hy, rfl⟩
    exact (hO' hy).1
  choose O hO hzO hOi hOm using hlocal
  let Z : Set W₀ := Subtype.val ⁻¹' range (Subtype.val : S.ZeroSet → E)
  have hZc : IsCompact Z := by
    have e : Z = range fun z : S.ZeroSet => (⟨z.1, hZW z⟩ : W₀) := by
      ext y
      constructor
      · rintro ⟨z, hz⟩
        exact ⟨z, Subtype.ext hz⟩
      · rintro ⟨z, rfl⟩
        exact ⟨z, rfl⟩
    rw [e]
    exact isCompact_range (continuous_subtype_val.subtype_mk _)
  have hΦZ : InjOn Φ Z := by
    rintro y ⟨z, hz⟩ y' ⟨z', hz'⟩ e
    have h1 : (Φ y).1.1.1 = (Φ y').1.1.1 := congrArg (fun p => p.1.1.1) e
    change r y.1 = r y'.1 at h1
    rw [← hz, ← hz', hrz, hrz] at h1
    exact Subtype.ext (hz.symm.trans (h1.trans hz'))
  have : T2Space S.TotalSpace := inferInstance
  obtain ⟨t, ht, hti⟩ := hΦZ.exists_mem_nhdsSet hZc (fun y _ => hΦc.continuousAt) (by
    rintro y ⟨z, hz⟩
    have e : y = ⟨z.1, hZW z⟩ := Subtype.ext hz.symm
    exact ⟨O z, (hO z).mem_nhds (e ▸ hzO z), hOi z⟩)
  obtain ⟨U, hU, hZU, hUt⟩ := mem_nhdsSet_iff_exists.mp ht
  let Wl : Set W₀ := U ∩ ⋃ z, O z
  have hWl : IsOpen Wl := hU.inter (isOpen_iUnion hO)
  let W : Set E := Subtype.val '' Wl
  have hW : IsOpen W := hW₀.isOpenMap_subtype_val _ hWl
  have hWW : W ⊆ W₀ := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  have hZW' (z : S.ZeroSet) : z.1 ∈ W :=
    ⟨⟨z.1, hZW z⟩, ⟨hZU ⟨z, rfl⟩, mem_iUnion.mpr ⟨z, hzO z⟩⟩, rfl⟩
  have hmem (y : W) : (⟨y.1, hWW y.2⟩ : W₀) ∈ Wl := by
    obtain ⟨y', hy', e⟩ := y.2
    have e' : (⟨y.1, hWW y.2⟩ : W₀) = y' := Subtype.ext e.symm
    rw [e']
    exact hy'
  let incl : W → W₀ := fun y => ⟨y.1, hWW y.2⟩
  have hinc : Continuous incl := continuous_subtype_val.subtype_mk _
  refine ⟨W, r, hW, hZW', hWW.trans hWD, hr.continuousOn.mono hWW, hrz, fun y => Φ (incl y),
    ?_, fun y => ⟨rfl, rfl⟩⟩
  refine .of_continuous_injective_isOpenMap (hΦc.comp hinc) (fun y y' e => ?_) fun U' hU' => ?_
  · have h := hti (hUt (hmem y).1) (hUt (hmem y').1) e
    exact Subtype.ext (congrArg (fun a : W₀ => a.1) h)
  · have e : (fun y => Φ (incl y)) '' U' = ⋃ z, Φ '' ((incl '' U') ∩ O z) := by
      ext p
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨z, hz⟩ := mem_iUnion.mp (hmem y).2
        exact mem_iUnion.mpr ⟨z, incl y, ⟨mem_image_of_mem _ hy, hz⟩, rfl⟩
      · intro hp
        obtain ⟨z, _, ⟨⟨y, hy, rfl⟩, -⟩, rfl⟩ := mem_iUnion.mp hp
        exact ⟨y, hy, rfl⟩
    rw [e]
    have hio : IsOpen (incl '' U') := by
      have e' : incl '' U' = Subtype.val ⁻¹' (Subtype.val '' U') := by
        ext a
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨y, hy, rfl⟩
        · rintro ⟨y, hy, h⟩
          exact ⟨y, hy, Subtype.ext h⟩
      rw [e']
      exact (hW.isOpenMap_subtype_val _ hU').preimage continuous_subtype_val
    exact isOpen_iUnion fun z => hOm z _ inter_subset_right (hio.inter (hO z))

end Novikov.RegularSection
