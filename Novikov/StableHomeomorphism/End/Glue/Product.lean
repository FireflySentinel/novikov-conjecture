module

public import Novikov.StableHomeomorphism.End.Glue.Flow
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric
open Novikov.SmoothCobordism
open scoped Manifold ContDiff

namespace Novikov.EndGlue

universe u

theorem derivWithin_ne_zero_of_apply_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} (hV : IsOpen V) {J I : Set ℝ} {k : E × ℝ → ℝ} {v₀ : E} {t₀ : ℝ} (hv₀ : v₀ ∈ V)
    (ht₀ : t₀ ∈ J) (hk : DifferentiableWithinAt ℝ k (V ×ˢ J) (v₀, t₀))
    (hk0 : ∀ v ∈ V, k (v, t₀) = 0) {x : ℝ → E} {h : ℝ → ℝ} (hI : UniqueDiffWithinAt ℝ I 0)
    (h0I : (0 : ℝ) ∈ I) (hx : DifferentiableWithinAt ℝ x I 0)
    (hh : DifferentiableWithinAt ℝ h I 0) (hx0 : x 0 = v₀) (hh0 : h 0 = t₀)
    (hmem : ∀ s ∈ I, (x s, h s) ∈ V ×ˢ J) (hkxh : ∀ s ∈ I, k (x s, h s) = s) :
    derivWithin h I 0 ≠ 0 := by
  set D := fderivWithin ℝ k (V ×ˢ J) (v₀, t₀) with hD
  have hDk : HasFDerivWithinAt k D (V ×ˢ J) (v₀, t₀) := hk.hasFDerivWithinAt
  have hleft : ∀ u : E, D (u, 0) = 0 := by
    have h1 : HasFDerivWithinAt (fun v => (v, t₀)) (ContinuousLinearMap.inl ℝ E ℝ) V v₀ :=
      (hasFDerivAt_prodMk_left v₀ t₀).hasFDerivWithinAt
    have h2 : HasFDerivAt (fun v => k (v, t₀)) (D.comp (ContinuousLinearMap.inl ℝ E ℝ)) v₀ :=
      (hDk.comp v₀ h1 fun v hv => mk_mem_prod hv ht₀).hasFDerivAt (hV.mem_nhds hv₀)
    have h3 : HasFDerivAt (fun v => k (v, t₀)) (0 : E →L[ℝ] ℝ) v₀ := by
      refine (hasFDerivAt_const (0 : ℝ) v₀).congr_of_eventuallyEq ?_
      filter_upwards [hV.mem_nhds hv₀] with v hv using hk0 v hv
    intro u
    exact DFunLike.congr_fun (h2.unique h3) u
  intro hd
  have h1 : HasDerivWithinAt (fun s => (x s, h s)) (derivWithin x I 0, derivWithin h I 0) I 0 :=
    hx.hasDerivWithinAt.prodMk hh.hasDerivWithinAt
  have hbase : (x 0, h 0) = (v₀, t₀) := by rw [hx0, hh0]
  have h2 : HasDerivWithinAt (fun s => k (x s, h s)) (D (derivWithin x I 0, derivWithin h I 0))
      I 0 := by
    rw [← hbase] at hDk
    exact hDk.comp_hasDerivWithinAt 0 h1 hmem
  have h3 : HasDerivWithinAt (fun s => k (x s, h s)) 1 I 0 :=
    (hasDerivWithinAt_id (0 : ℝ) I).congr hkxh (hkxh 0 h0I)
  have h4 := hI.eq_deriv _ h2 h3
  rw [hd, hleft] at h4
  exact zero_ne_one h4

variable {m : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (Fin (m + 2) → ℝ) W]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Fin (m + 1) → ℝ) N]
  [IsManifold (closedModel (m + 1)) ∞ N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin (m + 1) → ℝ) M]
  [IsManifold (closedModel (m + 1)) ∞ M]

theorem contDiffOn_chart_prod {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} {P : Type*} [TopologicalSpace P]
    [ChartedSpace H' P] {f : M × ℝ → P} {T : Set ℝ}
    (hf : ContMDiffOn ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) J ∞ f (univ ×ˢ T)) (p : M)
    {g : P → ℝ} {O : Set P} (hg : ContMDiffOn J 𝓘(ℝ, ℝ) ∞ g O) {V : Set (Fin (m + 1) → ℝ)}
    (hV : V ⊆ (chartAt (Fin (m + 1) → ℝ) p).target)
    (hmap : ∀ v ∈ V, ∀ t ∈ T, f ((chartAt (Fin (m + 1) → ℝ) p).symm v, t) ∈ O) :
    ContDiffOn ℝ ∞ (fun z : (Fin (m + 1) → ℝ) × ℝ =>
      g (f ((chartAt (Fin (m + 1) → ℝ) p).symm z.1, z.2))) (V ×ˢ T) := by
  have h1 : ContMDiffOn ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ))
      ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : (Fin (m + 1) → ℝ) × ℝ => ((chartAt (Fin (m + 1) → ℝ) p).symm z.1, z.2))
      (V ×ˢ T) :=
    (contMDiffOn_chart_symm.comp contMDiffOn_fst fun z hz => hV hz.1).prodMk contMDiffOn_snd
  have h2 := hg.comp (hf.comp h1 fun z hz => ⟨mem_univ _, hz.2⟩) fun z hz => hmap _ hz.1 _ hz.2
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2
  exact contMDiffOn_iff_contDiffOn.1 h2

omit [IsManifold (closedModel (m + 1)) ∞ N] in
theorem derivWithin_pos_of_product {β : N × ℝ → W}
    (hβ : IsSmoothOpenEmbedding ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) (closedModel (m + 2)) β)
    {G : M × ℝ → W}
    (hG : ContMDiffOn ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) (closedModel (m + 2)) ∞ G
      (univ ×ˢ Icc 0 1))
    {x : N × ℝ → M} {h : N × ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hx : ContMDiffOn ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) (closedModel (m + 1)) ∞ x
      (univ ×ˢ Icc 0 ε))
    (hh : ContMDiffOn ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ h (univ ×ˢ Icc 0 ε))
    (hGx : ∀ q, ∀ s ∈ Icc 0 ε, G (x (q, s), h (q, s)) = β (q, s))
    (h01 : ∀ q, ∀ s ∈ Icc 0 ε, h (q, s) ∈ Icc (0 : ℝ) 1)
    (hG0 : ∀ p, G (p, 0) ∈ range fun q => β (q, 0)) (h0 : ∀ q, h (q, 0) = 0) (q : N) :
    0 < derivWithin (fun s => h (q, s)) (Icc 0 ε) 0 := by
  have : Nonempty (N × ℝ) := ⟨(q, 0)⟩
  set B := hβ.isOpenEmbedding.toOpenPartialHomeomorph β with hB
  have hBl : ∀ z, B.symm (β z) = z := fun z =>
    hβ.isOpenEmbedding.toOpenPartialHomeomorph_left_inv β
  have h0ε : (0 : ℝ) ∈ Icc 0 ε := left_mem_Icc.2 hε.le
  set p := x (q, 0) with hp
  have hGp : G (p, 0) = β (q, 0) := by
    have := hGx q 0 h0ε
    rwa [h0] at this
  have hev : ∀ᶠ z in 𝓝 p ×ˢ 𝓝[Icc 0 1] (0 : ℝ), G z ∈ range β := by
    have h1 : ContinuousWithinAt G (univ ×ˢ Icc 0 1) (p, 0) :=
      hG.continuousOn (p, 0) ⟨mem_univ _, left_mem_Icc.2 zero_le_one⟩
    have h2 := h1.eventually (hβ.isOpenEmbedding.isOpen_range.mem_nhds
      (show G (p, 0) ∈ range β from hGp ▸ mem_range_self _))
    rwa [nhdsWithin_prod_eq, nhdsWithin_univ] at h2
  obtain ⟨U, hU, T, hT, hUT⟩ := mem_prod_iff.1 hev
  obtain ⟨δ, hδ, hδT⟩ := Metric.mem_nhdsWithin_iff.1 hT
  set d := min (δ / 2) 1 with hd
  have hd0 : 0 < d := lt_min (by linarith) one_pos
  have hdT : Icc 0 d ⊆ T := fun t ht => by
    refine hδT ⟨?_, ht.1, ht.2.trans (min_le_right _ _)⟩
    rw [mem_ball_zero_iff, Real.norm_of_nonneg ht.1]
    exact ht.2.trans_lt ((min_le_left _ _).trans_lt (by linarith))
  set e := chartAt (Fin (m + 1) → ℝ) p with he
  have hep : p ∈ e.source := mem_chart_source _ _
  set V := e.target ∩ e.symm ⁻¹' interior U with hV
  have hVo : IsOpen V := e.isOpen_inter_preimage_symm isOpen_interior
  have hvV : e p ∈ V := ⟨e.map_source hep, by
    rw [mem_preimage, e.left_inv hep]
    exact mem_interior_iff_mem_nhds.2 hU⟩
  have hrange : ∀ v ∈ V, ∀ t ∈ Icc 0 d, G (e.symm v, t) ∈ range β := fun v hv t ht =>
    hUT (show (e.symm v, t) ∈ U ×ˢ T from ⟨interior_subset hv.2, hdT ht⟩)
  set k : (Fin (m + 1) → ℝ) × ℝ → ℝ := fun z => (B.symm (G (e.symm z.1, z.2))).2 with hk
  have hks : ContDiffOn ℝ ∞ k (V ×ˢ Icc 0 d) := by
    have hsnd : ContMDiffOn (closedModel (m + 2)) 𝓘(ℝ, ℝ) ∞ (fun y => (B.symm y).2)
        (range β) :=
      contMDiff_snd.comp_contMDiffOn (contMDiffOn_symm_of_isSmoothOpenEmbedding hβ)
    exact contDiffOn_chart_prod (hG.mono (prod_mono Subset.rfl
      (Icc_subset_Icc le_rfl (min_le_right _ _)))) p hsnd inter_subset_left hrange
  have hk0 : ∀ v ∈ V, k (v, 0) = 0 := fun v _ => by
    obtain ⟨q', hq'⟩ := hG0 (e.symm v)
    change (B.symm (G (e.symm v, 0))).2 = 0
    rw [← hq', hBl]
  have hcurve : ContinuousOn (fun s => (x (q, s), h (q, s))) (Icc 0 ε) := by
    have h1 : ContinuousOn (fun s : ℝ => (q, s)) (Icc 0 ε) :=
      (continuous_const.prodMk continuous_id).continuousOn
    exact (hx.continuousOn.comp h1 fun s hs => ⟨mem_univ _, hs⟩).prodMk
      (hh.continuousOn.comp h1 fun s hs => ⟨mem_univ _, hs⟩)
  have hnear : ∀ᶠ s in 𝓝[Icc 0 ε] (0 : ℝ),
      x (q, s) ∈ e.source ∩ interior U ∧ h (q, s) < d := by
    have h1 := hcurve 0 h0ε
    have h2 : (e.source ∩ interior U) ×ˢ Iio d ∈ 𝓝 (x (q, 0), h (q, 0)) := by
      rw [h0]
      exact prod_mem_nhds ((e.open_source.inter isOpen_interior).mem_nhds
        ⟨hep, mem_interior_iff_mem_nhds.2 hU⟩) (Iio_mem_nhds hd0)
    exact h1.eventually h2
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhdsWithin_iff.1 hnear
  set c := min (r / 2) ε with hc
  have hc0 : 0 < c := lt_min (by linarith) hε
  have hI : Icc 0 c ⊆ Icc 0 ε := Icc_subset_Icc le_rfl (min_le_right _ _)
  have hgood : ∀ s ∈ Icc 0 c, x (q, s) ∈ e.source ∩ interior U ∧ h (q, s) < d := fun s hs => by
    refine hrsub ⟨?_, hI hs⟩
    rw [mem_ball_zero_iff, Real.norm_of_nonneg hs.1]
    exact hs.2.trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have h0c : (0 : ℝ) ∈ Icc 0 c := left_mem_Icc.2 hc0.le
  have hu : UniqueDiffWithinAt ℝ (Icc 0 c) 0 := uniqueDiffOn_Icc hc0 0 h0c
  have hxs : ContMDiffOn 𝓘(ℝ, ℝ) ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) ∞ (fun s : ℝ => (q, s))
      (Icc 0 c) := contMDiffOn_const.prodMk contMDiffOn_id
  have hxd : DifferentiableWithinAt ℝ (fun s => e (x (q, s))) (Icc 0 c) 0 := by
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ) (closedModel (m + 1)) ∞ (fun s => x (q, s)) (Icc 0 c) :=
      hx.comp hxs fun s hs => ⟨mem_univ _, hI hs⟩
    have h2 : ContMDiffOn 𝓘(ℝ, ℝ) (closedModel (m + 1)) ∞ (fun s => e (x (q, s))) (Icc 0 c) :=
      contMDiffOn_chart.comp h1 fun s hs => (hgood s hs).1.1
    exact (contMDiffOn_iff_contDiffOn.1 h2 0 h0c).differentiableWithinAt (by simp)
  have hhd : DifferentiableWithinAt ℝ (fun s => h (q, s)) (Icc 0 c) 0 := by
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s => h (q, s)) (Icc 0 c) :=
      hh.comp hxs fun s hs => ⟨mem_univ _, hI hs⟩
    exact (contMDiffOn_iff_contDiffOn.1 h1 0 h0c).differentiableWithinAt (by simp)
  have hne : derivWithin (fun s => h (q, s)) (Icc 0 c) 0 ≠ 0 := by
    refine derivWithin_ne_zero_of_apply_eq (k := k) (x := fun s => e (x (q, s))) hVo
      (J := Icc 0 d) hvV (left_mem_Icc.2 hd0.le)
      ((hks (e p, 0) ⟨hvV, left_mem_Icc.2 hd0.le⟩).differentiableWithinAt (by simp)) hk0 hu h0c
      hxd hhd rfl (h0 q) (fun s hs => ?_) fun s hs => ?_
    · refine ⟨⟨e.map_source (hgood s hs).1.1, ?_⟩, (h01 q s (hI hs)).1, (hgood s hs).2.le⟩
      rw [mem_preimage, e.left_inv (hgood s hs).1.1]
      exact (hgood s hs).1.2
    · change (B.symm (G (e.symm (e (x (q, s))), h (q, s)))).2 = s
      rw [e.left_inv (hgood s hs).1.1, hGx q s (hI hs), hBl]
  have hnonneg : 0 ≤ derivWithin (fun s => h (q, s)) (Icc 0 c) 0 := by
    have ht := hasDerivWithinAt_iff_tendsto_slope.1 hhd.hasDerivWithinAt
    have : (𝓝[Icc 0 c \ {0}] (0 : ℝ)).NeBot := by
      rw [Icc_sdiff_left]
      exact left_nhdsWithin_Ioc_neBot hc0
    refine ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun s hs => ?_)
    rw [slope_def_field, h0, sub_zero, sub_zero]
    exact div_nonneg (h01 q s (hI hs.1)).1 hs.1.1
  have heq : derivWithin (fun s => h (q, s)) (Icc 0 c) 0 =
      derivWithin (fun s => h (q, s)) (Icc 0 ε) 0 := by
    refine derivWithin_congr_set ?_
    have h1 : Iio c ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hc0
    filter_upwards [h1] with s hs
    exact propext ⟨fun h => hI h, fun h => ⟨h.1, hs.le⟩⟩
  rw [← heq]
  exact lt_of_le_of_ne hnonneg hne.symm

theorem exists_le_deriv_of_derivWithin_pos [CompactSpace N] {h : N × ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hh : ContMDiffOn ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ h (univ ×ˢ Icc 0 ε))
    (hpos : ∀ q, 0 < derivWithin (fun s => h (q, s)) (Icc 0 ε) 0) :
    ∃ δ > (0 : ℝ), δ ≤ ε ∧ ∃ κ > (0 : ℝ), ∀ q, ∀ s ∈ Ioo 0 δ,
      κ ≤ deriv (fun s => h (q, s)) s := by
  have h0ε : (0 : ℝ) ∈ Icc 0 ε := left_mem_Icc.2 hε.le
  have hloc : ∀ q₀ : N, ∃ U ∈ 𝓝 q₀, ∃ δ > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ q ∈ U, ∀ s ∈ Ioo 0 δ,
      s < ε → κ ≤ deriv (fun s => h (q, s)) s := by
    intro q₀
    set e := chartAt (Fin (m + 1) → ℝ) q₀ with he
    have he₀ : q₀ ∈ e.source := mem_chart_source _ _
    set H : (Fin (m + 1) → ℝ) × ℝ → ℝ := fun z => h (e.symm z.1, z.2) with hH
    set T := e.target ×ˢ Icc (0 : ℝ) ε with hT
    have hHs : ContDiffOn ℝ ∞ H T := by
      exact contDiffOn_chart_prod (J := 𝓘(ℝ, ℝ)) (g := id) (O := univ) (f := h) hh q₀
        contMDiffOn_id Subset.rfl fun _ _ _ _ => mem_univ _
    have huT : UniqueDiffOn ℝ T := e.open_target.uniqueDiffOn.prod (uniqueDiffOn_Icc hε)
    set g := fun z => fderivWithin ℝ H T z (0, 1) with hg
    have hgc : ContinuousOn g T :=
      (hHs.continuousOn_fderivWithin huT (by simp)).clm_apply continuousOn_const
    have hslice : ∀ v ∈ e.target, ∀ s ∈ Icc 0 ε,
        HasDerivWithinAt (fun r => h (e.symm v, r)) (g (v, s)) (Icc 0 ε) s := by
      intro v hv s hs
      have h1 : HasFDerivWithinAt H (fderivWithin ℝ H T (v, s)) T (v, s) :=
        ((hHs (v, s) ⟨hv, hs⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
      exact h1.comp_hasDerivWithinAt s
        ((hasDerivWithinAt_const s (Icc 0 ε) v).prodMk (hasDerivWithinAt_id s (Icc 0 ε)))
        fun r hr => ⟨hv, hr⟩
    have hv₀ : e q₀ ∈ e.target := e.map_source he₀
    have hg₀ : 0 < g (e q₀, 0) := by
      have h1 := (hslice (e q₀) hv₀ 0 h0ε).derivWithin (uniqueDiffOn_Icc hε 0 h0ε)
      rw [e.left_inv he₀] at h1
      rw [← h1]
      exact hpos q₀
    have hev : ∀ᶠ z in 𝓝[T] (e q₀, (0 : ℝ)), g (e q₀, 0) / 2 < g z :=
      (hgc (e q₀, 0) ⟨hv₀, h0ε⟩).eventually (lt_mem_nhds (by linarith))
    obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
    refine ⟨e.source ∩ e ⁻¹' ball (e q₀) r,
      (e.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨he₀, mem_ball_self hr⟩, r, hr,
      g (e q₀, 0) / 2, by linarith, fun q hq s hs hsε => ?_⟩
    have hv : e q ∈ e.target := e.map_source hq.1
    have h1 : g (e q₀, 0) / 2 < g (e q, s) := by
      refine hrsub ⟨?_, hv, hs.1.le, hsε.le⟩
      rw [← ball_prod_same]
      refine ⟨hq.2, ?_⟩
      rw [mem_ball_zero_iff, Real.norm_of_nonneg hs.1.le]
      exact hs.2
    have h2 := (hslice (e q) hv s ⟨hs.1.le, hsε.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hsε)
    rw [e.left_inv hq.1] at h2
    rw [h2.deriv]
    exact h1.le
  choose U hU δ hδ κ hκ hb using hloc
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover U fun q _ => hU q
  have aux : ∀ s : Finset N, ∃ d > (0 : ℝ), ∃ k > (0 : ℝ), d ≤ ε ∧ ∀ q ∈ s, d ≤ δ q ∧ k ≤ κ q := by
    classical
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨ε, hε, 1, one_pos, le_rfl, by simp⟩
    | insert a s _ ih =>
      obtain ⟨d, hd, k, hk, hdε, h⟩ := ih
      refine ⟨min d (δ a), lt_min hd (hδ a), min k (κ a), lt_min hk (hκ a),
        (min_le_left _ _).trans hdε, fun q hq => ?_⟩
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact ⟨min_le_right _ _, min_le_right _ _⟩
      · exact ⟨(min_le_left _ _).trans (h q hq).1, (min_le_left _ _).trans (h q hq).2⟩
  obtain ⟨d, hd, k, hk, hdε, h⟩ := aux t
  refine ⟨d, hd, hdε, k, hk, fun q s hs => ?_⟩
  have := ht (mem_univ q)
  simp only [mem_iUnion, exists_prop] at this
  obtain ⟨p, hp, hqp⟩ := this
  exact (h p hp).2.trans (hb p q hqp s ⟨hs.1, hs.2.trans_le (h p hp).1⟩ (hs.2.trans_le hdε))

theorem exists_le_deriv_of_product [CompactSpace N] {β : N × ℝ → W}
    (hβ : IsSmoothOpenEmbedding ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) (closedModel (m + 2)) β)
    {G : M × ℝ → W}
    (hG : ContMDiffOn ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) (closedModel (m + 2)) ∞ G
      (univ ×ˢ Icc 0 1))
    {x : N × ℝ → M} {h : N × ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hx : ContMDiffOn ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) (closedModel (m + 1)) ∞ x
      (univ ×ˢ Icc 0 ε))
    (hh : ContMDiffOn ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ h (univ ×ˢ Icc 0 ε))
    (hGx : ∀ q, ∀ s ∈ Icc 0 ε, G (x (q, s), h (q, s)) = β (q, s))
    (h01 : ∀ q, ∀ s ∈ Icc 0 ε, h (q, s) ∈ Icc (0 : ℝ) 1)
    (hG0 : ∀ p, G (p, 0) ∈ range fun q => β (q, 0)) (h0 : ∀ q, h (q, 0) = 0) :
    ∃ δ > (0 : ℝ), δ ≤ ε ∧ ∃ κ > (0 : ℝ), ∀ q, ∀ s ∈ Ioo 0 δ,
      κ ≤ deriv (fun s => h (q, s)) s :=
  exists_le_deriv_of_derivWithin_pos hε hh
    (derivWithin_pos_of_product hβ hG hε hx hh hGx h01 hG0 h0)

def bump (ε s : ℝ) : ℝ :=
  1 - Real.smoothTransition (4 / ε * s - 1) - Real.smoothTransition (4 / ε * -s - 1)

theorem contDiff_bump (ε : ℝ) : ContDiff ℝ ∞ (bump ε) :=
  (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))).sub
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_neg).sub contDiff_const))

theorem smoothTransition_bump_eq_zero {ε s : ℝ} (hε : 0 < ε) (hs : s ≤ ε / 4) :
    Real.smoothTransition (4 / ε * s - 1) = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ?_)
  rw [div_mul_eq_mul_div, div_le_one hε]
  linarith

theorem bump_of_abs_le {ε s : ℝ} (hε : 0 < ε) (hs : |s| ≤ ε / 4) : bump ε s = 1 := by
  rw [bump, smoothTransition_bump_eq_zero hε (abs_le.1 hs).2,
    smoothTransition_bump_eq_zero hε (show -s ≤ ε / 4 by linarith [(abs_le.1 hs).1]), sub_zero,
    sub_zero]

theorem bump_of_le_abs {ε s : ℝ} (hε : 0 < ε) (hs : ε / 2 ≤ |s|) : bump ε s = 0 := by
  have one : ∀ t : ℝ, ε / 2 ≤ t → Real.smoothTransition (4 / ε * t - 1) = 1 := fun t ht => by
    refine Real.smoothTransition.one_of_one_le ?_
    rw [le_sub_iff_add_le, div_mul_eq_mul_div, le_div_iff₀ hε]
    linarith
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h] at hs
    rw [bump, one s hs, smoothTransition_bump_eq_zero hε (show -s ≤ ε / 4 by linarith),
      sub_self, sub_zero]
  · rw [abs_of_nonpos h] at hs
    rw [bump, smoothTransition_bump_eq_zero hε (show s ≤ ε / 4 by linarith), one (-s) hs,
      sub_zero, sub_self]

theorem bump_eq_of_nonneg {ε s : ℝ} (hε : 0 < ε) (hs : 0 ≤ s) :
    bump ε s = 1 - Real.smoothTransition (4 / ε * s - 1) := by
  rw [bump, smoothTransition_bump_eq_zero hε (show -s ≤ ε / 4 by linarith), sub_zero]

theorem bump_eq_of_nonpos {ε s : ℝ} (hε : 0 < ε) (hs : s ≤ 0) :
    bump ε s = 1 - Real.smoothTransition (4 / ε * -s - 1) := by
  rw [bump, smoothTransition_bump_eq_zero hε (show s ≤ ε / 4 by linarith), sub_zero]

theorem bump_mem_Icc {ε : ℝ} (hε : 0 < ε) (s : ℝ) : bump ε s ∈ Icc (0 : ℝ) 1 := by
  rcases le_total 0 s with h | h
  · rw [bump_eq_of_nonneg hε h]
    exact ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  · rw [bump_eq_of_nonpos hε h]
    exact ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩

theorem deriv_bump_nonpos {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) : deriv (bump ε) s ≤ 0 := by
  have h : bump ε =ᶠ[𝓝 s] fun t => 1 - Real.smoothTransition (4 / ε * t - 1) := by
    filter_upwards [Ioi_mem_nhds hs] with t ht using bump_eq_of_nonneg hε (le_of_lt ht)
  rw [h.deriv_eq]
  refine Antitone.deriv_nonpos fun a b hab => sub_le_sub_left
    (Real.smoothTransition.monotone (sub_le_sub_right ?_ 1)) 1
  exact mul_le_mul_of_nonneg_left hab (div_nonneg (by norm_num) hε.le)

theorem deriv_bump_nonneg {ε s : ℝ} (hε : 0 < ε) (hs : s < 0) : 0 ≤ deriv (bump ε) s := by
  have h : bump ε =ᶠ[𝓝 s] fun t => 1 - Real.smoothTransition (4 / ε * -t - 1) := by
    filter_upwards [Iio_mem_nhds hs] with t ht using bump_eq_of_nonpos hε (le_of_lt ht)
  rw [h.deriv_eq]
  refine Monotone.deriv_nonneg fun a b hab => sub_le_sub_left
    (Real.smoothTransition.monotone (sub_le_sub_right ?_ 1)) 1
  exact mul_le_mul_of_nonneg_left (neg_le_neg hab) (div_nonneg (by norm_num) hε.le)

omit [IsManifold (closedModel (m + 1)) ∞ N] in
theorem contMDiff_extend [T2Space W] [CompactSpace N] {β : N × ℝ → W}
    (hβ : IsSmoothOpenEmbedding ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) (closedModel (m + 2)) β)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {c : ℝ} (hc : ∀ s, c ≤ |s| → g s = 0) :
    ContMDiff (closedModel (m + 2)) 𝓘(ℝ, ℝ) ∞ (extend β (fun p => g p.2) 0) := by
  intro x
  by_cases hx : x ∈ β '' (univ ×ˢ Icc (-c) c)
  · obtain ⟨p, -, rfl⟩ := hx
    have : Nonempty (N × ℝ) := ⟨p⟩
    set B := hβ.isOpenEmbedding.toOpenPartialHomeomorph β with hB
    have h1 : ContMDiffOn (closedModel (m + 2)) 𝓘(ℝ, ℝ) ∞ (fun y => g (B.symm y).2)
        (range β) :=
      hg.contMDiff.comp_contMDiffOn
        (contMDiff_snd.comp_contMDiffOn (contMDiffOn_symm_of_isSmoothOpenEmbedding hβ))
    have hn : range β ∈ 𝓝 (β p) := hβ.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self p)
    refine (h1.contMDiffAt hn).congr_of_eventuallyEq ?_
    filter_upwards [hn] with y hy
    obtain ⟨z, rfl⟩ := hy
    have h2 : B.symm (β z) = z := hβ.isOpenEmbedding.toOpenPartialHomeomorph_left_inv β
    rw [hβ.isOpenEmbedding.injective.extend_apply, h2]
  · have hK : IsCompact (β '' (univ ×ˢ Icc (-c) c)) :=
      (isCompact_univ.prod isCompact_Icc).image hβ.isOpenEmbedding.continuous
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
    by_cases h : ∃ z, β z = y
    · obtain ⟨z, rfl⟩ := h
      rw [hβ.isOpenEmbedding.injective.extend_apply]
      refine hc _ (le_of_lt (not_le.1 fun hle => hy ⟨z, ⟨mem_univ _, abs_le.1 hle⟩, rfl⟩))
    · rw [extend_apply' _ _ _ h]
      rfl

theorem mfderiv_ne_zero_of_comp {F : W → ℝ} {γ : ℝ → W} {s c : ℝ}
    (hF : MDifferentiableAt (closedModel (m + 2)) 𝓘(ℝ, ℝ) F (γ s))
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (closedModel (m + 2)) γ s) (h : HasDerivAt (F ∘ γ) c s)
    (hc : c ≠ 0) : mfderiv (closedModel (m + 2)) 𝓘(ℝ, ℝ) F (γ s) ≠ 0 := by
  intro h0
  have h1 := (hF.hasMFDerivAt.comp s hγ.hasMFDerivAt).mfderiv
  rw [h0, ContinuousLinearMap.zero_comp, mfderiv_eq_fderiv] at h1
  have h2 : fderiv ℝ (F ∘ γ) s 1 = 0 := DFunLike.congr_fun h1 (1 : ℝ)
  rw [fderiv_eq_smul_deriv, h.deriv, one_smul] at h2
  exact hc h2

theorem exists_diffeomorph_of_products [IsManifold (closedModel (m + 2)) ∞ W] [T2Space W]
    [SecondCountableTopology W] (S : ℤ → CompactManifold.{u} (closedModel (m + 1)))
    (β : ∀ i, S i × ℝ → W)
    (hβ : ∀ i, IsSmoothOpenEmbedding ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) (closedModel (m + 2))
      (β i))
    (side : ℤ → Set W) (hclosed : ∀ i, IsClosed (side i))
    (hmem : ∀ i p t, β i (p, t) ∈ side i ↔ 0 ≤ t)
    (hint : ∀ i p t, β i (p, t) ∈ interior (side i) ↔ 0 < t)
    (hbd : ∀ i x, x ∈ side i → x ∉ interior (side i) → ∃ p, β i (p, 0) = x)
    (hsub : ∀ i, side (i + 1) ⊆ interior (side i))
    (hcompact : ∀ i, IsCompact (side i \ interior (side (i + 1))))
    (hexh : ∀ x, ∃ i, x ∉ side i) (hcoexh : ∀ x, ∃ i, x ∈ side i)
    (G : ∀ i, S i × ℝ → W) (τ : ℤ → W → ℝ)
    (hG : ∀ i, ContMDiffOn ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) (closedModel (m + 2)) ∞ (G i)
      (univ ×ˢ Icc 0 1))
    (hτG : ∀ i p, ∀ t ∈ Icc (0 : ℝ) 1, τ i (G i (p, t)) = t)
    (hGτ : ∀ i, ∀ x ∈ side i \ interior (side (i + 1)),
      τ i x ∈ Icc (0 : ℝ) 1 ∧ ∃ p, G i (p, τ i x) = x)
    (hG0 : ∀ i p, G i (p, 0) ∈ range fun q => β i (q, 0))
    (hG1 : ∀ i j, j = i + 1 → ∀ p, G i (p, 1) ∈ range fun q => β j (q, 0))
    (hτ0 : ∀ i p, τ i (β i (p, 0)) = 0) (hτ1 : ∀ i j, j = i + 1 → ∀ p, τ i (β j (p, 0)) = 1)
    (hτ : ∀ i, ContMDiffOn (closedModel (m + 2)) 𝓘(ℝ, ℝ) ∞ (τ i)
      (interior (side i) \ side (i + 1)))
    (hlow : ∀ i, ∀ ε > (0 : ℝ),
      (∀ p, ∀ s ∈ Icc 0 ε, β i (p, s) ∈ side i \ interior (side (i + 1))) →
      ∃ x : S i × ℝ → S i,
        ContMDiffOn ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) (closedModel (m + 1)) ∞ x
          (univ ×ˢ Icc 0 ε) ∧
        ContMDiffOn ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (τ i ∘ β i)
          (univ ×ˢ Icc 0 ε) ∧
        ∀ p, ∀ s ∈ Icc 0 ε, G i (x (p, s), τ i (β i (p, s))) = β i (p, s))
    (hupp : ∀ i j, j = i + 1 → ∀ ε > (0 : ℝ),
      (∀ p, ∀ s ∈ Icc (-ε) 0, β j (p, s) ∈ side i \ interior (side (i + 1))) →
      ∃ x : S j × ℝ → S i,
        ContMDiffOn ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) (closedModel (m + 1)) ∞ x
          (univ ×ˢ Icc (-ε) 0) ∧
        ContMDiffOn ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (τ i ∘ β j)
          (univ ×ˢ Icc (-ε) 0) ∧
        ∀ p, ∀ s ∈ Icc (-ε) 0, G i (x (p, s), τ i (β j (p, s))) = β j (p, s)) :
    ∃ Φ : W ≃ₘ^∞⟮closedModel (m + 2), (closedModel (m + 1)).prod 𝓘(ℝ, ℝ)⟯ S 0 × ℝ,
      Φ ⁻¹' (univ ×ˢ Ici 0) = side 0 := by
  set L : ℤ → Set W := fun i => range fun p => β i (p, 0) with hL
  have hLc : ∀ i, IsCompact (L i) := fun i => isCompact_range
    ((hβ i).isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const))
  have hanti : Antitone side := antitone_int_of_succ_le fun i => (hsub i).trans interior_subset
  have hLs : ∀ i, L i ⊆ side i := by
    rintro i _ ⟨p, rfl⟩
    exact (hmem i p 0).2 le_rfl
  have hLi : ∀ i, ∀ x ∈ L i, x ∉ interior (side i) := by
    rintro i _ ⟨p, rfl⟩ h
    exact lt_irrefl _ ((hint i p 0).1 h)
  have hLn : ∀ i, ∀ x ∈ L i, x ∉ side (i + 1) := fun i x hx h => hLi i x hx (hsub i h)
  have hLp : ∀ i, L i ⊆ interior (side (i - 1)) := fun i x hx => by
    have h := hsub (i - 1)
    rw [sub_add_cancel] at h
    exact h (hLs i hx)
  have hsep : ∀ i, SeparatedNhds (L i) (L (i + 1)) := fun i =>
    SeparatedNhds.of_isCompact_isCompact (hLc i) (hLc (i + 1))
      (disjoint_left.2 fun x hx h => hLn i x hx (hLs (i + 1) h))
  choose A B hA hB hLA hLB hAB using hsep
  have hρ : ∀ i, ∃ ρ > (0 : ℝ), ∀ p, ∀ s : ℝ, |s| ≤ ρ → β i (p, s) ∈
      interior (side (i - 1)) ∩ (side (i + 1))ᶜ ∩ A i ∩ B (i - 1) := by
    intro i
    set O := interior (side (i - 1)) ∩ (side (i + 1))ᶜ ∩ A i ∩ B (i - 1) with hO
    have hOo : IsOpen O :=
      ((isOpen_interior.inter (hclosed _).isOpen_compl).inter (hA i)).inter (hB _)
    have hLO : L i ⊆ O := fun x hx => by
      refine ⟨⟨⟨hLp i hx, hLn i x hx⟩, hLA i hx⟩, ?_⟩
      have h := hLB (i - 1)
      rw [sub_add_cancel] at h
      exact h hx
    obtain ⟨U, V, -, hV, hU, h0V, hUV⟩ := generalized_tube_lemma (isCompact_univ (X := S i))
      (isCompact_singleton (x := (0 : ℝ))) (hOo.preimage (hβ i).isOpenEmbedding.continuous)
      (fun z hz => by
        obtain ⟨p, t⟩ := z
        have ht : t = 0 := hz.2
        rw [ht]
        exact hLO (mem_range_self p))
    obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV 0 (h0V rfl)
    refine ⟨r / 2, by linarith, fun p s hs => hUV ⟨hU (mem_univ p), hrV ?_⟩⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    linarith
  choose ρ hρ0 hρ using hρ
  have hRL : ∀ i p, ∀ s ∈ Icc 0 (ρ i), β i (p, s) ∈ side i \ interior (side (i + 1)) := by
    intro i p s hs
    refine ⟨(hmem i p s).2 hs.1, fun h => ?_⟩
    exact (hρ i p s (abs_le.2 ⟨by linarith [hs.1, hs.2], hs.2⟩)).1.1.2 (interior_subset h)
  have hRU : ∀ i j, j = i + 1 → ∀ p, ∀ s ∈ Icc (-ρ j) 0,
      β j (p, s) ∈ side i \ interior (side (i + 1)) := by
    intro i j hj p s hs
    subst hj
    refine ⟨?_, fun h => ?_⟩
    · have h := (hρ (i + 1) p s (abs_le.2 ⟨hs.1, by linarith [hs.2, hρ0 (i + 1)]⟩)).1.1.1
      rw [add_sub_cancel_right] at h
      exact interior_subset h
    · exact absurd ((hint (i + 1) p s).1 h) (not_lt.2 hs.2)
  have hrate : ∀ i, ∃ ε > (0 : ℝ), ε ≤ ρ i ∧ ∃ κ > (0 : ℝ),
      (∀ p, ∀ s ∈ Ioo 0 ε, κ ≤ deriv (fun s => τ i (β i (p, s))) s) ∧
      ∀ j, i = j + 1 → ∀ p, ∀ s ∈ Ioo (-ε) 0, κ ≤ deriv (fun s => τ j (β i (p, s))) s := by
    intro i
    have h1 : i = (i - 1) + 1 := (sub_add_cancel i 1).symm
    obtain ⟨x, hx, hh, hGx⟩ := hlow i (ρ i) (hρ0 i) (hRL i)
    obtain ⟨δ₁, hδ₁, hδ₁ρ, κ₁, hκ₁, r₁⟩ := exists_le_deriv_of_product (hβ i) (hG i) (hρ0 i) hx
      hh hGx (fun p s hs => (hGτ i _ (hRL i p s hs)).1) (hG0 i) (hτ0 i)
    obtain ⟨x', hx', hh', hGx'⟩ := hupp (i - 1) i h1 (ρ i) (hρ0 i) (hRU (i - 1) i h1)
    set ν := (Diffeomorph.refl (closedModel (m + 1)) (S i) ∞).prodCongr
      (ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph with hν
    have hβ' : IsSmoothOpenEmbedding ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) (closedModel (m + 2))
        (fun p : S i × ℝ => β i (p.1, -p.2)) :=
      ⟨(hβ i).isOpenEmbedding.comp ν.toHomeomorph.isOpenEmbedding,
        fun p => IsLocalDiffeomorphAt.comp (hf := ν.isLocalDiffeomorph p)
          (hg := (hβ i).isLocalDiffeomorph _)⟩
    have hmaps : MapsTo ν (univ ×ˢ Icc 0 (ρ i)) (univ ×ˢ Icc (-ρ i) 0) := fun p hp =>
      ⟨mem_univ _, show -p.2 ∈ Icc (-ρ i) 0 from
        ⟨neg_le_neg hp.2.2, neg_nonpos.2 hp.2.1⟩⟩
    have hflip : ContMDiffOn ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ))
        ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : S (i - 1) × ℝ => (p.1, 1 - p.2)) (univ ×ˢ Icc 0 1) :=
      (contMDiff_fst.prodMk ((contDiff_const.sub contDiff_id).contMDiff.comp
        contMDiff_snd)).contMDiffOn
    have hneg : ∀ s ∈ Icc 0 (ρ i), -s ∈ Icc (-ρ i) 0 := fun s hs =>
      ⟨neg_le_neg hs.2, neg_nonpos.2 hs.1⟩
    obtain ⟨δ₂, hδ₂, -, κ₂, hκ₂, r₂⟩ := exists_le_deriv_of_product (β := fun p => β i (p.1, -p.2))
      hβ' (G := fun p => G (i - 1) (p.1, 1 - p.2))
      ((hG (i - 1)).comp hflip fun p hp => ⟨mem_univ _,
        show 1 - p.2 ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩)
      (x := fun p => x' (p.1, -p.2)) (h := fun p => 1 - τ (i - 1) (β i (p.1, -p.2))) (hρ0 i)
      (hx'.comp ν.contMDiff.contMDiffOn hmaps)
      ((contDiff_const.sub contDiff_id).contMDiff.comp_contMDiffOn
        (hh'.comp ν.contMDiff.contMDiffOn hmaps))
      (fun p s hs => by
        change G (i - 1) (x' (p, -s), 1 - (1 - τ (i - 1) (β i (p, -s)))) = β i (p, -s)
        rw [sub_sub_cancel]
        exact hGx' p _ (hneg s hs))
      (fun p s hs => by
        have := (hGτ (i - 1) _ (hRU (i - 1) i h1 p _ (hneg s hs))).1
        exact ⟨sub_nonneg.2 this.2, sub_le_self _ this.1⟩)
      (fun p => by
        change G (i - 1) (p, 1 - 0) ∈ range fun q => β i (q, -0)
        rw [sub_zero, neg_zero]
        exact hG1 (i - 1) i h1 p)
      (fun p => by
        change 1 - τ (i - 1) (β i (p, -0)) = 0
        rw [neg_zero, hτ1 (i - 1) i h1 p, sub_self])
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, (min_le_left _ _).trans hδ₁ρ, min κ₁ κ₂, lt_min hκ₁ hκ₂,
      fun p s hs => (min_le_left _ _).trans (r₁ p s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩),
      fun j hj p s hs => ?_⟩
    obtain rfl : j = i - 1 := by omega
    have h2 := r₂ p (-s) ⟨neg_pos.2 hs.2, by linarith [hs.1, min_le_right δ₁ δ₂]⟩
    have h3 : deriv (fun s => 1 - τ (i - 1) (β i (p, -s))) (-s) =
        deriv (fun s => τ (i - 1) (β i (p, s))) s := by
      rw [deriv_const_sub,
        deriv_comp_neg (f := fun s => τ (i - 1) (β i (p, s))) (x := -s), neg_neg, neg_neg]
    exact (min_le_right _ _).trans (h3 ▸ h2)
  choose ε hε0 hερ κ hκ0 hrl hru using hrate
  set wt : ℤ → W → ℝ := fun i => extend (β i) (fun p => bump (ε i) p.2) 0 with hwt
  set zt : ℤ → W → ℝ := fun i => extend (β i) (fun p => bump (ε i) p.2 * p.2) 0 with hzt
  have hwtβ : ∀ i p s, wt i (β i (p, s)) = bump (ε i) s := fun i p s =>
    (hβ i).isOpenEmbedding.injective.extend_apply _ _ _
  have hztβ : ∀ i p s, zt i (β i (p, s)) = bump (ε i) s * s := fun i p s =>
    (hβ i).isOpenEmbedding.injective.extend_apply _ _ _
  set K : ℤ → Set W := fun i => β i '' (univ ×ˢ Icc (-(ε i / 2)) (ε i / 2)) with hK
  have hKc : ∀ i, IsClosed (K i) := fun i =>
    ((isCompact_univ.prod isCompact_Icc).image (hβ i).isOpenEmbedding.continuous).isClosed
  have hoff : ∀ i x, x ∉ K i → wt i x = 0 ∧ zt i x = 0 := by
    intro i x hx
    by_cases h : ∃ z, β i z = x
    · obtain ⟨⟨p, s⟩, rfl⟩ := h
      have hs : ε i / 2 ≤ |s| := le_of_lt (not_le.1 fun hle =>
        hx ⟨(p, s), ⟨mem_univ _, abs_le.1 hle⟩, rfl⟩)
      rw [hwtβ, hztβ, bump_of_le_abs (hε0 i) hs, zero_mul]
      exact ⟨rfl, rfl⟩
    · exact ⟨extend_apply' _ _ _ h, extend_apply' _ _ _ h⟩
  have hwtzt : ∀ i x, wt i x = 0 → zt i x = 0 := by
    intro i x hx
    by_cases h : ∃ z, β i z = x
    · obtain ⟨⟨p, s⟩, rfl⟩ := h
      rw [hwtβ] at hx
      rw [hztβ, hx, zero_mul]
    · exact extend_apply' _ _ _ h
  have hwtA : ∀ i p s, |s| ≤ ρ i → wt (i + 1) (β i (p, s)) = 0 := by
    intro i p s hs
    refine (hoff _ _ ?_).1
    rintro ⟨⟨q, t⟩, ⟨-, ht⟩, he⟩
    have ht' : |t| ≤ ρ (i + 1) := (abs_le.2 ht).trans (by linarith [hερ (i + 1), hρ0 (i + 1)])
    have h1 := (hρ (i + 1) q t ht').2
    rw [add_sub_cancel_right] at h1
    rw [he] at h1
    exact disjoint_left.1 (hAB i) (hρ i p s hs).1.2 h1
  have hwtB : ∀ i p s, |s| ≤ ρ (i + 1) → wt i (β (i + 1) (p, s)) = 0 := by
    intro i p s hs
    refine (hoff _ _ ?_).1
    rintro ⟨⟨q, t⟩, ⟨-, ht⟩, he⟩
    have ht' : |t| ≤ ρ i := (abs_le.2 ht).trans (by linarith [hερ i, hρ0 i])
    have h1 := (hρ i q t ht').1.2
    have h2 := (hρ (i + 1) p s hs).2
    rw [add_sub_cancel_right] at h2
    rw [he] at h1
    exact disjoint_left.1 (hAB i) h1 h2
  have hmax : ∀ x, ∃ i, x ∈ side i ∧ x ∉ side (i + 1) := by
    intro x
    obtain ⟨a, ha⟩ := hexh x
    obtain ⟨b, hb⟩ := hcoexh x
    obtain ⟨i, hi, hgreatest⟩ := Int.exists_greatest_of_bdd (P := fun i => x ∈ side i)
      ⟨a, fun i hi => le_of_lt (not_le.1 fun h => ha (hanti h hi))⟩ ⟨b, hb⟩
    exact ⟨i, hi, fun h => by
      have := hgreatest (i + 1) h
      omega⟩
  choose idx hidx hidx' using hmax
  have hidxeq : ∀ x i, x ∈ side i → x ∉ side (i + 1) → idx x = i := by
    intro x i h1 h2
    have a : idx x < i + 1 := not_le.1 fun h => h2 (hanti h (hidx x))
    have b : i < idx x + 1 := not_le.1 fun h => hidx' x (hanti h h1)
    omega
  set f : ℤ → W → ℝ := fun i x => (i : ℝ) + κ i * zt i x +
    (wt (i + 1) x + κ (i + 1) * zt (i + 1) x) + (1 - wt i x - wt (i + 1) x) * τ i x with hf
  set F : W → ℝ := fun x => f (idx x) x with hF
  have hFf : ∀ x i, x ∈ side i → x ∉ side (i + 1) → F x = f i x := fun x i h1 h2 => by
    change f (idx x) x = f i x
    rw [hidxeq x i h1 h2]
  have hFlevel : ∀ i p s, |s| < ε i / 4 → F (β i (p, s)) = i + κ i * s := by
    intro i p s hs
    have hsρ : |s| ≤ ρ i := by linarith [hερ i, hρ0 i, hε0 i]
    have hb : bump (ε i) s = 1 := bump_of_abs_le (hε0 i) hs.le
    have hn : β i (p, s) ∉ side (i + 1) := (hρ i p s hsρ).1.1.2
    rcases le_or_gt 0 s with h | h
    · rw [hFf _ i ((hmem i p s).2 h) hn]
      have h1 := hwtA i p s hsρ
      simp only [hf, hwtβ, hztβ, hb, h1, hwtzt _ _ h1]
      ring
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have h1 : β (j + 1) (p, s) ∈ side j := by
        have h2 := (hρ (j + 1) p s hsρ).1.1.1
        rw [add_sub_cancel_right] at h2
        exact interior_subset h2
      have h2 : β (j + 1) (p, s) ∉ side (j + 1) := fun h3 =>
        absurd ((hmem _ p s).1 h3) (not_le.2 h)
      have h3 := hwtB j p s hsρ
      rw [hFf _ j h1 h2]
      simp only [hf, hwtβ, hztβ, hb, h3, hwtzt _ _ h3]
      push_cast
      ring
  have hzts : ∀ i, ContMDiff (closedModel (m + 2)) 𝓘(ℝ, ℝ) ∞ (zt i) := fun i =>
    contMDiff_extend (hβ i) ((contDiff_bump (ε i)).mul contDiff_id) (c := ε i / 2)
      fun s hs => by
        change bump (ε i) s * s = 0
        rw [bump_of_le_abs (hε0 i) hs, zero_mul]
  have hwts : ∀ i, ContMDiff (closedModel (m + 2)) 𝓘(ℝ, ℝ) ∞ (wt i) := fun i =>
    contMDiff_extend (hβ i) (contDiff_bump (ε i)) (c := ε i / 2)
      fun s hs => bump_of_le_abs (hε0 i) hs
  set O : ℤ → Set W := fun i => interior (side i) \ side (i + 1) with hO
  have hOo : ∀ i, IsOpen (O i) := fun i => isOpen_interior.sdiff (hclosed _)
  have hFO : ∀ i x, x ∈ O i → F =ᶠ[𝓝 x] f i := fun i x hx => by
    filter_upwards [(hOo i).mem_nhds hx] with y hy using hFf y i (interior_subset hy.1) hy.2
  have hfs : ∀ i x, x ∈ O i → ContMDiffAt (closedModel (m + 2)) 𝓘(ℝ, ℝ) ∞ (f i) x := by
    intro i x hx
    have hτx := (hτ i).contMDiffAt ((hOo i).mem_nhds hx)
    have c : ∀ r : ℝ, ContMDiffAt (closedModel (m + 2)) 𝓘(ℝ, ℝ) ∞ (fun _ => r) x :=
      fun r => contMDiffAt_const
    exact (((c _).add ((c _).mul (hzts i x))).add
      ((hwts (i + 1) x).add ((c _).mul (hzts (i + 1) x)))).add
      (((c _).sub (hwts i x) |>.sub (hwts (i + 1) x)).mul hτx)
  have hcases : ∀ x, x ∈ O (idx x) ∨ x ∈ L (idx x) := by
    intro x
    by_cases h : x ∈ interior (side (idx x))
    · exact Or.inl ⟨h, hidx' x⟩
    · exact Or.inr (hbd _ x (hidx x) h)
  have hFLev : ∀ i p, F =ᶠ[𝓝 (β i (p, 0))] fun y => (i : ℝ) + κ i * zt i y := by
    intro i p
    have hn : β i '' (univ ×ˢ Ioo (-(ε i / 4)) (ε i / 4)) ∈ 𝓝 (β i (p, 0)) :=
      ((hβ i).isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).mem_nhds
        ⟨(p, 0), ⟨mem_univ _, by linarith [hε0 i], by linarith [hε0 i]⟩, rfl⟩
    filter_upwards [hn] with y hy
    obtain ⟨⟨q, s⟩, ⟨-, hs⟩, rfl⟩ := hy
    have hs' : |s| < ε i / 4 := abs_lt.2 hs
    rw [hFlevel i q s hs', hztβ, bump_of_abs_le (hε0 i) hs'.le, one_mul]
  have hFs : ContMDiff (closedModel (m + 2)) 𝓘(ℝ, ℝ) ∞ F := by
    intro x
    rcases hcases x with h | ⟨p, hp⟩
    · exact (hfs _ x h).congr_of_eventuallyEq (hFO _ x h)
    · rw [← hp]
      exact (contMDiffAt_const.add (contMDiffAt_const.mul (hzts _ _))).congr_of_eventuallyEq
        (hFLev _ p)
  have hτO : ∀ i x, x ∈ O i → τ i x ∈ Ioo (0 : ℝ) 1 ∧ ∃ p, G i (p, τ i x) = x := by
    intro i x hx
    have hR : x ∈ side i \ interior (side (i + 1)) :=
      ⟨interior_subset hx.1, fun h => hx.2 (interior_subset h)⟩
    obtain ⟨h01, p, hp⟩ := hGτ i x hR
    refine ⟨⟨lt_of_le_of_ne h01.1 fun h => ?_, lt_of_le_of_ne h01.2 fun h => ?_⟩, p, hp⟩
    · rw [← h] at hp
      have : x ∈ L i := hp ▸ hG0 i p
      exact hLi i x this hx.1
    · rw [h] at hp
      have : x ∈ L (i + 1) := hp ▸ hG1 i (i + 1) rfl p
      exact hx.2 (hLs _ this)
  have hsmoothβ : ∀ i p s, MDifferentiableAt 𝓘(ℝ, ℝ) (closedModel (m + 2))
      (fun s => β i (p, s)) s := fun i p s => by
    have h1 : ContMDiff 𝓘(ℝ, ℝ) ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) ∞ fun s : ℝ => (p, s) :=
      contMDiff_const.prodMk contMDiff_id
    exact (((hβ i).isLocalDiffeomorph.contMDiff.comp h1) s).mdifferentiableAt (by simp)
  have hτβ : ∀ i j p s, β j (p, s) ∈ O i →
      HasDerivAt (fun s => τ i (β j (p, s))) (deriv (fun s => τ i (β j (p, s))) s) s := by
    intro i j p s h
    have h1 := ((hτ i).contMDiffAt ((hOo i).mem_nhds h)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => τ i (β j (p, s))) s :=
      h1.comp s (hsmoothβ j p s)
    exact (mdifferentiableAt_iff_differentiableAt.1 h2).hasDerivAt
  have hlower : ∀ i p s, 0 < s → s ≤ ε i / 2 →
      F (β i (p, s)) - i ∈ Ioo (0 : ℝ) 1 ∧
        mfderiv (closedModel (m + 2)) 𝓘(ℝ, ℝ) F (β i (p, s)) ≠ 0 := by
    intro i p s hs hsε
    set h : ℝ → ℝ := fun s => τ i (β i (p, s)) with hh
    have hinO : ∀ t ∈ Ioo 0 (ε i), β i (p, t) ∈ O i := fun t ht => by
      have htρ : |t| ≤ ρ i := by
        rw [abs_of_pos ht.1]
        linarith [ht.2, hερ i]
      exact ⟨(hint i p t).2 ht.1, (hρ i p t htρ).1.1.2⟩
    have hF' : ∀ t ∈ Ioo 0 (ε i), F (β i (p, t)) =
        (i : ℝ) + bump (ε i) t * (κ i * t) + (1 - bump (ε i) t) * h t := fun t ht => by
      have htρ : |t| ≤ ρ i := by
        rw [abs_of_pos ht.1]
        linarith [ht.2, hερ i]
      have h1 := hwtA i p t htρ
      rw [hFf _ i (interior_subset (hinO t ht).1) (hinO t ht).2]
      simp only [hf, hh, hwtβ, hztβ, h1, hwtzt _ _ h1]
      ring
    have hsI : s ∈ Ioo 0 (ε i) := ⟨hs, by linarith [hε0 i]⟩
    have hcont : ContinuousOn h (Icc 0 s) := by
      obtain ⟨-, -, hh', -⟩ := hlow i (ρ i) (hρ0 i) (hRL i)
      refine hh'.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht => ⟨mem_univ p, ht.1, ht.2.trans ?_⟩
      linarith [hsI.2, hερ i]
    have hκs : κ i * s ≤ h s := by
      have h1 := (convex_Icc (0 : ℝ) s).mul_sub_le_image_sub_of_le_deriv hcont
        (fun t ht => by
          rw [interior_Icc] at ht
          exact (hτβ i i p t (hinO t ⟨ht.1, ht.2.trans hsI.2⟩)).differentiableAt
            |>.differentiableWithinAt)
        (C := κ i) (fun t ht => by
          rw [interior_Icc] at ht
          exact hrl i p t ⟨ht.1, ht.2.trans hsI.2⟩)
        0 (left_mem_Icc.2 hs.le) s (right_mem_Icc.2 hs.le) hs.le
      have h2 : h 0 = 0 := hτ0 i p
      rwa [h2, sub_zero, sub_zero] at h1
    have hb := bump_mem_Icc (hε0 i) s
    have h01 := (hτO i _ (hinO s hsI)).1
    change h s ∈ Ioo (0 : ℝ) 1 at h01
    constructor
    · rw [hF' s hsI]
      have e : (i : ℝ) + bump (ε i) s * (κ i * s) + (1 - bump (ε i) s) * h s - i =
          bump (ε i) s * (κ i * s) + (1 - bump (ε i) s) * h s := by ring
      rw [e]
      exact (convex_Ioo (0 : ℝ) 1) ⟨mul_pos (hκ0 i) hs, hκs.trans_lt h01.2⟩ h01 hb.1
        (sub_nonneg.2 hb.2) (add_sub_cancel _ _)
    · have hbd' : HasDerivAt (bump (ε i)) (deriv (bump (ε i)) s) s :=
        ((contDiff_bump (ε i)).differentiable (by simp) s).hasDerivAt
      have hhd : HasDerivAt h (deriv h s) s := hτβ i i p s (hinO s hsI)
      have hd := ((hasDerivAt_const s (i : ℝ)).add
        (hbd'.mul ((hasDerivAt_id s).const_mul (κ i)))).add
        (((hasDerivAt_const s (1 : ℝ)).sub hbd').mul hhd)
      have hd' : HasDerivAt (F ∘ fun t => β i (p, t))
          (deriv (bump (ε i)) s * (κ i * s - h s) + bump (ε i) s * κ i +
            (1 - bump (ε i) s) * deriv h s) s := by
        refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
        · filter_upwards [isOpen_Ioo.mem_nhds hsI] with t ht using hF' t ht
        · simp only [Pi.sub_apply, id_eq]
          ring
      refine mfderiv_ne_zero_of_comp (γ := fun t => β i (p, t))
        ((hFs _).mdifferentiableAt (by simp)) (hsmoothβ i p s) hd' (ne_of_gt ?_)
      have h1 : 0 ≤ deriv (bump (ε i)) s * (κ i * s - h s) :=
        mul_nonneg_of_nonpos_of_nonpos (deriv_bump_nonpos (hε0 i) hs) (sub_nonpos.2 hκs)
      have h2 : κ i ≤ deriv h s := hrl i p s hsI
      have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hb.2)
      nlinarith [hκ0 i]
  have hupper : ∀ i j : ℤ, j = i + 1 → ∀ p s, s < 0 → -(ε j / 2) ≤ s →
      F (β j (p, s)) - i ∈ Ioo (0 : ℝ) 1 ∧
        mfderiv (closedModel (m + 2)) 𝓘(ℝ, ℝ) F (β j (p, s)) ≠ 0 := by
    intro i j hj p s hs hsε
    subst hj
    set k : ℝ → ℝ := fun s => τ i (β (i + 1) (p, s)) with hk
    have htρ : ∀ t ∈ Ioo (-ε (i + 1)) 0, |t| ≤ ρ (i + 1) := fun t ht => by
      rw [abs_of_neg ht.2]
      linarith [ht.1, hερ (i + 1)]
    have hinO : ∀ t ∈ Ioo (-ε (i + 1)) 0, β (i + 1) (p, t) ∈ O i := fun t ht => by
      refine ⟨?_, fun h => absurd ((hmem _ p t).1 h) (not_le.2 ht.2)⟩
      have h := (hρ (i + 1) p t (htρ t ht)).1.1.1
      rwa [add_sub_cancel_right] at h
    have hF' : ∀ t ∈ Ioo (-ε (i + 1)) 0, F (β (i + 1) (p, t)) =
        (i : ℝ) + (bump (ε (i + 1)) t + κ (i + 1) * (bump (ε (i + 1)) t * t)) +
          (1 - bump (ε (i + 1)) t) * k t := fun t ht => by
      have h1 := hwtB i p t (htρ t ht)
      rw [hFf _ i (interior_subset (hinO t ht).1) (hinO t ht).2]
      simp only [hf, hk, hwtβ, hztβ, h1, hwtzt _ _ h1]
      ring
    have hsI : s ∈ Ioo (-ε (i + 1)) 0 := ⟨by linarith [hε0 (i + 1)], hs⟩
    have hcont : ContinuousOn k (Icc s 0) := by
      obtain ⟨-, -, hh', -⟩ := hupp i (i + 1) rfl (ρ (i + 1)) (hρ0 _) (hRU i (i + 1) rfl)
      refine hh'.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht => ⟨mem_univ p, le_trans ?_ ht.1, ht.2⟩
      linarith [hsI.1, hερ (i + 1)]
    have hrate := hru (i + 1) i rfl p
    have hκs : k s ≤ 1 + κ (i + 1) * s := by
      have h1 := (convex_Icc s (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv hcont
        (fun t ht => by
          rw [interior_Icc] at ht
          exact (hτβ i (i + 1) p t (hinO t ⟨hsI.1.trans ht.1, ht.2⟩)).differentiableAt
            |>.differentiableWithinAt)
        (C := κ (i + 1)) (fun t ht => by
          rw [interior_Icc] at ht
          exact hrate t ⟨hsI.1.trans ht.1, ht.2⟩)
        s (left_mem_Icc.2 hs.le) 0 (right_mem_Icc.2 hs.le) hs.le
      have h2 : k 0 = 1 := hτ1 i (i + 1) rfl p
      rw [h2] at h1
      linarith
    have hb := bump_mem_Icc (hε0 (i + 1)) s
    have h01 := (hτO i _ (hinO s hsI)).1
    change k s ∈ Ioo (0 : ℝ) 1 at h01
    constructor
    · rw [hF' s hsI]
      have e : (i : ℝ) + (bump (ε (i + 1)) s + κ (i + 1) * (bump (ε (i + 1)) s * s)) +
          (1 - bump (ε (i + 1)) s) * k s - i =
          bump (ε (i + 1)) s * (1 + κ (i + 1) * s) + (1 - bump (ε (i + 1)) s) * k s := by ring
      rw [e]
      have h1 : 1 + κ (i + 1) * s ∈ Ioo (0 : ℝ) 1 :=
        ⟨h01.1.trans_le hκs, by linarith [mul_neg_of_pos_of_neg (hκ0 (i + 1)) hs]⟩
      exact (convex_Ioo (0 : ℝ) 1) h1 h01 hb.1 (sub_nonneg.2 hb.2) (add_sub_cancel _ _)
    · have hbd' : HasDerivAt (bump (ε (i + 1))) (deriv (bump (ε (i + 1))) s) s :=
        ((contDiff_bump (ε (i + 1))).differentiable (by simp) s).hasDerivAt
      have hkd : HasDerivAt k (deriv k s) s := hτβ i (i + 1) p s (hinO s hsI)
      have hd := ((hasDerivAt_const s (i : ℝ)).add
        (hbd'.add ((hbd'.mul (hasDerivAt_id s)).const_mul (κ (i + 1))))).add
        (((hasDerivAt_const s (1 : ℝ)).sub hbd').mul hkd)
      have hd' : HasDerivAt (F ∘ fun t => β (i + 1) (p, t))
          (deriv (bump (ε (i + 1))) s * (1 + κ (i + 1) * s - k s) +
            bump (ε (i + 1)) s * κ (i + 1) + (1 - bump (ε (i + 1)) s) * deriv k s) s := by
        refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
        · filter_upwards [isOpen_Ioo.mem_nhds hsI] with t ht using hF' t ht
        · simp only [Pi.sub_apply, id_eq]
          ring
      refine mfderiv_ne_zero_of_comp (γ := fun t => β (i + 1) (p, t))
        ((hFs _).mdifferentiableAt (by simp)) (hsmoothβ _ p s) hd' (ne_of_gt ?_)
      have h1 : 0 ≤ deriv (bump (ε (i + 1))) s * (1 + κ (i + 1) * s - k s) :=
        mul_nonneg (deriv_bump_nonneg (hε0 _) hs) (sub_nonneg.2 hκs)
      have h2 : κ (i + 1) ≤ deriv k s := hrate s hsI
      have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hb.2)
      nlinarith [hκ0 (i + 1)]
  have hinterior : ∀ i x, x ∈ O i → F x - i ∈ Ioo (0 : ℝ) 1 ∧
      mfderiv (closedModel (m + 2)) 𝓘(ℝ, ℝ) F x ≠ 0 := by
    intro i x hx
    by_cases h₁ : x ∈ K i
    · obtain ⟨⟨p, s⟩, ⟨-, hs⟩, rfl⟩ := h₁
      exact hlower i p s ((hint i p s).1 hx.1) hs.2
    by_cases h₂ : x ∈ K (i + 1)
    · obtain ⟨⟨p, s⟩, ⟨-, hs⟩, rfl⟩ := h₂
      exact hupper i (i + 1) rfl p s (not_le.1 fun h => hx.2 ((hmem _ p s).2 h)) hs.1
    have hFτ : F =ᶠ[𝓝 x] fun y => (i : ℝ) + τ i y := by
      filter_upwards [hFO i x hx, (hKc i).isOpen_compl.mem_nhds h₁,
        (hKc (i + 1)).isOpen_compl.mem_nhds h₂] with y hy hy1 hy2
      rw [hy]
      simp only [hf, (hoff i y hy1).1, (hoff i y hy1).2, (hoff (i + 1) y hy2).1,
        (hoff (i + 1) y hy2).2]
      ring
    obtain ⟨h01, p, hp⟩ := hτO i x hx
    constructor
    · rw [hFτ.self_of_nhds, add_sub_cancel_left]
      exact h01
    set t₀ := τ i x with ht₀
    have hGd : MDifferentiableAt 𝓘(ℝ, ℝ) (closedModel (m + 2)) (fun t => G i (p, t)) t₀ := by
      have h1 : ContMDiffOn 𝓘(ℝ, ℝ) ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) ∞
          (fun t : ℝ => (p, t)) (Icc 0 1) := contMDiffOn_const.prodMk contMDiffOn_id
      exact (((hG i).comp h1 fun t ht => ⟨mem_univ _, ht⟩).contMDiffAt
        (Icc_mem_nhds h01.1 h01.2)).mdifferentiableAt (by simp)
    have hd : HasDerivAt (F ∘ fun t => G i (p, t)) 1 t₀ := by
      refine ((hasDerivAt_id t₀).const_add (i : ℝ)).congr_of_eventuallyEq ?_
      have h1 : ∀ᶠ t in 𝓝 t₀, F (G i (p, t)) = i + τ i (G i (p, t)) := by
        have h2 := hGd.continuousAt.tendsto
        rw [hp] at h2
        exact h2.eventually hFτ
      filter_upwards [h1, Ioo_mem_nhds h01.1 h01.2] with t ht ht01
      change F (G i (p, t)) = i + t
      rw [ht, hτG i p t ⟨ht01.1.le, ht01.2.le⟩]
    have h := mfderiv_ne_zero_of_comp (γ := fun t => G i (p, t))
      ((hFs _).mdifferentiableAt (by simp)) hGd hd one_ne_zero
    rwa [hp] at h
  have hFL : ∀ i, ∀ x ∈ L i, F x = i := by
    rintro i _ ⟨p, rfl⟩
    rw [hFlevel i p 0 (by rw [abs_zero]; linarith [hε0 i]), mul_zero, add_zero]
  have hrange : ∀ x, F x - idx x ∈ Ico (0 : ℝ) 1 := by
    intro x
    rcases hcases x with h | h
    · exact Ioo_subset_Ico_self (hinterior _ x h).1
    · rw [hFL _ x h, sub_self]
      exact ⟨le_rfl, one_pos⟩
  have hsubm : ∀ x, mfderiv (closedModel (m + 2)) 𝓘(ℝ, ℝ) F x ≠ 0 := by
    intro x
    obtain ⟨i, h | ⟨p, hp⟩⟩ : ∃ i, x ∈ O i ∨ x ∈ L i := ⟨_, hcases x⟩
    · exact (hinterior _ x h).2
    replace hp : β i (p, 0) = x := hp
    have hd : HasDerivAt (F ∘ fun s => β i (p, s)) (κ i) 0 := by
      refine (((hasDerivAt_id (0 : ℝ)).const_mul (κ i)).const_add (i : ℝ)).congr_of_eventuallyEq
        ?_ |>.congr_deriv (mul_one _)
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos (hε0 i) four_pos)] with s hs
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hs
      exact hFlevel i p s hs
    have h := mfderiv_ne_zero_of_comp (γ := fun s => β i (p, s))
      ((hFs _).mdifferentiableAt (by simp)) (hsmoothβ i p 0) hd (hκ0 i).ne'
    rwa [hp] at h
  have hproper : ∀ a b, IsCompact (F ⁻¹' Icc a b) := by
    intro a b
    have hfin : IsCompact (⋃ i ∈ Finset.Icc (⌊a⌋ - 1) ⌊b⌋, side i \ interior (side (i + 1))) :=
      (Finset.Icc _ _).isCompact_biUnion fun i _ => hcompact i
    refine hfin.of_isClosed_subset (isClosed_Icc.preimage hFs.continuous) fun x hx => ?_
    have h := hrange x
    refine mem_biUnion (x := idx x) (Finset.mem_Icc.2 ⟨?_, ?_⟩)
      ⟨hidx x, fun h => hidx' x (interior_subset h)⟩
    · have h1 : (⌊a⌋ : ℝ) - 1 < idx x := by linarith [Int.floor_le a, hx.1, h.2]
      have h2 : ⌊a⌋ - 1 < idx x := by exact_mod_cast h1
      omega
    · exact Int.le_floor.2 (by linarith [hx.2, h.1])
  have hzero : (range fun p => β 0 (p, 0)) = F ⁻¹' {0} := by
    refine Subset.antisymm (fun x hx => ?_) fun x (hx : F x = 0) => ?_
    · change F x = 0
      rw [hFL 0 x hx, Int.cast_zero]
    have h := hrange x
    rw [hx, zero_sub] at h
    have h0 : idx x = 0 := by
      have h1 : (-1 : ℝ) < idx x := by linarith [h.2]
      have h2 : (idx x : ℝ) ≤ 0 := by linarith [h.1]
      have h3 : (-1 : ℤ) < idx x := by exact_mod_cast h1
      have h4 : idx x ≤ 0 := by exact_mod_cast h2
      omega
    rcases hcases x with h' | h'
    · have h1 := (hinterior _ x h').1.1
      rw [hx, h0, Int.cast_zero, sub_zero] at h1
      exact (lt_irrefl _ h1).elim
    · rwa [h0] at h'
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_proper_submersion (J := closedModel (m + 1)) hFs
    hproper hsubm (hβ 0) hzero
  refine ⟨Φ, Set.ext fun x => ?_⟩
  have h := hrange x
  constructor
  · intro hx
    have h0 : 0 ≤ F x := hΦ x ▸ hx.2
    have h1 : (-1 : ℝ) < idx x := by linarith [h.2]
    have h2 : (-1 : ℤ) < idx x := by exact_mod_cast h1
    exact hanti (show (0 : ℤ) ≤ idx x by omega) (hidx x)
  · intro hx
    have h1 : (0 : ℤ) ≤ idx x := by
      have : (0 : ℤ) < idx x + 1 := not_le.1 fun h => hidx' x (hanti h hx)
      omega
    have h2 : (0 : ℝ) ≤ idx x := by exact_mod_cast h1
    refine ⟨mem_univ _, ?_⟩
    change 0 ≤ (Φ x).2
    rw [hΦ]
    linarith [h.1]

end Novikov.EndGlue
