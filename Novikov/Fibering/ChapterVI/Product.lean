module

public import Novikov.Fibering.ChapterVI.CutRelative
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.Instances.Icc

@[expose] public section

noncomputable section

open Set Function Topology Filter
open Novikov.SmoothCobordism Novikov.HomotopySphere Novikov.Fibering.ChapterII
open scoped Manifold ContDiff

namespace Novikov.Fibering.ChapterVI

universe u

variable {k : ℕ} {M : CompactManifold.{u} (manifoldModel (k + 2))}
  {B : CompactManifold.{u} (closedModel (k + 1))} {β : BoundaryParametrization B M}
  {g : C(M, Circle)} (hg : RegularAtOne β g)

theorem exists_derivative_along_interval {N : Type*} [TopologicalSpace N]
    [ChartedSpace (ManifoldHalfSpace (k + 1)) N] [IsManifold (manifoldModel (k + 1)) ∞ N]
    {T : N × unitInterval → ℝ}
    (hT : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ T) :
    Continuous (fun p : N × unitInterval =>
        derivWithin (fun s : ℝ => T (p.1, projIcc 0 1 zero_le_one s)) (Icc 0 1) p.2) ∧
      ∀ (x : N) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → HasDerivWithinAt
        (fun s : ℝ => T (x, projIcc 0 1 zero_le_one s))
        (derivWithin (fun s : ℝ => T (x, projIcc 0 1 zero_le_one s)) (Icc 0 1) s) (Icc 0 1) s := by
  set J := manifoldModel (k + 1)
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  set F : N × ℝ → ℝ := fun p => T (p.1, projIcc 0 1 zero_le_one p.2) with hF
  have hFs : ContMDiffOn (J.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ F (univ ×ˢ Icc 0 1) := by
    have h1 : ContMDiffOn (J.prod 𝓘(ℝ)) (cobordismModel (k + 1)) ∞
        (fun p : N × ℝ => (p.1, projIcc (0 : ℝ) 1 zero_le_one p.2)) (univ ×ˢ Icc 0 1) :=
      contMDiffOn_fst.prodMk
        ((contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp contMDiffOn_snd
          fun p hp => hp.2)
    exact hT.comp_contMDiffOn h1
  have key (x₀ : N) : ∃ G : (Fin (k + 1) → ℝ) × ℝ → ℝ,
      ContDiffOn ℝ ∞ G ((extChartAt J x₀).target ×ˢ Icc 0 1) ∧
        ∀ x ∈ (extChartAt J x₀).source, ∀ s, F (x, s) = G (extChartAt J x₀ x, s) := by
    refine ⟨fun q => F ((extChartAt J x₀).symm q.1, q.2), ?_, fun x hx s => by
      change _ = F ((extChartAt J x₀).symm (extChartAt J x₀ x), s)
      rw [(extChartAt J x₀).left_inv hx]⟩
    have h2 : ContMDiffOn (𝓘(ℝ, Fin (k + 1) → ℝ).prod 𝓘(ℝ)) (J.prod 𝓘(ℝ)) ∞
        (fun q : (Fin (k + 1) → ℝ) × ℝ => ((extChartAt J x₀).symm q.1, q.2))
        ((extChartAt J x₀).target ×ˢ Icc 0 1) :=
      ((contMDiffOn_extChartAt_symm x₀).comp contMDiffOn_fst fun q hq => hq.1).prodMk
        contMDiffOn_snd
    have h3 := hFs.comp h2 fun q hq => ⟨mem_univ _, hq.2⟩
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h3
    exact contMDiffOn_iff_contDiffOn.1 h3
  have hlocal (x₀ : N) : ∃ D : (Fin (k + 1) → ℝ) × ℝ → ℝ,
      ContinuousOn D ((extChartAt J x₀).target ×ˢ Icc 0 1) ∧
        ∀ x ∈ (extChartAt J x₀).source, ∀ s ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt (fun s => F (x, s)) (D (extChartAt J x₀ x, s)) (Icc 0 1) s := by
    obtain ⟨G, hG, hFG⟩ := key x₀
    have huq : UniqueDiffOn ℝ ((extChartAt J x₀).target ×ˢ Icc (0 : ℝ) 1) := by
      refine UniqueDiffOn.prod ?_ hu
      rw [extChartAt_target]
      exact J.uniqueDiffOn_preimage (chartAt (ManifoldHalfSpace (k + 1)) x₀).open_target
    refine ⟨fun q => fderivWithin ℝ G ((extChartAt J x₀).target ×ˢ Icc 0 1) q (0, 1),
      (hG.continuousOn_fderivWithin huq (by simp)).clm_apply continuousOn_const,
      fun x hx s hs => ?_⟩
    have hmem : (extChartAt J x₀ x, s) ∈ (extChartAt J x₀).target ×ˢ Icc (0 : ℝ) 1 :=
      ⟨(extChartAt J x₀).map_source hx, hs⟩
    have h1 := ((hG _ hmem).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have h2 : HasDerivWithinAt (fun s : ℝ => (extChartAt J x₀ x, s)) (0, 1) (Icc 0 1) s :=
      (hasDerivWithinAt_const s (Icc 0 1) _).prodMk (hasDerivWithinAt_id s _)
    have h3 := h1.comp_hasDerivWithinAt s h2 fun r hr => ⟨hmem.1, hr⟩
    exact h3.congr (fun r _ => hFG x hx r) (hFG x hx s)
  have hval (x : N) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (D : ℝ)
      (h : HasDerivWithinAt (fun s => F (x, s)) D (Icc 0 1) s) :
      derivWithin (fun s => F (x, s)) (Icc 0 1) s = D := h.derivWithin (hu s hs)
  refine ⟨continuous_iff_continuousAt.2 fun p₀ => ?_, fun x s hs => ?_⟩
  · obtain ⟨D, hD, hDd⟩ := hlocal p₀.1
    have hsrc : ∀ᶠ p in 𝓝 p₀, p.1 ∈ (extChartAt J p₀.1).source :=
      continuous_fst.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source p₀.1).mem_nhds (mem_extChartAt_source p₀.1))
    have he : (fun p : N × unitInterval => derivWithin (fun s => F (p.1, s)) (Icc 0 1) p.2) =ᶠ[𝓝 p₀]
        fun p => D (extChartAt J p₀.1 p.1, (p.2 : ℝ)) := by
      filter_upwards [hsrc] with p hp using hval _ _ p.2.2 _ (hDd _ hp _ p.2.2)
    refine ContinuousAt.congr ?_ he.symm
    have hmap : Tendsto (fun p : N × unitInterval => (extChartAt J p₀.1 p.1, (p.2 : ℝ))) (𝓝 p₀)
        (𝓝[(extChartAt J p₀.1).target ×ˢ Icc 0 1] (extChartAt J p₀.1 p₀.1, (p₀.2 : ℝ))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · refine Tendsto.prodMk_nhds ?_ (continuous_subtype_val.comp continuous_snd).continuousAt
        exact (continuousAt_extChartAt p₀.1).tendsto.comp continuous_fst.continuousAt
      · filter_upwards [hsrc] with p hp using ⟨(extChartAt J p₀.1).map_source hp, p.2.2⟩
    exact (hD _ ⟨(extChartAt J p₀.1).map_source (mem_extChartAt_source p₀.1), p₀.2.2⟩).tendsto.comp
      hmap
  · obtain ⟨D, -, hDd⟩ := hlocal x
    have h := hDd x (mem_extChartAt_source x) s hs
    change HasDerivWithinAt (fun s => F (x, s))
      (derivWithin (fun s => F (x, s)) (Icc 0 1) s) (Icc 0 1) s
    rwa [hval x s hs _ h]

theorem exists_interpolation {N : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace (ManifoldHalfSpace (k + 1)) N] [IsManifold (manifoldModel (k + 1)) ∞ N]
    {T : N × unitInterval → ℝ} (hT : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ T)
    (h0 : ∀ x, T (x, 0) = 0) (h1 : ∀ x, T (x, 1) = 2 * Real.pi)
    (hlo : ∀ x s, 0 ≤ T (x, s)) (hhi : ∀ x s, T (x, s) ≤ 2 * Real.pi)
    (hd : ∀ x (s : unitInterval), s = 0 ∨ s = 1 →
      derivWithin (fun r : ℝ => T (x, projIcc 0 1 zero_le_one r)) (Icc 0 1) s ≠ 0)
    {Z : Set N} (hZ : IsClosed Z)
    (hside : ∀ x ∈ Z, ∀ s : unitInterval, T (x, s) = 2 * Real.pi * s) :
    ∃ (κ : N × unitInterval → ℝ) (ε : ℝ), 0 < ε ∧
      ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ κ ∧
      (∀ x (s : unitInterval), (s : ℝ) ≤ ε ∨ 1 - ε ≤ (s : ℝ) → κ (x, s) = 0) ∧
      (∀ x ∈ Z, ∀ s, κ (x, s) = 0) ∧
      ∀ x (s : unitInterval), ∃ d > 0, HasDerivWithinAt
        (fun r : ℝ => T (x, projIcc 0 1 zero_le_one r) + κ (x, projIcc 0 1 zero_le_one r))
        d (Icc 0 1) s := by
  have hpi := Real.pi_gt_three
  obtain ⟨hDc, hDd⟩ := exists_derivative_along_interval hT
  set D : N × unitInterval → ℝ := fun p =>
    derivWithin (fun s : ℝ => T (p.1, projIcc 0 1 zero_le_one s)) (Icc 0 1) p.2 with hD
  have hproj (s : unitInterval) : projIcc (0 : ℝ) 1 zero_le_one s = s := projIcc_val _ s
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hDend (x : N) (s : unitInterval) (hs : s = 0 ∨ s = 1) : 0 < D (x, s) := by
    refine lt_of_le_of_ne ?_ (hd x s hs).symm
    have h := hDd x s s.2
    have hlim := hasDerivWithinAt_iff_tendsto_slope.1 h
    have hne : (𝓝[Icc (0 : ℝ) 1 \ {(s : ℝ)}] (s : ℝ)).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      rcases hs with rfl | rfl
      · have e : Icc (0 : ℝ) 1 \ {0} = Ioc 0 1 := Icc_sdiff_left
        change (0 : ℝ) ∈ closure (Icc 0 1 \ {0})
        rw [e, closure_Ioc zero_ne_one]
        exact ⟨le_rfl, zero_le_one⟩
      · have e : Icc (0 : ℝ) 1 \ {1} = Ico 0 1 := Icc_sdiff_right
        change (1 : ℝ) ∈ closure (Icc 0 1 \ {1})
        rw [e, closure_Ico zero_ne_one]
        exact ⟨zero_le_one, le_rfl⟩
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr1 : r ∈ Icc (0 : ℝ) 1 := hr.1
    have hr2 : r ≠ (s : ℝ) := hr.2
    rw [slope_def_field, hproj]
    rcases hs with rfl | rfl
    · change 0 ≤ (T (x, projIcc 0 1 zero_le_one r) - T (x, 0)) / (r - 0)
      rw [h0, sub_zero, sub_zero]
      exact div_nonneg (hlo _ _) hr1.1
    · change 0 ≤ (T (x, projIcc 0 1 zero_le_one r) - T (x, 1)) / (r - 1)
      rw [h1]
      exact div_nonneg_of_nonpos (sub_nonpos.2 (hhi _ _)) (sub_nonpos.2 hr1.2)
  have hDside (x : N) (hx : x ∈ Z) (s : unitInterval) : D (x, s) = 2 * Real.pi := by
    have h : HasDerivWithinAt (fun r : ℝ => 2 * Real.pi * r) (2 * Real.pi) (Icc 0 1) s := by
      have := (hasDerivWithinAt_id (s : ℝ) (Icc (0 : ℝ) 1)).const_mul (2 * Real.pi)
      simpa using this
    have h' : HasDerivWithinAt (fun r : ℝ => T (x, projIcc 0 1 zero_le_one r)) (2 * Real.pi)
        (Icc 0 1) s := by
      refine h.congr (fun r hr => ?_) ?_
      · rw [hside x hx, projIcc_of_mem _ hr]
      · rw [hside x hx, projIcc_of_mem _ s.2]
    exact h'.derivWithin (hu s s.2)
  have hV : IsOpen {x : N | ∀ s : unitInterval, 0 < D (x, s)} := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    have h : ∀ᶠ y in 𝓝 x, ∀ s ∈ (univ : Set unitInterval), 0 < D (y, s) := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun s _ => ?_
      exact hDc.continuousAt.eventually (lt_mem_nhds (hx s))
    exact h.mono fun y hy s => hy s (mem_univ s)
  obtain ⟨bm, hb1, hb0, hb01⟩ := exists_contMDiffMap_zero_one_of_isClosed (manifoldModel (k + 1))
    (n := (⊤ : ℕ∞)) hV.isClosed_compl hZ (by
      rw [Set.disjoint_left]
      exact fun x hx hxZ => hx fun s => by
        rw [hDside x hxZ]
        positivity)
  obtain ⟨ε, hε, hε4, hεD⟩ : ∃ ε > (0 : ℝ), ε < 1 / 4 ∧ ∀ x (s : unitInterval),
      ((s : ℝ) ≤ 2 * ε → 0 < D (x, s) ∧ T (x, s) ≤ Real.pi) ∧
        (1 - 2 * ε ≤ (s : ℝ) → 0 < D (x, s) ∧ Real.pi + 1 / 4 ≤ T (x, s)) := by
    have hend (e : unitInterval) (P : N × unitInterval → Prop) (h : ∀ x, ∀ᶠ p in 𝓝 (x, e), P p) :
        ∃ δ > (0 : ℝ), ∀ x (s : unitInterval), |(s : ℝ) - e| < δ → P (x, s) := by
      have h' : ∀ᶠ s in 𝓝 e, ∀ x ∈ (univ : Set N), P (x, s) := by
        refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
        have := h x
        rw [nhds_prod_eq] at this ⊢
        exact (tendsto_snd.prodMk tendsto_fst).eventually (p := fun q : N × unitInterval => P q)
          (by
            have h2 : Tendsto (fun q : unitInterval × N => (q.2, q.1)) (𝓝 e ×ˢ 𝓝 x)
                (𝓝 x ×ˢ 𝓝 e) := tendsto_snd.prodMk tendsto_fst
            exact this) |>.mono fun q hq => hq
      obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 h'
      exact ⟨δ, hδ, fun x s hs => hb (by rwa [Subtype.dist_eq, Real.dist_eq]) x (mem_univ x)⟩
    have hTc := hT.continuous
    obtain ⟨δ0, hδ0, hA⟩ := hend 0 (fun p => 0 < D p ∧ T p < Real.pi) fun x =>
      (hDc.continuousAt.eventually (lt_mem_nhds (hDend x 0 (Or.inl rfl)))).and
        (hTc.continuousAt.eventually (gt_mem_nhds (by rw [h0]; positivity)))
    obtain ⟨δ1, hδ1, hB⟩ := hend 1 (fun p => 0 < D p ∧ Real.pi + 1 / 4 < T p) fun x =>
      (hDc.continuousAt.eventually (lt_mem_nhds (hDend x 1 (Or.inr rfl)))).and
        (hTc.continuousAt.eventually (lt_mem_nhds (by rw [h1]; linarith)))
    set ε := min (min (δ0 / 3) (δ1 / 3)) (1 / 5) with hεdef
    have hε0 : 0 < ε := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
    have he0 : ε ≤ δ0 / 3 := (min_le_left _ _).trans (min_le_left _ _)
    have he1 : ε ≤ δ1 / 3 := (min_le_left _ _).trans (min_le_right _ _)
    refine ⟨ε, hε0, (min_le_right _ _).trans_lt (by norm_num), fun x s => ⟨fun hs => ?_,
      fun hs => ?_⟩⟩
    · have h := hA x s (by
        change |(s : ℝ) - 0| < δ0
        rw [sub_zero, abs_of_nonneg s.2.1]
        linarith)
      exact ⟨h.1, h.2.le⟩
    · have h := hB x s (by
        change |(s : ℝ) - 1| < δ1
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 s.2.2)]
        linarith)
      exact ⟨h.1, h.2.le⟩
  set l : ℝ → ℝ := fun r =>
    Real.smoothTransition ((2 * ε - r) / ε) with hl
  set m : ℝ → ℝ := fun r =>
    Real.smoothTransition ((r - (1 - 2 * ε)) / ε) with hm
  have hls : ContDiff ℝ ∞ l :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hms : ContDiff ℝ ∞ m :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hlanti : Antitone l := fun a b hab =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hε.le)
  have hmmono : Monotone m := fun a b hab =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hε.le)
  have hl0 (r : ℝ) (hr : 2 * ε ≤ r) : l r = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
  have hm0 (r : ℝ) (hr : r ≤ 1 - 2 * ε) : m r = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
  have hl1 (r : ℝ) (hr : r ≤ ε) : l r = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div₀ hε).2 (by linarith))
  have hm1 (r : ℝ) (hr : 1 - ε ≤ r) : m r = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div₀ hε).2 (by linarith))
  set κ : N × unitInterval → ℝ := fun p =>
    (1 - (l p.2 + m p.2)) * (1 - bm p.1) * (Real.pi + (p.2 : ℝ) / 4 - T p) with hκ
  have hval : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ fun p : N × unitInterval => (p.2 : ℝ) :=
    (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp contMDiff_snd
  have hκs : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ κ := by
    have hA : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞
        fun p : N × unitInterval => 1 - (l p.2 + m p.2) :=
      contMDiff_const.sub ((hls.contMDiff.comp hval).add (hms.contMDiff.comp hval))
    have hB : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞
        fun p : N × unitInterval => 1 - bm p.1 :=
      contMDiff_const.sub (bm.contMDiff.comp contMDiff_fst)
    have hC : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞
        fun p : N × unitInterval => Real.pi + (p.2 : ℝ) / 4 - T p := by
      have h4 : ContDiff ℝ ∞ fun r : ℝ => Real.pi + r / 4 :=
        contDiff_const.add (contDiff_id.div_const _)
      exact (h4.contMDiff.comp hval).sub hT
    exact (hA.mul hB).mul hC
  refine ⟨κ, ε, hε, hκs, fun x s hs => ?_, fun x hx s => ?_, fun x s => ?_⟩
  · have h : l s + m s = 1 := by
      rcases hs with hs | hs
      · rw [hl1 _ hs, hm0 _ (by linarith), add_zero]
      · rw [hm1 _ hs, hl0 _ (by linarith), zero_add]
    change (1 - (l s + m s)) * _ * _ = 0
    rw [h, sub_self, zero_mul, zero_mul]
  · have h : bm x = 1 := hb0 hx
    change (1 - (l s + m s)) * (1 - bm x) * _ = 0
    rw [h, sub_self, mul_zero, zero_mul]
  · have hTd := hDd x s s.2
    have hld : HasDerivAt l (deriv l s) s := (hls.differentiable (by simp) _).hasDerivAt
    have hmd : HasDerivAt m (deriv m s) s := (hms.differentiable (by simp) _).hasDerivAt
    set b : ℝ := bm x with hbdef
    set G : ℝ → ℝ := fun r => T (x, projIcc 0 1 zero_le_one r) with hG
    have hGs : G s = T (x, s) := by rw [hG]; exact congrArg (fun q => T (x, q)) (hproj s)
    have hsum : HasDerivWithinAt (fun r => G r + (1 - (l r + m r)) * (1 - b) *
        (Real.pi + r / 4 - G r))
        (D (x, s) + ((-(deriv l s + deriv m s)) * (1 - b) * (Real.pi + s / 4 - G s) +
          (1 - (l s + m s)) * (1 - b) * (1 / 4 - D (x, s)))) (Icc 0 1) s := by
      have h2 : HasDerivWithinAt (fun r => 1 - (l r + m r)) (-(deriv l s + deriv m s))
          (Icc 0 1) s := ((hld.add hmd).const_sub 1).hasDerivWithinAt
      have h3 : HasDerivWithinAt (fun r => Real.pi + r / 4 - G r) (1 / 4 - D (x, s))
          (Icc 0 1) s := by
        have h4 := ((hasDerivWithinAt_id (s : ℝ) (Icc (0 : ℝ) 1)).div_const 4).const_add Real.pi
        exact h4.sub hTd
      exact hTd.add ((h2.mul_const (1 - b)).mul h3)
    have hfun (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
        T (x, projIcc 0 1 zero_le_one r) + κ (x, projIcc 0 1 zero_le_one r) =
          G r + (1 - (l r + m r)) * (1 - b) * (Real.pi + r / 4 - G r) := by
      have e : (projIcc (0 : ℝ) 1 zero_le_one r : ℝ) = r := by rw [projIcc_of_mem _ hr]
      change G r + (1 - (l (projIcc 0 1 zero_le_one r) + m (projIcc 0 1 zero_le_one r))) *
        (1 - b) * (Real.pi + (projIcc 0 1 zero_le_one r : ℝ) / 4 - G r) = _
      rw [e]
    refine ⟨_, ?_, hsum.congr hfun (hfun s s.2)⟩
    have hb : 0 ≤ b ∧ b ≤ 1 := hb01 x
    have hl01 : 0 ≤ l s ∧ 0 ≤ m s := ⟨Real.smoothTransition.nonneg _,
      Real.smoothTransition.nonneg _⟩
    have hle : l s + m s ≤ 1 := by
      rcases le_total (s : ℝ) (2 * ε) with h | h
      · rw [hm0 _ (by linarith), add_zero]
        exact Real.smoothTransition.le_one _
      · rw [hl0 _ h, zero_add]
        exact Real.smoothTransition.le_one _
    have hDl : 0 < l s + m s → 0 < D (x, s) := by
      intro h
      by_cases h2 : (s : ℝ) ≤ 2 * ε
      · exact ((hεD x s).1 h2).1
      by_cases h3 : 1 - 2 * ε ≤ (s : ℝ)
      · exact ((hεD x s).2 h3).1
      rw [hl0 _ (le_of_not_ge h2), hm0 _ (le_of_not_ge h3), add_zero] at h
      exact absurd h (lt_irrefl 0)
    have hDb : 0 < b → 0 < D (x, s) := by
      intro h
      by_contra hcon
      have hx : x ∈ {x : N | ∀ s : unitInterval, 0 < D (x, s)}ᶜ := fun h' => hcon (h' s)
      have : bm x = 0 := hb1 hx
      rw [hbdef, this] at h
      exact lt_irrefl _ h
    have hbpos : 0 < (1 - b) / 4 + b * D (x, s) := by
      rcases hb.1.eq_or_lt with h | h
      · rw [← h]
        norm_num
      · have := hDb h
        have h1b : 0 ≤ (1 - b) / 4 := div_nonneg (by linarith) (by norm_num)
        exact add_pos_of_nonneg_of_pos h1b (mul_pos h this)
    have hmain : 0 < (l s + m s) * D (x, s) +
        (1 - (l s + m s)) * ((1 - b) / 4 + b * D (x, s)) := by
      rcases (add_nonneg hl01.1 hl01.2).eq_or_lt with h | h
      · rw [← h, zero_mul, zero_add, sub_zero, one_mul]
        exact hbpos
      · exact add_pos_of_pos_of_nonneg (mul_pos h (hDl h))
          (mul_nonneg (by linarith) hbpos.le)
    have hsign : 0 ≤ (-(deriv l s + deriv m s)) * (1 - b) * (Real.pi + s / 4 - G s) := by
      have h1 : 0 ≤ (-deriv l s) * (Real.pi + s / 4 - G s) := by
        by_cases h2 : (s : ℝ) ≤ 2 * ε
        · refine mul_nonneg (neg_nonneg.2 hlanti.deriv_nonpos) ?_
          rw [hGs]
          have := ((hεD x s).1 h2).2
          have := s.2.1
          linarith
        · have : deriv l s = 0 := by
            have h3 : l =ᶠ[𝓝 (s : ℝ)] fun _ => 0 := by
              filter_upwards [lt_mem_nhds (lt_of_not_ge h2)] with r hr using hl0 r hr.le
            rw [h3.deriv_eq, deriv_const]
          rw [this, neg_zero, zero_mul]
      have h2 : 0 ≤ (-deriv m s) * (Real.pi + s / 4 - G s) := by
        by_cases h3 : 1 - 2 * ε ≤ (s : ℝ)
        · refine mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 hmmono.deriv_nonneg) ?_
          rw [hGs]
          have := ((hεD x s).2 h3).2
          have := s.2.2
          linarith
        · have : deriv m s = 0 := by
            have h4 : m =ᶠ[𝓝 (s : ℝ)] fun _ => 0 := by
              filter_upwards [gt_mem_nhds (lt_of_not_ge h3)] with r hr using hm0 r hr.le
            rw [h4.deriv_eq, deriv_const]
          rw [this, neg_zero, zero_mul]
      have e : (-(deriv l s + deriv m s)) * (1 - b) * (Real.pi + s / 4 - G s) =
          (1 - b) * ((-deriv l s) * (Real.pi + s / 4 - G s) +
            (-deriv m s) * (Real.pi + s / 4 - G s)) := by ring
      rw [e]
      exact mul_nonneg (by linarith) (add_nonneg h1 h2)
    have e : D (x, s) + ((-(deriv l s + deriv m s)) * (1 - b) * (Real.pi + s / 4 - G s) +
          (1 - (l s + m s)) * (1 - b) * (1 / 4 - D (x, s))) =
        ((l s + m s) * D (x, s) + (1 - (l s + m s)) * ((1 - b) / 4 + b * D (x, s))) +
          (-(deriv l s + deriv m s)) * (1 - b) * (Real.pi + s / 4 - G s) := by ring
    rw [gt_iff_lt, e]
    exact add_pos_of_pos_of_nonneg hmain hsign

theorem mfderiv_time_ne_zero (d : CutData (k := k) g) (w : total hg)
    (hw : (w : Cut g) ∈ d.source) (c e : ℝ)
    (hcoord : ∀ w' ∈ d.source, (cobordismModel (k + 1) (d.chart w')).2 0 = c + e * w'.1.2)
    (hw0 : 0 = c + e * (w : Cut g).1.2) :
    mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) (fun w : total hg => (w : Cut g).1.2) w ≠ 0 := by
  intro h0
  let ψ : OpenPartialHomeomorph (total hg)
      (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) := d.chart
  let I := cobordismModel (k + 1)
  set a := ψ.extend I w with ha
  set v : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
    (0, EuclideanSpace.single 0 1) with hv
  have hsrc : w ∈ (ψ.extend I).source := by
    rw [OpenPartialHomeomorph.extend_source]
    exact hw
  have ha2 : a.2 0 = 0 := (hcoord w hw).trans hw0.symm
  have har : a ∈ range I := mem_range_self _
  set γ : ℝ → (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) := fun σ => a + σ • v with hγ
  have hγr (σ : ℝ) (hσ : 0 ≤ σ) : γ σ ∈ range I := by
    refine (cobordismModel_range_iff _).2 ⟨?_, ?_⟩
    · change 0 ≤ a.1 0 + σ * 0
      rw [mul_zero, add_zero]
      exact ((cobordismModel_range_iff _).1 har).1
    · change 0 ≤ a.2 0 + σ * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0
      rw [ha2, PiLp.single_eq_same, mul_one, zero_add]
      exact hσ
  have hγd : HasDerivAt γ v 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
    rw [one_smul] at h
    exact h
  have hγ0 : γ 0 = a := by
    change a + (0 : ℝ) • v = a
    rw [zero_smul, add_zero]
  have hev : ∀ᶠ σ in 𝓝[Ici 0] (0 : ℝ), γ σ ∈ (ψ.extend I).target := by
    have h1 : ∀ᶠ y in 𝓝[range I] a, y ∈ (ψ.extend I).target :=
      OpenPartialHomeomorph.extend_target_mem_nhdsWithin (I := I) ψ hw
    have h2 : Tendsto γ (𝓝[Ici 0] 0) (𝓝[range I] a) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · rw [← hγ0]
        exact hγd.continuousAt.continuousWithinAt
      · exact eventually_nhdsWithin_of_forall fun σ hσ => hγr σ hσ
    exact h2.eventually h1
  obtain ⟨ε, hε, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 hev
  have hε' : (0 : ℝ) < ε := hε
  set cur : ℝ → total hg := fun σ => (ψ.extend I).symm (γ σ) with hcur
  have hcur0 : cur 0 = w := by
    change (ψ.extend I).symm (γ 0) = w
    rw [hγ0]
    exact (ψ.extend I).left_inv hsrc
  have h0mem : (0 : ℝ) ∈ Icc 0 ε := ⟨le_rfl, hε'.le⟩
  have hcurd : MDifferentiableWithinAt 𝓘(ℝ) I cur (Icc 0 ε) 0 := by
    have h1 : ContMDiffOn 𝓘(ℝ, (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) I ∞
        (ψ.extend I).symm (ψ.extend I).target := by
      rw [OpenPartialHomeomorph.extend_target']
      exact contMDiffOn_extend_symm (I := I) (M := (total hg).carrier)
        (chart_mem_maximalAtlas_total hg d)
    have h2 : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ∞ γ
        (Icc 0 ε) :=
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.contMDiffOn
    exact ((h1.comp h2 fun σ hσ => hsub hσ) 0 h0mem).mdifferentiableWithinAt (by simp)
  have htime : HasMFDerivAt I 𝓘(ℝ) (fun w : total hg => (w : Cut g).1.2) (cur 0)
      (mfderiv I 𝓘(ℝ) (fun w : total hg => (w : Cut g).1.2) (cur 0)) :=
    ((contMDiff_total_snd hg).mdifferentiableAt (by simp)).hasMFDerivAt
  have hcomp := htime.comp_hasMFDerivWithinAt (s := Icc (0 : ℝ) ε) (0 : ℝ)
    hcurd.hasMFDerivWithinAt
  rw [hcur0, h0] at hcomp
  set A : ℝ →L[ℝ] ℝ := 0 with hA
  have h1 : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ) ((fun w : total hg => (w : Cut g).1.2) ∘ cur)
      (Icc 0 ε) 0 A := by
    refine hcomp.congr_mfderiv ?_
    exact ContinuousLinearMap.zero_comp _
  have h2 : HasFDerivWithinAt ((fun w : total hg => (w : Cut g).1.2) ∘ cur) A (Icc 0 ε) 0 :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h1
  have h3 : HasDerivWithinAt ((fun w : total hg => (w : Cut g).1.2) ∘ cur) 0 (Icc 0 ε) 0 :=
    h2.hasDerivWithinAt
  have hline (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) ε) : σ = c + e * (cur σ : Cut g).1.2 := by
    have ht := hsub hσ
    have hs : cur σ ∈ d.source := by
      have := (ψ.extend I).map_target ht
      rwa [OpenPartialHomeomorph.extend_source] at this
    have h4 : I (ψ (cur σ)) = γ σ := (ψ.extend I).right_inv ht
    have h5 := hcoord (cur σ) hs
    change (I (ψ (cur σ))).2 0 = _ at h5
    rw [h4] at h5
    change a.2 0 + σ * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = _ at h5
    rwa [ha2, PiLp.single_eq_same, mul_one, zero_add] at h5
  have h6 : HasDerivWithinAt (fun σ : ℝ => σ) (e * 0) (Icc 0 ε) 0 :=
    ((h3.const_mul e).const_add c).congr (fun σ hσ => hline σ hσ) (hline 0 h0mem)
  have h7 := (uniqueDiffOn_Icc hε' 0 h0mem).eq_deriv _ h6 (hasDerivWithinAt_id 0 (Icc 0 ε))
  rw [mul_zero] at h7
  exact zero_ne_one h7

theorem isSubmersion_of_fderiv_total {N : Type*} [TopologicalSpace N] [ChartedSpace
    (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) N]
    [IsManifold (cobordismModel (k + 1)) ∞ N] {H : N → ℝ}
    (hH : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ H) {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (ManifoldHalfSpace (k + 1)) Y] [IsManifold (manifoldModel (k + 1)) ∞ Y]
    (Ψ : (Y × unitInterval) ≃ₘ⟮cobordismModel (k + 1), cobordismModel (k + 1)⟯ N)
    (x : Y) (s : unitInterval) {d : ℝ} (hd : d ≠ 0)
    (h : HasDerivWithinAt (fun r : ℝ => H (Ψ (x, projIcc 0 1 zero_le_one r))) d (Icc 0 1) s) :
    mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) H (Ψ (x, s)) ≠ 0 := by
  intro h0
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hp : projIcc (0 : ℝ) 1 zero_le_one s = s := projIcc_val _ s
  set c : ℝ → N := fun r => Ψ (x, projIcc 0 1 zero_le_one r) with hc
  have hcs : ContMDiffOn 𝓘(ℝ) (cobordismModel (k + 1)) ∞ c (Icc 0 1) :=
    Ψ.contMDiff.comp_contMDiffOn (contMDiffOn_const.prodMk
      (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)))
  have hcd : MDifferentiableWithinAt 𝓘(ℝ) (cobordismModel (k + 1)) c (Icc 0 1) s :=
    (hcs _ s.2).mdifferentiableWithinAt (by simp)
  have hcp : c s = Ψ (x, s) := by rw [hc]; exact congrArg (fun q => Ψ (x, q)) hp
  have hHd : HasMFDerivAt (cobordismModel (k + 1)) 𝓘(ℝ) H (c s)
      (mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) H (c s)) :=
    (hH.mdifferentiableAt (by simp)).hasMFDerivAt
  have hcomp := hHd.comp_hasMFDerivWithinAt (s := Icc (0 : ℝ) 1) (s : ℝ) hcd.hasMFDerivWithinAt
  rw [hcp] at hcomp
  rw [h0] at hcomp
  set A : ℝ →L[ℝ] ℝ := 0 with hA
  have h1 : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ) (H ∘ c) (Icc 0 1) s A := by
    refine hcomp.congr_mfderiv ?_
    exact ContinuousLinearMap.zero_comp _
  have h2 : HasFDerivWithinAt (H ∘ c) A (Icc 0 1) s :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h1
  have h3 : HasDerivWithinAt (H ∘ c) 0 (Icc 0 1) s := h2.hasDerivWithinAt
  exact hd (((hu s s.2).eq_deriv _ h h3))

section Fibration

variable (Φ : BoundaryFlow g) {B' : CompactManifold.{u} (closedModel k)}
  (γ : BoundaryParametrization B' (fibre hg))
  (ψ : B' ≃ₘ⟮closedModel k, closedModel k⟯ B')
  (hψ : ∀ b, point hg γ (ψ b) = Φ.map (point hg γ b) (2 * Real.pi))

theorem exists_submersive_of_isProduct
    (hbs : ∀ b, Surjective (mfderiv (closedModel (k + 1)) (𝓡 1) (g ∘ β) b))
    (hprod : (cutCobordism hg Φ γ ψ hψ).IsProduct) :
    ∃ g' : C(M, Circle), Submersive β g' ∧
      g.HomotopicRel g' ((manifoldModel (k + 2)).boundary M) := by
  obtain ⟨Ψ₀, hΨ0, hΨside, hΨ1⟩ := hprod
  let Ψ : (fibre hg × unitInterval) ≃ₘ⟮cobordismModel (k + 1), cobordismModel (k + 1)⟯
    total hg := Ψ₀
  have hlow (x : fibre hg) : Ψ (x, 0) = lower hg x := hΨ0 x
  have hsd (b : B') (t : unitInterval) : Ψ (γ b, t) = side hg Φ γ (b, t) := hΨside b t
  have hup : range (fun x => Ψ (x, 1)) = range (upper hg) := hΨ1
  set T : fibre hg × unitInterval → ℝ := fun p => (Ψ p : Cut g).1.2 with hT
  have hTs : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ T :=
    (contMDiff_total_snd hg).comp Ψ.contMDiff
  have hT0 (x : fibre hg) : T (x, 0) = 0 := by
    change (Ψ (x, 0) : Cut g).1.2 = 0
    rw [hlow]
    rfl
  have hT1 (x : fibre hg) : T (x, 1) = 2 * Real.pi := by
    have h : Ψ (x, 1) ∈ range (upper hg) := hup ▸ mem_range_self x
    obtain ⟨y, hy⟩ := h
    change (Ψ (x, 1) : Cut g).1.2 = _
    rw [← hy]
    rfl
  have hzero (w : total hg) (h : (w : Cut g).1.2 = 0) : (Ψ.symm w).2 = 0 := by
    have hm : g (w : Cut g).1.1 = 1 := by rw [← (w : Cut g).2.1, h, Circle.exp_zero]
    have e : w = Ψ ((⟨_, hm⟩ : {m : M // g m = 1}), 0) :=
      (show w = lower hg (⟨_, hm⟩ : {m : M // g m = 1}) from
        Subtype.ext (Prod.ext rfl h)).trans (hlow _).symm
    exact (congrArg (fun z => (Ψ.symm z).2) e).trans (congrArg Prod.snd (Ψ.symm_apply_apply _))
  have htwo (w : total hg) (h : (w : Cut g).1.2 = 2 * Real.pi) : (Ψ.symm w).2 = 1 := by
    have hm : g (w : Cut g).1.1 = 1 := by rw [← (w : Cut g).2.1, h, Circle.exp_two_pi]
    have h1 : w ∈ range (upper hg) :=
      ⟨(⟨_, hm⟩ : {m : M // g m = 1}), Subtype.ext (Prod.ext rfl h.symm)⟩
    rw [← hup] at h1
    obtain ⟨x, hx⟩ := h1
    exact (congrArg (fun z => (Ψ.symm z).2) hx).symm.trans
      (congrArg Prod.snd (Ψ.symm_apply_apply _))
  have hderiv (x : fibre hg) (s : unitInterval) (hs : s = 0 ∨ s = 1) :
      derivWithin (fun r : ℝ => T (x, projIcc 0 1 zero_le_one r)) (Icc 0 1) s ≠ 0 := by
    intro h0
    have htime : mfderiv (cobordismModel (k + 1)) 𝓘(ℝ)
        (fun w : total hg => (w : Cut g).1.2) (Ψ (x, s)) ≠ 0 := by
      have hm : g (x : {m : M // g m = 1}).1 = 1 := (x : {m : M // g m = 1}).2
      rcases hs with rfl | rfl
      · rw [hlow]
        refine mfderiv_time_ne_zero hg (lowerData hg x) (lower hg x)
          (mem_lowerData_source hg x) 0 1 (fun w' hw' => ?_) ?_
        · rw [zero_add, one_mul]
          refine (congrArg (fun p => p.2 0) ((lowerData hg x).model_toY hw')).trans ?_
          change (EuclideanSpace.single (0 : Fin 1)
            (1 * (adaptedChart hg x w'.1.1).1 (Fin.last (k + 1)) + 0)) 0 = w'.1.2
          rw [PiLp.single_eq_same, one_mul, add_zero, adaptedChart_last hg x hw'.1]
          exact ((lowerData hg x).eq_time hw'.1 hw'.2.1 hw'.2.2).symm
        · change (0 : ℝ) = 0 + 1 * 0
          ring
      · have h : Ψ (x, 1) ∈ range (upper hg) := hup ▸ mem_range_self x
        obtain ⟨y, hy⟩ := h
        rw [← hy]
        refine mfderiv_time_ne_zero hg (upperData hg y) (upper hg y)
          (mem_upperData_source hg y) (2 * Real.pi) (-1) (fun w' hw' => ?_) ?_
        · refine (congrArg (fun p => p.2 0) ((upperData hg y).model_toY hw')).trans ?_
          change (EuclideanSpace.single (0 : Fin 1)
            (-1 * (adaptedChart hg y w'.1.1).1 (Fin.last (k + 1)) + 0)) 0 = _
          have e : w'.1.2 = angle g 1 w'.1.1 + 2 * Real.pi :=
            (upperData hg y).eq_time hw'.1 hw'.2.1 hw'.2.2
          rw [PiLp.single_eq_same, add_zero, adaptedChart_last hg y hw'.1, e]
          ring
        · change 0 = 2 * Real.pi + -1 * (2 * Real.pi)
          ring
    refine htime ?_
    have hTx : (fun y : fibre hg => T (y, s)) = fun _ => T (x, s) := by
      funext y
      rcases hs with rfl | rfl
      · rw [hT0, hT0]
      · rw [hT1, hT1]
    have hdT : mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) T (x, s) = 0 := by
      have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
      set F : ℝ → ℝ := fun r => T (x, projIcc 0 1 zero_le_one r) with hF
      have hFs : ContDiffOn ℝ ∞ F (Icc 0 1) := by
        have h1 : ContMDiffOn 𝓘(ℝ) (cobordismModel (k + 1)) ∞
            (fun r : ℝ => (x, projIcc (0 : ℝ) 1 zero_le_one r)) (Icc 0 1) :=
          contMDiffOn_const.prodMk (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞))
        exact contMDiffOn_iff_contDiffOn.1 (hTs.comp_contMDiffOn h1)
      have hFd : HasDerivWithinAt F 0 (Icc 0 1) s := by
        have := ((hFs _ s.2).differentiableWithinAt (by simp)).hasDerivWithinAt
        rwa [show derivWithin F (Icc 0 1) (s : ℝ) = 0 from h0] at this
      have h2 : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ) F (Icc 0 1) (s : ℝ) (0 : ℝ →L[ℝ] ℝ) := by
        refine hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 ?_
        have h3 := hFd.hasFDerivWithinAt
        rwa [ContinuousLinearMap.toSpanSingleton_zero] at h3
      have h4 : (fun t : unitInterval => T (x, t)) = F ∘ Subtype.val := by
        funext t
        change T (x, t) = T (x, projIcc 0 1 zero_le_one t)
        rw [projIcc_val]
      have h5 : mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun t : unitInterval => T (x, t)) s = 0 := by
        have hv : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) s :=
          (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)).mdifferentiable
            (by simp) _
        have h6 := h2.comp s (hv.hasMFDerivAt.hasMFDerivWithinAt (s := univ))
          (fun t _ => t.2)
        rw [hasMFDerivWithinAt_univ] at h6
        rw [h4]
        exact h6.mfderiv.trans (ContinuousLinearMap.zero_comp _)
      have h7 : mfderiv (manifoldModel (k + 1)) 𝓘(ℝ) (fun y : fibre hg => T (y, s)) x = 0 := by
        rw [hTx]
        exact mfderiv_const
      refine ContinuousLinearMap.ext fun v => ?_
      have h8 := mfderiv_prod_eq_add_apply (I := manifoldModel (k + 1)) (I' := 𝓡∂ 1)
        (I'' := 𝓘(ℝ)) (f := T) (p := (x, s)) (v := v) (hTs.mdifferentiableAt (by simp))
      rw [h8]
      change (mfderiv (manifoldModel (k + 1)) 𝓘(ℝ) (fun y : fibre hg => T (y, s)) x) v.1 +
        (mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun t : unitInterval => T (x, t)) s) v.2 = 0
      rw [h7, h5]
      exact add_zero (0 : ℝ)
    have e : (fun w : total hg => (w : Cut g).1.2) = T ∘ Ψ.symm := by
      funext w
      change (w : Cut g).1.2 = (Ψ (Ψ.symm w) : Cut g).1.2
      rw [Ψ.apply_symm_apply]
    rw [e]
    have h9 := mfderiv_comp (Ψ (x, s)) (I := cobordismModel (k + 1))
      (I' := cobordismModel (k + 1)) (I'' := 𝓘(ℝ)) (g := T) (f := Ψ.symm)
      (hTs.mdifferentiableAt (by simp)) (Ψ.symm.contMDiff.mdifferentiableAt (by simp))
    rw [h9, Ψ.symm_apply_apply, hdT]
    exact ContinuousLinearMap.zero_comp _
  have hside (x : fibre hg) (hx : x ∈ (manifoldModel (k + 1)).boundary (fibre hg).carrier)
      (s : unitInterval) : T (x, s) = 2 * Real.pi * s := by
    rw [← γ.range_eq] at hx
    obtain ⟨b, rfl⟩ := hx
    change (Ψ (γ b, s) : Cut g).1.2 = _
    rw [hsd]
    rfl
  obtain ⟨κ, ε, hε, hκs, hκend, hκside, hκd⟩ := exists_interpolation (k := k) hTs hT0 hT1
    (fun x s => (Ψ (x, s) : Cut g).2.2.1) (fun x s => (Ψ (x, s) : Cut g).2.2.2) hderiv
    ((manifoldModel (k + 1)).isClosed_boundary (M := (fibre hg).carrier) (n := ∞) (by simp))
    hside
  set K : total hg → ℝ := fun w => κ (Ψ.symm w) with hK
  have hKs : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ K := hκs.comp Ψ.symm.contMDiff
  obtain ⟨δ, hδ, hKend⟩ : ∃ δ > (0 : ℝ), ∀ w : total hg,
      (w : Cut g).1.2 < δ ∨ 2 * Real.pi - δ < (w : Cut g).1.2 → K w = 0 := by
    have hc : IsCompact {p : fibre hg × unitInterval | (p.2 : ℝ) ∈ Icc ε (1 - ε)} :=
      (isClosed_Icc.preimage (continuous_subtype_val.comp continuous_snd)).isCompact
    have hpos : ∀ p ∈ {p : fibre hg × unitInterval | (p.2 : ℝ) ∈ Icc ε (1 - ε)},
        0 < min (T p) (2 * Real.pi - T p) := by
      intro p hp
      have h1 : T p ≠ 0 := fun h => by
        have h2 := hzero (Ψ p) h
        rw [Ψ.symm_apply_apply] at h2
        have h3 := hp.1
        rw [h2] at h3
        exact absurd (show ε ≤ 0 from h3) (not_le.2 hε)
      have h2 : T p ≠ 2 * Real.pi := fun h => by
        have h3 := htwo (Ψ p) h
        rw [Ψ.symm_apply_apply] at h3
        have h4 := hp.2
        rw [h3] at h4
        change (1 : ℝ) ≤ 1 - ε at h4
        linarith
      exact lt_min (lt_of_le_of_ne (Ψ p : Cut g).2.2.1 h1.symm)
        (sub_pos.2 (lt_of_le_of_ne (Ψ p : Cut g).2.2.2 h2))
    obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > (0 : ℝ),
        ∀ p ∈ {p : fibre hg × unitInterval | (p.2 : ℝ) ∈ Icc ε (1 - ε)},
          δ ≤ min (T p) (2 * Real.pi - T p) := by
      rcases {p : fibre hg × unitInterval | (p.2 : ℝ) ∈ Icc ε (1 - ε)}.eq_empty_or_nonempty
        with h | h
      · exact ⟨1, one_pos, fun p hp => by
          rw [h] at hp
          exact hp.elim⟩
      · obtain ⟨p₀, hp₀, hmin⟩ := hc.exists_isMinOn h
          (hTs.continuous.min (continuous_const.sub hTs.continuous)).continuousOn
        exact ⟨_, hpos p₀ hp₀, fun p hp => hmin hp⟩
    refine ⟨δ, hδ, fun w hw => ?_⟩
    have e : T (Ψ.symm w) = (w : Cut g).1.2 := by
      change (Ψ (Ψ.symm w) : Cut g).1.2 = _
      rw [Ψ.apply_symm_apply]
    refine hκend _ _ ?_
    by_contra hcon
    push Not at hcon
    have h := hδ' (Ψ.symm w) ⟨hcon.1.le, hcon.2.le⟩
    rw [e] at h
    rcases hw with hw | hw
    · exact absurd (h.trans (min_le_left _ _)) (not_le.2 hw)
    · have := h.trans (min_le_right _ _)
      linarith
  classical
  set τ : M → ℝ := fun m => if 0 ≤ angle g 1 m then angle g 1 m else angle g 1 m + 2 * Real.pi
    with hτ
  have hτmem (m : M) : τ m ∈ Icc (0 : ℝ) (2 * Real.pi) := by
    have h1 := neg_pi_lt_angle g 1 m
    have h2 : angle g 1 m ≤ Real.pi := Complex.arg_le_pi _
    have hpi := Real.pi_pos
    simp only [hτ]
    split_ifs with h
    · exact ⟨h, by linarith⟩
    · exact ⟨by linarith, by linarith [not_le.1 h]⟩
  have hτexp (m : M) : Circle.exp (τ m) = g m := by
    have h : Circle.exp (angle g 1 m) = g m := by
      conv_rhs => rw [eq_mul_exp_angle g 1 m, one_mul]
    simp only [hτ]
    split_ifs
    · exact h
    · rw [Circle.exp_add, Circle.exp_two_pi, mul_one, h]
  have hmem (m : M) : (m, τ m) ∈ cutSet g := ⟨hτexp m, hτmem m⟩
  set pt : M → total hg := fun m => (show Cut g from ⟨_, hmem m⟩) with hpt
  set κM : M → ℝ := fun m => K (pt m) with hκM
  have hnear (m : M) (hm : |angle g 1 m| < δ) : κM m = 0 := by
    have h1 := abs_lt.1 hm
    refine hKend (pt m) ?_
    change τ m < δ ∨ 2 * Real.pi - δ < τ m
    simp only [hτ]
    split_ifs
    · exact Or.inl h1.2
    · exact Or.inr (by linarith [h1.1])
  have hone (m : M) (hm : g m = 1) : ∀ᶠ y in 𝓝 m, κM y = 0 := by
    have h0 : angle g 1 m = 0 := (eq_one_iff_angle_eq_zero g m).1 hm
    have hd : m ∈ angleDomain g 1 := by
      have := mem_angleDomain g m
      rwa [hm] at this
    have hc : ContinuousAt (angle g 1) m :=
      (continuousOn_angle hg 1).continuousAt ((isOpen_angleDomain g.continuous 1).mem_nhds hd)
    have : ∀ᶠ y in 𝓝 m, |angle g 1 y| < δ := by
      refine hc.abs.eventually (gt_mem_nhds ?_)
      change |angle g 1 m| < δ
      rwa [h0, abs_zero]
    exact this.mono fun y hy => hnear y hy
  have hne (m : M) (hm : g m ≠ 1) :
      ∀ᶠ y in 𝓝 m, τ y = τ m + angle g (g m) y := by
    have hmd : m ∈ angleDomain g (g m) := mem_angleDomain g m
    have hopen : IsOpen {y : M | g y ≠ 1} := isOpen_ne.preimage g.continuous
    have hτ0 : 0 < τ m ∧ τ m < 2 * Real.pi := by
      refine ⟨(hτmem m).1.lt_of_ne fun h => hm ?_, (hτmem m).2.lt_of_ne fun h => hm ?_⟩
      · rw [← hτexp m, ← h, Circle.exp_zero]
      · rw [← hτexp m, h, Circle.exp_two_pi]
    have hc : ContinuousAt (angle g (g m)) m :=
      (continuousOn_angle hg _).continuousAt ((isOpen_angleDomain g.continuous _).mem_nhds hmd)
    have h1 : ∀ᶠ y in 𝓝 m, τ m + angle g (g m) y ∈ Ioo 0 (2 * Real.pi) := by
      refine (continuousAt_const.add hc).eventually (Ioo_mem_nhds ?_ ?_)
      · change 0 < τ m + angle g (g m) m
        rw [angle_self_value, add_zero]
        exact hτ0.1
      · change τ m + angle g (g m) m < 2 * Real.pi
        rw [angle_self_value, add_zero]
        exact hτ0.2
    filter_upwards [h1, hopen.mem_nhds hm] with y hy hy1
    have he : Circle.exp (τ y) = Circle.exp (τ m + angle g (g m) y) := by
      rw [Circle.exp_add, hτexp, hτexp]
      exact eq_mul_exp_angle g (g m) y
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 he
    have hτy := hτmem y
    have hpi := Real.pi_pos
    have h2 : n = 0 := by
      have h3 : -1 < (n : ℝ) := by
        by_contra hcon
        have := mul_le_mul_of_nonneg_right (not_lt.1 hcon)
          (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
        have h4 : τ y < 0 := by linarith [hy.2]
        exact absurd hτy.1 (not_le.2 h4)
      have h5 : (n : ℝ) < 1 := by
        by_contra hcon
        have := mul_le_mul_of_nonneg_right (not_lt.1 hcon)
          (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
        have h4 : 2 * Real.pi < τ y := by linarith [hy.1]
        exact absurd hτy.2 (not_le.2 h4)
      have h6 : -1 < n := by exact_mod_cast h3
      have h7 : n < 1 := by exact_mod_cast h5
      omega
    rw [hn, h2, Int.cast_zero, zero_mul, add_zero]
  have hptc (m : M) (hm : g m ≠ 1) : ContMDiffAt (manifoldModel (k + 2))
      (cobordismModel (k + 1)) ∞ pt m := by
    have hmd : m ∈ angleDomain g (g m) := mem_angleDomain g m
    have hc : ContinuousAt (angle g (g m)) m :=
      (continuousOn_angle hg _).continuousAt ((isOpen_angleDomain g.continuous _).mem_nhds hmd)
    have hτc : ContinuousAt τ m :=
      (continuousAt_const.add hc).congr (Filter.EventuallyEq.symm (hne m hm))
    refine contMDiffAt_into_total hg ?_ contMDiffAt_id
    exact IsInducing.subtypeVal.continuousAt_iff.2 (continuousAt_id.prodMk hτc)
  have hκMs : ContMDiff (manifoldModel (k + 2)) 𝓘(ℝ) ∞ κM := by
    intro m
    by_cases hm : g m = 1
    · exact contMDiffAt_const.congr_of_eventuallyEq (hone m hm)
    · exact hKs.contMDiffAt.comp m (hptc m hm)
  set g' : C(M, Circle) := ⟨fun m => g m * Circle.exp (κM m),
    g.continuous.mul (Circle.exp.continuous.comp hκMs.continuous)⟩ with hg'
  have hg's : ContMDiff (manifoldModel (k + 2)) (𝓡 1) ∞ g' := by
    have h := contMDiff_perturb (k := k + 1) (g := g) (ρ := ⟨κM, hκMs.continuous⟩) hg.smooth
      hκMs 1
    have e : perturb g ⟨κM, hκMs.continuous⟩ 1 = g' := ContinuousMap.ext fun m => by
      change g m * Circle.exp (1 * κM m) = g m * Circle.exp (κM m)
      rw [one_mul]
    rwa [e] at h
  have hbd (m : M) (hm : m ∈ (manifoldModel (k + 2)).boundary M) : κM m = 0 := by
    by_cases h1 : g m = 1
    · exact (hone m h1).self_of_nhds
    have h2 : pt m ∈ (cobordismModel (k + 1)).boundary (total hg) := by
      change (cobordismModel (k + 1)).IsBoundaryPoint (pt m)
      rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
        isInteriorPoint_total_iff hg _ (pt m) (mem_chartData_source hg (pt m : Cut g))]
      have h0 : (pt m : Cut g).1.2 ≠ 0 := fun h => h1 <| by
        rw [← hτexp m, show τ m = 0 from h, Circle.exp_zero]
      have h2 : (pt m : Cut g).1.2 ≠ 2 * Real.pi := fun h => h1 <| by
        rw [← hτexp m, show τ m = 2 * Real.pi from h, Circle.exp_two_pi]
      rw [chartData_of_interior hg _ h0 h2]
      intro h
      have h3 : 0 < (chartAt (ManifoldHalfSpace (k + 2)) m m).1 0 := h.1
      rw [(mem_boundary_iff_coordinate (W := M.carrier)
        (chart_mem_atlas (ManifoldHalfSpace (k + 2)) m)
        (mem_chart_source (ManifoldHalfSpace (k + 2)) m)).1 hm] at h3
      exact lt_irrefl _ h3
    rw [boundary_total hg Φ γ] at h2
    rcases h2 with (⟨x, hx⟩ | ⟨p, hp⟩) | ⟨x, hx⟩
    · refine (h1 ?_).elim
      have := congrArg (fun w : Cut g => w.1.1) hx
      change (x : {m : M // g m = 1}).1 = m at this
      rw [← this]
      exact (x : {m : M // g m = 1}).2
    · change κ (Ψ.symm (pt m)) = 0
      rw [← hp, ← hsd p.1 p.2, Ψ.symm_apply_apply]
      refine hκside _ ?_ _
      rw [← γ.range_eq]
      exact mem_range_self _
    · refine (h1 ?_).elim
      have := congrArg (fun w : Cut g => w.1.1) hx
      change (x : {m : M // g m = 1}).1 = m at this
      rw [← this]
      exact (x : {m : M // g m = 1}).2
  have hreg (m : M) : Surjective (mfderiv (manifoldModel (k + 2)) (𝓡 1) g' m) := by
    by_cases hm : g m = 1
    · have h : g' =ᶠ[𝓝 m] g := by
        filter_upwards [hone m hm] with y hy
        change g y * Circle.exp (κM y) = g y
        rw [hy, Circle.exp_zero, mul_one]
      rw [h.mfderiv_eq]
      have h2 := hg.regular m hm
      have h3 : g' m = g m := h.self_of_nhds
      rw [h3]
      exact h2
    set H : total hg → ℝ := fun w => (w : Cut g).1.2 + K w with hH
    have hHs : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ H := (contMDiff_total_snd hg).add hKs
    have hθ : ContMDiffAt (manifoldModel (k + 2)) 𝓘(ℝ) ∞ (H ∘ pt) m :=
      hHs.contMDiffAt.comp m (hptc m hm)
    have he : g' =ᶠ[𝓝 m] fun y => 1 * Circle.exp ((H ∘ pt) y) := by
      refine Eventually.of_forall fun y => ?_
      change g y * Circle.exp (κM y) = 1 * Circle.exp (τ y + κM y)
      rw [one_mul, Circle.exp_add, hτexp]
    refine (surjective_mfderiv_iff_of_eventuallyEq_exp (g := g') (z := 1)
      (hg's.mdifferentiableAt (by simp)) (hθ.mdifferentiableAt (by simp)) he).2 fun h0 => ?_
    have hdH : mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) H (pt m) ≠ 0 := by
      obtain ⟨d, hd0, hd⟩ := hκd (Ψ.symm (pt m)).1 (Ψ.symm (pt m)).2
      have h := isSubmersion_of_fderiv_total (k := k) (N := (total hg).carrier)
        (Y := (fibre hg).carrier) hHs Ψ (Ψ.symm (pt m)).1 (Ψ.symm (pt m)).2 hd0.ne' (by
          refine hd.congr (fun r _ => ?_) ?_
          all_goals
            change _ + κ (Ψ.symm (Ψ _)) = _ + _
            rw [Ψ.symm_apply_apply])
      rwa [Prod.mk.eta, Ψ.apply_symm_apply] at h
    have hfst : ContMDiff (cobordismModel (k + 1)) (manifoldModel (k + 2)) ∞
        (fun w : total hg => (w : Cut g).1.1) := contMDiff_total_fst hg
    have hinv : (fun y => (pt y : Cut g).1.1) = fun y => y := rfl
    have hd1 := (hfst.mdifferentiableAt (by simp) (x := pt m))
    have hd2 := (hptc m hm).mdifferentiableAt (by simp)
    have h4 : (mfderiv (cobordismModel (k + 1)) (manifoldModel (k + 2))
        (fun w : total hg => (w : Cut g).1.1) (pt m)).comp
        (mfderiv (manifoldModel (k + 2)) (cobordismModel (k + 1)) pt m) =
        ContinuousLinearMap.id ℝ (TangentSpace (manifoldModel (k + 2)) m) := by
      rw [← mfderiv_comp m hd1 hd2]
      exact mfderiv_id
    have h5 : Injective (mfderiv (manifoldModel (k + 2)) (cobordismModel (k + 1)) pt m) := by
      intro a b hab
      have ha := DFunLike.congr_fun h4 a
      have hb := DFunLike.congr_fun h4 b
      change (mfderiv (cobordismModel (k + 1)) (manifoldModel (k + 2))
        (fun w : total hg => (w : Cut g).1.1) (pt m))
        (mfderiv (manifoldModel (k + 2)) (cobordismModel (k + 1)) pt m a) = a at ha
      change (mfderiv (cobordismModel (k + 1)) (manifoldModel (k + 2))
        (fun w : total hg => (w : Cut g).1.1) (pt m))
        (mfderiv (manifoldModel (k + 2)) (cobordismModel (k + 1)) pt m b) = b at hb
      rw [← ha, hab, hb]
    let L : (Fin (k + 2) → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
      (mfderiv (manifoldModel (k + 2)) (cobordismModel (k + 1)) pt m).toLinearMap
    have h6 : Surjective L := by
      have hL : Injective L := h5
      have hdim : Module.finrank ℝ (Fin (k + 2) → ℝ) =
          Module.finrank ℝ ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) := by
        rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_fin_fun,
          Module.finrank_fin_fun]
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hL
    refine hdH (ContinuousLinearMap.ext fun v => ?_)
    obtain ⟨a, ha⟩ := h6 v
    have h7 := mfderiv_comp m (hHs.mdifferentiableAt (by simp) (x := pt m)) hd2
    rw [h0] at h7
    have h8 := DFunLike.congr_fun h7 a
    change (0 : ℝ) = (mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) H (pt m)) (L a) at h8
    rw [ha] at h8
    exact h8.symm
  refine ⟨g', ⟨hg's, hreg, fun b => ?_⟩, ?_⟩
  · have e : g' ∘ β = g ∘ β := funext fun b => by
      have h1 : β b ∈ (manifoldModel (k + 2)).boundary M := β.range_eq ▸ mem_range_self b
      change g (β b) * Circle.exp (κM (β b)) = g (β b)
      rw [hbd _ h1, Circle.exp_zero, mul_one]
    rw [e]
    exact hbs b
  · refine ⟨{ toFun := fun p => g p.2 * Circle.exp ((p.1 : ℝ) * κM p.2)
              continuous_toFun := (g.continuous.comp continuous_snd).mul
                (Circle.exp.continuous.comp ((continuous_subtype_val.comp continuous_fst).mul
                  (hκMs.continuous.comp continuous_snd)))
              map_zero_left := fun m => by
                change g m * Circle.exp (0 * κM m) = g m
                rw [zero_mul, Circle.exp_zero, mul_one]
              map_one_left := fun m => by
                change g m * Circle.exp (1 * κM m) = g m * Circle.exp (κM m)
                rw [one_mul]
              prop' := fun t m hm => by
                change g m * Circle.exp ((t : ℝ) * κM m) = g m
                rw [hbd m hm, mul_zero, Circle.exp_zero, mul_one] }⟩

end Fibration

end Novikov.Fibering.ChapterVI
