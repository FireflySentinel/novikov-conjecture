module

public import Novikov.SmoothCobordism.MorseExistence.SideChart
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

noncomputable section

open Set Function Filter Topology Module Bundle
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.MorseExistence

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} (c : RelativeCobordism V V' B)

theorem isClosed_range_side : IsClosed (range c.side) :=
  (isCompact_range c.side_isSmoothEmbedding.isEmbedding.continuous).isClosed

theorem isClosed_boundary_total : IsClosed ((cobordismModel (k + 1)).boundary c.total) := by
  rw [c.boundary_total]
  exact ((isClosed_endSet c 0).union (isClosed_range_side c)).union (isClosed_endSet c 1)

theorem exists_endChart_of_immersion
    {P : CompactManifold.{u} (manifoldModel (k + 1))} {f : P → c.total}
    (hf : Manifold.IsSmoothEmbedding (manifoldModel (k + 1)) (cobordismModel (k + 1)) ∞ f)
    (hbd : ∀ v, f v ∈ (cobordismModel (k + 1)).boundary c.total) (v : P)
    (hv : (manifoldModel (k + 1)).IsInteriorPoint v) :
    ∃ ψ : OpenPartialHomeomorph c.total
        (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)),
      ψ ∈ IsManifold.maximalAtlas (cobordismModel (k + 1)) ∞ c.total ∧ f v ∈ ψ.source ∧
        ∃ i : Fin 2, coord k i (ψ.extend (cobordismModel (k + 1)) (f v)) = 0 ∧
          0 < coord k i.rev (ψ.extend (cobordismModel (k + 1)) (f v)) := by
  set I := cobordismModel (k + 1) with hI
  have himm := hf.isImmersion.isImmersionAt v
  set χ := himm.domChart with hχdef
  set ψ := himm.codChart with hψdef
  have hχ : χ ∈ IsManifold.maximalAtlas (manifoldModel (k + 1)) ∞ P := himm.domChart_mem_maximalAtlas
  have hψ : ψ ∈ IsManifold.maximalAtlas I ∞ c.total := himm.codChart_mem_maximalAtlas
  have hp : v ∈ χ.source := himm.mem_domChart_source
  have hq : f v ∈ ψ.source := himm.mem_codChart_source
  set L : (Fin (k + 1) → ℝ) →L[ℝ] Model k :=
    himm.equiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _) with hLdef
  have hL : Injective L := LeftInverse.injective
    (g := fun z => (himm.equiv.symm z).1) fun w => by simp [hLdef]
  set w0 := χ.extend (manifoldModel (k + 1)) v with hw0
  set T := (χ.extend (manifoldModel (k + 1))).target with hT
  have hw0T : w0 ∈ T := (χ.extend (manifoldModel (k + 1))).map_source (by rwa [χ.extend_source])
  have hw0v : (χ.extend (manifoldModel (k + 1))).symm w0 = v :=
    (χ.extend (manifoldModel (k + 1))).left_inv (by rwa [χ.extend_source])
  have hchart : ∀ w ∈ T, ψ.extend I (f ((χ.extend (manifoldModel (k + 1))).symm w)) = L w :=
    fun w hw => himm.writtenInCharts hw
  have hz0 : ψ.extend I (f v) = L w0 := by rw [← hchart w0 hw0T, hw0v]
  have hTn : T ∈ 𝓝 w0 := by
    have h := χ.extend_target_mem_nhdsWithin (I := (manifoldModel (k + 1))) hp
    have hint : w0 ∈ interior (range (manifoldModel (k + 1))) :=
      (isInteriorPoint_iff_of_maximalAtlas hχ hp).mp hv
    rwa [← hT, ← hw0, nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hint)] at h
  have hvanish : ∀ j, coord k j (L w0) = 0 → ∀ u, coord k j (L u) = 0 := by
    intro j hj u
    have hline : ∀ᶠ r : ℝ in 𝓝 0, w0 + r • u ∈ T := by
      have : Continuous fun r : ℝ => w0 + r • u := by fun_prop
      exact (this.tendsto' 0 w0 (by simp)).eventually hTn
    have hmin : IsLocalMin (fun r : ℝ => r * coord k j (L u)) 0 := by
      filter_upwards [hline] with r hr
      have h : 0 ≤ coord k j (L (w0 + r • u)) := by
        rw [← hchart _ hr]
        exact coord_extend_nonneg j _
      simpa [hj] using h
    exact hmin.hasDerivAt_eq_zero (hasDerivAt_mul_const (coord k j (L u)))
  obtain ⟨i, hi⟩ := (mem_boundary_iff hψ hq).mp (hbd v)
  refine ⟨ψ, hψ, hq, i, hi, ?_⟩
  refine lt_of_le_of_ne (coord_extend_nonneg _ _) fun h => ?_
  refine not_forall_coord_eq_zero (k := k) (V := Fin (k + 1) → ℝ) (by simp) L.toLinearMap hL
    fun u j => ?_
  obtain rfl | rfl : j = i ∨ j = i.rev := by fin_cases i <;> fin_cases j <;> decide
  · exact hvanish _ (hz0 ▸ hi) u
  · exact hvanish _ (hz0 ▸ h.symm) u

theorem exists_endChart {e : Fin 2} {x : c.total} (hx : x ∈ endSet c e) (hs : x ∉ range c.side) :
    ∃ ψ : OpenPartialHomeomorph c.total
        (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)),
      ψ ∈ IsManifold.maximalAtlas (cobordismModel (k + 1)) ∞ c.total ∧ x ∈ ψ.source ∧
        ∃ i : Fin 2, coord k i (ψ.extend (cobordismModel (k + 1)) x) = 0 ∧
          0 < coord k i.rev (ψ.extend (cobordismModel (k + 1)) x) ∧
          ∀ᶠ y in 𝓝 x, y ∈ ψ.source →
            (y ∈ endSet c e ↔ coord k i (ψ.extend (cobordismModel (k + 1)) y) = 0) := by
  have hbd : ∀ (e : Fin 2) (y : c.total), y ∈ endSet c e →
      y ∈ (cobordismModel (k + 1)).boundary c.total :=
    fun e y hy => (mem_boundary_total_iff c y).mpr (Or.inr ⟨e, hy⟩)
  have hchart : ∃ ψ : OpenPartialHomeomorph c.total
        (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)),
      ψ ∈ IsManifold.maximalAtlas (cobordismModel (k + 1)) ∞ c.total ∧ x ∈ ψ.source ∧
        ∃ i : Fin 2, coord k i (ψ.extend (cobordismModel (k + 1)) x) = 0 ∧
          0 < coord k i.rev (ψ.extend (cobordismModel (k + 1)) x) := by
    have hint : ∀ {P : CompactManifold.{u} (manifoldModel (k + 1))} (β : BoundaryParametrization B P)
        (v : P), v ∉ range β → (manifoldModel (k + 1)).IsInteriorPoint v := by
      intro P β v hv
      rw [β.range_eq] at hv
      exact ((manifoldModel (k + 1)).isInteriorPoint_iff_not_isBoundaryPoint v).mpr hv
    fin_cases e
    · obtain ⟨v, rfl⟩ : x ∈ range c.lower := hx
      refine exists_endChart_of_immersion c c.lower_isSmoothEmbedding
        (fun w => hbd 0 _ (mem_range_self w)) v (hint c.boundary₀ v ?_)
      rintro ⟨b, rfl⟩
      exact hs ⟨(b, 0), c.side_zero b⟩
    · obtain ⟨v, rfl⟩ : x ∈ range c.upper := hx
      refine exists_endChart_of_immersion c c.upper_isSmoothEmbedding
        (fun w => hbd 1 _ (mem_range_self w)) v (hint c.boundary₁ v ?_)
      rintro ⟨b, rfl⟩
      exact hs ⟨(b, 1), c.side_one b⟩
  obtain ⟨ψ, hψ, hxs, i, hi, hrev⟩ := hchart
  refine ⟨ψ, hψ, hxs, i, hi, hrev, ?_⟩
  have hne : e.rev ≠ e := by fin_cases e <;> decide
  have hfar : ∀ᶠ y in 𝓝 x, y ∉ range c.side ∧ y ∉ endSet c e.rev := by
    refine Filter.Eventually.and ((isClosed_range_side c).isOpen_compl.mem_nhds hs)
      ((isClosed_endSet c _).isOpen_compl.mem_nhds fun h => ?_)
    exact (disjoint_endSet c hne).le_bot ⟨h, hx⟩
  have hpos : ∀ᶠ y in 𝓝 x, 0 < coord k i.rev (ψ.extend (cobordismModel (k + 1)) y) :=
    (((coord k i.rev).continuous.tendsto _).comp
      (ψ.continuousAt_extend (I := cobordismModel (k + 1)) hxs).tendsto).eventually
        (lt_mem_nhds hrev)
  filter_upwards [hfar, hpos] with y hy hpy hys
  constructor
  · intro hye
    obtain ⟨j, hj⟩ := (mem_boundary_iff hψ hys).mp (hbd e y hye)
    obtain rfl | rfl : j = i ∨ j = i.rev := by fin_cases i <;> fin_cases j <;> decide
    · exact hj
    · exact (hpy.ne' hj).elim
  · intro h0
    rcases (mem_boundary_total_iff c y).mp ((mem_boundary_iff hψ hys).mpr ⟨i, h0⟩) with
      h | ⟨e', he'⟩
    · exact (hy.1 h).elim
    · obtain rfl | rfl : e' = e ∨ e' = e.rev := by fin_cases e <;> fin_cases e' <;> decide
      · exact he'
      · exact (hy.2 he').elim

theorem exists_localFunction (q : c.total) :
    ∃ U : Set c.total, IsOpen U ∧ q ∈ U ∧ ∃ g : c.total → ℝ,
      ContMDiffOn (cobordismModel (k + 1)) 𝓘(ℝ) ∞ g U ∧
      (∀ x ∈ U, g x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ U, ∀ e, g x = (endTime e : ℝ) ↔ x ∈ endSet c e) ∧
      (∀ p, c.side p ∈ U → g (c.side p) = (p.2 : ℝ)) ∧
      ∀ x ∈ U, x ∈ (cobordismModel (k + 1)).boundary c.total →
        mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) g x ≠ 0 := by
  set I := cobordismModel (k + 1) with hI
  by_cases hs : q ∈ range c.side
  · obtain ⟨p, rfl⟩ := hs
    obtain ⟨U, hUo, hqU, r, X, hr, -, hrside, hends, hunit, -⟩ := exists_sideCollar c p
    refine ⟨U, hUo, hqU, fun x => ((r x).2 : ℝ),
      (contMDiff_subtypeVal_Icc.comp contMDiff_snd).comp_contMDiffOn hr, fun x _ => (r x).2.2,
      fun x hx e => Subtype.coe_inj.trans (hends x hx e).symm, fun p' hp' => ?_,
      fun x hx _ h => ?_⟩
    · exact congrArg (fun y : B × unitInterval => (y.2 : ℝ)) (hrside p' hp')
    · have h1 := hunit x hx
      rw [h] at h1
      exact zero_ne_one (α := ℝ) h1
  by_cases hb : q ∈ I.boundary c.total
  · obtain ⟨e, he⟩ := ((mem_boundary_total_iff c q).mp hb).resolve_left hs
    obtain ⟨ψ, hψ, hqs, i, hi, hrev, hiff⟩ := exists_endChart c he hs
    have hne : e.rev ≠ e := by fin_cases e <;> decide
    set z : c.total → ℝ := fun x => coord k i (ψ.extend I x) with hz
    have hcont : ∀ j, ContinuousAt (fun x => coord k j (ψ.extend I x)) q := fun j =>
      (coord k j).continuous.continuousAt.comp (ψ.continuousAt_extend (I := I) hqs)
    have hgood : ∀ᶠ x in 𝓝 q, x ∈ ψ.source ∧ z x < 1 / 2 ∧ x ∉ range c.side ∧
        x ∉ endSet c e.rev ∧ (x ∈ endSet c e ↔ z x = 0) := by
      have h1 : ∀ᶠ x in 𝓝 q, z x < 1 / 2 :=
        (hcont i).tendsto.eventually (gt_mem_nhds (by rw [hi]; norm_num))
      have h2 : ∀ᶠ x in 𝓝 q, x ∉ endSet c e.rev :=
        (isClosed_endSet c _).isOpen_compl.mem_nhds fun h =>
          (disjoint_endSet c hne).le_bot ⟨h, he⟩
      filter_upwards [ψ.open_source.mem_nhds hqs, h1,
        (isClosed_range_side c).isOpen_compl.mem_nhds hs, h2, hiff] with x hx h1 h3 h2 h4
      exact ⟨hx, h1, h3, h2, h4 hx⟩
    obtain ⟨U, hU, hUo, hqU⟩ := eventually_nhds_iff.mp hgood
    have htime : ∀ e' : Fin 2, (endTime e' : ℝ) = 0 ∨ (endTime e' : ℝ) = 1 := fun e' => by
      fin_cases e' <;> simp [endTime]
    have hother : (endTime e.rev : ℝ) = 1 - (endTime e : ℝ) := by
      fin_cases e <;> simp [endTime]
    set s : ℝ := 1 - 2 * (endTime e : ℝ) with hsdef
    have hs1 : s = 1 ∨ s = -1 := by
      rcases htime e with h | h <;> rw [hsdef, h] <;> norm_num
    set g : c.total → ℝ := fun x => (endTime e : ℝ) + s * z x with hg
    have hz_smooth : ContMDiffOn I 𝓘(ℝ) ∞ z ψ.source :=
      (coord k i).contMDiff.comp_contMDiffOn (ψ.contMDiffOn_extend hψ)
    have hz0 : ∀ x, 0 ≤ z x := fun x => coord_extend_nonneg i x
    refine ⟨U, hUo, hqU, g, ?_, fun x hx => ?_, fun x hx e' => ?_, fun p hp => ?_,
      fun x hx _ => ?_⟩
    · exact (show ContDiff ℝ ∞ fun y : ℝ => (endTime e : ℝ) + s * y by
        fun_prop).contMDiff.comp_contMDiffOn (hz_smooth.mono fun x hx => (hU x hx).1)
    · have h1 := (hU x hx).2.1
      have h2 := hz0 x
      rcases htime e with h | h <;> simp only [hg, hsdef, h, mem_Icc] <;>
        constructor <;> linarith
    · obtain rfl | rfl : e' = e ∨ e' = e.rev := by fin_cases e <;> fin_cases e' <;> decide
      · rw [(hU x hx).2.2.2.2]
        change (endTime _ : ℝ) + s * z x = (endTime _ : ℝ) ↔ _
        rw [add_eq_left, mul_eq_zero, or_iff_right]
        rcases hs1 with h | h <;> rw [h] <;> norm_num
      · refine iff_of_false (fun h => ?_) (hU x hx).2.2.2.1
        have h1 := (hU x hx).2.1
        have h2 := hz0 x
        change (endTime e : ℝ) + s * z x = (endTime e.rev : ℝ) at h
        rw [hother] at h
        rcases htime e with h3 | h3 <;> rw [hsdef, h3] at h <;> linarith
    · exact ((hU _ hp).2.2.1 (mem_range_self p)).elim
    · intro h
      have hxs := (hU x hx).1
      have hψd : MDifferentiableAt I 𝓘(ℝ, Model k) (ψ.extend I) x :=
        ((ψ.contMDiffOn_extend hψ x hxs).contMDiffAt
          (ψ.open_source.mem_nhds hxs)).mdifferentiableAt (n := ∞) (by simp)
      have hinv : (mfderiv I 𝓘(ℝ, Model k) (ψ.extend I) x).IsInvertible :=
        isInvertible_mfderiv_extend (IsManifold.maximalAtlas_subset_of_le
          (show (1 : ℕ∞ω) ≤ ∞ by simp) hψ) hxs
      obtain ⟨w, hw⟩ := hinv.surjective (axis k i)
      set l : Model k →L[ℝ] ℝ := s • coord k i with hl
      have hgl : g = (fun y => (endTime e : ℝ) + y) ∘ (l ∘ ψ.extend I) := rfl
      have h1 : HasMFDerivAt I 𝓘(ℝ) (l ∘ ψ.extend I) x
          (l.comp (mfderiv I 𝓘(ℝ, Model k) (ψ.extend I) x)) :=
        l.hasMFDerivAt.comp x hψd.hasMFDerivAt
      have h2 : HasMFDerivAt I 𝓘(ℝ) g x
          (l.comp (mfderiv I 𝓘(ℝ, Model k) (ψ.extend I) x)) := by
        have h3 := (hasMFDerivAt_const (I := I) (I' := 𝓘(ℝ)) (endTime e : ℝ) x).add h1
        exact h3.congr_mfderiv (zero_add _)
      rw [h2.mfderiv] at h
      have h4 := DFunLike.congr_fun h w
      change l (mfderiv I 𝓘(ℝ, Model k) (ψ.extend I) x w) = 0 at h4
      rw [hw, hl] at h4
      change s * coord k i (axis k i) = 0 at h4
      rw [coord_axis_self, mul_one] at h4
      rcases hs1 with h5 | h5 <;> rw [h5] at h4 <;> norm_num at h4
  · refine ⟨(I.boundary c.total)ᶜ, (isClosed_boundary_total c).isOpen_compl, hb,
      fun _ => 1 / 2, contMDiffOn_const, fun _ _ => by norm_num, fun x hx e => ?_,
      fun p hp => ?_, fun x hx h => (hx h).elim⟩
    · refine iff_of_false ?_ fun h => hx ((mem_boundary_total_iff c x).mpr (Or.inr ⟨e, h⟩))
      fin_cases e <;> norm_num [endTime]
    · exact (hp ((mem_boundary_total_iff c _).mpr (Or.inl (mem_range_self p)))).elim

theorem mfderivWithin_extend_symm_pos
    {ψ : OpenPartialHomeomorph c.total
      (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1))}
    (hψ : ψ ∈ IsManifold.maximalAtlas (cobordismModel (k + 1)) ∞ c.total)
    {x : c.total} (hx : x ∈ ψ.source) {i : Fin 2}
    (hi : coord k i (ψ.extend (cobordismModel (k + 1)) x) = 0)
    (hrev : 0 < coord k i.rev (ψ.extend (cobordismModel (k + 1)) x))
    {g : c.total → ℝ} (hg : ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ) ∞ g x)
    (hdg : mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) g x ≠ 0) {t s : ℝ}
    (hface : ∀ᶠ y in 𝓝 x, coord k i (ψ.extend (cobordismModel (k + 1)) y) = 0 → g y = t)
    (hsign : ∀ᶠ y in 𝓝 x, 0 ≤ s * (g y - t)) (hs : s ≠ 0) (hgx : g x = t) :
    0 < s * (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) g x
      (mfderivWithin 𝓘(ℝ, Model k) (cobordismModel (k + 1))
        (ψ.extend (cobordismModel (k + 1))).symm (range (cobordismModel (k + 1)))
        (ψ.extend (cobordismModel (k + 1)) x) (axis k i))) := by
  set I := cobordismModel (k + 1) with hI
  set z := ψ.extend I x with hz
  set Φ := (ψ.extend I).symm with hΦ
  have hzx : Φ z = x := (ψ.extend I).left_inv (by rwa [ψ.extend_source])
  have hzT : z ∈ (ψ.extend I).target := (ψ.extend I).map_source (by rwa [ψ.extend_source])
  have hTn : (ψ.extend I).target ∈ 𝓝[range I] z := ψ.extend_target_mem_nhdsWithin hx
  have hzr : z ∈ range I := ψ.extend_target_subset_range hzT
  have hΦd : MDifferentiableWithinAt 𝓘(ℝ, Model k) I Φ (range I) z := by
    refine MDifferentiableWithinAt.mono_of_mem_nhdsWithin ?_ hTn
    have h : ContMDiffOn 𝓘(ℝ, Model k) I ∞ Φ (ψ.extend I).target := by
      rw [ψ.extend_target']
      exact contMDiffOn_extend_symm hψ
    exact (h z hzT).mdifferentiableWithinAt (by simp)
  have huniq : UniqueMDiffWithinAt 𝓘(ℝ, Model k) (range I) z :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (I.uniqueDiffOn z hzr)
  have hgd : MDifferentiableAt I 𝓘(ℝ) g x := hg.mdifferentiableAt (by simp)
  set F : Model k → ℝ := g ∘ Φ with hF
  have hFd : DifferentiableWithinAt ℝ F (range I) z :=
    mdifferentiableWithinAt_iff_differentiableWithinAt.mp
      (hgd.comp_mdifferentiableWithinAt_of_eq z hΦd hzx)
  set D : Model k →L[ℝ] ℝ := fderivWithin ℝ F (range I) z with hD
  have hchain : ∀ v, D v = (show ℝ from mfderiv I 𝓘(ℝ) g x
      (mfderivWithin 𝓘(ℝ, Model k) I Φ (range I) z v)) := by
    intro v
    have h := mfderiv_comp_mfderivWithin z (I'' := 𝓘(ℝ)) (g := g) (by rw [hzx]; exact hgd)
      hΦd huniq
    have h1 := DFunLike.congr_fun h v
    rw [mfderivWithin_eq_fderivWithin] at h1
    change D v = mfderiv I 𝓘(ℝ) g (Φ z) (mfderivWithin 𝓘(ℝ, Model k) I Φ (range I) z v) at h1
    rwa [hzx] at h1
  have hΦt : Tendsto Φ (𝓝[range I] z) (𝓝 x) :=
    by
      have h := (ψ.continuousAt_extend_symm (I := I) hx).tendsto
      change Tendsto Φ (𝓝 z) (𝓝 (Φ z)) at h
      rw [hzx] at h
      exact h.mono_left nhdsWithin_le_nhds
  have hFz : F z = t := by rw [hF, comp_apply, hzx, hgx]
  have hface' : ∀ v : Model k, coord k i v = 0 → D v = 0 := by
    intro v hv
    have hrange : ∀ᶠ r : ℝ in 𝓝 0, z + r • v ∈ range I :=
      eventually_add_smul_mem_range hzr hrev hv
    have hline : Tendsto (fun r : ℝ => z + r • v) (𝓝 0) (𝓝[range I] z) := by
      have : Continuous fun r : ℝ => z + r • v := by fun_prop
      exact tendsto_nhdsWithin_iff.mpr ⟨this.tendsto' 0 z (by simp), hrange⟩
    have hconst : (fun r : ℝ => F (z + r • v)) =ᶠ[𝓝 0] fun _ => t := by
      have h1 : ∀ᶠ y in 𝓝[range I] z, coord k i y = 0 → F y = t := by
        have h2 : ∀ᶠ y in 𝓝[range I] z, y ∈ (ψ.extend I).target := hTn
        filter_upwards [hΦt.eventually hface, h2] with y hy hyT hy0
        exact hy (by rwa [(ψ.extend I).right_inv hyT])
      filter_upwards [hline.eventually h1] with r hr
      exact hr (by rw [map_add, map_smul, hv, hi, smul_zero, add_zero])
    have hHD : HasDerivWithinAt (fun r : ℝ => F (z + r • v)) (D v)
        {r : ℝ | z + r • v ∈ range I} 0 := by
      have h0 : z + (0 : ℝ) • v = z := by simp
      have h1 : HasFDerivWithinAt F D (range I) (z + (0 : ℝ) • v) := by
        rw [h0]; exact hFd.hasFDerivWithinAt
      have h2 : HasDerivAt (fun r : ℝ => z + r • v) v 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z
      exact h1.comp_hasDerivWithinAt (0 : ℝ) h2.hasDerivWithinAt fun r hr => hr
    exact (hHD.hasDerivAt hrange).unique
      ((hasDerivAt_const (0 : ℝ) t).congr_of_eventuallyEq hconst)
  have hD_eq : ∀ v, D v = coord k i v * D (axis k i) := by
    intro v
    have h := hface' (v - coord k i v • axis k i) (by simp [coord_axis_self])
    rwa [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h
  have hDne : D (axis k i) ≠ 0 := by
    intro h0
    refine hdg (ContinuousLinearMap.ext fun w => ?_)
    have hright : (Φ ∘ ψ.extend I) =ᶠ[𝓝 x] id := by
      filter_upwards [ψ.open_source.mem_nhds hx] with y hy
      exact (ψ.extend I).left_inv (by rwa [ψ.extend_source])
    have hFψ : (F ∘ ψ.extend I) =ᶠ[𝓝 x] g := by
      filter_upwards [hright] with y hy
      exact congrArg g hy
    have hψd : MDifferentiableWithinAt I 𝓘(ℝ, Model k) (ψ.extend I) ψ.source x :=
      (ψ.contMDiffOn_extend hψ x hx).mdifferentiableWithinAt (by simp)
    have hmaps : ψ.source ⊆ ψ.extend I ⁻¹' range I := fun y _ => ⟨ψ y, rfl⟩
    have hFm : MDifferentiableWithinAt 𝓘(ℝ, Model k) 𝓘(ℝ) F (range I) z :=
      mdifferentiableWithinAt_iff_differentiableWithinAt.mpr hFd
    have h := mfderivWithin_comp x (I'' := 𝓘(ℝ)) (g := F) (u := range I) hFm hψd hmaps
      (ψ.open_source.uniqueMDiffOn x hx)
    rw [mfderivWithin_of_isOpen ψ.open_source hx, mfderivWithin_of_isOpen ψ.open_source hx,
      hFψ.mfderiv_eq, mfderivWithin_eq_fderivWithin] at h
    have h1 := DFunLike.congr_fun h w
    refine h1.trans ?_
    change D (mfderiv I 𝓘(ℝ, Model k) (ψ.extend I) x w) = 0
    exact (hD_eq _).trans (by rw [h0, mul_zero])
  have hnonneg : 0 ≤ s * D (axis k i) := by
    have hline : ∀ r : ℝ, 0 ≤ r → z + r • axis k i ∈ range I := by
      intro r hr
      rw [hI, range_cobordismModel] at hzr ⊢
      intro j
      rw [map_add, map_smul, coord_axis, smul_eq_mul]
      exact add_nonneg (hzr j) (mul_nonneg hr (by split <;> norm_num))
    have hHD : HasDerivWithinAt (fun r : ℝ => s * (F (z + r • axis k i) - t))
        (s * D (axis k i)) (Ici 0) 0 := by
      have h0 : z + (0 : ℝ) • axis k i = z := by simp
      have h1 : HasFDerivWithinAt F D (range I) (z + (0 : ℝ) • axis k i) := by
        rw [h0]; exact hFd.hasFDerivWithinAt
      have h2 : HasDerivAt (fun r : ℝ => z + r • axis k i) (axis k i) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (axis k i)).const_add z
      exact ((h1.comp_hasDerivWithinAt (0 : ℝ) h2.hasDerivWithinAt hline).sub_const t).const_mul s
    have hmin : IsLocalMinOn (fun r : ℝ => s * (F (z + r • axis k i) - t)) (Ici 0) 0 := by
      have htend : Tendsto (fun r : ℝ => z + r • axis k i) (𝓝[Ici 0] 0) (𝓝[range I] z) := by
        have : Continuous fun r : ℝ => z + r • axis k i := by fun_prop
        refine tendsto_nhdsWithin_iff.mpr
          ⟨(this.tendsto' 0 z (by simp)).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with r hr using hline r hr
      filter_upwards [htend.eventually (hΦt.eventually hsign)] with r hr
      simp only [zero_smul, add_zero, hFz, sub_self, mul_zero]
      exact hr
    have h1 : (1 : ℝ) ∈ posTangentConeAt (Ici (0 : ℝ)) 0 :=
      mem_posTangentConeAt_of_segment_subset (by
        rw [zero_add, segment_eq_Icc zero_le_one]
        exact Icc_subset_Ici_self)
    have h2 := hmin.hasFDerivWithinAt_nonneg hHD.hasFDerivWithinAt h1
    simpa using h2
  have hpos : 0 < s * D (axis k i) := lt_of_le_of_ne hnonneg (Ne.symm (mul_ne_zero hs hDne))
  rwa [hchain] at hpos

theorem exists_collarFunction :
    ∃ f : c.total → ℝ, ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ f ∧
      (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, f x = 0 ↔ x ∈ range c.lower) ∧ (∀ x, f x = 1 ↔ x ∈ range c.upper) ∧
      (∀ b t, f (c.side (b, t)) = t) ∧
      ∀ x ∈ (cobordismModel (k + 1)).boundary c.total,
        mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) f x ≠ 0 := by
  classical
  set I := cobordismModel (k + 1) with hI
  choose U hUo hmem g hg hIcc hends hside hdg using exists_localFunction c
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hUo
    fun x _ => mem_iUnion.mpr ⟨x, hmem x⟩
  have hcover : (univ : Set c.total) ⊆ ⋃ j : s, U j := fun x hx => by
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion.mpr ⟨⟨j, hj⟩, hxj⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun j : s => U j) (fun j => hUo j) hcover
  set f : c.total → ℝ := fun x => ∑ j : s, ρ j x * g j x with hf
  have hf_smooth : ContMDiff I 𝓘(ℝ) ∞ f := by
    have h := hρ.contMDiff_finsum_smul (g := fun j : s => g j) (n := (⊤ : ℕ∞)) (fun j => hUo j)
      fun j => hg j
    have heq : f = fun x => ∑ᶠ j : s, ρ j x • g j x := by
      funext x
      rw [finsum_eq_sum_of_fintype]
      rfl
    rw [heq]
    exact h
  have hsum : ∀ x, ∑ j : s, ρ j x = 1 := fun x => by
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one (mem_univ x)
  have hsupp : ∀ (j : s) (x), ρ j x ≠ 0 → x ∈ U j := fun j x h =>
    hρ j (subset_closure (mem_support.mpr h))
  have hconst : ∀ (x : c.total) (t : ℝ), (∀ j : s, ρ j x ≠ 0 → g j x = t) → f x = t := by
    intro x t h
    have h1 : f x = ∑ j : s, ρ j x * t := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : ρ j x = 0
      · rw [hj, zero_mul, zero_mul]
      · rw [h j hj]
    rw [h1, ← Finset.sum_mul, hsum, one_mul]
  have hIccf : ∀ x, f x ∈ Icc (0 : ℝ) 1 := by
    intro x
    have h := (convex_Icc (0 : ℝ) 1).sum_mem (t := Finset.univ) (w := fun j : s => ρ j x)
      (z := fun j : s => if ρ j x = 0 then 0 else g j x) (fun j _ => ρ.nonneg j x) (hsum x)
      fun j _ => by
        split
        · exact left_mem_Icc.mpr zero_le_one
        · rename_i hj
          exact hIcc j x (hsupp j x hj)
    have heq : f x = ∑ j : s, ρ j x • (if ρ j x = 0 then 0 else g j x) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      split
      · rename_i hj
        rw [hj, zero_mul, zero_smul]
      · rfl
    rwa [heq]
  have hend : ∀ (e : Fin 2) (x), f x = (endTime e : ℝ) ↔ x ∈ endSet c e := by
    intro e x
    obtain ⟨σ, hσ, hσ0⟩ : ∃ σ : ℝ, (∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ σ * (y - (endTime e : ℝ))) ∧
        σ ≠ 0 := by
      fin_cases e
      · exact ⟨1, fun y hy => by simpa [endTime] using hy.1, one_ne_zero⟩
      · exact ⟨-1, fun y hy => by simpa [endTime] using hy.2, by norm_num⟩
    constructor
    · intro h
      obtain ⟨j, hj⟩ : ∃ j : s, ρ j x ≠ 0 := by
        by_contra h0
        push Not at h0
        have := hsum x
        simp [h0] at this
      have hzero : ∑ j : s, ρ j x * (σ * (g j x - (endTime e : ℝ))) = 0 := by
        have h1 : ∑ j : s, ρ j x * (σ * (g j x - (endTime e : ℝ))) =
            σ * (f x - (∑ j : s, ρ j x) * (endTime e : ℝ)) := by
          rw [hf, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [h1, hsum, one_mul, h, sub_self, mul_zero]
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => ?_).mp hzero j (Finset.mem_univ j)
      · have h2 : g j x = (endTime e : ℝ) :=
          sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_left hj)).resolve_left hσ0)
        exact (hends j x (hsupp j x hj) e).mp h2
      · by_cases hj' : ρ j x = 0
        · rw [hj', zero_mul]
        · exact mul_nonneg (ρ.nonneg j x) (hσ _ (hIcc j x (hsupp j x hj')))
    · intro h
      exact hconst x _ fun j hj => (hends j x (hsupp j x hj) e).mpr h
  have hsidef : ∀ p, f (c.side p) = (p.2 : ℝ) := fun p =>
    hconst _ _ fun j hj => hside j p (hsupp j _ hj)
  refine ⟨f, hf_smooth, hIccf, fun x => ?_, fun x => ?_, fun b t => hsidef (b, t),
    fun x hx h => ?_⟩
  · simpa [endTime, endSet] using hend 0 x
  · simpa [endTime, endSet] using hend 1 x
  by_cases hxs : x ∈ range c.side
  · obtain ⟨p, rfl⟩ := hxs
    have hsd : MDifferentiableAt (sideModel k) I c.side p :=
      c.side_isSmoothEmbedding.contMDiff.mdifferentiable (by simp) p
    have h1 := mfderiv_comp_apply p (I'' := 𝓘(ℝ)) (g := f)
      (hf_smooth.mdifferentiable (by simp) _) hsd (unitField p)
    have h2 : f ∘ c.side = fun y : B × unitInterval => (y.2 : ℝ) := funext hsidef
    rw [h2, h] at h1
    have h3 := mfderiv_time_unitField p
    exact one_ne_zero (α := ℝ) (h3.symm.trans h1)
  obtain ⟨e, he⟩ := ((mem_boundary_total_iff c x).mp hx).resolve_left hxs
  obtain ⟨ψ, hψ, hxψ, i, hi, hrev, hiff⟩ := exists_endChart c he hxs
  obtain ⟨σ, hσ, hσ0⟩ : ∃ σ : ℝ, (∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ σ * (y - (endTime e : ℝ))) ∧
      σ ≠ 0 := by
    fin_cases e
    · exact ⟨1, fun y hy => by simpa [endTime] using hy.1, one_ne_zero⟩
    · exact ⟨-1, fun y hy => by simpa [endTime] using hy.2, by norm_num⟩
  set w : Model k :=
    mfderivWithin 𝓘(ℝ, Model k) I (ψ.extend I).symm (range I) (ψ.extend I x) (axis k i) with hw
  obtain ⟨D, hDon, hDoff⟩ : ∃ D : s → (Model k →L[ℝ] ℝ),
      (∀ j : s, x ∈ U j → D j = mfderiv I 𝓘(ℝ) (g j) x) ∧ ∀ j : s, x ∉ U j → D j = 0 :=
    ⟨fun j => if x ∈ U j then (show Model k →L[ℝ] ℝ from mfderiv I 𝓘(ℝ) (g j) x) else 0,
      fun j hj => ite_eq_left hj, fun j hj => ite_eq_right hj⟩
  have hgat : ∀ j : s, x ∈ U j → ContMDiffAt I 𝓘(ℝ) ∞ (g j) x := fun j hj =>
    (hg j x hj).contMDiffAt ((hUo j).mem_nhds hj)
  have hDpos : ∀ j : s, x ∈ U j → 0 < σ * D j w := by
    intro j hj
    have h1 := mfderivWithin_extend_symm_pos c hψ hxψ hi hrev (hgat j hj) (hdg j x hj hx)
      (t := (endTime e : ℝ)) (s := σ) (by
        filter_upwards [hiff, ψ.open_source.mem_nhds hxψ, (hUo j).mem_nhds hj] with y hy hys hyU h0
        exact (hends j y hyU e).mpr ((hy hys).mpr h0)) (by
        filter_upwards [(hUo j).mem_nhds hj] with y hy using hσ _ (hIcc j y hy)) hσ0
      ((hends j x hj e).mpr he)
    rw [hDon j hj]
    exact h1
  have hterm : ∀ j : s, HasMFDerivAt I 𝓘(ℝ) (fun y => ρ j y * (g j y - (endTime e : ℝ))) x
      (ρ j x • D j) := by
    intro j
    by_cases hj : x ∈ U j
    · have h1 : HasMFDerivAt I 𝓘(ℝ) (ρ j) x (mfderiv I 𝓘(ℝ) (ρ j) x) :=
        ((ρ j).contMDiff.mdifferentiable (by simp) x).hasMFDerivAt
      have h2 : HasMFDerivAt I 𝓘(ℝ) (fun y => g j y - (endTime e : ℝ)) x
          (mfderiv I 𝓘(ℝ) (g j) x) :=
        (((hgat j hj).mdifferentiableAt (by simp)).hasMFDerivAt.sub
          (hasMFDerivAt_const (I := I) (I' := 𝓘(ℝ)) (endTime e : ℝ) x)).congr_mfderiv (sub_zero _)
      have h4 := h1.mul h2
      refine h4.congr_mfderiv (ContinuousLinearMap.ext fun v => ?_)
      have h5 : g j x - (endTime e : ℝ) = 0 := sub_eq_zero.mpr ((hends j x hj e).mpr he)
      rw [hDon j hj]
      change ρ j x * _ + (g j x - (endTime e : ℝ)) * _ = ρ j x * _
      rw [h5, zero_mul, add_zero]
      rfl
    · have h0 : (fun y => ρ j y * (g j y - (endTime e : ℝ))) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        have : x ∉ tsupport (ρ j) := fun h => hj (hρ j h)
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp this] with y hy
        rw [hy, Pi.zero_apply, zero_mul]
      rw [hDoff j hj, smul_zero]
      exact ((hasMFDerivAt_const (I := I) (I' := 𝓘(ℝ)) (0 : ℝ) x).congr_of_eventuallyEq
        h0).congr_mfderiv rfl
  have htotal : HasMFDerivAt I 𝓘(ℝ) (fun y => ∑ j : s, ρ j y * (g j y - (endTime e : ℝ))) x
      (∑ j : s, ρ j x • D j) := by
    have h1 := HasMFDerivAt.sum (I := I) (E' := ℝ) (t := Finset.univ) (z := x)
      (f := fun j : s => fun y => ρ j y * (g j y - (endTime e : ℝ)))
      (f' := fun j : s => ρ j x • D j) fun j _ => hterm j
    have h2 : (∑ j : s, fun y => ρ j y * (g j y - (endTime e : ℝ))) =
        fun y => ∑ j : s, ρ j y * (g j y - (endTime e : ℝ)) := by
      funext y
      rw [Finset.sum_apply]
    rw [h2] at h1
    exact h1
  have hshift : (fun y => ∑ j : s, ρ j y * (g j y - (endTime e : ℝ))) =
      fun y => f y - (endTime e : ℝ) := by
    funext y
    have h1 : ∑ j : s, ρ j y * (g j y - (endTime e : ℝ)) =
        f y - (∑ j : s, ρ j y) * (endTime e : ℝ) := by
      rw [hf, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1, hsum, one_mul]
  rw [hshift] at htotal
  have hfd : HasMFDerivAt I 𝓘(ℝ) (fun y => f y - (endTime e : ℝ)) x (mfderiv I 𝓘(ℝ) f x) :=
    (((hf_smooth.mdifferentiable (by simp) x).hasMFDerivAt).sub
      (hasMFDerivAt_const (I := I) (I' := 𝓘(ℝ)) (endTime e : ℝ) x)).congr_mfderiv (sub_zero _)
  have heq := hasMFDerivAt_unique hfd htotal
  have h2 : (0 : ℝ) = ∑ j : s, ρ j x * D j w :=
    calc (0 : ℝ) = (show Model k →L[ℝ] ℝ from mfderiv I 𝓘(ℝ) f x) w := by rw [h]; rfl
      _ = (∑ j : s, ρ j x • D j) w := DFunLike.congr_fun heq w
      _ = ∑ j : s, ρ j x * D j w := by
        rw [sum_apply]
        rfl
  obtain ⟨j0, hj0⟩ : ∃ j : s, ρ j x ≠ 0 := by
    by_contra h0
    push Not at h0
    have := hsum x
    simp [h0] at this
  have h3 : 0 < ∑ j : s, ρ j x * (σ * D j w) := by
    refine Finset.sum_pos' (fun j _ => ?_) ⟨j0, Finset.mem_univ _,
      mul_pos (lt_of_le_of_ne (ρ.nonneg j0 x) (Ne.symm hj0)) (hDpos j0 (hsupp j0 x hj0))⟩
    by_cases hj : ρ j x = 0
    · rw [hj, zero_mul]
    · exact mul_nonneg (ρ.nonneg j x) (hDpos j (hsupp j x hj)).le
  have h4 : ∑ j : s, ρ j x * (σ * D j w) = σ * ∑ j : s, ρ j x * D j w := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h4, ← h2, mul_zero] at h3
  exact lt_irrefl _ h3

end Novikov.SmoothCobordism.MorseExistence
