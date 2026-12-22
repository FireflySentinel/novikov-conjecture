module

public import Novikov.SmoothCobordism.MorseExistence.Function
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module Bundle
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery.Closing

open SmoothCobordism (closedModel cobordismModel CompactManifold RelativeCobordism)
open SmoothCobordism.MorseExistence

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} (c : RelativeCobordism V V' B)

def IsInwardVector (y : c.total) (v : TangentSpace (cobordismModel (k + 1)) y) : Prop :=
  ∀ g : c.total → ℝ, ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ) ∞ g y →
    (∀ᶠ x in 𝓝 y, 0 ≤ g x) → g y = 0 →
      0 ≤ (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) g y v)

theorem exists_inwardVector_of_chart
    {ψ : OpenPartialHomeomorph c.total
      (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1))}
    (hψ : ψ ∈ IsManifold.maximalAtlas (cobordismModel (k + 1)) ∞ c.total)
    {y : c.total} (hy : y ∈ ψ.source) (i : Fin 2) :
    ∃ v : TangentSpace (cobordismModel (k + 1)) y, IsInwardVector c y v ∧
      (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ)
        (fun x => coord k i (ψ.extend (cobordismModel (k + 1)) x)) y v) = 1 := by
  set I := cobordismModel (k + 1) with hI
  set z := ψ.extend I y with hz
  set Φ := (ψ.extend I).symm with hΦ
  have hzx : Φ z = y := (ψ.extend I).left_inv (by rwa [ψ.extend_source])
  have hzT : z ∈ (ψ.extend I).target := (ψ.extend I).map_source (by rwa [ψ.extend_source])
  have hTn : (ψ.extend I).target ∈ 𝓝[range I] z := ψ.extend_target_mem_nhdsWithin hy
  have hzr : z ∈ range I := ψ.extend_target_subset_range hzT
  have hΦd : MDifferentiableWithinAt 𝓘(ℝ, Model k) I Φ (range I) z := by
    refine MDifferentiableWithinAt.mono_of_mem_nhdsWithin ?_ hTn
    have h : ContMDiffOn 𝓘(ℝ, Model k) I ∞ Φ (ψ.extend I).target := by
      rw [ψ.extend_target']
      exact contMDiffOn_extend_symm hψ
    exact (h z hzT).mdifferentiableWithinAt (by simp)
  have huniq : UniqueMDiffWithinAt 𝓘(ℝ, Model k) (range I) z :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (I.uniqueDiffOn z hzr)
  set w : Model k := axis k i with hw
  have hcone : w ∈ posTangentConeAt (range I) z := by
    refine mem_posTangentConeAt_of_segment_subset (I.convex_range.segment_subset hzr ?_)
    rw [hI, range_cobordismModel] at hzr ⊢
    intro j
    rw [map_add, hw, coord_axis]
    refine add_nonneg (hzr j) ?_
    split <;> norm_num
  have chain (g : c.total → ℝ) (hg : MDifferentiableAt I 𝓘(ℝ) g y) :
      HasFDerivWithinAt (g ∘ Φ) (fderivWithin ℝ (g ∘ Φ) (range I) z) (range I) z ∧
        fderivWithin ℝ (g ∘ Φ) (range I) z w = (show ℝ from mfderiv I 𝓘(ℝ) g y
          (mfderivWithin 𝓘(ℝ, Model k) I Φ (range I) z w)) := by
    have hFd : DifferentiableWithinAt ℝ (g ∘ Φ) (range I) z :=
      mdifferentiableWithinAt_iff_differentiableWithinAt.mp
        (hg.comp_mdifferentiableWithinAt_of_eq z hΦd hzx)
    refine ⟨hFd.hasFDerivWithinAt, ?_⟩
    have h := mfderiv_comp_mfderivWithin z (I'' := 𝓘(ℝ)) (g := g) (by rw [hzx]; exact hg)
      hΦd huniq
    have h1 := DFunLike.congr_fun h w
    rw [mfderivWithin_eq_fderivWithin] at h1
    change fderivWithin ℝ (g ∘ Φ) (range I) z w = mfderiv I 𝓘(ℝ) g (Φ z)
      (mfderivWithin 𝓘(ℝ, Model k) I Φ (range I) z w) at h1
    rwa [hzx] at h1
  have hΦt : Tendsto Φ (𝓝[range I] z) (𝓝 y) := by
    have h := (ψ.continuousAt_extend_symm (I := I) hy).tendsto
    change Tendsto Φ (𝓝 z) (𝓝 (Φ z)) at h
    rw [hzx] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine ⟨mfderivWithin 𝓘(ℝ, Model k) I Φ (range I) z w, fun g hg hpos h0 => ?_, ?_⟩
  · obtain ⟨hF, e⟩ := chain g (hg.mdifferentiableAt (by simp))
    have hmin : IsLocalMinOn (g ∘ Φ) (range I) z := by
      filter_upwards [hΦt.eventually hpos] with x hx
      change g (Φ z) ≤ g (Φ x)
      rw [hzx, h0]
      exact hx
    have h := hmin.hasFDerivWithinAt_nonneg hF hcone
    rwa [e] at h
  · have hgs : MDifferentiableAt I 𝓘(ℝ) (fun x => coord k i (ψ.extend I x)) y :=
      (((coord k i).contMDiff.comp_contMDiffOn (ψ.contMDiffOn_extend hψ)).contMDiffAt
        (ψ.open_source.mem_nhds hy)).mdifferentiableAt (n := ∞) (by simp)
    obtain ⟨hF, e⟩ := chain _ hgs
    rw [← e]
    have heq : ((fun x => coord k i (ψ.extend I x)) ∘ Φ) =ᶠ[𝓝[range I] z] coord k i := by
      filter_upwards [hTn] with x hx
      exact congrArg (coord k i) ((ψ.extend I).right_inv hx)
    have hzz : ((fun x => coord k i (ψ.extend I x)) ∘ Φ) z = coord k i z :=
      congrArg (coord k i) ((ψ.extend I).right_inv hzT)
    rw [heq.fderivWithin_eq hzz, (coord k i).fderivWithin (I.uniqueDiffOn z hzr), hw,
      coord_axis_self]

theorem exists_localSideFunction (x : c.total) :
    ∃ U : Set c.total, IsOpen U ∧ x ∈ U ∧ ∃ g : c.total → ℝ,
      ContMDiffOn (cobordismModel (k + 1)) 𝓘(ℝ) ∞ g U ∧ (∀ y ∈ U, 0 ≤ g y) ∧
      (∀ q, c.side q ∈ U → g (c.side q) = 0) ∧
      ∀ q, c.side q ∈ U → ∃ v : TangentSpace (cobordismModel (k + 1)) (c.side q),
        IsInwardVector c (c.side q) v ∧
          (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) g (c.side q) v) = 1 := by
  set I := cobordismModel (k + 1) with hI
  by_cases hs : x ∈ range c.side
  swap
  · refine ⟨(range c.side)ᶜ, (isClosed_range_side c).isOpen_compl, hs, fun _ => 1,
      contMDiffOn_const, fun _ _ => zero_le_one, fun q hq => (hq (mem_range_self q)).elim,
      fun q hq => (hq (mem_range_self q)).elim⟩
  obtain ⟨p, rfl⟩ := hs
  have himm := c.side_isSmoothEmbedding.isImmersion.isImmersionAt p
  set χ := himm.domChart with hχdef
  set ψ := himm.codChart with hψdef
  have hχ : χ ∈ IsManifold.maximalAtlas (sideModel k) ∞ (B × unitInterval) :=
    himm.domChart_mem_maximalAtlas
  have hψ : ψ ∈ IsManifold.maximalAtlas I ∞ c.total := himm.codChart_mem_maximalAtlas
  have hp : p ∈ χ.source := himm.mem_domChart_source
  have hq : c.side p ∈ ψ.source := himm.mem_codChart_source
  set L : SideModel k →L[ℝ] Model k :=
    himm.equiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _) with hLdef
  set Linv : Model k →L[ℝ] SideModel k :=
    (ContinuousLinearMap.fst ℝ _ _).comp himm.equiv.symm.toContinuousLinearMap with hLinvdef
  have hLinv : ∀ w, Linv (L w) = w := fun w => by simp [hLdef, hLinvdef]
  have hL : Injective L := LeftInverse.injective hLinv
  set T := (χ.extend (sideModel k)).target with hT
  have hsource : ∀ w ∈ T, (χ.extend (sideModel k)).symm w ∈ χ.source := fun w hw => by
    rw [← χ.extend_source (I := sideModel k)]
    exact (χ.extend (sideModel k)).map_target hw
  have hmaps : ∀ w ∈ T, c.side ((χ.extend (sideModel k)).symm w) ∈ ψ.source := fun w hw =>
    himm.source_subset_preimage_source (hsource w hw)
  have hchart : ∀ w ∈ T, ψ.extend I (c.side ((χ.extend (sideModel k)).symm w)) = L w :=
    fun w hw => himm.writtenInCharts hw
  obtain ⟨i, hi, -⟩ := exists_face c p hχ hψ hp hq L hL hmaps hchart
  have hnear : ∀ᶠ y in 𝓝 (c.side p), ∀ q, c.side q = y → q ∈ χ.source := by
    have h : χ.source ∈ 𝓝 p := χ.open_source.mem_nhds hp
    rw [c.side_isSmoothEmbedding.isEmbedding.nhds_eq_comap, mem_comap] at h
    obtain ⟨O, hO, hsub⟩ := h
    filter_upwards [hO] with y hy q hq
    exact hsub (show c.side q ∈ O by rwa [hq])
  obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.mp (hnear.and (ψ.open_source.mem_nhds hq))
  have hzero : ∀ q, c.side q ∈ U → coord k i (ψ.extend I (c.side q)) = 0 := by
    intro q hqU
    have hq' : q ∈ χ.source := (hU _ hqU).1 q rfl
    have hw : χ.extend (sideModel k) q ∈ T :=
      (χ.extend (sideModel k)).map_source (by rwa [χ.extend_source])
    have h := hchart _ hw
    rw [(χ.extend (sideModel k)).left_inv (by rwa [χ.extend_source])] at h
    rw [h]
    exact hi _
  refine ⟨U, hUo, hpU, fun y => coord k i (ψ.extend I y), ?_, fun y _ => coord_extend_nonneg i y,
    hzero, fun q hqU => ?_⟩
  · exact ((coord k i).contMDiff.comp_contMDiffOn (ψ.contMDiffOn_extend hψ)).mono
      fun y hy => (hU y hy).2
  · exact exists_inwardVector_of_chart c hψ (hU _ hqU).2 i

theorem exists_sideFunction :
    ∃ h : c.total → ℝ, ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ h ∧ (∀ x, 0 ≤ h x) ∧
      (∀ q, h (c.side q) = 0) ∧ ∀ q, ∃ v : TangentSpace (cobordismModel (k + 1)) (c.side q),
        0 < (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) h (c.side q) v) := by
  classical
  set I := cobordismModel (k + 1) with hI
  choose U hUo hmem g hg hnn hzero hin using exists_localSideFunction c
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hUo
    fun x _ => mem_iUnion.mpr ⟨x, hmem x⟩
  have hcover : (univ : Set c.total) ⊆ ⋃ j : s, U j := fun x hx => by
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion.mpr ⟨⟨j, hj⟩, hxj⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun j : s => U j) (fun j => hUo j) hcover
  set G : s → c.total → ℝ := fun j x => ρ j x * g j x with hG
  have hsupp : ∀ (j : s) (x), ρ j x ≠ 0 → x ∈ U j := fun j x h =>
    hρ j (subset_closure (mem_support.mpr h))
  have hGs (j : s) : ContMDiff I 𝓘(ℝ) ∞ (G j) := by
    have h := contMDiff_of_tsupport (I := I) (I' := 𝓘(ℝ)) (n := ∞)
      (f := fun x => ρ j x • g j x) fun x hx => by
        have hxU : x ∈ U j := hρ j (tsupport_smul_subset_left _ _ hx)
        exact ((ρ j).contMDiff x).smul ((hg j).contMDiffAt ((hUo j).mem_nhds hxU))
    exact h
  have hG0 (j : s) (x) : 0 ≤ G j x := by
    by_cases h : ρ j x = 0
    · simp [hG, h]
    · exact mul_nonneg (ρ.nonneg j x) (hnn j x (hsupp j x h))
  have hGz (j : s) (q) : G j (c.side q) = 0 := by
    by_cases h : ρ j (c.side q) = 0
    · simp [hG, h]
    · change _ * g j (c.side q) = 0
      rw [hzero j q (hsupp j _ h), mul_zero]
  refine ⟨fun x => ∑ j : s, G j x, ?_, fun x => Finset.sum_nonneg fun j _ => hG0 j x,
    fun q => Finset.sum_eq_zero fun j _ => hGz j q, fun q => ?_⟩
  · exact contMDiff_finsetSum fun j _ => hGs j
  · set y := c.side q with hy
    obtain ⟨j₀, hj₀⟩ := ρ.exists_pos_of_mem (mem_univ y)
    obtain ⟨v, hv, hv1⟩ := hin j₀ q (hsupp j₀ y hj₀.ne')
    have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hd (j : s) : MDifferentiableAt I 𝓘(ℝ) (G j) y := (hGs j).mdifferentiableAt h1
    have sum : (show ℝ from mfderiv I 𝓘(ℝ) (fun x => ∑ j : s, G j x) y v) =
        ∑ j : s, (show ℝ from mfderiv I 𝓘(ℝ) (G j) y v) := by
      have h : HasMFDerivAt I 𝓘(ℝ) (fun x => ∑ j : s, G j x) y
          (∑ j : s, (show TangentSpace I y →L[ℝ] ℝ from mfderiv I 𝓘(ℝ) (G j) y)) := by
        have h' := HasMFDerivAt.sum (I := I) (t := Finset.univ) (f := G)
          (f' := fun j => (show TangentSpace I y →L[ℝ] ℝ from mfderiv I 𝓘(ℝ) (G j) y))
          (z := y) fun j _ => (hd j).hasMFDerivAt
        have e : (∑ j : s, G j) = fun x => ∑ j : s, G j x :=
          funext fun x => Finset.sum_apply _ _ _
        rwa [e] at h'
      rw [h.mfderiv]
      exact sum_apply _ _ _
    refine ⟨v, ?_⟩
    rw [sum]
    refine Finset.sum_pos' (fun j _ => hv (G j) ((hGs j).contMDiffAt)
      (Eventually.of_forall (hG0 j)) (hGz j q)) ⟨j₀, Finset.mem_univ _, ?_⟩
    have prod : (show ℝ from mfderiv I 𝓘(ℝ) (G j₀) y v) = ρ j₀ y := by
      have hρd : MDifferentiableAt I 𝓘(ℝ) (ρ j₀) y := (ρ j₀).contMDiff.mdifferentiableAt h1
      have hgd : MDifferentiableAt I 𝓘(ℝ) (g j₀) y :=
        ((hg j₀).contMDiffAt ((hUo j₀).mem_nhds (hsupp j₀ y hj₀.ne'))).mdifferentiableAt h1
      have h := hρd.hasMFDerivAt.mul hgd.hasMFDerivAt
      change (show ℝ from mfderiv I 𝓘(ℝ) (⇑(ρ j₀) * g j₀) y v) = _
      rw [h.mfderiv]
      change ρ j₀ y * (show ℝ from mfderiv I 𝓘(ℝ) (g j₀) y v) +
        g j₀ y * (show ℝ from mfderiv I 𝓘(ℝ) (ρ j₀) y v) = _
      rw [hv1, hy, hzero j₀ q (hsupp j₀ y hj₀.ne'), zero_mul, add_zero, mul_one]
    rw [prod]
    exact hj₀

theorem exists_sideField (h : c.total → ℝ) (hs : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ h)
    (hd : ∀ q, ∃ v : TangentSpace (cobordismModel (k + 1)) (c.side q),
      0 < (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) h (c.side q) v)) :
    ∃ W : (x : c.total) → TangentSpace (cobordismModel (k + 1)) x,
      Continuous (fun x => (⟨x, W x⟩ : TangentBundle (cobordismModel (k + 1)) c.total)) ∧
      ∀ q, 0 < (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) h (c.side q) (W (c.side q))) := by
  set I := cobordismModel (k + 1) with hI
  let t : (x : c.total) → Set (TangentSpace I x) := fun x =>
    {w | x ∈ range c.side → 0 < (show ℝ from mfderiv I 𝓘(ℝ) h x w)}
  have conv (x : c.total) : Convex ℝ (t x) := by
    intro a ha b hb r r' hr hr' hrr hx
    let D : TangentSpace I x →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) h x
    change 0 < D (r • a + r' • b)
    rw [map_add, map_smul, map_smul]
    have h1 : 0 < D a := ha hx
    have h2 : 0 < D b := hb hx
    rcases eq_or_lt_of_le hr with h0 | h0
    · have : r' = 1 := by rw [← h0, zero_add] at hrr; exact hrr
      rw [← h0, this, zero_smul, one_smul, zero_add]
      exact h2
    · exact add_pos_of_pos_of_nonneg (mul_pos h0 h1) (mul_nonneg hr' h2.le)
  have loc (x₀ : c.total) : ∃ U ∈ 𝓝 x₀, ∃ sl : (x : c.total) → TangentSpace I x,
      ContMDiffOn I (I.prod 𝓘(ℝ, Model k)) ∞
        (fun x => TotalSpace.mk' (Model k) x (sl x)) U ∧ ∀ y ∈ U, sl y ∈ t y := by
    by_cases hx : x₀ ∈ range c.side
    swap
    · refine ⟨(range c.side)ᶜ, (isClosed_range_side c).isOpen_compl.mem_nhds hx, fun _ => 0,
        (contMDiff_zeroSection ℝ (TangentSpace I : c.total → Type _)).contMDiffOn,
        fun y hy hy' => (hy hy').elim⟩
    obtain ⟨q, rfl⟩ := hx
    obtain ⟨v, hv⟩ := hd q
    set e := trivializationAt (Model k) (TangentSpace I : c.total → Type _) (c.side q) with he
    have hmem : c.side q ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
    obtain ⟨v₀, hv₀⟩ : ∃ w : Model k, w = (e ⟨c.side q, v⟩).2 := ⟨_, rfl⟩
    set sl : (x : c.total) → TangentSpace I x := fun x => e.symm x v₀ with hsl
    have smooth : ContMDiffOn I (I.prod 𝓘(ℝ, Model k)) ∞
        (fun x => TotalSpace.mk' (Model k) x (sl x)) e.baseSet := by
      refine (Trivialization.contMDiffOn_section_iff e e.open_baseSet subset_rfl).2 ?_
      exact contMDiffOn_const.congr fun y hy =>
        show (e ⟨y, e.symm y v₀⟩).2 = v₀ from congrArg Prod.snd (e.apply_mk_symm hy v₀)
    have value : sl (c.side q) = v := by
      change e.symm (c.side q) v₀ = v
      rw [hv₀]
      exact e.symm_apply_apply_mk hmem v
    have cont : ContinuousOn (fun x => (show ℝ from mfderiv I 𝓘(ℝ) h x (sl x))) e.baseSet := by
      have h1 : Continuous (tangentMap I 𝓘(ℝ) h) := hs.continuous_tangentMap (mod_cast le_top)
      have h2 := h1.comp_continuousOn smooth.continuousOn
      have h3 := continuous_snd.comp_continuousOn
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).continuous.comp_continuousOn h2)
      exact h3
    have pos : ∀ᶠ x in 𝓝 (c.side q), 0 < (show ℝ from mfderiv I 𝓘(ℝ) h x (sl x)) := by
      refine (cont.continuousAt (e.open_baseSet.mem_nhds hmem)).preimage_mem_nhds
        (isOpen_Ioi.mem_nhds ?_)
      change 0 < (show ℝ from mfderiv I 𝓘(ℝ) h (c.side q) (sl (c.side q)))
      rw [value]
      exact hv
    refine ⟨e.baseSet ∩ {x | 0 < (show ℝ from mfderiv I 𝓘(ℝ) h x (sl x))},
      inter_mem (e.open_baseSet.mem_nhds hmem) pos, sl, smooth.mono inter_subset_left,
      fun y hy _ => hy.2⟩
  obtain ⟨W, hW⟩ := exists_contMDiffSection_forall_mem_convex_of_local (I := I) (n := (⊤ : ℕ∞))
    (F_fiber := Model k) (TangentSpace I : c.total → Type _) t conv loc
  exact ⟨fun x => W x, W.contMDiff.continuous, fun q => hW _ (mem_range_self q)⟩

end Novikov.HomotopySphere.EvenSurgery.Closing
