module

public import Novikov.SmoothCobordism.Slide.Presentation
public import Novikov.SmoothCobordism.Slide.FlowLevel
public import Novikov.SmoothCobordism.Level.Manifold
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Geometry.Manifold.Instances.Sphere

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.HandleSlide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Slide Whitney Level

universe u

theorem dimH_image_le_of_contMDiffOn {d : ℕ} {S F : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) S] [IsManifold (𝓡 d) ∞ S]
    [SecondCountableTopology S] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {h : S → F} {U : Set S} (hU : IsOpen U)
    (hh : ContMDiffOn (𝓡 d) 𝓘(ℝ, F) ∞ h U) : dimH (h '' U) ≤ d := by
  have key : ∀ x ∈ U, ∃ N ∈ 𝓝[U] x, dimH (h '' N) ≤ d := by
    intro x hx
    set φ := extChartAt (𝓡 d) x with hφ
    have htgt : φ.target ∩ φ.symm ⁻¹' U ∈ 𝓝 (φ x) := by
      refine inter_mem (extChartAt_target_mem_nhds x) ?_
      exact (continuousAt_extChartAt_symm x).preimage_mem_nhds
        (by rw [extChartAt_to_inv]; exact hU.mem_nhds hx)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 htgt
    have hs : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, F) ∞ (h ∘ φ.symm)
        (ball (φ x) r) :=
      hh.comp ((contMDiffOn_extChartAt_symm x).mono fun z hz => (hball hz).1)
        fun z hz => (hball hz).2
    have h₁ : ContDiffOn ℝ 1 (h ∘ φ.symm) (ball (φ x) r) :=
      (contMDiffOn_iff_contDiffOn.1 hs).of_le (by simp)
    refine ⟨φ.source ∩ φ ⁻¹' ball (φ x) r, mem_nhdsWithin_of_mem_nhds (inter_mem
      (extChartAt_source_mem_nhds x)
      ((continuousAt_extChartAt x).preimage_mem_nhds (ball_mem_nhds _ hr))), ?_⟩
    have h₂ : h '' (φ.source ∩ φ ⁻¹' ball (φ x) r) ⊆ (h ∘ φ.symm) '' ball (φ x) r := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨φ y, hy.2, by rw [comp_apply, φ.left_inv hy.1]⟩
    refine (dimH_mono h₂).trans ((h₁.differentiableOn one_ne_zero).dimH_image_le.trans ?_)
    refine (dimH_mono (subset_univ _)).trans ?_
    rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin]
  choose! N hN hdim using key
  obtain ⟨t, htU, htc, htcov⟩ := TopologicalSpace.countable_cover_nhdsWithin hN
  have h₁ : h '' U ⊆ ⋃ x ∈ t, h '' N x := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (htcov hy)
    exact mem_iUnion₂.2 ⟨x, hx, y, hyx, rfl⟩
  refine (dimH_mono h₁).trans ?_
  rw [dimH_bUnion htc]
  exact iSup₂_le fun x hx => hdim x (htU hx)

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

theorem locallyPathConnected_total (c : RelativeCobordism V V' B) :
    LocallyPathConnectedSpace c.total := by
  have hconvex : Convex ℝ {v : Fin (k + 1) → ℝ | ∀ i : Fin (k + 1), i.val = 0 → 0 ≤ v i} :=
    fun _ hu _ hv _ _ ha hb _ i hi => add_nonneg (mul_nonneg ha (hu i hi)) (mul_nonneg hb (hv i hi))
  have : LocallyPathConnectedSpace (ManifoldHalfSpace (k + 1)) := hconvex.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) :=
    inferInstanceAs (LocallyPathConnectedSpace (ManifoldHalfSpace (k + 1) × EuclideanHalfSpace 1))
  exact ChartedSpace.locallyPathConnectedSpace
    (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) c.total

theorem dense_value_mem_Ioo (f : c.MorseFunction) : Dense {x : c.total | f x ∈ Ioo (0 : ℝ) 1} := by
  set I := cobordismModel (k + 1) with hI
  intro x
  set φ := extChartAt I x with hφ
  have hint : interior (range I) ∈ 𝓝[interior (range I)] (φ x) := self_mem_nhdsWithin
  have hcl : φ x ∈ closure (interior (range I)) :=
    I.range_subset_closure_interior (extChartAt_target_subset_range x (mem_extChartAt_target x))
  have : (𝓝[interior (range I)] (φ x)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have htend : Tendsto φ.symm (𝓝[interior (range I)] (φ x)) (𝓝 x) := by
    have h₁ : ContinuousWithinAt φ.symm φ.target (φ x) :=
      (continuousOn_extChartAt_symm x) _ (mem_extChartAt_target x)
    have h₂ : 𝓝[interior (range I)] (φ x) ≤ 𝓝[φ.target] (φ x) := by
      refine nhdsWithin_le_of_mem ?_
      exact nhdsWithin_mono _ interior_subset (extChartAt_target_mem_nhdsWithin x)
    have h₃ := h₁.tendsto.mono_left h₂
    rwa [extChartAt_to_inv] at h₃
  refine mem_closure_of_tendsto htend ?_
  have htgt : ∀ᶠ z in 𝓝[interior (range I)] (φ x), z ∈ φ.target :=
    nhdsWithin_mono _ interior_subset (extChartAt_target_mem_nhdsWithin x)
  filter_upwards [htgt, hint] with z hz hzi
  have hsrc : φ.symm z ∈ (chartAt (ModelProd (ManifoldHalfSpace (k + 1))
      (EuclideanHalfSpace 1)) x).source := by
    rw [← extChartAt_source I]
    exact φ.map_target hz
  have hin : I.IsInteriorPoint (φ.symm z) := by
    refine (MorseExistence.isInteriorPoint_iff_of_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) x) hsrc).2 ?_
    have h : (chartAt (ModelProd (ManifoldHalfSpace (k + 1))
        (EuclideanHalfSpace 1)) x).extend I (φ.symm z) = z := φ.right_inv hz
    rw [h]
    exact hzi
  have hnb : φ.symm z ∉ I.boundary c.total :=
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).mp hin
  rw [c.boundary_total] at hnb
  have hm := f.mem_Icc (φ.symm z)
  refine ⟨lt_of_le_of_ne hm.1 fun h => hnb (Or.inl (Or.inl ?_)),
    lt_of_le_of_ne hm.2 fun h => hnb (Or.inr ?_)⟩
  · exact (f.eq_zero_iff _).1 h.symm
  · exact (f.eq_one_iff _).1 h

theorem joined_of_tendsto {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    {γ : ℝ → X} (hγ : Continuous γ) {l : Filter ℝ} [l.NeBot] {p : X} (h : Tendsto γ l (𝓝 p)) :
    Joined (γ 0) p := by
  have hsub : range γ ⊆ pathComponent (γ 0) :=
    (isPathConnected_range hγ).subset_pathComponent (mem_range_self 0)
  exact (IsClosed.pathComponent (γ 0)).mem_of_tendsto h
    (Eventually.of_forall fun t => hsub (mem_range_self t))

theorem joined_level {q s α β : ℕ} {x : c.total} {ξ : f.GradientLikeField}
    (m : Marking ξ q s α β x) (hcrit : f.criticalPoints = range m.low ∪ range m.high)
    (z : c.total) : ∃ y, f y = m.value ∧ Joined z y := by
  have := locallyPathConnected_total c
  have hreg : ∀ p ∈ f.criticalPoints, f p ≠ m.value := by
    intro p hp
    rw [hcrit] at hp
    rcases hp with ⟨j, rfl⟩ | ⟨i, rfl⟩
    · exact (m.apply_low_lt j).ne
    · exact (m.lt_apply_high i).ne'
  have ha : m.value ∈ Ioo (0 : ℝ) 1 := ⟨m.value_pos, m.value_lt_one⟩
  have key : ∀ w : c.total, f w ∈ Ioo (0 : ℝ) 1 → ∃ y, f y = m.value ∧ Joined w y := by
    intro w hw
    have hflow : Continuous fun t => flow ξ t w := continuous_flow_time ξ w
    have hlim : ∀ {l : Filter ℝ} [l.NeBot] {p : c.total},
        Tendsto (fun t => flow ξ t w) l (𝓝 p) → Joined w p := by
      intro l _ p h
      have h' := joined_of_tendsto hflow h
      rwa [flow_zero] at h'
    have hrange : ∀ y ∈ range m.level.incl, f y = m.value := by
      intro y hy
      rw [m.level.range_eq] at hy
      exact hy
    rcases mem_levelDomain_or (ξ := ξ) hreg ha hw with h | ⟨p, hp, hpa, hwp⟩ | ⟨p, hp, hpa, hwp⟩
    · refine ⟨levelPush ξ m.value w, apply_levelPush h, ?_⟩
      have hsub : range (fun t => flow ξ t w) ⊆ pathComponent w :=
        (isPathConnected_range hflow).subset_pathComponent ⟨0, flow_zero ξ w⟩
      exact hsub (mem_range_self _)
    · rw [hcrit] at hp
      rcases hp with ⟨j, rfl⟩ | ⟨i, rfl⟩
      swap
      · exact absurd (m.lt_apply_high i) (not_lt.2 hpa.le)
      have h₁ : Joined w (m.low j) :=
        hlim ((mem_leftHandSet_iff ξ hw (by rw [hcrit]; exact Or.inl (mem_range_self j))).1 hwp)
      set y := m.level.incl (m.belt j m.beltPoint) with hy
      have hym : y ∈ ξ.rightHandSet (m.low j) := by
        have h : m.belt j m.beltPoint ∈ range (m.belt j) := mem_range_self _
        rwa [m.range_belt] at h
      have hyv : f y = m.value := hrange y (mem_range_self _)
      have h₂ : Joined y (m.low j) := by
        have h := (mem_rightHandSet_iff ξ (x := y) (hyv ▸ ha)
          (by rw [hcrit]; exact Or.inl (mem_range_self j))).1 hym
        have h' := joined_of_tendsto (continuous_flow_time ξ y) h
        rwa [flow_zero] at h'
      exact ⟨y, hyv, h₁.trans h₂.symm⟩
    · rw [hcrit] at hp
      rcases hp with ⟨j, rfl⟩ | ⟨i, rfl⟩
      · exact absurd (m.apply_low_lt j) (not_lt.2 hpa.le)
      have h₁ : Joined w (m.high i) :=
        hlim ((mem_rightHandSet_iff ξ hw (by rw [hcrit]; exact Or.inr (mem_range_self i))).1 hwp)
      set y := m.level.incl (m.sphere i m.spherePoint) with hy
      have hym : y ∈ ξ.leftHandSet (m.high i) := by
        have h : m.sphere i m.spherePoint ∈ range (m.sphere i) := mem_range_self _
        rwa [m.range_sphere] at h
      have hyv : f y = m.value := hrange y (mem_range_self _)
      have h₂ : Joined y (m.high i) := by
        have h := (mem_leftHandSet_iff ξ (x := y) (hyv ▸ ha)
          (by rw [hcrit]; exact Or.inr (mem_range_self i))).1 hym
        have h' := joined_of_tendsto (continuous_flow_time ξ y) h
        rwa [flow_zero] at h'
      exact ⟨y, hyv, h₁.trans h₂.symm⟩
  obtain ⟨w, hwz, hw⟩ := (dense_value_mem_Ioo f).inter_open_nonempty (pathComponent z)
    (IsOpen.pathComponent z) ⟨z, mem_pathComponent_self z⟩
  obtain ⟨y, hy, hj⟩ := key w hw
  exact ⟨y, hy, Joined.trans hwz hj⟩

theorem exists_basepoint {n : ℕ} {V V' : CompactManifold.{u} (manifoldModel (n + 1 + 1))}
    {B : CompactManifold.{u} (closedModel (n + 1))} {c : RelativeCobordism V V' B}
    {f : c.MorseFunction} {q s α β : ℕ} {x : c.total} {ξ : f.GradientLikeField}
    (m : Marking ξ q s α β x) (hcrit : f.criticalPoints = range m.low ∪ range m.high) :
    ∃ x₀ : c.total, f x₀ = m.value ∧ (cobordismModel (n + 1 + 1)).IsInteriorPoint x₀ ∧
      Joined x x₀ ∧ (∀ i, x₀ ∉ range (m.level.incl ∘ m.sphere i)) ∧
      ∀ j, x₀ ∉ range (m.level.incl ∘ m.belt j) := by
  set I := cobordismModel (n + 1 + 1) with hI
  obtain ⟨y, hy, hxy⟩ := joined_level m hcrit x
  have ha : m.value ∈ Ioo (0 : ℝ) 1 := ⟨m.value_pos, m.value_lt_one⟩
  have hncrit : mfderiv I 𝓘(ℝ) f y ≠ 0 := by
    intro h
    have hp : y ∈ f.criticalPoints := h
    rw [hcrit] at hp
    rcases hp with ⟨j, rfl⟩ | ⟨i, rfl⟩
    · exact (m.apply_low_lt j).ne hy
    · exact (m.lt_apply_high i).ne' hy
  obtain ⟨ψ, hψ, hys, i₀, hchart⟩ := exists_adaptedChart f (hy ▸ ha) hncrit
  set N : ((Fin (n + 2) → ℝ) × ℝ) ≃L[ℝ] _ := (normalForm n i₀).toContinuousLinearEquiv with hN
  set u₀ : Fin (n + 2) → ℝ := (N.symm (ψ.extend I y)).1 with hu₀
  have hyN : N (u₀, 0) = ψ.extend I y := by
    have h : (N.symm (ψ.extend I y)).2 = 0 := by
      have h' := (hchart y hys).1
      rwa [sub_self] at h'
    conv_rhs => rw [← N.apply_symm_apply (ψ.extend I y)]
    exact congrArg N (Prod.ext rfl h.symm)
  have hrange : ∀ (w : Fin (n + 2) → ℝ), N (w, 0) ∈ range I ↔ 0 ≤ w 0 ∧ 0 ≤ w 1 :=
    fun w => mem_range_normalForm n i₀ w 0
  have hu₀1 : 0 < u₀ 1 := (hchart y hys).2
  have hu₀0 : 0 ≤ u₀ 0 := by
    have h : N (u₀, 0) ∈ range I := by
      rw [hyN]
      exact ⟨ψ y, rfl⟩
    exact ((hrange _).1 h).1
  set σ : (Fin (n + 2) → ℝ) → c.total := fun w => (ψ.extend I).symm (N (w, 0)) with hσ
  have hσ0 : σ u₀ = y := by
    change (ψ.extend I).symm (N (u₀, 0)) = y
    rw [hyN]
    exact (ψ.extend I).left_inv (by rwa [ψ.extend_source])
  have hNc : Continuous fun w : Fin (n + 2) → ℝ => N (w, 0) :=
    N.continuous.comp (continuous_id.prodMk continuous_const)
  have hpos : ∀ᶠ w in 𝓝 u₀, 0 < w 1 :=
    (continuous_apply 1).continuousAt.eventually (eventually_gt_nhds hu₀1)
  have htgt : ∀ᶠ w in 𝓝 u₀, 0 ≤ w 0 → N (w, 0) ∈ (ψ.extend I).target := by
    have h₁ : ∀ᶠ z in 𝓝[range I] (ψ.extend I y), z ∈ (ψ.extend I).target :=
      ψ.extend_target_mem_nhdsWithin hys
    rw [eventually_nhdsWithin_iff, ← hyN] at h₁
    filter_upwards [hNc.continuousAt.eventually h₁, hpos] with w hw hw1 hw0
    exact hw ((hrange _).2 ⟨hw0, hw1.le⟩)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hpos.and htgt)
  set D : Set (Fin (n + 2) → ℝ) := ball u₀ δ ∩ {w | 0 ≤ w 0} with hD
  have hDc : Convex ℝ D :=
    (convex_ball _ _).inter (convex_halfSpace_ge (LinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (n + 2) => ℝ) 0).isLinear 0)
  have hu₀D : u₀ ∈ D := ⟨mem_ball_self hδ, hu₀0⟩
  have hσD : ContinuousOn σ D :=
    (ψ.continuousOn_extend_symm (I := I)).comp hNc.continuousOn fun w hw =>
      (hball w hw.1).2 hw.2
  have hJD : ∀ w ∈ D, Joined y (σ w) := by
    intro w hw
    have h := (hDc.isPathConnected ⟨u₀, hu₀D⟩).image' hσD
    have h' := h.joinedIn (σ u₀) (mem_image_of_mem _ hu₀D) (σ w) (mem_image_of_mem _ hw)
    rw [hσ0] at h'
    exact h'.joined
  set O : Set (Fin (n + 2) → ℝ) := ball u₀ δ ∩ {w | 0 < w 0} with hO
  have hOo : IsOpen O := isOpen_ball.inter (isOpen_lt continuous_const (continuous_apply 0))
  have hOne : O.Nonempty := by
    have h₁ : Tendsto (fun t : ℝ => u₀ + Pi.single 0 t) (𝓝 0) (𝓝 u₀) := by
      have h : Continuous fun t : ℝ => u₀ + Pi.single 0 t :=
        continuous_const.add (continuous_single (A := fun _ : Fin (n + 2) => ℝ) 0)
      have h' := h.tendsto 0
      rwa [Pi.single_zero, add_zero] at h'
    have h₂ : ∀ᶠ t : ℝ in 𝓝 0, u₀ + Pi.single 0 t ∈ ball u₀ δ :=
      h₁.eventually (ball_mem_nhds _ hδ)
    obtain ⟨t, ht, ht0⟩ := ((h₂.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    refine ⟨_, ht, ?_⟩
    change 0 < u₀ 0 + (Pi.single 0 t : Fin (n + 2) → ℝ) 0
    rw [Pi.single_eq_same]
    exact add_pos_of_nonneg_of_pos hu₀0 ht0
  set π : c.total → (Fin (n + 2) → ℝ) := fun z => (N.symm (ψ.extend I z)).1 with hπ
  have hbad : ∀ {d : ℕ} {S : Type} [TopologicalSpace S]
      [ChartedSpace (EuclideanSpace ℝ (Fin d)) S] [IsManifold (𝓡 d) ∞ S]
      [SecondCountableTopology S] (g : S → c.total), ContMDiff (𝓡 d) I ∞ g →
      dimH (π '' (g '' (g ⁻¹' ψ.source))) ≤ d := by
    intro d S _ _ _ _ g hg
    rw [image_image]
    have hUo : IsOpen (g ⁻¹' ψ.source) := ψ.open_source.preimage hg.continuous
    refine dimH_image_le_of_contMDiffOn hUo ?_
    have h₁ : ContMDiffOn (𝓡 d) 𝓘(ℝ, (Fin (n + 2) → ℝ) × EuclideanSpace ℝ (Fin 1)) ∞
        (fun z => ψ.extend I (g z)) (g ⁻¹' ψ.source) :=
      (ψ.contMDiffOn_extend hψ).comp hg.contMDiffOn fun _ h => h
    have h₂ : ContDiff ℝ ∞ fun z => (N.symm z).1 := contDiff_fst.comp N.symm.contDiff
    exact h₂.contMDiff.comp_contMDiffOn h₁
  have hsphere : ∀ i : Fin α, dimH (π '' (range (m.level.incl ∘ m.sphere i) ∩ ψ.source)) ≤
      (q + 2 : ℕ) := by
    intro i
    rw [← image_preimage_eq_range_inter]
    exact hbad (d := q + 2) (S := HandleSphere (q + 3)) (m.level.incl ∘ m.sphere i)
      (m.level.isSmoothEmbedding.isImmersion.contMDiff.comp
        (m.isSmoothEmbedding_sphere i).isImmersion.contMDiff)
  have hbelt : ∀ j : Fin β, dimH (π '' (range (m.level.incl ∘ m.belt j) ∩ ψ.source)) ≤
      (s + 3 : ℕ) := by
    intro j
    rw [← image_preimage_eq_range_inter]
    exact hbad (d := s + 3) (S := HandleSphere (s + 4)) (m.level.incl ∘ m.belt j)
      (m.level.isSmoothEmbedding.isImmersion.contMDiff.comp
        (m.isSmoothEmbedding_belt j).isImmersion.contMDiff)
  set Bad : Set (Fin (n + 2) → ℝ) :=
    (⋃ i, π '' (range (m.level.incl ∘ m.sphere i) ∩ ψ.source)) ∪
      ⋃ j, π '' (range (m.level.incl ∘ m.belt j) ∩ ψ.source) with hBad
  have hdim : dimH Bad < finrank ℝ (Fin (n + 2) → ℝ) := by
    have hk := m.dim_eq
    rw [Module.finrank_fin_fun]
    have h : dimH Bad ≤ (n + 1 : ℕ) := by
      rw [hBad, dimH_union, dimH_iUnion, dimH_iUnion]
      refine sup_le (iSup_le fun i => (hsphere i).trans ?_) (iSup_le fun j => (hbelt j).trans ?_)
      · exact_mod_cast (by omega : q + 2 ≤ n + 1)
      · exact_mod_cast (by omega : s + 3 ≤ n + 1)
    exact h.trans_lt (by exact_mod_cast Nat.lt_succ_self (n + 1))
  obtain ⟨w, hwO, hwB⟩ := (dense_compl_of_dimH_lt_finrank hdim).inter_open_nonempty O hOo hOne
  have hwD : w ∈ D := ⟨hwO.1, le_of_lt (show 0 < w 0 from hwO.2)⟩
  have hwt : N (w, 0) ∈ (ψ.extend I).target := (hball w hwO.1).2 hwD.2
  have hσs : σ w ∈ ψ.source := by
    rw [← ψ.extend_source (I := I)]
    exact (ψ.extend I).map_target hwt
  have hσr : ψ.extend I (σ w) = N (w, 0) := (ψ.extend I).right_inv hwt
  have hπσ : π (σ w) = w := by
    change (N.symm (ψ.extend I (σ w))).1 = w
    rw [hσr, N.symm_apply_apply]
  have hfσ : f (σ w) = m.value := by
    have h := (hchart _ hσs).1
    change (N.symm (ψ.extend I (σ w))).2 = f (σ w) - f y at h
    rw [hσr, N.symm_apply_apply, hy] at h
    exact (sub_eq_zero.1 h.symm)
  have hint : I.IsInteriorPoint (σ w) := by
    refine (MorseExistence.isInteriorPoint_iff_of_maximalAtlas hψ hσs).2 ?_
    rw [hσr]
    have h₁ : ∀ᶠ v in 𝓝 w, N (v, 0) ∈ range I := by
      have h₂ : ∀ᶠ v : Fin (n + 2) → ℝ in 𝓝 w, 0 < v 0 ∧ 0 < v 1 :=
        ((continuous_apply 0).continuousAt.eventually (eventually_gt_nhds hwO.2)).and
          ((continuous_apply 1).continuousAt.eventually (eventually_gt_nhds (hball w hwO.1).1))
      exact h₂.mono fun v hv => (hrange v).2 ⟨hv.1.le, hv.2.le⟩
    have h₃ : {z : Fin (n + 2) → ℝ | 0 < z 0 ∧ 0 < z 1} ∈ 𝓝 w :=
      (((continuous_apply 0).continuousAt.eventually (eventually_gt_nhds hwO.2)).and
        ((continuous_apply 1).continuousAt.eventually (eventually_gt_nhds (hball w hwO.1).1)))
    set T : Set _ := (fun z => (N.symm z)) ⁻¹' ({v | 0 < v 0 ∧ 0 < v 1} ×ˢ univ) with hT
    have hTo : IsOpen T :=
      (((isOpen_lt continuous_const (continuous_apply 0)).inter
        (isOpen_lt continuous_const (continuous_apply 1))).prod isOpen_univ).preimage
        N.symm.continuous
    have hTr : T ⊆ range I := by
      intro z hz
      have h₄ := mem_range_normalForm n i₀ (N.symm z).1 (N.symm z).2
      change N (N.symm z) ∈ range I ↔ _ at h₄
      rw [N.apply_symm_apply] at h₄
      exact h₄.2 ⟨hz.1.1.le, hz.1.2.le⟩
    refine interior_maximal hTr hTo ?_
    change N.symm (N (w, 0)) ∈ ({v : Fin (n + 2) → ℝ | 0 < v 0 ∧ 0 < v 1} ×ˢ (univ : Set ℝ))
    rw [N.symm_apply_apply]
    exact ⟨⟨hwO.2, (hball w hwO.1).1⟩, mem_univ _⟩
  refine ⟨σ w, hfσ, hint, hxy.trans (hJD w hwD), fun i h => hwB (Or.inl ?_),
    fun j h => hwB (Or.inr ?_)⟩
  · exact mem_iUnion.2 ⟨i, σ w, ⟨h, hσs⟩, hπσ⟩
  · exact mem_iUnion.2 ⟨j, σ w, ⟨h, hσs⟩, hπσ⟩

end Novikov.SmoothCobordism.HandleSlide
