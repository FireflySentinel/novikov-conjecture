module

public import Novikov.SmoothCobordism.Slide.NormalOrientation

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide

open Whitney

theorem exists_partialDiffeomorph_eqOn {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {N P : Type*} [TopologicalSpace N]
    [ChartedSpace H N] [TopologicalSpace P] [ChartedSpace H P] {Φ : N → P} {y : N}
    (h : IsLocalDiffeomorphAt J J ∞ Φ y) :
    ∃ ψ : PartialDiffeomorph J J N P ∞, y ∈ ψ.source ∧ EqOn Φ ψ ψ.source := by
  refine ⟨h.localInverse.symm, h.localInverse_mem_target, fun z hz => ?_⟩
  have h₁ : h.localInverse.symm z ∈ h.localInverse.source := h.localInverse.symm.map_source' hz
  have h₂ : h.localInverse (h.localInverse.symm z) = z := h.localInverse.right_inv' hz
  have h₃ := h.localInverse_right_inv h₁
  rw [h₂] at h₃
  exact h₃

theorem exists_transported_chart {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace G] {J : ModelWithCorners ℝ E G} {N P : Type*} [TopologicalSpace N]
    [ChartedSpace G N] [TopologicalSpace P] [ChartedSpace G P] [IsManifold J ∞ N]
    [IsManifold J ∞ P] (ψ : OpenPartialHomeomorph N P) (h : ContMDiffOn J J ∞ ψ ψ.source)
    (h' : ContMDiffOn J J ∞ ψ.symm ψ.target) (κ : OpenPartialHomeomorph N G)
    (hκ : κ ∈ IsManifold.maximalAtlas J ∞ N) :
    ∃ d ∈ IsManifold.maximalAtlas J ∞ P,
      (∀ y ∈ ψ.source, y ∈ κ.source → ψ y ∈ d.source) ∧
      ∀ y ∈ ψ.source, d.extend J (ψ y) = κ.extend J y := by
  refine ⟨ψ.symm.trans κ, ?_, fun y hy hy' => ?_, fun y hy => ?_⟩
  · refine DiffStructure.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · exact (contMDiffOn_of_mem_maximalAtlas hκ).comp (h'.mono fun z hz => hz.1)
        fun z hz => hz.2
    · exact h.comp ((contMDiffOn_symm_of_mem_maximalAtlas hκ).mono fun v hv => hv.1)
        fun v hv => hv.2
  · refine ⟨ψ.map_source hy, ?_⟩
    change ψ.symm (ψ y) ∈ κ.source
    rw [ψ.left_inv hy]
    exact hy'
  · change J (κ (ψ.symm (ψ y))) = J (κ y)
    rw [ψ.left_inv hy]

theorem exists_restricted_chart {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (κ : OpenPartialHomeomorph M H)
    (hκ : κ ∈ IsManifold.maximalAtlas I ∞ M) (W : Set M) (hW : IsOpen W) :
    ∃ e ∈ IsManifold.maximalAtlas I ∞ M, (∀ z, z ∈ e.source ↔ z ∈ κ.source ∧ z ∈ W) ∧
      ∀ v ∈ (e.extend I).target, v ∈ (κ.extend I).target ∧ (κ.extend I).symm v ∈ W ∧
        (e.extend I).symm v = (κ.extend I).symm v := by
  refine ⟨κ.restr W, restr_mem_maximalAtlas (contDiffGroupoid ∞ I) hκ hW,
    fun z => by rw [κ.restr_source' W hW]; rfl, fun v hv => ?_⟩
  rw [OpenPartialHomeomorph.extend_target, κ.restr_target W, hW.interior_eq] at hv
  obtain ⟨⟨hv₁, hv₂⟩, hv₃⟩ := hv
  refine ⟨?_, hv₂, rfl⟩
  rw [OpenPartialHomeomorph.extend_target]
  exact ⟨hv₁, hv₃⟩

theorem isSmoothEmbedding_comp_of_isLocalDiffeomorphAt {E E' H G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H]
    [TopologicalSpace G] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' G}
    {M N P : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [TopologicalSpace N]
    [ChartedSpace G N] [TopologicalSpace P] [ChartedSpace G P] [T2Space P] [IsManifold I ∞ M]
    [IsManifold J ∞ N] [IsManifold J ∞ P] {S : M → N} {Φ : N → P} {O : Set N}
    (hS : Manifold.IsSmoothEmbedding I J ∞ S) (hmem : ∀ x, S x ∈ O)
    (hΦ : ∀ y ∈ O, IsLocalDiffeomorphAt J J ∞ Φ y) (hinj : InjOn Φ O) :
    Manifold.IsSmoothEmbedding I J ∞ (Φ ∘ S) := by
  have hcont : Continuous (Φ ∘ S) := continuous_iff_continuousAt.mpr fun x =>
    (hΦ _ (hmem x)).contMDiffAt.continuousAt.comp hS.isEmbedding.continuous.continuousAt
  refine ⟨?_, (hcont.isClosedEmbedding fun a b h => hS.isEmbedding.injective
    (hinj (hmem a) (hmem b) h)).isEmbedding⟩
  have hF : Manifold.IsImmersionOfComplement hS.isImmersion.complement I J ∞ (Φ ∘ S) := by
    intro x
    have hx := hS.isImmersion.isImmersionOfComplement_complement x
    obtain ⟨ψ, hψx, hψ⟩ := exists_partialDiffeomorph_eqOn (hΦ (S x) (hmem x))
    obtain ⟨ψo, hψs, hψt, hψf, hψi, hψc, hψc'⟩ : ∃ ψo : OpenPartialHomeomorph N P,
        ψo.source = ψ.source ∧ ψo.target = ψ.target ∧ (∀ y, ψo y = ψ y) ∧
        (∀ w, ψo.symm w = ψ.invFun w) ∧ ContMDiffOn J J ∞ ψo ψo.source ∧
        ContMDiffOn J J ∞ ψo.symm ψo.target :=
      ⟨ψ.toOpenPartialHomeomorph, rfl, rfl, fun _ => rfl, fun _ => rfl, ψ.contMDiffOn_toFun,
        ψ.contMDiffOn_invFun⟩
    obtain ⟨d, hdmax, hmemd, hdval⟩ := exists_transported_chart (J := J) ψo hψc hψc'
      hx.codChart hx.codChart_mem_maximalAtlas
    obtain ⟨e, hemax, hesource, heext⟩ := exists_restricted_chart (I := I) hx.domChart
      hx.domChart_mem_maximalAtlas _ (ψo.open_source.preimage hS.isEmbedding.continuous)
    have hΦψ : ∀ z, S z ∈ ψo.source → (Φ ∘ S) z = ψo (S z) := fun z hz =>
      (hψ (hψs ▸ hz)).trans (hψf _).symm
    have hxψ : S x ∈ ψo.source := hψs.symm ▸ hψx
    refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt hcont.continuousAt hx.equiv
      e d ((hesource x).mpr ⟨hx.mem_domChart_source, hxψ⟩)
      (by rw [hΦψ x hxψ]; exact hmemd _ hxψ hx.mem_codChart_source) hemax hdmax ?_
    intro v hv
    obtain ⟨hv₁, hv₂, hv₃⟩ := heext v hv
    have h₁ := hx.writtenInCharts hv₁
    change d.extend J ((Φ ∘ S) ((e.extend I).symm v)) = _
    rw [hv₃, hΦψ _ hv₂, hdval _ hv₂]
    exact h₁
  exact hF.isImmersion

theorem homotopic_path_transfer {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {i₀ i₁ : C(X, Y)} (H : ContinuousMap.Homotopy i₀ i₁) {y₀ y₁ : X} (σ : Path y₀ y₁) :
    Path.Homotopic.Quotient.mk ((H.evalAt y₀).trans (σ.map i₁.continuous)) =
      Path.Homotopic.Quotient.mk ((σ.map i₀.continuous).trans (H.evalAt y₁)) := by
  obtain ⟨p⟩ : Nonempty (Path.Homotopic ((σ.map i₀.continuous).trans (H.evalAt y₁))
      ((H.evalAt y₀).trans (σ.map i₁.continuous))) :=
    ⟨Path.Homotopic.map_trans_evalAt H σ⟩
  exact (Path.Homotopic.Quotient.eq.mpr p).symm

theorem path_transfer_crossing {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {i₀ i₁ : C(X, Y)} (H : ContinuousMap.Homotopy i₀ i₁) {s₀ s t₀ : X} (σ : Path s₀ s)
    (τ : Path s t₀) {x : Y} (a : Path x (i₀ s₀)) (b : Path (i₀ t₀) x) :
    Path.Homotopic.Quotient.mk ((a.trans (H.evalAt s₀)).trans ((σ.map i₁.continuous).trans
        ((τ.map i₁.continuous).trans ((H.evalAt t₀).symm.trans b)))) =
      Path.Homotopic.Quotient.mk (a.trans ((σ.map i₀.continuous).trans
        ((τ.map i₀.continuous).trans b))) := by
  have h₁ := homotopic_path_transfer H σ
  have h₂ := homotopic_path_transfer H τ
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h₁ h₂ ⊢
  rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc
    (Path.Homotopic.Quotient.mk (H.evalAt s₀)), h₁, Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (H.evalAt s)), h₂,
    Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc
    (Path.Homotopic.Quotient.mk (H.evalAt t₀)), Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

section LevelMap

variable {k : ℕ} {M P : Type*} [TopologicalSpace M]
  [ChartedSpace (ManifoldHalfSpace (k + 1)) M] [IsManifold (manifoldModel (k + 1)) ∞ M]
  [TopologicalSpace P] [ChartedSpace (ManifoldHalfSpace (k + 1)) P]
  [IsManifold (manifoldModel (k + 1)) ∞ P] {Φ : M → P}

def mapDet (Φ : M → P) (y : M) : ℝ :=
  LinearMap.det ((show (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) from
    mfderiv (manifoldModel (k + 1)) (manifoldModel (k + 1)) Φ y) :
    (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ))

omit [IsManifold (manifoldModel (k + 1)) ∞ M] [IsManifold (manifoldModel (k + 1)) ∞ P] in
theorem surjective_mfderiv_of_isLocalDiffeomorphAt {y : M}
    (h : IsLocalDiffeomorphAt (manifoldModel (k + 1)) (manifoldModel (k + 1)) ∞ Φ y) :
    Surjective (show (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) from
      mfderiv (manifoldModel (k + 1)) (manifoldModel (k + 1)) Φ y) :=
  (h.mfderivToContinuousLinearEquiv (by simp)).surjective

omit [IsManifold (manifoldModel (k + 1)) ∞ M] [IsManifold (manifoldModel (k + 1)) ∞ P] in
theorem mapDet_ne_zero {y : M}
    (h : IsLocalDiffeomorphAt (manifoldModel (k + 1)) (manifoldModel (k + 1)) ∞ Φ y) :
    mapDet (k := k) Φ y ≠ 0 := fun h0 => by
  have hker := LinearMap.bot_lt_ker_of_det_eq_zero h0
  have hinj : Injective (show (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) from
      mfderiv (manifoldModel (k + 1)) (manifoldModel (k + 1)) Φ y) :=
    (h.mfderivToContinuousLinearEquiv (by simp)).injective
  exact hker.ne' (LinearMap.ker_eq_bot.mpr hinj)

theorem mfderiv_chartAt_eq_extChartAt {u y : M}
    (hy : y ∈ (chartAt (ManifoldHalfSpace (k + 1)) u).source) :
    mfderiv (manifoldModel (k + 1)) (manifoldModel (k + 1))
        (chartAt (ManifoldHalfSpace (k + 1)) u) y =
      mfderiv (manifoldModel (k + 1)) 𝓘(ℝ, Fin (k + 1) → ℝ)
        (extChartAt (manifoldModel (k + 1)) u) y := by
  have h₁ := (mdifferentiableAt_chartAt_of_mem (manifoldModel (k + 1)) hy).hasMFDerivAt
  have h₂ := ((manifoldModel (k + 1)).hasMFDerivAt
    (x := chartAt (ManifoldHalfSpace (k + 1)) u y)).comp y h₁
  exact h₂.mfderiv.symm

theorem eventually_unitSign_mapDet {x : M} {O : Set M} (hO : IsOpen O) (hx : x ∈ O)
    (hΦ : ∀ y ∈ O, IsLocalDiffeomorphAt (manifoldModel (k + 1)) (manifoldModel (k + 1)) ∞ Φ y)
    (hint : (manifoldModel (k + 1)).IsInteriorPoint x) :
    ∀ᶠ w in 𝓝 x, unitSign (mapDet (k := k) Φ w) *
        unitSign (chartDet (manifoldModel (k + 1)) x w) =
      unitSign (mapDet (k := k) Φ x) *
        unitSign (chartDet (manifoldModel (k + 1)) (Φ x) (Φ w)) := by
  set J := manifoldModel (k + 1) with hJ
  have hΦc : ContinuousAt Φ x := (hΦ x hx).contMDiffAt.continuousAt
  have hΦint : J.IsInteriorPoint (Φ x) := ((hΦ x hx).isInteriorPoint_iff (by simp)).mp hint
  set F : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) :=
    extChartAt J (Φ x) ∘ Φ ∘ (extChartAt J x).symm with hF
  have hxs : x ∈ (chartAt (ManifoldHalfSpace (k + 1)) x).source := mem_chart_source _ x
  have hΦxs : Φ x ∈ (chartAt (ManifoldHalfSpace (k + 1)) (Φ x)).source := mem_chart_source _ _
  have hsymm : (extChartAt J x).symm (extChartAt J x x) = x :=
    (extChartAt J x).left_inv (mem_extChartAt_source x)
  have htarget := eventually_mem_interior_target J hxs hint
  have hFsmooth : ContDiffAt ℝ ∞ F (extChartAt J x x) := by
    have h₁ : ContMDiffAt 𝓘(ℝ, Fin (k + 1) → ℝ) J ∞ (extChartAt J x).symm (extChartAt J x x) :=
      (contMDiffOn_extChartAt_symm x).contMDiffAt htarget
    have h₂ : ContMDiffAt J J ∞ Φ ((extChartAt J x).symm (extChartAt J x x)) := by
      rw [hsymm]
      exact (hΦ x hx).contMDiffAt
    have h₃ : ContMDiffAt J 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ (extChartAt J (Φ x))
        (Φ ((extChartAt J x).symm (extChartAt J x x))) := by
      rw [hsymm]
      exact contMDiffAt_extChartAt' hΦxs
    exact contMDiffAt_iff_contDiffAt.mp
      (ContMDiffAt.comp (I' := J) (extChartAt J x x) h₃ (ContMDiffAt.comp (extChartAt J x x) h₂ h₁))
  set κ : M → ℝ := fun w => LinearMap.det ((fderiv ℝ F (extChartAt J x w) :
    (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ)) :
      (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ)) with hκ
  have hκc : ContinuousAt κ x := by
    have h₁ : ContinuousAt (fderiv ℝ F) (extChartAt J x x) :=
      (hFsmooth.fderiv_right (m := 0) (by simp)).continuousAt
    have h₂ : ContinuousAt (extChartAt J x) x := continuousAt_extChartAt x
    exact ContinuousLinearMap.continuous_det.continuousAt.comp (h₁.comp h₂)
  have hgood : ∀ᶠ w in 𝓝 x, w ∈ O ∧ J.IsInteriorPoint w ∧
      w ∈ (chartAt (ManifoldHalfSpace (k + 1)) x).source ∧
      Φ w ∈ (chartAt (ManifoldHalfSpace (k + 1)) (Φ x)).source ∧
      DifferentiableAt ℝ F (extChartAt J x w) := by
    have h₁ : ∀ᶠ w in 𝓝 x, J.IsInteriorPoint w :=
      (ModelWithCorners.isOpen_interior (I := J) (M := M) (n := ∞) (by simp)).mem_nhds hint
    have h₂ : ∀ᶠ w in 𝓝 x, Φ w ∈ (chartAt (ManifoldHalfSpace (k + 1)) (Φ x)).source :=
      hΦc.preimage_mem_nhds ((chartAt _ (Φ x)).open_source.mem_nhds hΦxs)
    have h₃ : ∀ᶠ w in 𝓝 x, DifferentiableAt ℝ F (extChartAt J x w) :=
      (continuousAt_extChartAt x).eventually
        ((hFsmooth.of_le (m := 1) (by
          exact_mod_cast le_top)).eventually (by simp) |>.mono fun _ h =>
            h.differentiableAt one_ne_zero)
    filter_upwards [hO.mem_nhds hx, h₁, (chartAt _ x).open_source.mem_nhds hxs, h₂, h₃]
      with w a b c d e using ⟨a, b, c, d, e⟩
  have hchain : ∀ w, w ∈ O → J.IsInteriorPoint w →
      w ∈ (chartAt (ManifoldHalfSpace (k + 1)) x).source →
      Φ w ∈ (chartAt (ManifoldHalfSpace (k + 1)) (Φ x)).source →
      DifferentiableAt ℝ F (extChartAt J x w) →
      chartDet J (Φ x) (Φ w) * mapDet (k := k) Φ w = κ w * chartDet J x w := by
    intro w hwO hwint hws hΦws hFd
    have hev : (extChartAt J (Φ x) ∘ Φ) =ᶠ[𝓝 w] F ∘ extChartAt J x := by
      have h : ∀ᶠ u in 𝓝 w, u ∈ (chartAt (ManifoldHalfSpace (k + 1)) x).source :=
        (chartAt _ x).open_source.mem_nhds hws
      filter_upwards [h] with u hu
      change extChartAt J (Φ x) (Φ u) =
        extChartAt J (Φ x) (Φ ((extChartAt J x).symm (extChartAt J x u)))
      rw [(extChartAt J x).left_inv (by rwa [extChartAt_source])]
    have hΦd : MDifferentiableAt J J Φ w :=
      (hΦ w hwO).contMDiffAt.mdifferentiableAt (by simp)
    have h₁ := ((contMDiffAt_extChartAt' (I := J) (n := ∞) hΦws).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp w hΦd.hasMFDerivAt
    have h₂ := (hFd.mdifferentiableAt.hasMFDerivAt.comp w
      (mdifferentiableAt_extChartAt (I := J) hws).hasMFDerivAt).congr_of_eventuallyEq hev
    have h := hasMFDerivAt_unique h₁ h₂
    have key : (show (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) from
          mfderiv J J (chartAt (ManifoldHalfSpace (k + 1)) (Φ x)) (Φ w)).comp
        (show (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) from mfderiv J J Φ w) =
        (fderiv ℝ F (extChartAt J x w)).comp
          (show (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) from
            mfderiv J J (chartAt (ManifoldHalfSpace (k + 1)) x) w) := by
      rw [mfderiv_chartAt_eq_extChartAt hΦws, mfderiv_chartAt_eq_extChartAt hws]
      refine h.trans ?_
      rw [mfderiv_eq_fderiv]
      rfl
    have hdet := congrArg (fun L : (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) =>
      LinearMap.det (L : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ))) key
    exact (LinearMap.det_comp _ _).symm.trans (hdet.trans (LinearMap.det_comp _ _))
  have h₀ := hgood.self_of_nhds
  have hκx : κ x = mapDet (k := k) Φ x := by
    have h := hchain x h₀.1 h₀.2.1 h₀.2.2.1 h₀.2.2.2.1 h₀.2.2.2.2
    rw [chartDet_self J x hint, chartDet_self J (Φ x) hΦint, one_mul, mul_one] at h
    exact h.symm
  have hκne : κ x ≠ 0 := hκx ▸ mapDet_ne_zero (hΦ x hx)
  filter_upwards [hgood, unitSign_eventually_eq hκc hκne] with w hw hsign
  have h := congrArg unitSign (hchain w hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2)
  have hΦw : J.IsInteriorPoint (Φ w) := ((hΦ w hw.1).isInteriorPoint_iff (by simp)).mp hw.2.1
  have n₁ : chartDet J (Φ x) (Φ w) ≠ 0 := chartDet_ne_zero J hw.2.2.2.1 hΦw
  have n₂ : mapDet (k := k) Φ w ≠ 0 := mapDet_ne_zero (hΦ w hw.1)
  have n₃ : chartDet J x w ≠ 0 := chartDet_ne_zero J hw.2.2.1 hw.2.1
  have n₄ : κ w ≠ 0 := fun h0 => by
    have h' := hchain w hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2
    rw [h0, zero_mul] at h'
    exact mul_ne_zero n₁ n₂ h'
  rw [unitSign_mul n₁ n₂, unitSign_mul n₄ n₃, hsign, hκx] at h
  have key : ∀ a b c d : ℤˣ, a * b = c * d → b * d = c * a := by decide
  exact key _ _ _ _ h

theorem exists_normalOrientation_comp {N : Type*} [TopologicalSpace N] {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] {T : N → M} (hT : Continuous T) {O : Set M}
    (hO : IsOpen O) (hmem : ∀ y, T y ∈ O)
    (hΦ : ∀ y ∈ O, IsLocalDiffeomorphAt (manifoldModel (k + 1)) (manifoldModel (k + 1)) ∞ Φ y)
    (hint : ∀ y, (manifoldModel (k + 1)).IsInteriorPoint (T y))
    (o : NormalOrientation (EuclideanSpace ℝ (Fin n)) (manifoldModel (k + 1)) T) :
    ∃ o' : NormalOrientation (EuclideanSpace ℝ (Fin n)) (manifoldModel (k + 1)) (Φ ∘ T),
      ∀ y, o'.sign y = o.sign y * unitSign (mapDet (k := k) Φ (T y)) := by
  refine ⟨⟨fun y => o.sign y * unitSign (mapDet (k := k) Φ (T y)), fun x => ?_⟩, fun _ => rfl⟩
  have h := hT.continuousAt.eventually
    (eventually_unitSign_mapDet (k := k) hO (hmem x) hΦ (hint x))
  have hchart : ∀ᶠ y in 𝓝 x, T y ∈ (chartAt (ManifoldHalfSpace (k + 1)) (T x)).source ∧
      Φ (T y) ∈ (chartAt (ManifoldHalfSpace (k + 1)) (Φ (T x))).source ∧
      y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source := by
    have h₁ := hT.continuousAt.preimage_mem_nhds
      ((chartAt (ManifoldHalfSpace (k + 1)) (T x)).open_source.mem_nhds (mem_chart_source _ _))
    have h₂ := ((hΦ _ (hmem x)).contMDiffAt.continuousAt.comp
      hT.continuousAt).preimage_mem_nhds
      ((chartAt (ManifoldHalfSpace (k + 1)) (Φ (T x))).open_source.mem_nhds
        (mem_chart_source _ _))
    have h₃ := (chartAt (EuclideanSpace ℝ (Fin n)) x).open_source.mem_nhds (mem_chart_source _ x)
    filter_upwards [h₁, h₂, h₃] with y a b c using ⟨a, b, c⟩
  filter_upwards [h, o.compatible x, hchart] with y hy ho hc
  have n₁ : chartDet (manifoldModel (k + 1)) (T x) (T y) ≠ 0 :=
    chartDet_ne_zero _ hc.1 (hint y)
  have n₂ : chartDet (manifoldModel (k + 1)) (Φ (T x)) (Φ (T y)) ≠ 0 :=
    chartDet_ne_zero _ hc.2.1 (((hΦ _ (hmem y)).isInteriorPoint_iff (by simp)).mp (hint y))
  change (((o.sign y * unitSign (mapDet (k := k) Φ (T y)) : ℤˣ)) : ℤ) =
    ((o.sign x * unitSign (mapDet (k := k) Φ (T x)) : ℤˣ) : ℤ) *
      (SignType.sign (chartDet (manifoldModel (k + 1)) (Φ (T x)) (Φ (T y))) : ℤ) *
      (SignType.sign (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (chartAt (EuclideanSpace ℝ (Fin n)) x) y).det : ℤ)
  change ((o.sign y : ℤˣ) : ℤ) = ((o.sign x : ℤˣ) : ℤ) *
    (SignType.sign (chartDet (manifoldModel (k + 1)) (T x) (T y)) : ℤ) * _ at ho
  set z : ℤ := (SignType.sign (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (chartAt (EuclideanSpace ℝ (Fin n)) x) y).det : ℤ) with hz
  rw [Units.val_mul, Units.val_mul, ho, ← coe_unitSign n₁, ← coe_unitSign n₂]
  have key : ∀ a b c d e : ℤˣ, b * c = d * e → a * c * b = a * d * e := by
    decide
  have h' := congrArg (fun w : ℤˣ => (w : ℤ)) (key (o.sign x) _ _ _ _ hy)
  simp only [Units.val_mul] at h'
  linear_combination z * h'

omit [IsManifold (manifoldModel (k + 1)) ∞ M] [IsManifold (manifoldModel (k + 1)) ∞ P] in
theorem isTransverse_comp {N₁ N₂ : Type*} [TopologicalSpace N₁] [TopologicalSpace N₂] {a b : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin a)) N₁] [ChartedSpace (EuclideanSpace ℝ (Fin b)) N₂]
    {S : N₁ → M} {T : N₂ → M} {O : Set M}
    (hS : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) (manifoldModel (k + 1)) ∞ S)
    (hT : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin b)) (manifoldModel (k + 1)) ∞ T)
    (hSm : ∀ x, S x ∈ O) (hTm : ∀ y, T y ∈ O)
    (hΦ : ∀ y ∈ O, IsLocalDiffeomorphAt (manifoldModel (k + 1)) (manifoldModel (k + 1)) ∞ Φ y)
    (hinj : InjOn Φ O)
    (h : IsTransverse (EuclideanSpace ℝ (Fin a)) (EuclideanSpace ℝ (Fin b))
      (manifoldModel (k + 1)) S T) :
    IsTransverse (EuclideanSpace ℝ (Fin a)) (EuclideanSpace ℝ (Fin b))
      (manifoldModel (k + 1)) (Φ ∘ S) (Φ ∘ T) := by
  intro x y hxy w
  have he : S x = T y := hinj (hSm x) (hTm y) hxy
  obtain ⟨v, hv⟩ := surjective_mfderiv_of_isLocalDiffeomorphAt (hΦ _ (hSm x)) w
  obtain ⟨u, hu⟩ := h x y he v
  refine ⟨u, ?_⟩
  have h₁ := mfderiv_comp x ((hΦ _ (hSm x)).contMDiffAt.mdifferentiableAt (by simp))
    (hS.mdifferentiableAt (x := x) (by simp))
  have h₂ := mfderiv_comp y ((hΦ _ (hTm y)).contMDiffAt.mdifferentiableAt (by simp))
    (hT.mdifferentiableAt (x := y) (by simp))
  change (show Fin (k + 1) → ℝ from mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin a))
      (manifoldModel (k + 1)) (Φ ∘ S) x u.1) +
    (show Fin (k + 1) → ℝ from mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin b))
      (manifoldModel (k + 1)) (Φ ∘ T) y u.2) = w
  rw [h₁, h₂]
  change (show (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) from
        mfderiv (manifoldModel (k + 1)) (manifoldModel (k + 1)) Φ (S x))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) (manifoldModel (k + 1)) S x u.1) +
    (show (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) from
        mfderiv (manifoldModel (k + 1)) (manifoldModel (k + 1)) Φ (T y))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin b)) (manifoldModel (k + 1)) T y u.2) = w
  rw [← he]
  refine (map_add _ _ _).symm.trans ?_
  refine (congrArg _ hu).trans hv

omit [IsManifold (manifoldModel (k + 1)) ∞ M] [IsManifold (manifoldModel (k + 1)) ∞ P] in
theorem intersectionSign_comp {a b : ℕ}
    {S : HandleSphere a → M} {T : HandleSphere b → M} {a' b' : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin a')) (HandleSphere a)]
    [ChartedSpace (EuclideanSpace ℝ (Fin b')) (HandleSphere b)]
    (e : (EuclideanSpace ℝ (Fin a') × EuclideanSpace ℝ (Fin b')) ≃L[ℝ] (Fin (k + 1) → ℝ))
    (oM : ManifoldOrientation (EuclideanSpace ℝ (Fin a')) (HandleSphere a))
    (oN : NormalOrientation (EuclideanSpace ℝ (Fin b')) (manifoldModel (k + 1)) T)
    (oN' : NormalOrientation (EuclideanSpace ℝ (Fin b')) (manifoldModel (k + 1)) (Φ ∘ T))
    (hoN : ∀ y, oN'.sign y = oN.sign y * unitSign (mapDet (k := k) Φ (T y)))
    (x : HandleSphere a) (y : HandleSphere b) (he : S x = T y)
    (hΦ : IsLocalDiffeomorphAt (manifoldModel (k + 1)) (manifoldModel (k + 1)) ∞ Φ (S x))
    (hS : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin a')) (manifoldModel (k + 1)) S x)
    (hT : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin b')) (manifoldModel (k + 1)) T y) :
    intersectionSign e oM oN' (Φ ∘ S) x y = intersectionSign e oM oN S x y := by
  have hΦT : IsLocalDiffeomorphAt (manifoldModel (k + 1)) (manifoldModel (k + 1)) ∞ Φ (T y) :=
    he ▸ hΦ
  set D : (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) :=
    mfderiv (manifoldModel (k + 1)) (manifoldModel (k + 1)) Φ (T y) with hD
  have hcross : crossingDerivative (EuclideanSpace ℝ (Fin a')) (EuclideanSpace ℝ (Fin b'))
        (manifoldModel (k + 1)) (Φ ∘ S) (Φ ∘ T) x y =
      D.comp (crossingDerivative (EuclideanSpace ℝ (Fin a')) (EuclideanSpace ℝ (Fin b'))
        (manifoldModel (k + 1)) S T x y) := by
    have h₁ := mfderiv_comp x (hΦ.contMDiffAt.mdifferentiableAt (by simp)) hS
    have h₂ := mfderiv_comp y (hΦT.contMDiffAt.mdifferentiableAt (by simp)) hT
    refine ContinuousLinearMap.ext fun u => ?_
    change (show Fin (k + 1) → ℝ from mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin a'))
        (manifoldModel (k + 1)) (Φ ∘ S) x u.1) +
      (show Fin (k + 1) → ℝ from mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin b'))
        (manifoldModel (k + 1)) (Φ ∘ T) y u.2) =
      D ((show Fin (k + 1) → ℝ from mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin a'))
          (manifoldModel (k + 1)) S x u.1) +
        (show Fin (k + 1) → ℝ from mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin b'))
          (manifoldModel (k + 1)) T y u.2))
    rw [h₁, h₂, map_add]
    congr 1
    change (show (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) from
        mfderiv (manifoldModel (k + 1)) (manifoldModel (k + 1)) Φ (S x))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin a')) (manifoldModel (k + 1)) S x u.1) = _
    rw [he]
  have hn : mapDet (k := k) Φ (T y) ≠ 0 := mapDet_ne_zero hΦT
  have hsq : ∀ z : ℤˣ, (z : ℤ) * z = 1 := fun z => by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  unfold intersectionSign
  rw [hcross, hoN, ContinuousLinearMap.toLinearMap_comp, LinearMap.comp_assoc,
    LinearMap.det_comp, sign_mul, SignType.coe_mul, Units.val_mul]
  have hD' : ((SignType.sign (LinearMap.det (D : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ))) :
      SignType) : ℤ) = (unitSign (mapDet (k := k) Φ (T y)) : ℤ) :=
    (coe_unitSign hn).symm
  rw [hD']
  linear_combination ((oM.sign x : ℤ) * (oN.sign y : ℤ) *
    (SignType.sign (LinearMap.det ((crossingDerivative (EuclideanSpace ℝ (Fin a'))
      (EuclideanSpace ℝ (Fin b')) (manifoldModel (k + 1)) S T x y :
        EuclideanSpace ℝ (Fin a') × EuclideanSpace ℝ (Fin b') →ₗ[ℝ] (Fin (k + 1) → ℝ)) ∘ₗ
      (e.symm : (Fin (k + 1) → ℝ) →ₗ[ℝ] _))) : ℤ)) * hsq (unitSign (mapDet (k := k) Φ (T y)))

end LevelMap

end Novikov.SmoothCobordism.Slide
