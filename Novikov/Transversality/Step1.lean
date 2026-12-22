module

public import Novikov.Transversality.Open
public import Novikov.SmoothStructure.Product.Structure
public import Novikov.SmoothStructure.ProductStructure
public import OAI.GeometricTopology.InvarianceOfDomain.Embeddings
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

namespace Novikov.Transversality

variable {m n k : ℕ}

theorem pos_of_mapsTo_halfSpace {O : Set (Fin m → ℝ)} (hO : IsOpen O) (hm : k + n = m)
    (h : (Fin m → ℝ) → (Fin k → ℝ) × (Fin n → ℝ)) (hc : ContinuousOn h O) (hi : InjOn h O)
    (hp : ∀ u ∈ O, ∀ i : Fin k, i.val = 0 → 0 ≤ (h u).1 i) :
    ∀ u ∈ O, ∀ i : Fin k, i.val = 0 → 0 < (h u).1 i := by
  intro u hu i hi0
  have hd : finrank ℝ (Fin m → ℝ) = finrank ℝ ((Fin k → ℝ) × (Fin n → ℝ)) := by
    rw [finrank_prod, finrank_fin_fun, finrank_fin_fun, finrank_fin_fun, hm]
  have ho : IsOpen (h '' O) := OAI.GeometricTopology.InvarianceOfDomain.open_eqdim hd hc hi hO
  refine lt_of_le_of_ne (hp u hu i hi0) fun h0 => ?_
  have hline : Continuous fun t : ℝ => ((h u).1 + t • Pi.single i (1 : ℝ), (h u).2) :=
    (continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const
  have h₁ : ∀ᶠ t in 𝓝 (0 : ℝ), ((h u).1 + t • Pi.single i (1 : ℝ), (h u).2) ∈ h '' O := by
    refine hline.continuousAt.preimage_mem_nhds (ho.mem_nhds ?_)
    simp only [zero_smul, add_zero]
    exact mem_image_of_mem h hu
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp h₁
  have h₂ : -(ε / 2) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, norm_neg, Real.norm_of_nonneg (by positivity)]
    linarith
  obtain ⟨v, hv, hve⟩ := hball h₂
  have h₃ := hp v hv i hi0
  rw [hve] at h₃
  change 0 ≤ (h u).1 i + -(ε / 2) * (Pi.single i (1 : ℝ) : Fin k → ℝ) i at h₃
  rw [← h0, Pi.single_eq_same] at h₃
  linarith

theorem agree_of_concordance_isRel {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] {σ σ' : DiffStructure I M} (Γ : σ.Concordance σ') {S : Set M}
    (hΓ : Γ.IsRel S) {e e₀ : OpenPartialHomeomorph M H} (he : e ∈ σ'.atlas)
    (he₀ : e₀ ∈ σ.atlas) {x : M} (hx : x ∈ S) (hxe : x ∈ e.source) (hxe₀ : x ∈ e₀.source)
    (hi : I (e x) ∈ interior (range I)) (hi₀ : I (e₀ x) ∈ interior (range I)) :
    ContMDiffAt I I ∞ (e₀ ∘ e.symm) (e x) ∧ ContMDiffAt I I ∞ (e ∘ e₀.symm) (e₀ x) := by
  obtain ⟨U, hSU, hU⟩ := hΓ
  have hxU : (x, (1 : unitInterval)) ∈ U := hSU ⟨hx, mem_univ _⟩
  let := σ'.chartedSpace
  have := σ'.isManifold
  let csT := Γ.total.chartedSpace
  have := Γ.total.isManifold
  let ci : OpenPartialHomeomorph unitInterval (EuclideanHalfSpace 1) :=
    chartAt (EuclideanHalfSpace 1) (1 : unitInterval)
  have hci : ci ∈ DiffStructure.interval.atlas :=
    IsManifold.chart_mem_maximalAtlas _
  have h1ci : (1 : unitInterval) ∈ ci.source := mem_chart_source _ _
  let b : OpenPartialHomeomorph (M × unitInterval) (ModelProd H (EuclideanHalfSpace 1)) :=
    e₀.prod ci
  have hb : b ∈ (σ.prod DiffStructure.interval).atlas := by
    let := σ.chartedSpace
    have := σ.isManifold
    let := DiffStructure.interval.chartedSpace
    have := DiffStructure.interval.isManifold
    have hmax : e₀ ∈ IsManifold.maximalAtlas I ∞ M :=
      IsManifold.subset_maximalAtlas (show e₀ ∈ σ.atlas from he₀)
    have hmax' : ci ∈ IsManifold.maximalAtlas (𝓡∂ 1) ∞ unitInterval :=
      IsManifold.subset_maximalAtlas (show ci ∈ DiffStructure.interval.atlas from hci)
    exact IsManifold.mem_maximalAtlas_prod hmax hmax'
  obtain ⟨a, ha, haz⟩ := Γ.total.cover (x, (1 : unitInterval))
  have hbz : (x, (1 : unitInterval)) ∈ b.source := ⟨hxe₀, h1ci⟩
  have : Nonempty U := ⟨⟨_, hxU⟩⟩
  let ι := U.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : U → M × unitInterval)
  have hres (τ : DiffStructure (I.prod (𝓡∂ 1)) (M × unitInterval)) (c) (hc : c ∈ τ.atlas) :
      ι.trans c ∈ (τ.restrict U).atlas :=
    τ.mem_atlas_comap U.isOpen.isOpenEmbedding_subtypeVal hc
  have h₁ := hres Γ.total a ha
  have h₂ := hres (σ.prod DiffStructure.interval) b hb
  rw [← hU] at h₂
  have h₃ := (Γ.total.restrict U).compatible _ h₁ _ h₂
  have h₄ := (Γ.total.restrict U).compatible _ h₂ _ h₁
  have hzU : (⟨_, hxU⟩ : U) ∈ (ι.trans a).source := ⟨mem_univ _, haz⟩
  have hzU' : (⟨_, hxU⟩ : U) ∈ (ι.trans b).source := ⟨mem_univ _, hbz⟩
  have htr : ContMDiffAt (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) ∞ (b ∘ a.symm) (a (x, 1)) := by
    have h₅ := contMDiffOn_of_mem_contDiffGroupoid (I := I.prod (𝓡∂ 1)) (n := ∞) h₃
    have hmem : a (x, 1) ∈ ((ι.trans a).symm.trans (ι.trans b)).source := by
      refine ⟨(ι.trans a).map_source hzU, ?_⟩
      change (ι.trans a).symm ((ι.trans a) ⟨_, hxU⟩) ∈ (ι.trans b).source
      rw [(ι.trans a).left_inv hzU]
      exact hzU'
    have h₆ := h₅.contMDiffAt (((ι.trans a).symm.trans (ι.trans b)).open_source.mem_nhds hmem)
    refine h₆.congr_of_eventuallyEq ?_
    filter_upwards [((ι.trans a).symm.trans (ι.trans b)).open_source.mem_nhds hmem] with y hy
    have h₇ : y ∈ (ι.trans a).target := hy.1
    have h₈ := (ι.trans a).right_inv h₇
    change a (ι ((ι.trans a).symm y)) = y at h₈
    change b (a.symm y) = b (ι ((ι.trans a).symm y))
    have h₉ : ι ((ι.trans a).symm y) ∈ a.source := ((ι.trans a).map_target h₇).2
    exact congrArg b ((congrArg a.symm h₈.symm).trans (a.left_inv h₉))
  have htr' : MDifferentiableAt (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) (a ∘ b.symm) (b (x, 1)) := by
    have h₅ := contMDiffOn_of_mem_contDiffGroupoid (I := I.prod (𝓡∂ 1)) (n := ∞) h₄
    have hmem : b (x, 1) ∈ ((ι.trans b).symm.trans (ι.trans a)).source := by
      refine ⟨(ι.trans b).map_source hzU', ?_⟩
      change (ι.trans b).symm ((ι.trans b) ⟨_, hxU⟩) ∈ (ι.trans a).source
      rw [(ι.trans b).left_inv hzU']
      exact hzU
    have h₆ := h₅.contMDiffAt (((ι.trans b).symm.trans (ι.trans a)).open_source.mem_nhds hmem)
    refine (h₆.congr_of_eventuallyEq ?_).mdifferentiableAt (by simp)
    filter_upwards [((ι.trans b).symm.trans (ι.trans a)).open_source.mem_nhds hmem] with y hy
    have h₇ : y ∈ (ι.trans b).target := hy.1
    have h₈ := (ι.trans b).right_inv h₇
    change b (ι ((ι.trans b).symm y)) = y at h₈
    change a (b.symm y) = a (ι ((ι.trans b).symm y))
    have h₉ : ι ((ι.trans b).symm y) ∈ b.source := ((ι.trans b).map_target h₇).2
    exact congrArg a ((congrArg b.symm h₈.symm).trans (b.left_inv h₉))
  let j : M → M × unitInterval := fun y => (y, 1)
  obtain ⟨hj, hjd⟩ := Γ.slice_one
  have hemax : e ∈ IsManifold.maximalAtlas I ∞ M :=
    IsManifold.subset_maximalAtlas (show e ∈ σ'.atlas from he)
  have hamax : a ∈ IsManifold.maximalAtlas (I.prod (𝓡∂ 1)) ∞ (M × unitInterval) :=
    IsManifold.subset_maximalAtlas ha
  have hes : ContMDiffAt I I ∞ e.symm (e x) :=
    (contMDiffOn_symm_of_mem_maximalAtlas hemax).contMDiffAt
      (e.open_target.mem_nhds (e.map_source hxe))
  have has : ContMDiffAt (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) ∞ a (x, 1) :=
    (contMDiffOn_of_mem_maximalAtlas hamax).contMDiffAt (a.open_source.mem_nhds haz)
  have hex : e.symm (e x) = x := e.left_inv hxe
  have haj : ContMDiffAt I (I.prod (𝓡∂ 1)) ∞ (a ∘ j ∘ e.symm) (e x) := by
    have h₅ : ContMDiffAt (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) ∞ a (j (e.symm (e x))) := by
      rw [hex]
      exact has
    exact h₅.comp (e x) ((hj (e.symm (e x))).comp (e x) hes)
  have hbj : ContMDiffAt I (I.prod (𝓡∂ 1)) ∞ (b ∘ j ∘ e.symm) (e x) := by
    have h₅ : ContMDiffAt (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) ∞ (b ∘ a.symm)
        ((a ∘ j ∘ e.symm) (e x)) := by
      change ContMDiffAt _ _ ∞ (b ∘ a.symm) (a (e.symm (e x), 1))
      rw [hex]
      exact htr
    refine (h₅.comp (e x) haj).congr_of_eventuallyEq ?_
    have h₆ : ∀ᶠ y in 𝓝 (e x), j (e.symm y) ∈ a.source := by
      have hc : ContinuousAt (j ∘ e.symm) (e x) :=
        (continuous_id.prodMk continuous_const).continuousAt.comp
          (e.continuousAt_symm (e.map_source hxe))
      refine hc.preimage_mem_nhds (a.open_source.mem_nhds ?_)
      change (e.symm (e x), (1 : unitInterval)) ∈ a.source
      rw [hex]
      exact haz
    filter_upwards [h₆] with y hy
    exact (congrArg b (a.left_inv hy)).symm
  have hfwd : ContMDiffAt I I ∞ (e₀ ∘ e.symm) (e x) :=
    contMDiffAt_iff.mpr ⟨(contMDiffAt_iff.mp hbj).1.fst, (contMDiffAt_iff.mp hbj).2.fst⟩
  refine ⟨hfwd, ?_⟩
  let f : H → H := e₀ ∘ e.symm
  have hfd : Injective (mfderiv I (I.prod (𝓡∂ 1)) (b ∘ j ∘ e.symm) (e x)) := by
    have hjm : MDifferentiableAt I (I.prod (𝓡∂ 1)) j (e.symm (e x)) :=
      (hj _).mdifferentiableAt (by simp)
    have hesm := hes.mdifferentiableAt (by simp)
    have h₆ : (b ∘ j ∘ e.symm) =ᶠ[𝓝 (e x)] (b ∘ a.symm) ∘ (a ∘ j ∘ e.symm) := by
      have h₇ : ∀ᶠ y in 𝓝 (e x), j (e.symm y) ∈ a.source := by
        have hc : ContinuousAt (j ∘ e.symm) (e x) :=
          (continuous_id.prodMk continuous_const).continuousAt.comp
            (e.continuousAt_symm (e.map_source hxe))
        refine hc.preimage_mem_nhds (a.open_source.mem_nhds ?_)
        change (e.symm (e x), (1 : unitInterval)) ∈ a.source
        rw [hex]
        exact haz
      filter_upwards [h₇] with y hy
      exact (congrArg b (a.left_inv hy)).symm
    have hpt : (a ∘ j ∘ e.symm) (e x) = a (x, 1) := by
      change a (e.symm (e x), 1) = a (x, 1)
      rw [hex]
    have h₈ : MDifferentiableAt (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) (b ∘ a.symm)
        ((a ∘ j ∘ e.symm) (e x)) := by
      rw [hpt]
      exact htr.mdifferentiableAt (by simp)
    rw [h₆.mfderiv_eq, mfderiv_comp (e x) h₈ (haj.mdifferentiableAt (by simp))]
    have h₉ : Injective (mfderiv (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) (b ∘ a.symm)
        ((a ∘ j ∘ e.symm) (e x))) := by
      rw [hpt]
      have h10 : (a ∘ b.symm) ∘ (b ∘ a.symm) =ᶠ[𝓝 (a (x, 1))] id := by
        have h11 : ∀ᶠ y in 𝓝 (a (x, 1)), y ∈ a.target ∧ a.symm y ∈ b.source := by
          refine inter_mem (a.open_target.mem_nhds (a.map_source haz))
            ((a.continuousAt_symm (a.map_source haz)).preimage_mem_nhds
              (b.open_source.mem_nhds ?_))
          rw [a.left_inv haz]
          exact hbz
        filter_upwards [h11] with y hy
        change a (b.symm (b (a.symm y))) = y
        rw [b.left_inv hy.2, a.right_inv hy.1]
      have h12 : (b ∘ a.symm) (a (x, 1)) = b (x, 1) := congrArg b (a.left_inv haz)
      have h13 := mfderiv_comp (a (x, 1)) (g := a ∘ b.symm) (f := b ∘ a.symm)
        (I' := I.prod (𝓡∂ 1)) (I'' := I.prod (𝓡∂ 1)) (h12 ▸ htr')
        (htr.mdifferentiableAt (by simp))
      rw [h10.mfderiv_eq, mfderiv_id] at h13
      intro u v huv
      have h14 := DFunLike.congr_fun h13 u
      have h15 := DFunLike.congr_fun h13 v
      exact h14.trans ((congrArg _ huv).trans h15.symm)
    refine h₉.comp ?_
    have h16 : MDifferentiableAt (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) a (j (e.symm (e x))) := by
      rw [hex]
      exact has.mdifferentiableAt (by simp)
    rw [mfderiv_comp (e x) h16 (hjm.comp (e x) hesm), mfderiv_comp (e x) hjm hesm]
    have h17 : Injective (mfderiv (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) a (j (e.symm (e x)))) := by
      have h18 : a.MDifferentiable (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) :=
        mdifferentiable_of_mem_atlas (show a ∈ atlas _ (M × unitInterval) from ha)
      refine h18.mfderiv_injective ?_
      change (e.symm (e x), (1 : unitInterval)) ∈ a.source
      rw [hex]
      exact haz
    have h19 : Injective (mfderiv I I e.symm (e x)) := by
      have h20 : e.MDifferentiable I I := mdifferentiable_of_mem_atlas
        (show e ∈ atlas H M from he)
      exact h20.symm.mfderiv_injective (e.map_source hxe)
    exact h17.comp ((hjd _).comp h19)
  let g : E → E := I ∘ f ∘ I.symm
  let u₀ : E := I (e x)
  have hg : ContDiffAt ℝ ∞ g u₀ := by
    have h₅ := (contMDiffAt_iff.mp hfwd).2
    simp only [extChartAt_self_eq] at h₅
    exact h₅.contDiffAt (mem_interior_iff_mem_nhds.mp hi)
  have hginj : Injective (fderiv ℝ g u₀) := by
    have h₁ := (hbj.mdifferentiableAt (by simp)).mfderiv
    have h₂ : writtenInExtChartAt I (I.prod (𝓡∂ 1)) (e x) (b ∘ j ∘ e.symm) =
        fun u => (g u, (𝓡∂ 1) (ci 1)) := rfl
    have h₄ : range I ∈ 𝓝 (extChartAt I (e x) (e x)) := mem_interior_iff_mem_nhds.mp hi
    rw [h₂, fderivWithin_of_mem_nhds h₄] at h₁
    have h₃ : HasFDerivAt (fun u => (g u, (𝓡∂ 1) (ci 1)))
        ((fderiv ℝ g u₀).prod (0 : E →L[ℝ] EuclideanSpace ℝ (Fin 1))) u₀ :=
      (ContDiffAt.differentiableAt hg (by simp)).hasFDerivAt.prodMk (hasFDerivAt_const _ _)
    refine (injective_iff_map_eq_zero _).mpr fun u hu => ?_
    refine (injective_iff_map_eq_zero _).mp hfd u ?_
    rw [h₁]
    change fderiv ℝ (fun u => (g u, (𝓡∂ 1) (ci 1))) u₀ u = 0
    rw [h₃.fderiv]
    exact Prod.ext hu rfl
  let D : E ≃L[ℝ] E :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ g u₀).toLinearMap hginj).toContinuousLinearEquiv
  have hD : HasFDerivAt g (D : E →L[ℝ] E) u₀ := (ContDiffAt.differentiableAt hg (by simp)).hasFDerivAt
  have hinv := ContDiffAt.to_localInverse hg hD (by simp)
  have hgu : g u₀ = I (e₀ x) := by
    change I (e₀ (e.symm (I.symm (I (e x))))) = _
    rw [I.left_inv, hex]
  have hsd : HasStrictFDerivAt g (D : E →L[ℝ] E) u₀ := ContDiffAt.hasStrictFDerivAt' hg hD (by simp)
  have heq : (I ∘ (e ∘ e₀.symm) ∘ I.symm) =ᶠ[𝓝 (I (e₀ x))] ContDiffAt.localInverse hg hD (by simp) := by
    have h₅ := hsd.eventually_right_inverse
    have h₆ := hsd.localInverse_tendsto
    have h₇ : ContDiffAt.localInverse hg hD (by simp) (g u₀) = u₀ := hsd.localInverse_apply_image
    have h₈ : ∀ᶠ v in 𝓝 (g u₀), v ∈ interior (range I) := by
      rw [hgu]
      exact isOpen_interior.mem_nhds hi₀
    have h₉ : ∀ᶠ u in 𝓝 u₀, u ∈ interior (range I) ∧ e.symm (I.symm u) ∈ e₀.source ∧
        I.symm u ∈ e.target := by
      have hu : I.symm u₀ = e x := I.left_inv _
      refine inter_mem (isOpen_interior.mem_nhds hi) (inter_mem ?_ ?_)
      · have hc : ContinuousAt (e.symm ∘ I.symm) u₀ := by
          refine ContinuousAt.comp ?_ I.continuous_symm.continuousAt
          rw [hu]
          exact e.continuousAt_symm (e.map_source hxe)
        refine hc.preimage_mem_nhds (e₀.open_source.mem_nhds ?_)
        change e.symm (I.symm u₀) ∈ e₀.source
        rw [hu, hex]
        exact hxe₀
      · refine I.continuous_symm.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds ?_)
        rw [hu]
        exact e.map_source hxe
    rw [← hgu]
    filter_upwards [h₅, h₆.eventually h₉, h₈] with v hv hv' hvi
    let u := ContDiffAt.localInverse hg hD (by simp) v
    have hgv : g u = v := hv
    have hsymm : I.symm v = e₀ (e.symm (I.symm u)) := by
      rw [← hgv]
      exact I.left_inv _
    change I (e (e₀.symm (I.symm v))) = u
    rw [hsymm, e₀.left_inv (show e.symm (I.symm u) ∈ e₀.source from hv'.2.1),
      e.right_inv (show I.symm u ∈ e.target from hv'.2.2)]
    exact I.right_inv (interior_subset hv'.1)
  have hlast : ContDiffAt ℝ ∞ (I ∘ (e ∘ e₀.symm) ∘ I.symm) (I (e₀ x)) := by
    rw [← hgu] at heq ⊢
    exact hinv.congr_of_eventuallyEq heq
  refine contMDiffAt_iff.mpr ⟨?_, ?_⟩
  · have h₅ : e₀.symm (e₀ x) = x := e₀.left_inv hxe₀
    refine ContinuousAt.comp ?_ (e₀.continuousAt_symm (e₀.map_source hxe₀))
    rw [h₅]
    exact e.continuousAt hxe
  · simp only [extChartAt_self_eq]
    exact hlast.contDiffWithinAt

def chartToEuclidean (k n m : ℕ) (hm : k + n = m) :
    OpenPartialHomeomorph (ModelProd (ManifoldHalfSpace k) (Fin n → ℝ)) (Fin m → ℝ) :=
  OpenPartialHomeomorph.transHomeomorph
    ((halfSpaceChart k).symm.prod (OpenPartialHomeomorph.refl (Fin n → ℝ)))
    (ContinuousLinearEquiv.ofFinrankEq (show finrank ℝ ((Fin k → ℝ) × (Fin n → ℝ)) =
      finrank ℝ (Fin m → ℝ) by
        rw [finrank_prod, finrank_fin_fun, finrank_fin_fun, finrank_fin_fun, hm])).toHomeomorph

theorem chartToEuclidean_source (hm : k + n = m) (p : ModelProd (ManifoldHalfSpace k) (Fin n → ℝ))
    (hp : ∀ i : Fin k, i.val = 0 → 0 < p.1.val i) : p ∈ (chartToEuclidean k n m hm).source :=
  ⟨hp, mem_univ _⟩

theorem contMDiffOn_chartToEuclidean (hm : k + n = m) :
    ContMDiffOn ((manifoldModel k).prod 𝓘(ℝ, Fin n → ℝ)) 𝓘(ℝ, Fin m → ℝ) ∞
      (chartToEuclidean k n m hm) (chartToEuclidean k n m hm).source := by
  let A := (ContinuousLinearEquiv.ofFinrankEq (show finrank ℝ ((Fin k → ℝ) × (Fin n → ℝ)) =
      finrank ℝ (Fin m → ℝ) by
        rw [finrank_prod, finrank_fin_fun, finrank_fin_fun, finrank_fin_fun, hm]))
  let lg (v : Fin k → ℝ) : Fin k → ℝ := fun i => if i.val = 0 then Real.log (v i) else v i
  let G (p : (Fin k → ℝ) × (Fin n → ℝ)) : Fin m → ℝ := A (lg p.1, p.2)
  have hG : ContDiffOn ℝ ∞ G {p | ∀ i : Fin k, i.val = 0 → 0 < p.1 i} := by
    refine A.contDiff.comp_contDiffOn (ContDiffOn.prodMk (contDiffOn_pi.mpr fun i => ?_)
      contDiff_snd.contDiffOn)
    by_cases hi : i.val = 0
    · simp only [lg, ite_eq_left hi]
      exact (contDiff_pi.mp contDiff_fst i).contDiffOn.log fun p hp => (hp i hi).ne'
    · simp only [lg, ite_eq_right hi]
      exact (contDiff_pi.mp contDiff_fst i).contDiffOn
  have hI := (((manifoldModel k).prod 𝓘(ℝ, Fin n → ℝ)).contMDiff (n := ∞)).contMDiffOn
    (s := (chartToEuclidean k n m hm).source)
  exact hG.contMDiffOn.comp hI fun p hp => hp.1

theorem contMDiffOn_chartToEuclidean_symm (hm : k + n = m) :
    ContMDiffOn 𝓘(ℝ, Fin m → ℝ) ((manifoldModel k).prod 𝓘(ℝ, Fin n → ℝ)) ∞
      (chartToEuclidean k n m hm).symm (chartToEuclidean k n m hm).target := by
  let A := (ContinuousLinearEquiv.ofFinrankEq (show finrank ℝ ((Fin k → ℝ) × (Fin n → ℝ)) =
      finrank ℝ (Fin m → ℝ) by
        rw [finrank_prod, finrank_fin_fun, finrank_fin_fun, finrank_fin_fun, hm]))
  let ex (v : Fin k → ℝ) : Fin k → ℝ := fun i => if i.val = 0 then Real.exp (v i) else v i
  let G (u : Fin m → ℝ) : (Fin k → ℝ) × (Fin n → ℝ) := (ex (A.symm u).1, (A.symm u).2)
  have hG : ContDiff ℝ ∞ G := by
    have h₁ : ContDiff ℝ ∞ ex := contDiff_pi.mpr fun i => by
      by_cases hi : i.val = 0
      · simp only [ex, ite_eq_left hi]
        exact Real.contDiff_exp.comp (contDiff_pi.mp contDiff_id i)
      · simp only [ex, ite_eq_right hi]
        exact contDiff_pi.mp contDiff_id i
    exact (h₁.comp (contDiff_fst.comp A.symm.contDiff)).prodMk (contDiff_snd.comp A.symm.contDiff)
  have hrange (u : Fin m → ℝ) : G u ∈ range ((manifoldModel k).prod 𝓘(ℝ, Fin n → ℝ)) := by
    refine ⟨(⟨ex (A.symm u).1, fun i hi => ?_⟩, (A.symm u).2), rfl⟩
    simp only [ex, ite_eq_left hi]
    exact (Real.exp_pos _).le
  have h₁ := (((manifoldModel k).prod 𝓘(ℝ, Fin n → ℝ)).contMDiffOn_symm (n := ∞)).comp
    (hG.contMDiff.contMDiffOn (s := (chartToEuclidean k n m hm).target)) fun u _ => hrange u
  refine h₁.congr fun u _ => ?_
  have h₂ : (chartToEuclidean k n m hm).symm u =
      ((halfSpaceChart k) (A.symm u).1, (A.symm u).2) := rfl
  rw [h₂]
  refine (((manifoldModel k).prod 𝓘(ℝ, Fin n → ℝ)).left_inv
    ((halfSpaceChart k) (A.symm u).1, (A.symm u).2)).symm.trans ?_
  rfl

theorem exists_smooth_charts {M : Opens (Fin m → ℝ)} (hk : k + n = m) (hn : 1 ≤ n)
    (hk5 : 5 ≤ k) (f : C(M, Fin n → ℝ)) {C U : Set M} (hC : IsClosed C) (hCU : C ⊆ U)
    (ν₀ : NormalData n (U ∩ f ⁻¹' {0})) (h₀ : IsZeroTransverse m f U ν₀)
    (x₀ : M) (hx₀ : x₀ ∈ C ∩ f ⁻¹' {0}) :
    ∃ (_ : ChartedSpace (Fin m → ℝ) M) (_ : IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ M) (U₁ : Set M)
      (ν₁ : NormalData n (U₁ ∩ f ⁻¹' {0})), IsOpen U₁ ∧ C ⊆ U₁ ∧ U₁ ⊆ U ∧ ν₁.total ⊆ U₁ ∧
      ν₁.total ⊆ ν₀.total ∧ ν₁.retr = ν₀.retr ∧
      ContMDiffOn 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ f ν₁.total ∧
      (∀ x ∈ U₁ ∩ f ⁻¹' {0},
        Surjective (mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) f x)) ∧
      ContMDiffOn 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin m → ℝ) ∞ ν₁.retr ν₁.total := by
  let := TopologicalSpace.metrizableSpaceMetric M
  let L : Set M := U ∩ f ⁻¹' {0}
  have hf0 : IsClosed (f ⁻¹' {0}) := isClosed_singleton.preimage f.continuous
  obtain ⟨E, hrm, hE, hLE, hEν, hemb⟩ :=
    exists_isOpenEmbedding_total ν₀ f f.continuous.continuousOn h₀.fiber
  have : TopologicalSpace.MetrizableSpace L := IsEmbedding.subtypeVal.metrizableSpace
  have hkmn : m - n = k := by omega
  have hman : Nonempty (ChartedSpace (ManifoldHalfSpace k) L) := hkmn ▸ h₀.manifold
  obtain ⟨csL⟩ := hman
  let Φ : E → L × (Fin n → ℝ) := fun z => (⟨ν₀.retr z, hrm z.2⟩, f z)
  have hΦ : IsOpenEmbedding Φ := hemb
  have hx₀L : x₀ ∈ L := ⟨hCU hx₀.1, hx₀.2⟩
  have : Nonempty E := ⟨⟨x₀, hLE hx₀L⟩⟩
  let W₀ : Opens (L × (Fin n → ℝ)) := ⟨range Φ, hΦ.isOpen_range⟩
  have hΦ0 (x : L) : Φ ⟨x.1, hLE x.2⟩ = (x, 0) :=
    Prod.ext (Subtype.ext (ν₀.retr_eq x x.2)) x.2.2
  have hW₀ (x : L) : (x, (0 : Fin n → ℝ)) ∈ W₀ := ⟨_, hΦ0 x⟩
  have : Nonempty W₀ := ⟨⟨_, hW₀ ⟨x₀, hx₀L⟩⟩⟩
  have : Nonempty M := ⟨x₀⟩
  let h := hΦ.isEmbedding.toHomeomorph
  let ιE := hE.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : E → M)
  let p : OpenPartialHomeomorph M W₀ := ιE.symm.trans h.toOpenPartialHomeomorph
  have hιsrc : ιE.source = univ := by simp [ιE]
  have hιtgt : ιE.target = E := by
    simp [ιE]
  have hpsrc : p.source = E := by
    change ιE.target ∩ ιE.symm ⁻¹' univ = E
    rw [preimage_univ, inter_univ, hιtgt]
  have hpapp (z : M) (hz : z ∈ E) : (p z).1 = Φ ⟨z, hz⟩ := by
    have h₁ : ιE.symm z = ⟨z, hz⟩ :=
      ιE.left_inv (x := (⟨z, hz⟩ : E)) (by rw [hιsrc]; trivial)
    change (h (ιE.symm z)).1 = _
    rw [h₁]
    rfl
  have hptgt : p.target = univ := by
    change univ ∩ h.toOpenPartialHomeomorph.symm ⁻¹' ιE.source = univ
    rw [hιsrc, preimage_univ, inter_univ]
  let incl := chartAt (Fin m → ℝ) x₀
  have hincl (z : M) : incl z = z.1 := rfl
  have hincls : incl.source = univ := by
    simp [incl, Opens.chartAt_eq]
  let Q := chartToEuclidean k n m hk
  let χ : OpenPartialHomeomorph W₀ (ModelProd (ManifoldHalfSpace k) (Fin n → ℝ)) :=
    p.symm.trans (incl.trans Q.symm)
  have hQt : ∀ u, u ∈ Q.target := fun u => by
    simp [Q, chartToEuclidean, halfSpaceChart]
  have hχsrc : χ.source = univ := by
    refine eq_univ_of_forall fun w => ?_
    change w ∈ p.target ∩ p.symm ⁻¹' (incl.source ∩ incl ⁻¹' Q.target)
    rw [hptgt, hincls]
    exact ⟨trivial, trivial, hQt _⟩
  let cs₀ : ChartedSpace (ModelProd (ManifoldHalfSpace k) (Fin n → ℝ)) W₀ :=
    χ.singletonChartedSpace hχsrc
  have : IsManifold ((manifoldModel k).prod 𝓘(ℝ, Fin n → ℝ)) ∞ W₀ := by
    have : HasGroupoid W₀ (contDiffGroupoid ∞ ((manifoldModel k).prod 𝓘(ℝ, Fin n → ℝ))) :=
      χ.singleton_hasGroupoid hχsrc _
    exact IsManifold.mk' _ _ _
  let σs : DiffStructure ((manifoldModel k).prod 𝓘(ℝ, Fin n → ℝ)) W₀ :=
    DiffStructure.ofChartedSpace _ _
  have hχσ : χ ∈ σs.atlas := IsManifold.subset_maximalAtlas (by
    change χ ∈ ({χ} : Set _)
    rfl)
  let D : Set L := Subtype.val ⁻¹' C
  have hD : IsClosed D := hC.preimage continuous_subtype_val
  have hDE : C ∩ f ⁻¹' {0} ⊆ E := fun x hx => hLE ⟨hCU hx.1, hx.2⟩
  obtain ⟨K₁, hK₁, hCK, hKE⟩ := normal_exists_closure_subset (hC.inter hf0) hE hDE
  let K : Set M := closure K₁
  let Vset : Set W₀ := Subtype.val ⁻¹' (Φ '' (Subtype.val ⁻¹' K₁))
  have hVo : IsOpen (Φ '' (Subtype.val ⁻¹' K₁)) :=
    hΦ.isOpenMap _ (hK₁.preimage continuous_subtype_val)
  let V' : Opens (L × (Fin n → ℝ)) := ⟨_, hVo⟩
  have hV'W : V' ≤ W₀ := by
    rintro _ ⟨z, -, rfl⟩
    exact ⟨z, rfl⟩
  have hDV : (D \ ∅) ×ˢ {0} ⊆ (V' : Set (L × (Fin n → ℝ))) := by
    rintro ⟨x, y⟩ ⟨⟨hx, -⟩, hy⟩
    rw [mem_singleton_iff] at hy
    subst hy
    exact ⟨⟨x.1, hLE x.2⟩, hCK ⟨hx, x.2.2⟩, hΦ0 x⟩
  have hbd : (manifoldModel k).boundary L ⊆ ∅ := by
    intro x hx
    let c := chartAt (ManifoldHalfSpace k) x
    have hk0 : 0 < k := by omega
    exfalso
    let T : Set E := Φ ⁻¹' (c.source ×ˢ univ)
    have hT : IsOpen T := (c.open_source.prod isOpen_univ).preimage hΦ.continuous
    let T' : Set (Fin m → ℝ) := Subtype.val '' (Subtype.val '' T)
    have hT' : IsOpen T' :=
      M.isOpen.isOpenMap_subtype_val _ (hE.isOpenMap_subtype_val _ hT)
    have hmem (u : Fin m → ℝ) (hu : u ∈ T') : ∃ z : E, z ∈ T ∧ z.1.1 = u := by
      obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hu
      exact ⟨z, hz, rfl⟩
    classical
    let z₀ : E := ⟨x.1, hLE x.2⟩
    let g (u : Fin m → ℝ) : E :=
      if hu : u ∈ T' then (hmem u hu).choose else z₀
    have hg (u) (hu : u ∈ T') : g u ∈ T ∧ (g u).1.1 = u := by
      simp only [g, dite_eq_left hu]
      exact (hmem u hu).choose_spec
    have hgc : ContinuousOn g T' := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).continuous_iff.mpr ?_
      have e : (Subtype.val ∘ Subtype.val) ∘ T'.domRestrict g = Subtype.val :=
        funext fun u => (hg u.1 u.2).2
      rw [e]
      exact continuous_subtype_val
    let H (u : Fin m → ℝ) : (Fin k → ℝ) × (Fin n → ℝ) :=
      ((c (Φ (g u)).1).val, (Φ (g u)).2)
    have hHc : ContinuousOn H T' := by
      have h₁ : ContinuousOn (fun u => Φ (g u)) T' := hΦ.continuous.comp_continuousOn hgc
      have h₂ : ContinuousOn (fun u => c (Φ (g u)).1) T' :=
        c.continuousOn.comp (continuous_fst.comp_continuousOn h₁) fun u hu => (hg u hu).1.1
      exact (continuous_subtype_val.comp_continuousOn h₂).prodMk
        (continuous_snd.comp_continuousOn h₁)
    have hHi : InjOn H T' := by
      intro u hu v hv huv
      have h₁ : c (Φ (g u)).1 = c (Φ (g v)).1 := Subtype.ext (congrArg Prod.fst huv)
      have h₂ := c.injOn (hg u hu).1.1 (hg v hv).1.1 h₁
      have h₃ : Φ (g u) = Φ (g v) := Prod.ext h₂ (congrArg Prod.snd huv :)
      have h₄ := hΦ.injective h₃
      rw [← (hg u hu).2, ← (hg v hv).2, h₄]
    have hpos := pos_of_mapsTo_halfSpace hT' hk H hHc hHi fun u _ i hi =>
      (c (Φ (g u)).1).2 i hi
    have hu₀ : x.1.1 ∈ T' := by
      refine ⟨x.1, ⟨z₀, ?_, rfl⟩, rfl⟩
      change Φ z₀ ∈ c.source ×ˢ univ
      rw [hΦ0 x]
      exact ⟨mem_chart_source _ x, mem_univ _⟩
    have hgu : g x.1.1 = z₀ := by
      have h₁ := (hg _ hu₀).2
      exact Subtype.ext (Subtype.ext h₁)
    obtain ⟨i, hi, h0⟩ : ∃ i : Fin k, i.val = 0 ∧ (c x).val i = 0 := by
      have h₁ := ModelWithCorners.isBoundaryPoint_iff (I := manifoldModel k) (M := L) (x := x)
      have h₂ : (manifoldModel k).IsBoundaryPoint x := hx
      rw [h₁] at h₂
      have h₃ : (c x).val ∈ frontier (range (manifoldModel k)) := by
        have h₄ : extChartAt (manifoldModel k) x x = (c x).val := by
          rfl
        rw [← h₄]
        exact h₂
      have h₅ : range (manifoldModel k) = {v | ∀ i : Fin k, i.val = 0 → 0 ≤ v i} := by
        ext v
        constructor
        · rintro ⟨w, rfl⟩
          exact w.2
        · intro hv
          exact ⟨⟨v, hv⟩, rfl⟩
      by_contra hcon
      push Not at hcon
      refine h₃.2 (mem_interior.mpr ⟨{v | ∀ i : Fin k, i.val = 0 → 0 < v i}, ?_, ?_, ?_⟩)
      · rw [h₅]
        exact fun v hv i hi => (hv i hi).le
      · have h₆ : {v : Fin k → ℝ | ∀ i : Fin k, i.val = 0 → 0 < v i} =
            ⋂ i : Fin k, {v | i.val = 0 → 0 < v i} := by
          ext v
          simp
        rw [h₆]
        refine isOpen_iInter_of_finite fun i => ?_
        by_cases hi : i.val = 0
        · simp only [hi, forall_const]
          exact isOpen_lt continuous_const (continuous_apply i)
        · simp [hi]
      · exact fun i hi => lt_of_le_of_ne ((c x).2 i hi) (Ne.symm (hcon i hi))
    have h₁ := hpos _ hu₀ i hi
    have h₂ : (H x.1.1).1 = (c x).val := by
      change (c (Φ (g x.1.1)).1).val = (c x).val
      rw [hgu, hΦ0 x]
    rw [h₂, h0] at h₁
    exact lt_irrefl _ h₁
  have hchoice := local_product_structure (m := k) (s := n) hn (M := L) W₀ σs
    (C := ∅) (D := D) isClosed_empty (fun z hz => by simp at hz) hD V' hV'W hDV
    (Or.inr ⟨hk5, hbd⟩)
  obtain ⟨σ', hσ'p, Γ, -, hΓ⟩ := hchoice
  have hint (e : OpenPartialHomeomorph W₀ (ModelProd (ManifoldHalfSpace k) (Fin n → ℝ)))
      (w : W₀) (hw : w ∈ e.source) : ∀ i : Fin k, i.val = 0 → 0 < (e w).1.val i := by
    let T' : Set (Fin m → ℝ) := incl '' (p.source ∩ p ⁻¹' e.source)
    have hT' : IsOpen T' := by
      refine incl.isOpen_image_of_subset_source (p.isOpen_inter_preimage e.open_source) ?_
      rw [hincls]
      exact subset_univ _
    let g (u : Fin m → ℝ) : W₀ := p (incl.symm u)
    have hg (u) (hu : u ∈ T') : g u ∈ e.source ∧ incl.symm u ∈ p.source ∧
        (incl.symm u).1 = u := by
      obtain ⟨z, hz, rfl⟩ := hu
      have h₁ : incl.symm (incl z) = z := incl.left_inv (by rw [hincls]; trivial)
      refine ⟨?_, ?_, ?_⟩
      · change p (incl.symm (incl z)) ∈ e.source
        rw [h₁]
        exact hz.2
      · rw [h₁]
        exact hz.1
      · rw [h₁]
        rfl
    have hT't : T' ⊆ incl.target := by
      rintro _ ⟨z, -, rfl⟩
      exact incl.map_source (by rw [hincls]; trivial)
    have hgc : ContinuousOn g T' :=
      p.continuousOn.comp (incl.continuousOn_symm.mono hT't) fun u hu => (hg u hu).2.1
    let H (u : Fin m → ℝ) : (Fin k → ℝ) × (Fin n → ℝ) := ((e (g u)).1.val, (e (g u)).2)
    have hHc : ContinuousOn H T' := by
      have h₁ : ContinuousOn (fun u => e (g u)) T' :=
        e.continuousOn.comp hgc fun u hu => (hg u hu).1
      exact (continuous_subtype_val.comp_continuousOn (continuous_fst.comp_continuousOn h₁)).prodMk
        (continuous_snd.comp_continuousOn h₁)
    have hHi : InjOn H T' := by
      intro u hu v hv huv
      have h₁ : e (g u) = e (g v) :=
        Prod.ext (Subtype.ext (congrArg Prod.fst huv)) (congrArg Prod.snd huv :)
      have h₂ := e.injOn (hg u hu).1 (hg v hv).1 h₁
      have h₃ := p.injOn (hg u hu).2.1 (hg v hv).2.1 h₂
      rw [← (hg u hu).2.2, ← (hg v hv).2.2, h₃]
    have hpos := pos_of_mapsTo_halfSpace hT' hk H hHc hHi fun u _ i hi => (e (g u)).1.2 i hi
    have hws : p.symm w ∈ p.source := p.map_target (by rw [hptgt]; trivial)
    have hwp : p (p.symm w) = w := p.right_inv (by rw [hptgt]; trivial)
    have hu₀ : incl (p.symm w) ∈ T' := by
      refine ⟨p.symm w, ⟨hws, ?_⟩, rfl⟩
      rw [mem_preimage, hwp]
      exact hw
    have hgu : g (incl (p.symm w)) = w := by
      change p (incl.symm (incl (p.symm w))) = w
      rw [incl.left_inv (by rw [hincls]; trivial), hwp]
    intro i hi
    have h₁ := hpos _ hu₀ i hi
    change 0 < (e (g (incl (p.symm w)))).1.val i at h₁
    rwa [hgu] at h₁
  let ψ (e : OpenPartialHomeomorph W₀ (ModelProd (ManifoldHalfSpace k) (Fin n → ℝ))) :
      OpenPartialHomeomorph M (Fin m → ℝ) := p.trans (e.trans Q)
  let Kc : Opens M := ⟨Kᶜ, isClosed_closure.isOpen_compl⟩
  have : Nonempty Kc ∨ IsEmpty Kc := (isEmpty_or_nonempty Kc).symm
  let std : OpenPartialHomeomorph M (Fin m → ℝ) := incl.restrOpen Kᶜ isClosed_closure.isOpen_compl
  let Atl : Set (OpenPartialHomeomorph M (Fin m → ℝ)) := insert std (ψ '' σ'.atlas)
  have hψsrc (z : M) (hz : z ∈ E) (e) (he : e ∈ σ'.atlas) (hze : p z ∈ e.source) :
      z ∈ (ψ e).source := by
    change z ∈ p.source ∩ p ⁻¹' (e.source ∩ e ⁻¹' Q.source)
    rw [hpsrc]
    exact ⟨hz, hze, chartToEuclidean_source hk _ (hint e _ hze)⟩
  have hcover (z : M) : ∃ c ∈ Atl, z ∈ c.source := by
    by_cases hz : z ∈ E
    · obtain ⟨e, he, hze⟩ := σ'.cover (p z)
      exact ⟨ψ e, Or.inr ⟨e, he, rfl⟩, hψsrc z hz e he hze⟩
    · refine ⟨std, Or.inl rfl, ?_⟩
      refine ⟨by rw [hincls]; trivial, fun h => hz (hKE h)⟩
  choose cAt hcAt hzc using hcover
  let cs : ChartedSpace (Fin m → ℝ) M :=
    { atlas := Atl
      chartAt := cAt
      mem_chart_source := hzc
      chart_mem_atlas := hcAt }
  have hQs := contMDiffOn_chartToEuclidean hk
  have hQi := contMDiffOn_chartToEuclidean_symm hk
  have htrans (τ : OpenPartialHomeomorph (ModelProd (ManifoldHalfSpace k) (Fin n → ℝ))
      (ModelProd (ManifoldHalfSpace k) (Fin n → ℝ))) (O : Set (Fin m → ℝ))
      (g : (Fin m → ℝ) → Fin m → ℝ)
      (hO : ∀ u ∈ O, u ∈ Q.target ∧ ContMDiffAt ((manifoldModel k).prod 𝓘(ℝ, Fin n → ℝ))
        ((manifoldModel k).prod 𝓘(ℝ, Fin n → ℝ)) ∞ τ (Q.symm u) ∧ τ (Q.symm u) ∈ Q.source)
      (hg : EqOn g (Q ∘ τ ∘ Q.symm) O) : ContDiffOn ℝ ∞ g O := by
    refine contMDiffOn_iff_contDiffOn.mp fun u hu => ?_
    refine ContMDiffWithinAt.congr ?_ (fun v hv => hg hv) (hg hu)
    obtain ⟨hu₁, hu₂, hu₃⟩ := hO u hu
    have h₁ := hQi.contMDiffAt (Q.open_target.mem_nhds hu₁)
    have h₂ := hQs.contMDiffAt (Q.open_source.mem_nhds hu₃)
    exact (h₂.comp u (hu₂.comp u h₁)).contMDiffWithinAt
  have hagree (e) (he : e ∈ σ'.atlas) (w : W₀) (hwK : p.symm w ∉ K) (hwe : w ∈ e.source) :
      ContMDiffAt ((manifoldModel k).prod 𝓘(ℝ, Fin n → ℝ))
          ((manifoldModel k).prod 𝓘(ℝ, Fin n → ℝ)) ∞ (χ ∘ e.symm) (e w) ∧
        ContMDiffAt ((manifoldModel k).prod 𝓘(ℝ, Fin n → ℝ))
          ((manifoldModel k).prod 𝓘(ℝ, Fin n → ℝ)) ∞ (e ∘ χ.symm) (χ w) := by
    have hwS : w ∈ {w : W₀ | w.1 ∉ V' ∨ w.1 ∈ (∅ : Set L) ×ˢ {(0 : Fin n → ℝ)}} := by
      refine Or.inl fun hwV => hwK ?_
      obtain ⟨z, hz, hzw⟩ := hwV
      have h₁ : p z.1 = w := Subtype.ext ((hpapp z.1 z.2).trans hzw)
      have h₂ : p.symm w = z.1 := by
        rw [← h₁]
        exact p.left_inv (by rw [hpsrc]; exact z.2)
      rw [h₂]
      exact subset_closure hz
    have hint' (e' : OpenPartialHomeomorph W₀ (ModelProd (ManifoldHalfSpace k) (Fin n → ℝ)))
        (w' : W₀) (hw' : w' ∈ e'.source) :
        ((manifoldModel k).prod 𝓘(ℝ, Fin n → ℝ)) (e' w') ∈
          interior (range ((manifoldModel k).prod 𝓘(ℝ, Fin n → ℝ))) := by
      refine mem_interior.mpr ⟨{q | ∀ i : Fin k, i.val = 0 → 0 < q.1 i}, ?_, ?_, hint e' w' hw'⟩
      · intro q hq
        exact ⟨(⟨q.1, fun i hi => (hq i hi).le⟩, q.2), rfl⟩
      · have h₆ : {q : (Fin k → ℝ) × (Fin n → ℝ) | ∀ i : Fin k, i.val = 0 → 0 < q.1 i} =
            ⋂ i : Fin k, {q | i.val = 0 → 0 < q.1 i} := by
          ext q
          simp
        rw [h₆]
        refine isOpen_iInter_of_finite fun i => ?_
        by_cases hi : i.val = 0
        · simp only [hi, forall_const]
          exact isOpen_lt continuous_const ((continuous_apply i).comp continuous_fst)
        · simp [hi]
    have hwχ : w ∈ χ.source := by
      rw [hχsrc]
      trivial
    exact agree_of_concordance_isRel Γ hΓ he hχσ hwS hwe hwχ (hint' e w hwe) (hint' χ w hwχ)
  have hψψ (e) (e') (u : Fin m → ℝ) (hu : u ∈ ((ψ e).symm.trans (ψ e')).source) :
      u ∈ Q.target ∧ Q.symm u ∈ e.target ∧ p.symm (e.symm (Q.symm u)) = (ψ e).symm u ∧
        e.symm (Q.symm u) ∈ e'.source ∧ e' (e.symm (Q.symm u)) ∈ Q.source ∧
        (ψ e') ((ψ e).symm u) = Q (e' (e.symm (Q.symm u))) := by
    have h₁ : u ∈ (ψ e).target := hu.1
    have h₂ : (ψ e).symm u ∈ (ψ e').source := hu.2
    have h₃ : u ∈ Q.target := hQt u
    have h₄ : Q.symm u ∈ e.target := h₁.1.2
    have h₅ : p (p.symm (e.symm (Q.symm u))) = e.symm (Q.symm u) :=
      p.right_inv (by rw [hptgt]; trivial)
    have h₆ : (ψ e).symm u = p.symm (e.symm (Q.symm u)) := rfl
    rw [h₆] at h₂
    have h₇ := h₂.2
    change p (p.symm (e.symm (Q.symm u))) ∈ e'.source ∩ e' ⁻¹' Q.source at h₇
    rw [h₅] at h₇
    refine ⟨h₃, h₄, h₆.symm, h₇.1, h₇.2, ?_⟩
    change Q (e' (p (p.symm (e.symm (Q.symm u))))) = _
    rw [h₅]
  have hcompat (e) (he : e ∈ σ'.atlas) (e') (he' : e' ∈ σ'.atlas) :
      ContDiffOn ℝ ∞ ((ψ e).symm.trans (ψ e')) ((ψ e).symm.trans (ψ e')).source := by
    refine htrans (e.symm.trans e') _ _ (fun u hu => ?_) fun u hu => ?_
    · obtain ⟨h₁, h₂, -, h₄, h₅, -⟩ := hψψ e e' u hu
      refine ⟨h₁, ?_, h₅⟩
      have h₆ := contMDiffOn_of_mem_contDiffGroupoid
        (I := (manifoldModel k).prod 𝓘(ℝ, Fin n → ℝ)) (n := ∞) (σ'.compatible e he e' he')
      exact h₆.contMDiffAt ((e.symm.trans e').open_source.mem_nhds ⟨h₂, h₄⟩)
    · exact (hψψ e e' u hu).2.2.2.2.2
  have hstd (z : M) : std z = z.1 := rfl
  have hQχ (z : M) (hz : z ∈ E) : Q (χ (p z)) = z.1 := by
    have h₁ : p.symm (p z) = z := p.left_inv (by rw [hpsrc]; exact hz)
    change Q (Q.symm (incl (p.symm (p z)))) = z.1
    rw [h₁]
    exact Q.right_inv (hQt _)
  have hχQ (u : Fin m → ℝ) (z : M) (hz : z ∈ E) (hzu : z.1 = u) : χ (p z) = Q.symm u := by
    have h₁ : p.symm (p z) = z := p.left_inv (by rw [hpsrc]; exact hz)
    change Q.symm (incl (p.symm (p z))) = Q.symm u
    rw [h₁]
    exact congrArg Q.symm hzu
  have hψstd (e) (he : e ∈ σ'.atlas) :
      ContDiffOn ℝ ∞ ((ψ e).symm.trans std) ((ψ e).symm.trans std).source ∧
        ContDiffOn ℝ ∞ (std.symm.trans (ψ e)) (std.symm.trans (ψ e)).source := by
    have hinv (u : Fin m → ℝ) (hu : u ∈ std.target) :
        (std.symm u).1 = u ∧ std.symm u ∉ K := by
      have h₁ : std (std.symm u) = u := std.right_inv hu
      have h₂ := std.map_target hu
      exact ⟨h₁, h₂.2⟩
    constructor
    · have key (u) (hu : u ∈ ((ψ e).symm.trans std).source) :
          u ∈ Q.target ∧ Q.symm u ∈ e.target ∧ (ψ e).symm u ∈ E ∧
            p ((ψ e).symm u) = e.symm (Q.symm u) ∧ p.symm (e.symm (Q.symm u)) ∉ K := by
        have h₁ : u ∈ (ψ e).target := hu.1
        have h₂ : (ψ e).symm u ∈ std.source := hu.2
        have h₆ : (ψ e).symm u = p.symm (e.symm (Q.symm u)) := rfl
        have h₅ : p (p.symm (e.symm (Q.symm u))) = e.symm (Q.symm u) :=
          p.right_inv (by rw [hptgt]; trivial)
        have h₇ : p.symm (e.symm (Q.symm u)) ∈ p.source :=
          p.map_target (by rw [hptgt]; trivial)
        rw [hpsrc] at h₇
        refine ⟨hQt u, h₁.1.2, h₆ ▸ h₇, h₆.symm ▸ h₅, h₆ ▸ h₂.2⟩
      refine htrans (e.symm.trans χ) _ _ (fun u hu => ?_) fun u hu => ?_
      · obtain ⟨h₁, h₂, -, -, h₅⟩ := key u hu
        have h₆ := (hagree e he _ h₅ (e.map_target h₂)).1
        rw [e.right_inv h₂] at h₆
        exact ⟨h₁, h₆, chartToEuclidean_source hk _ (hint χ _ (hχsrc.symm.subset (mem_univ _)))⟩
      · obtain ⟨-, -, h₃, h₄, -⟩ := key u hu
        change std ((ψ e).symm u) = Q (χ (e.symm (Q.symm u)))
        rw [← h₄, hQχ _ h₃]
        rfl
    · have key (u) (hu : u ∈ (std.symm.trans (ψ e)).source) :
          u ∈ Q.target ∧ (std.symm u) ∈ E ∧ χ (p (std.symm u)) = Q.symm u ∧
            std.symm u ∉ K ∧ p (std.symm u) ∈ e.source ∧ e (p (std.symm u)) ∈ Q.source := by
        have h₁ : u ∈ std.target := hu.1
        have h₂ : std.symm u ∈ (ψ e).source := hu.2
        have h₃ : std.symm u ∈ E := hpsrc ▸ h₂.1
        exact ⟨hQt u, h₃, hχQ u _ h₃ (hinv u h₁).1, (hinv u h₁).2, h₂.2.1, h₂.2.2⟩
      refine htrans (χ.symm.trans e) _ _ (fun u hu => ?_) fun u hu => ?_
      · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := key u hu
        have h₇ : p.symm (p (std.symm u)) = std.symm u := p.left_inv (by rw [hpsrc]; exact h₂)
        have h₈ := (hagree e he (p (std.symm u)) (by rw [h₇]; exact h₄) h₅).2
        rw [h₃] at h₈
        refine ⟨h₁, h₈, ?_⟩
        change e (χ.symm (Q.symm u)) ∈ Q.source
        rw [← h₃, χ.left_inv (hχsrc.symm.subset (mem_univ _))]
        exact h₆
      · obtain ⟨-, -, h₃, -, -, -⟩ := key u hu
        change Q (e (p (std.symm u))) = Q (e (χ.symm (Q.symm u)))
        rw [← h₃, χ.left_inv (hχsrc.symm.subset (mem_univ _))]
  have hss : ContDiffOn ℝ ∞ (std.symm.trans std) (std.symm.trans std).source :=
    contDiffOn_id.congr fun u hu => std.right_inv hu.1
  have hall : ∀ c ∈ Atl, ∀ c' ∈ Atl, ContDiffOn ℝ ∞ (c.symm.trans c') (c.symm.trans c').source := by
    rintro c (rfl | ⟨e, he, rfl⟩) c' (rfl | ⟨e', he', rfl⟩)
    · exact hss
    · exact (hψstd e' he').2
    · exact (hψstd e he).1
    · exact hcompat e he e' he'
  have hman : IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ M := by
    refine isManifold_of_contDiffOn _ _ _ fun c c' hc hc' => ?_
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
      Function.comp_id, preimage_id, range_id, inter_univ]
    exact hall c hc c' hc'
  have hprod (x : L) (hx : x.1 ∈ C) :
      ∃ (cχ : OpenPartialHomeomorph M (Fin m → ℝ)), cχ ∈ IsManifold.maximalAtlas
          𝓘(ℝ, Fin m → ℝ) ∞ M ∧ x.1 ∈ cχ.source ∧ cχ.source ⊆ E ∧
        ∃ (A : (Fin m → ℝ) ≃L[ℝ] (Fin k → ℝ) × (Fin n → ℝ)),
          (∀ z ∈ cχ.source, (A (cχ z)).2 = f z) ∧
          (∀ z ∈ cχ.source, ν₀.retr z ∈ cχ.source ∧
            cχ (ν₀.retr z) = A.symm ((A (cχ z)).1, 0)) := by
    obtain ⟨Uo, Vo, ρ, hUV, hxU, h0V, heq⟩ := hσ'p (x, 0) ⟨hx, rfl⟩
    let j : Uo × Vo → W₀ := fun w => ⟨((w.1 : L), (w.2 : Fin n → ℝ)), hUV w.1 w.2⟩
    have hj : IsOpenEmbedding j := IsOpenEmbedding.of_comp _ W₀.isOpen.isOpenEmbedding_subtypeVal
      (Uo.isOpen.isOpenEmbedding_subtypeVal.prodMap Vo.isOpen.isOpenEmbedding_subtypeVal)
    have : Nonempty (Uo × Vo) := ⟨(⟨x, hxU⟩, ⟨0, h0V⟩)⟩
    have : Nonempty Vo := ⟨⟨0, h0V⟩⟩
    obtain ⟨cρ, hcρ, hxρ⟩ := ρ.cover ⟨x, hxU⟩
    have hrefl : OpenPartialHomeomorph.refl (Fin n → ℝ) ∈ (DiffStructure.euclidean n).atlas :=
      IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Fin n → ℝ)) (n := ∞) (0 : Fin n → ℝ)
    let cV : OpenPartialHomeomorph Vo (Fin n → ℝ) :=
      (Vo.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : Vo → _)).trans
        (OpenPartialHomeomorph.refl (Fin n → ℝ))
    have hcV : cV ∈ ((DiffStructure.euclidean n).restrict Vo).atlas :=
      (DiffStructure.euclidean n).mem_atlas_comap Vo.isOpen.isOpenEmbedding_subtypeVal hrefl
    have h₁ : cρ.prod cV ∈ (ρ.prod ((DiffStructure.euclidean n).restrict Vo)).atlas := by
      let := ρ.chartedSpace
      have := ρ.isManifold
      let := ((DiffStructure.euclidean n).restrict Vo).chartedSpace
      have := ((DiffStructure.euclidean n).restrict Vo).isManifold
      have hmax : cρ ∈ IsManifold.maximalAtlas (manifoldModel k) ∞ Uo :=
        IsManifold.subset_maximalAtlas (show cρ ∈ ρ.atlas from hcρ)
      have hmax' : cV ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin n → ℝ) ∞ Vo :=
        IsManifold.subset_maximalAtlas
          (show cV ∈ ((DiffStructure.euclidean n).restrict Vo).atlas from hcV)
      exact IsManifold.mem_maximalAtlas_prod hmax hmax'
    rw [← heq] at h₁
    have h₂ := (σ'.mem_atlas_comap_iff hj _).mp h₁
    let gj := hj.toOpenPartialHomeomorph j
    let e := gj.symm.trans (cρ.prod cV)
    have hgj (w : Uo × Vo) : gj.symm (j w) = w := gj.left_inv (by simp [gj])
    have hcVa (v : Vo) : cV v = v.1 := rfl
    have hmem (u : Uo) (v : Vo) (hu : u ∈ cρ.source) :
        j (u, v) ∈ e.source ∧ e (j (u, v)) = (cρ u, v.1) := by
      refine ⟨⟨gj.map_source (x := (u, v)) (by simp [gj]), ?_⟩, ?_⟩
      · change gj.symm (j (u, v)) ∈ (cρ.prod cV).source
        rw [hgj]
        exact ⟨hu, by simp, mem_univ _⟩
      · change (cρ.prod cV) (gj.symm (j (u, v))) = _
        rw [hgj]
        rfl
    have hsrc (w : W₀) (hw : w ∈ e.source) :
        ∃ (u : Uo) (v : Vo), u ∈ cρ.source ∧ j (u, v) = w := by
      obtain ⟨⟨u, v⟩, huv⟩ : w ∈ range j := by
        have h₃ := hw.1
        simpa [gj] using h₃
      have h₄ := hw.2
      rw [← huv] at h₄
      change gj.symm (j (u, v)) ∈ (cρ.prod cV).source at h₄
      rw [hgj] at h₄
      exact ⟨u, v, h₄.1, huv⟩
    have hx0 : p x.1 = j (⟨x, hxU⟩, ⟨0, h0V⟩) := by
      refine Subtype.ext ?_
      rw [hpapp x.1 (hLE x.2)]
      exact hΦ0 x
    have hψmax : ψ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin m → ℝ) ∞ M :=
      IsManifold.subset_maximalAtlas (show ψ e ∈ Atl from Or.inr ⟨e, h₂, rfl⟩)
    have hz (z : M) (hzs : z ∈ (ψ e).source) : z ∈ E ∧
        ∃ (u : Uo) (v : Vo), u ∈ cρ.source ∧ (u : L).1 = ν₀.retr z ∧ v.1 = f z ∧
          (ψ e) z = Q (cρ u, v.1) := by
      have hzE : z ∈ E := hpsrc ▸ hzs.1
      obtain ⟨u, v, hu, huv⟩ := hsrc (p z) hzs.2.1
      have h₃ : ((u : L), (v : Fin n → ℝ)) = Φ ⟨z, hzE⟩ :=
        (congrArg Subtype.val huv).trans (hpapp z hzE)
      refine ⟨hzE, u, v, hu, congrArg (fun q : L × (Fin n → ℝ) => q.1.1) h₃,
        congrArg Prod.snd h₃, ?_⟩
      change Q (e (p z)) = _
      rw [← huv, (hmem u v hu).2]
    refine ⟨ψ e, hψmax, ?_, fun z hzs => hpsrc ▸ hzs.1,
      (ContinuousLinearEquiv.ofFinrankEq (show finrank ℝ ((Fin k → ℝ) × (Fin n → ℝ)) =
        finrank ℝ (Fin m → ℝ) by
          rw [finrank_prod, finrank_fin_fun, finrank_fin_fun, finrank_fin_fun, hk])).symm,
      fun z hzs => ?_, fun z hzs => ?_⟩
    · refine hψsrc x.1 (hLE x.2) e h₂ ?_
      rw [hx0]
      exact (hmem _ _ hxρ).1
    · obtain ⟨-, u, v, -, -, hv, hψz⟩ := hz z hzs
      rw [hψz, ← hv]
      exact congrArg Prod.snd (ContinuousLinearEquiv.symm_apply_apply _ _)
    · obtain ⟨-, u, v, hu, hr, -, hψz⟩ := hz z hzs
      have h₃ : p (ν₀.retr z) = j (u, ⟨0, h0V⟩) := by
        have h₄ : ν₀.retr z ∈ E := hr ▸ hLE (u : L).2
        refine Subtype.ext ?_
        rw [hpapp _ h₄]
        have h₅ : (⟨ν₀.retr z, h₄⟩ : E) = ⟨(u : L).1, hLE (u : L).2⟩ := Subtype.ext hr.symm
        rw [h₅]
        exact hΦ0 (u : L)
      have h₆ : ν₀.retr z ∈ (ψ e).source := by
        refine hψsrc _ (hr ▸ hLE (u : L).2) e h₂ ?_
        rw [h₃]
        exact (hmem _ _ hu).1
      refine ⟨h₆, ?_⟩
      have h₇ : (ψ e) (ν₀.retr z) = Q (cρ u, 0) := by
        change Q (e (p (ν₀.retr z))) = _
        rw [h₃, (hmem u ⟨0, h0V⟩ hu).2]
      rw [h₇, hψz]
      exact (congrArg (fun a : (Fin k → ℝ) × (Fin n → ℝ) =>
        (ContinuousLinearEquiv.ofFinrankEq (show finrank ℝ ((Fin k → ℝ) × (Fin n → ℝ)) =
          finrank ℝ (Fin m → ℝ) by
            rw [finrank_prod, finrank_fin_fun, finrank_fin_fun, finrank_fin_fun, hk])) (a.1, 0))
        (ContinuousLinearEquiv.symm_apply_apply _
          ((halfSpaceChart k).symm (cρ u), (v : Fin n → ℝ)))).symm
  have htot : ∀ x : L, x.1 ∈ C → ∃ O : Set M, IsOpen O ∧ x.1 ∈ O ∧ O ⊆ E ∧
      ContMDiffOn 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ f O ∧
      (∀ z ∈ O, Surjective (mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) f z)) ∧
      ContMDiffOn 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin m → ℝ) ∞ ν₀.retr O := by
    intro x hx
    obtain ⟨c, hc, hxc, hcE, A, hAf, hAr⟩ := hprod x hx
    let T : Set (Fin m → ℝ) := c.target
    have hsm := contMDiffOn_of_mem_maximalAtlas hc
    have hsmi := contMDiffOn_symm_of_mem_maximalAtlas hc
    have hfO : EqOn f (fun z => (A (c z)).2) c.source := fun z hz => (hAf z hz).symm
    have hfs : ContMDiffOn 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ f c.source := by
      have h₁ : ContDiff ℝ ∞ fun u => (A u).2 := contDiff_snd.comp A.contDiff
      exact (h₁.contMDiff.comp_contMDiffOn hsm).congr hfO
    refine ⟨c.source, c.open_source, hxc, hcE, hfs, fun z hz => ?_, ?_⟩
    · have hcd : MDifferentiableAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin m → ℝ) c z :=
        (hsm.contMDiffAt (c.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
      have hcsur : Surjective (mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin m → ℝ) c z) := by
        have h₁ : c.MDifferentiable 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin m → ℝ) :=
          ⟨hsm.mdifferentiableOn (by simp), hsmi.mdifferentiableOn (by simp)⟩
        exact h₁.mfderiv_surjective hz
      let B : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) :=
        (ContinuousLinearMap.snd ℝ _ _).comp (A : (Fin m → ℝ) →L[ℝ] (Fin k → ℝ) × (Fin n → ℝ))
      have he : f =ᶠ[𝓝 z] B ∘ c := by
        filter_upwards [c.open_source.mem_nhds hz] with y hy
        exact hfO hy
      have h₂ := he.mfderiv_eq.trans
        (mfderiv_comp z B.differentiableAt.mdifferentiableAt hcd)
      rw [B.mfderiv_eq] at h₂
      have hBsur : Surjective B := fun y => ⟨A.symm (0, y), by
        change (A (A.symm (0, y))).2 = y
        rw [A.apply_symm_apply]⟩
      intro y
      obtain ⟨u, hu⟩ := hBsur y
      obtain ⟨v, hv⟩ := hcsur u
      refine ⟨v, ?_⟩
      rw [h₂]
      change B (mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin m → ℝ) c z v) = y
      rw [hv]
      exact hu
    · have h₁ : ContDiff ℝ ∞ fun u => A.symm ((A u).1, 0) :=
        A.symm.contDiff.comp ((contDiff_fst.comp A.contDiff).prodMk contDiff_const)
      have h₂ : ContMDiffOn 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin m → ℝ) ∞
          (fun z => c.symm (A.symm ((A (c z)).1, 0))) c.source := by
        refine hsmi.comp (h₁.contMDiff.comp_contMDiffOn hsm) fun z hz => ?_
        change A.symm ((A (c z)).1, 0) ∈ c.target
        rw [← (hAr z hz).2]
        exact c.map_source (hAr z hz).1
      refine h₂.congr fun z hz => ?_
      rw [← (hAr z hz).2, c.left_inv (hAr z hz).1]
  choose Ox hOx hxOx hOxE hOf hOs hOr using htot
  let O : Set M := ⋃ (x : L) (hx : x.1 ∈ C), Ox x hx
  have hO : IsOpen O := isOpen_iUnion fun x => isOpen_iUnion fun hx => hOx x hx
  have hOE : O ⊆ E := iUnion₂_subset fun x hx => hOxE x hx
  have hCO : C ∩ f ⁻¹' {0} ⊆ O := fun x hx =>
    mem_iUnion₂.mpr ⟨⟨x, hCU hx.1, hx.2⟩, hx.1, hxOx _ _⟩
  obtain ⟨A₁, hA₁, hCA, hAO⟩ := normal_exists_closure_subset hC
    (hO.union hf0.isOpen_compl) (fun x hx => by
      by_cases h : f x = 0
      · exact Or.inl (hCO ⟨hx, h⟩)
      · exact Or.inr h)
  obtain ⟨U', hU', hCU', hU'U⟩ : ∃ U', IsOpen U' ∧ C ⊆ U' ∧ U' ⊆ U := by
    refine ⟨interior U, isOpen_interior, fun x hx => ?_, interior_subset⟩
    exact mem_interior.mpr ⟨U, Subset.rfl, h₀.isOpen, hCU hx⟩
  let U₁ : Set M := A₁ ∩ U'
  have hU₁ : IsOpen U₁ := hA₁.inter hU'
  have hL₁ : U₁ ∩ f ⁻¹' {0} = L ∩ U₁ := by
    ext x
    exact ⟨fun hx => ⟨⟨hU'U hx.1.2, hx.2⟩, hx.1⟩, fun hx => ⟨hx.2, hx.1.2⟩⟩
  have hLO : L ∩ U₁ ⊆ O := by
    intro x hx
    exact (hAO (subset_closure hx.2.1)).resolve_right (not_not.mpr hx.1.2)
  let ν₁ := (ν₀.restrict U₁ hU₁ hL₁).shrink O hO (hL₁ ▸ hLO)
  have hνt : ν₁.total ⊆ ν₀.total ∩ U₁ ∩ O := fun z hz => ⟨hz.1.1, hz.2⟩
  refine ⟨cs, hman, U₁, ν₁, hU₁, subset_inter hCA hCU', inter_subset_right.trans hU'U,
    fun z hz => (hνt hz).1.2, fun z hz => (hνt hz).1.1, rfl, ?_, fun x hx => ?_, ?_⟩
  · intro z hz
    have hzO := (hνt hz).2
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp hzO
    exact ((hOf x hx).contMDiffAt ((hOx x hx).mem_nhds hzx)).contMDiffWithinAt
  · have hxO : x ∈ O := hLO (hL₁ ▸ hx)
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hxO
    exact hOs y hy x hxy
  · intro z hz
    have hzO := (hνt hz).2
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp hzO
    exact ((hOr x hx).contMDiffAt ((hOx x hx).mem_nhds hzx)).contMDiffWithinAt

theorem hasZeroTransversality_zero {M : Opens (Fin m → ℝ)} (f : C(M, Fin 0 → ℝ))
    {C D U V : Set M} (hCU : C ⊆ U) (ν₀ : NormalData 0 (U ∩ f ⁻¹' {0}))
    (h₀ : IsZeroTransverse m f U ν₀) (δ : M → ℝ) (hδ0 : ∀ x, 0 < δ x) :
    HasZeroTransversality m f C D V ν₀ δ := by
  have hf (x : M) : f x = 0 := Subsingleton.elim _ _
  have hL : (univ : Set M) ∩ f ⁻¹' {0} = univ := by
    ext x
    simp [hf]
  have huniv : Nonempty (ChartedSpace (ManifoldHalfSpace (m - 0)) M) :=
    nonempty_halfSpaceCharts (m - 0) M
  let ν : NormalData 0 ((univ : Set M) ∩ f ⁻¹' {0}) :=
    { total := univ
      isOpen_total := isOpen_univ
      subset_total := subset_univ _
      retr := id
      continuousOn_retr := continuousOn_id
      mapsTo_retr := fun x _ => by
        rw [hL]
        trivial
      retr_eq := fun _ _ => rfl
      chart := fun x _ => by
        have hm : MapsTo (id : M → M) univ ((univ : Set M) ∩ f ⁻¹' {0}) := fun y _ => by
          rw [hL]
          trivial
        refine ⟨univ, fun _ => 0, hm, isOpen_univ, trivial, Subset.rfl, fun _ _ _ => rfl, ?_⟩
        let e : (univ : Set M) ≃ₜ ↥((univ : Set M) ∩ f ⁻¹' {0}) × (Fin 0 → ℝ) :=
          { toFun := fun z => (⟨z.1, hm (mem_univ z.1)⟩, 0)
            invFun := fun p => ⟨p.1.1, trivial⟩
            left_inv := fun _ => rfl
            right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
            continuous_toFun := (continuous_subtype_val.subtype_mk _).prodMk continuous_const
            continuous_invFun :=
              (continuous_subtype_val.comp continuous_fst).subtype_mk _ }
        exact e.isOpenEmbedding }
  have hνfib : ∀ x ∈ (univ : Set M) ∩ f ⁻¹' {0},
      IsOpenEmbedding (fun z : {z : ν.total // ν.retr z = x} => f z.1.1) := by
    intro x _
    have : Unique {z : ν.total // ν.retr z = x} :=
      { default := ⟨⟨x, trivial⟩, rfl⟩
        uniq := fun z => Subtype.ext (Subtype.ext z.2) }
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (f.continuous.comp (continuous_subtype_val.comp continuous_subtype_val))
      (fun a b _ => Subsingleton.elim a b) fun S hS => ?_
    rcases S.eq_empty_or_nonempty with h | ⟨a, ha⟩
    · rw [h, image_empty]
      exact isOpen_empty
    · have h : (fun z : {z : ν.total // ν.retr z = x} => f z.1.1) '' S = univ := by
        refine eq_univ_of_forall fun y => ⟨a, ha, Subsingleton.elim _ _⟩
      rw [h]
      exact isOpen_univ
  have hr₀ (z : M) (hz : z ∈ ν₀.total) : ν₀.retr z = z := by
    have hx := ν₀.mapsTo_retr hz
    have h₁ := (h₀.fiber _ hx).injective
      (a₁ := ⟨⟨z, hz⟩, rfl⟩) (a₂ := ⟨⟨ν₀.retr z, ν₀.subset_total hx⟩, ν₀.retr_eq _ hx⟩)
      (Subsingleton.elim _ _)
    exact (congrArg (fun w : {w : ν₀.total // ν₀.retr w = ν₀.retr z} => w.1.1) h₁).symm
  refine ⟨f, ContinuousMap.Homotopy.refl f, fun t x => ?_,
    ⟨univ, isOpen_univ, subset_univ _, fun t x _ => rfl⟩, univ, subset_univ _, ν,
    ⟨isOpen_univ, subset_univ _, ?_, hνfib⟩, ν₀.total, ν₀.isOpen_total,
    fun x hx => ν₀.subset_total ⟨hCU hx.1, hx.2⟩, subset_univ _, Subset.rfl,
    fun z hz => (hr₀ z hz).symm⟩
  · rw [ContinuousMap.Homotopy.refl_apply, sub_self, norm_zero]
    exact (hδ0 x).le
  · rw [hL]
    obtain ⟨cs⟩ := huniv
    let e : ↥(univ : Set M) ≃ₜ M := Homeomorph.Set.univ M
    let ch (x : ↥(univ : Set M)) : OpenPartialHomeomorph ↥(univ : Set M)
        (ManifoldHalfSpace (m - 0)) := e.transOpenPartialHomeomorph (chartAt _ (e x))
    exact ⟨{ atlas := range ch, chartAt := ch
             mem_chart_source := fun x => mem_chart_source (ManifoldHalfSpace (m - 0)) (e x)
             chart_mem_atlas := fun x => mem_range_self x }⟩

theorem step_one (hmn : n + 5 ≤ m) : StepOne m n := by
  intro M f C D U V hC hD hV hCU hDV ν₀ h₀ δ hδ hδ0
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact hasZeroTransversality_zero f hCU ν₀ h₀ δ hδ0
  have hf0 : IsClosed (f ⁻¹' {0}) := isClosed_singleton.preimage f.continuous
  have : TopologicalSpace.MetrizableSpace M := inferInstance
  have finish (cs : ChartedSpace (Fin m → ℝ) M) (hman : IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ M)
      (U₁ : Set M) (ν₁ : NormalData n (U₁ ∩ f ⁻¹' {0})) (hU₁ : IsOpen U₁) (hCU₁ : C ⊆ U₁)
      (hνU : ν₁.total ⊆ U₁) (hνt : ν₁.total ⊆ ν₀.total) (hνr : ν₁.retr = ν₀.retr)
      (hfs : ContMDiffOn 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ f ν₁.total)
      (hsurj : ∀ x ∈ U₁ ∩ f ⁻¹' {0},
        Surjective (mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) f x))
      (hrs : ContMDiffOn 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin m → ℝ) ∞ ν₁.retr ν₁.total) :
      HasZeroTransversality m f C D V ν₀ δ := by
    obtain ⟨g, F, hFδ, hW₁, W, hCDW, ν, hν, G, hG, hCG, hGν, hGν₁, hGr⟩ :=
      diff_transversality (m := m) f hC hD hV hCU₁ hDV hU₁ ν₁ hνU hfs hsurj hrs δ hδ hδ0
    refine ⟨g, F, hFδ, hW₁, W, hCDW, ν, hν, G, hG, hCG, hGν, hGν₁.trans hνt, fun z hz => ?_⟩
    rw [← hνr]
    exact hGr hz
  rcases (C ∩ f ⁻¹' {0}).eq_empty_or_nonempty with hempty | ⟨x₀, hx₀⟩
  · let U₁ : Set M := (f ⁻¹' {0})ᶜ
    have hU₁0 : U₁ ∩ f ⁻¹' {0} = ∅ := compl_inter_self _
    let ν₁ : NormalData n (U₁ ∩ f ⁻¹' {0}) :=
      { total := ∅
        isOpen_total := isOpen_empty
        subset_total := hU₁0 ▸ Subset.rfl
        retr := ν₀.retr
        continuousOn_retr := continuousOn_empty _
        mapsTo_retr := mapsTo_empty _ _
        retr_eq := fun x hx => (notMem_empty x (hU₁0 ▸ hx)).elim
        chart := fun x hx => (notMem_empty x (hU₁0 ▸ hx)).elim }
    exact finish inferInstance inferInstance U₁ ν₁ hf0.isOpen_compl
      (fun x hx h => (notMem_empty x (hempty ▸ ⟨hx, h⟩ : x ∈ (∅ : Set M))).elim)
      (empty_subset _) (empty_subset _) rfl contMDiffOn_empty
      (fun x hx => (notMem_empty x (hU₁0 ▸ hx)).elim) contMDiffOn_empty
  obtain ⟨cs, hman, U₁, ν₁, hU₁, hCU₁, -, hνU, hνt, hνr, hfs, hsurj, hrs⟩ :=
    exists_smooth_charts (k := m - n) (by omega) hn (by omega) f hC hCU ν₀ h₀ x₀ hx₀
  exact finish cs hman U₁ ν₁ hU₁ hCU₁ hνU hνt hνr hfs hsurj hrs

end Novikov.Transversality
