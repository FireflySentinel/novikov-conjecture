module

public import Novikov.SmoothCobordism.Whitney.SheetMetric
public import Novikov.SmoothCobordism.Whitney.Defs

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Whitney

set_option maxSynthPendingDepth 3

theorem sign_eq_of_continuous_of_ne_zero {X : Type*} [TopologicalSpace X] {f : X → ℝ} {x₀ : X}
    (hf : ContinuousAt f x₀) (h0 : f x₀ ≠ 0) :
    ∀ᶠ x in 𝓝 x₀, SignType.sign (f x) = SignType.sign (f x₀) := by
  rcases lt_or_gt_of_ne h0 with h | h
  · filter_upwards [hf.eventually (gt_mem_nhds h)] with x hx
    rw [sign_neg hx, sign_neg h]
  · filter_upwards [hf.eventually (lt_mem_nhds h)] with x hx
    rw [sign_pos hx, sign_pos h]

theorem eq_of_eventually_eq_on_Icc {β : Type*} {f : ℝ → β}
    (h : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ᶠ y in 𝓝[Icc (-1 : ℝ) 1] x, f y = f x) : f (-1) = f 1 := by
  have hc : IsLocallyConstant fun x : Icc (-1 : ℝ) 1 => f x := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
    have h1 := h x x.2
    rw [eventually_nhdsWithin_iff] at h1
    have h2 := (continuous_subtype_val.tendsto x).eventually h1
    filter_upwards [h2] with y hy
    exact hy y.2
  have : PreconnectedSpace (Icc (-1 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  exact hc.apply_eq_of_preconnectedSpace ⟨-1, le_rfl, by norm_num⟩ ⟨1, by norm_num, le_rfl⟩

variable {EV V EM M EN N : Type*} [NormedAddCommGroup EV] [NormedSpace ℝ EV]
  [FiniteDimensional ℝ EV] [TopologicalSpace V] [ChartedSpace EV V] [IsManifold 𝓘(ℝ, EV) ∞ V]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] [TopologicalSpace M]
  [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN] [TopologicalSpace N]
  [ChartedSpace EN N] [IsManifold 𝓘(ℝ, EN) ∞ N] {P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P] [FiniteDimensional ℝ P]

theorem mfderiv_chart_self {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] (x : X) :
    (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x) x) =
      ContinuousLinearMap.id ℝ E := by
  have hm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x) x :=
    ((contMDiffOn_chart (I := 𝓘(ℝ, E)) (n := ∞) (x := x)).contMDiffAt
      ((chartAt E x).open_source.mem_nhds (mem_chart_source E x))).mdifferentiableAt (by simp)
  rw [hm.mfderiv]
  have he : writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) x (chartAt E x) =ᶠ[𝓝 (chartAt E x x)]
      _root_.id := by
    filter_upwards [(chartAt E x).open_target.mem_nhds (mem_chart_target E x)] with y hy
    change chartAt E (chartAt E x x) (chartAt E x ((chartAt E x).symm y)) = y
    rw [(chartAt E x).right_inv hy]
    rfl
  change fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) x (chartAt E x))
    (range 𝓘(ℝ, E)) (chartAt E x x) = _
  rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ, he.fderiv_eq]
  exact fderiv_id

omit [FiniteDimensional ℝ EM] in
theorem eventually_sign_left {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (oM : ManifoldOrientation EM M) {κ : ℝ → Q → M} {W : Set (ℝ × Q)}
    (hW : IsOpen W) (hκ : ContMDiffOn 𝓘(ℝ, ℝ × Q) 𝓘(ℝ, EM) ∞ (uncurry κ) W) (τ : EM ≃L[ℝ] P)
    {x₀ : ℝ} (hx₀ : (x₀, (0 : Q)) ∈ W)
    (hinv : ∀ x, (x, (0 : Q)) ∈ W → Injective (show ℝ × Q →L[ℝ] EM from
      mfderiv 𝓘(ℝ, ℝ × Q) 𝓘(ℝ, EM) (uncurry κ) (x, 0)))
    (σ : P ≃L[ℝ] ℝ × Q) :
    ∀ᶠ x in 𝓝 x₀, (oM.sign (κ x 0) : ℤ) * (SignType.sign
        (((τ : EM →L[ℝ] P).comp ((show ℝ × Q →L[ℝ] EM from
          mfderiv 𝓘(ℝ, ℝ × Q) 𝓘(ℝ, EM) (uncurry κ) (x, 0)).comp
            (σ : P →L[ℝ] ℝ × Q))).det) : ℤ) =
      (oM.sign (κ x₀ 0) : ℤ) * (SignType.sign
        (((τ : EM →L[ℝ] P).comp ((show ℝ × Q →L[ℝ] EM from
          mfderiv 𝓘(ℝ, ℝ × Q) 𝓘(ℝ, EM) (uncurry κ) (x₀, 0)).comp
            (σ : P →L[ℝ] ℝ × Q))).det) : ℤ) := by
  set c := chartAt EM (κ x₀ 0) with hc
  set F : ℝ × Q → EM := c ∘ uncurry κ with hF
  have hκc : ContinuousAt (uncurry κ) (x₀, 0) :=
    hκ.continuousOn.continuousAt (hW.mem_nhds hx₀)
  set W' : Set (ℝ × Q) := W ∩ uncurry κ ⁻¹' c.source with hW'
  have hW'o : IsOpen W' := hκ.continuousOn.isOpen_inter_preimage hW c.open_source
  have h0 : (x₀, (0 : Q)) ∈ W' := ⟨hx₀, mem_chart_source EM (κ x₀ 0)⟩
  have hFc : ContDiffOn ℝ ∞ F W' := by
    have h : ContMDiffOn 𝓘(ℝ, ℝ × Q) 𝓘(ℝ, EM) ∞ F W' :=
      (contMDiffOn_chart (I := 𝓘(ℝ, EM)) (x := κ x₀ 0)).comp (hκ.mono inter_subset_left)
        fun w hw => hw.2
    exact contMDiffOn_iff_contDiffOn.mp h
  set G : ℝ → P →L[ℝ] P := fun x =>
    (τ : EM →L[ℝ] P).comp ((fderiv ℝ F (x, 0)).comp (σ : P →L[ℝ] ℝ × Q)) with hG
  have hGc : ContinuousAt G x₀ := by
    have h1 : ContinuousAt (fderiv ℝ F) (x₀, 0) :=
      ((hFc.contDiffAt (hW'o.mem_nhds h0)).fderiv_right (m := 0) (by simp)).continuousAt
    have h2 : ContinuousAt (fun x : ℝ => fderiv ℝ F (x, 0)) x₀ :=
      ContinuousAt.comp (x := x₀) (f := fun x : ℝ => (x, (0 : Q))) h1
        (continuous_id.prodMk continuous_const).continuousAt
    exact continuousAt_const.clm_comp (h2.clm_comp continuousAt_const)
  have hmem : ∀ᶠ x in 𝓝 x₀, (x, (0 : Q)) ∈ W' :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hW'o.mem_nhds h0)
  have hchain : ∀ x, (x, (0 : Q)) ∈ W' → fderiv ℝ F (x, 0) =
      (show EM →L[ℝ] EM from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EM) c (κ x 0)).comp
        (show ℝ × Q →L[ℝ] EM from mfderiv 𝓘(ℝ, ℝ × Q) 𝓘(ℝ, EM) (uncurry κ) (x, 0)) := by
    intro x hx
    have h := mfderiv_comp (I := 𝓘(ℝ, ℝ × Q)) (I' := 𝓘(ℝ, EM)) (I'' := 𝓘(ℝ, EM))
      (x, (0 : Q)) (g := c) (f := uncurry κ)
      (((contMDiffOn_chart (I := 𝓘(ℝ, EM)) (n := ∞) (x := κ x₀ 0)).contMDiffAt
        (c.open_source.mem_nhds hx.2)).mdifferentiableAt (by simp))
      ((hκ.contMDiffAt (hW.mem_nhds hx.1)).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h
    exact h
  have hD : ∀ x, (x, (0 : Q)) ∈ W' → Injective (show EM →L[ℝ] EM from
      mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EM) c (κ x 0)) := by
    intro x hx
    have hxs : κ x 0 ∈ c.source := hx.2
    have h := mfderiv_comp (I := 𝓘(ℝ, EM)) (I' := 𝓘(ℝ, EM)) (I'' := 𝓘(ℝ, EM)) (κ x 0)
      (g := c.symm) (f := c)
      (((contMDiffOn_chart_symm (I := 𝓘(ℝ, EM)) (n := ∞) (x := κ x₀ 0)).contMDiffAt
        (c.open_target.mem_nhds (c.map_source hxs))).mdifferentiableAt (by simp))
      (((contMDiffOn_chart (I := 𝓘(ℝ, EM)) (n := ∞) (x := κ x₀ 0)).contMDiffAt
        (c.open_source.mem_nhds hxs)).mdifferentiableAt (by simp))
    have he : c.symm ∘ c =ᶠ[𝓝 (κ x 0)] _root_.id := by
      filter_upwards [c.open_source.mem_nhds hxs] with w hw
      exact c.left_inv hw
    rw [he.mfderiv_eq, mfderiv_id] at h
    exact Function.LeftInverse.injective
      (g := show EM →L[ℝ] EM from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EM) c.symm (c (κ x 0)))
      fun v => (DFunLike.congr_fun h v).symm
  have hdet : ∀ x, (x, (0 : Q)) ∈ W' → (G x).det ≠ 0 := by
    intro x hx
    have hinj : Injective (G x) := by
      change Injective (τ ∘ (fderiv ℝ F (x, 0)) ∘ σ)
      refine τ.injective.comp (Injective.comp ?_ σ.injective)
      rw [hchain x hx]
      exact (hD x hx).comp (hinv x hx.1)
    exact (LinearEquiv.ofInjectiveEndo (G x : P →ₗ[ℝ] P) hinj).isUnit_det'.ne_zero
  have hsgn : ∀ᶠ x in 𝓝 x₀, SignType.sign (G x).det = SignType.sign (G x₀).det := by
    refine sign_eq_of_continuous_of_ne_zero ?_ (hdet x₀ h0)
    exact ContinuousLinearMap.continuous_det.continuousAt.comp hGc
  have hcompat : ∀ᶠ x in 𝓝 x₀, (oM.sign (κ x 0) : ℤ) = oM.sign (κ x₀ 0) *
      (SignType.sign (show EM →L[ℝ] EM from
        mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EM) c (κ x 0)).det : ℤ) := by
    have h : Tendsto (fun x => κ x 0) (𝓝 x₀) (𝓝 (κ x₀ 0)) :=
      ContinuousAt.comp (x := x₀) (f := fun x : ℝ => (x, (0 : Q))) hκc
        (continuous_id.prodMk continuous_const).continuousAt
    exact h.eventually (oM.compatible (κ x₀ 0))
  have hsplit : ∀ x, (x, (0 : Q)) ∈ W' → (G x).det =
      (show EM →L[ℝ] EM from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EM) c (κ x 0)).det *
      (((τ : EM →L[ℝ] P).comp ((show ℝ × Q →L[ℝ] EM from
        mfderiv 𝓘(ℝ, ℝ × Q) 𝓘(ℝ, EM) (uncurry κ) (x, 0)).comp (σ : P →L[ℝ] ℝ × Q))).det) := by
    intro x hx
    set D : EM →L[ℝ] EM := mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EM) c (κ x 0) with hDdef
    set H : P →L[ℝ] EM := (show ℝ × Q →L[ℝ] EM from
      mfderiv 𝓘(ℝ, ℝ × Q) 𝓘(ℝ, EM) (uncurry κ) (x, 0)).comp (σ : P →L[ℝ] ℝ × Q) with hH
    have e : (G x : P →ₗ[ℝ] P) = ((τ.toLinearEquiv : EM →ₗ[ℝ] P) ∘ₗ (D : EM →ₗ[ℝ] EM) ∘ₗ
        (τ.toLinearEquiv.symm : P →ₗ[ℝ] EM)) ∘ₗ ((τ : EM →L[ℝ] P).comp H : P →ₗ[ℝ] P) := by
      refine LinearMap.ext fun v => ?_
      change τ (fderiv ℝ F (x, 0) (σ v)) = τ (D (τ.symm (τ (H v))))
      rw [hchain x hx, τ.symm_apply_apply]
      rfl
    change LinearMap.det (G x : P →ₗ[ℝ] P) = LinearMap.det (D : EM →ₗ[ℝ] EM) *
      LinearMap.det ((τ : EM →L[ℝ] P).comp H : P →ₗ[ℝ] P)
    rw [e, LinearMap.det_comp, LinearMap.det_conj]
  filter_upwards [hmem, hsgn, hcompat] with x hx h1 h2
  have h3 : G x₀ = (τ : EM →L[ℝ] P).comp ((show ℝ × Q →L[ℝ] EM from
      mfderiv 𝓘(ℝ, ℝ × Q) 𝓘(ℝ, EM) (uncurry κ) (x₀, 0)).comp (σ : P →L[ℝ] ℝ × Q)) := by
    change (τ : EM →L[ℝ] P).comp ((fderiv ℝ F (x₀, 0)).comp (σ : P →L[ℝ] ℝ × Q)) = _
    have h4 : fderiv ℝ F (x₀, 0) = (show ℝ × Q →L[ℝ] EM from
        mfderiv 𝓘(ℝ, ℝ × Q) 𝓘(ℝ, EM) (uncurry κ) (x₀, 0)) := by
      rw [hchain x₀ h0]
      have h5 : (show EM →L[ℝ] EM from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EM) c (κ x₀ 0)) =
          ContinuousLinearMap.id ℝ EM := mfderiv_chart_self (E := EM) (κ x₀ 0)
      rw [h5, ContinuousLinearMap.id_comp]
    rw [h4]
  rw [← h3, ← h1, hsplit x hx, sign_mul, h2]
  push_cast
  ring

namespace Ambient

variable (A : Ambient EV V)

theorem coleft_mfderiv {c x : V} (hx : x ∈ (chartAt EV c).source) (v : EV) :
    A.coleft c (chartAt EV c x) ((show EV →L[ℝ] EuclideanSpace ℝ (Fin A.N) from
      mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e x) v) =
      (show EV →L[ℝ] EV from mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) (chartAt EV c) x) v := by
  set ch := chartAt EV c with hch
  set y := ch x with hy
  have hyt : y ∈ ch.target := ch.map_source hx
  have hyx : ch.symm y = x := ch.left_inv hx
  set w : EV := (show EV →L[ℝ] EV from mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) ch x) v with hw
  have hcd : MDifferentiableAt 𝓘(ℝ, EV) 𝓘(ℝ, EV) ch x :=
    ((contMDiffOn_chart (I := 𝓘(ℝ, EV)) (n := ∞) (x := c)).contMDiffAt
      (ch.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hsd : MDifferentiableAt 𝓘(ℝ, EV) 𝓘(ℝ, EV) ch.symm y :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ, EV)) (n := ∞) (x := c)).contMDiffAt
      (ch.open_target.mem_nhds hyt)).mdifferentiableAt (by simp)
  have hback : (show EV →L[ℝ] EV from mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) ch.symm y) w = v := by
    have hsd' : HasMFDerivAt 𝓘(ℝ, EV) 𝓘(ℝ, EV) ch.symm (ch x)
        (mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) ch.symm y) := hsd.hasMFDerivAt
    have h1 := HasMFDerivAt.comp x hsd' hcd.hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℝ, EV) 𝓘(ℝ, EV) (ch.symm ∘ ch) x (ContinuousLinearMap.id ℝ EV) :=
      (hasMFDerivAt_id x).congr_of_eventuallyEq (by
        filter_upwards [ch.open_source.mem_nhds hx] with z hz
        exact ch.left_inv hz)
    exact DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) v
  have h : A.diff c y w = (show EV →L[ℝ] EuclideanSpace ℝ (Fin A.N) from
      mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e x) v := by
    have h1 := DFunLike.congr_fun (A.diff_eq_mfderiv_comp hyt) w
    rw [h1, ContinuousLinearMap.comp_apply, hback, hyx]
  rw [← h, A.coleft_diff hyt]

theorem eventually_sign_right {j : N → V} (hj : ContMDiff 𝓘(ℝ, EN) 𝓘(ℝ, EV) ∞ j)
    (oN : NormalOrientation EN 𝓘(ℝ, EV) j) {β : ℝ → N} {x₀ : ℝ}
    (hβ : ContinuousAt β x₀) {F : ℝ → P →L[ℝ] EuclideanSpace ℝ (Fin A.N)}
    (hF : ContinuousAt F x₀) (hFT : ∀ᶠ x in 𝓝 x₀, ∀ v, F x v ∈ A.tangent (j (β x)))
    (e' : (P × EN) ≃L[ℝ] EV)
    (hinv : ∀ᶠ x in 𝓝 x₀, Injective (ContinuousLinearMap.coprod
      ((show EuclideanSpace ℝ (Fin A.N) →L[ℝ] EV from
        A.coleft (j (β x)) (chartAt EV (j (β x)) (j (β x)))).comp (F x))
      (show EN →L[ℝ] EV from mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EV) j (β x)))) :
    ∀ᶠ x in 𝓝 x₀, (oN.sign (β x) : ℤ) * (SignType.sign
        ((ContinuousLinearMap.coprod
          ((show EuclideanSpace ℝ (Fin A.N) →L[ℝ] EV from
            A.coleft (j (β x)) (chartAt EV (j (β x)) (j (β x)))).comp (F x))
          (show EN →L[ℝ] EV from mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EV) j (β x))).comp
            (e'.symm : EV →L[ℝ] P × EN)).det : ℤ) =
      (oN.sign (β x₀) : ℤ) * (SignType.sign
        ((ContinuousLinearMap.coprod
          ((show EuclideanSpace ℝ (Fin A.N) →L[ℝ] EV from
            A.coleft (j (β x₀)) (chartAt EV (j (β x₀)) (j (β x₀)))).comp (F x₀))
          (show EN →L[ℝ] EV from mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EV) j (β x₀))).comp
            (e'.symm : EV →L[ℝ] P × EN)).det : ℤ) := by
  set cV := chartAt EV (j (β x₀)) with hcV
  set cN := chartAt EN (β x₀) with hcN
  set Λ : ℝ → EV →L[ℝ] EV := fun x => (ContinuousLinearMap.coprod
      ((show EuclideanSpace ℝ (Fin A.N) →L[ℝ] EV from
        A.coleft (j (β x)) (chartAt EV (j (β x)) (j (β x)))).comp (F x))
      (show EN →L[ℝ] EV from mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EV) j (β x))).comp
        (e'.symm : EV →L[ℝ] P × EN) with hΛ
  set G : ℝ → EV →L[ℝ] EV := fun x => (ContinuousLinearMap.coprod
      ((A.coleft (j (β x₀)) (cV (j (β x)))).comp (F x))
      (fderiv ℝ (cV ∘ j ∘ cN.symm) (cN (β x)))).comp (e'.symm : EV →L[ℝ] P × EN) with hG
  have hsrc : ∀ᶠ x in 𝓝 x₀, β x ∈ cN.source ∧ j (β x) ∈ cV.source := by
    have h1 := hβ.preimage_mem_nhds (cN.open_source.mem_nhds (mem_chart_source EN (β x₀)))
    have h2 := (hj.continuous.continuousAt.comp hβ).preimage_mem_nhds
      (cV.open_source.mem_nhds (mem_chart_source EV (j (β x₀))))
    exact Filter.inter_mem h1 h2
  set τN : EN → EV := cV ∘ j ∘ cN.symm with hτN
  set Ω : Set EN := cN.target ∩ cN.symm ⁻¹' (j ⁻¹' cV.source) with hΩ
  have hΩo : IsOpen Ω := cN.isOpen_inter_preimage_symm (cV.open_source.preimage hj.continuous)
  have hτc : ContDiffOn ℝ ∞ τN Ω := by
    have h1 : ContMDiffOn 𝓘(ℝ, EN) 𝓘(ℝ, EV) ∞ (j ∘ cN.symm) Ω :=
      hj.comp_contMDiffOn ((contMDiffOn_chart_symm (I := 𝓘(ℝ, EN)) (x := β x₀)).mono
        inter_subset_left)
    exact contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_chart (I := 𝓘(ℝ, EV)) (x := j (β x₀))).comp h1 fun y hy => hy.2)
  have hΩmem : β x₀ ∈ cN.source ∧ j (β x₀) ∈ cV.source :=
    ⟨mem_chart_source EN _, mem_chart_source EV _⟩
  have hGc : ContinuousAt G x₀ := by
    have h0 : cN (β x₀) ∈ Ω := by
      refine ⟨cN.map_source hΩmem.1, ?_⟩
      change j (cN.symm (cN (β x₀))) ∈ cV.source
      rw [cN.left_inv hΩmem.1]
      exact hΩmem.2
    have h1 : ContinuousAt (fun x => fderiv ℝ τN (cN (β x))) x₀ := by
      have h2 : ContinuousAt (fderiv ℝ τN) (cN (β x₀)) :=
        ((hτc.contDiffAt (hΩo.mem_nhds h0)).fderiv_right (m := 0) (by simp)).continuousAt
      have h3 : ContinuousAt (fun x => cN (β x)) x₀ :=
        ContinuousAt.comp (x := x₀) (f := β) (cN.continuousAt hΩmem.1) hβ
      exact ContinuousAt.comp (x := x₀) (f := fun x => cN (β x)) h2 h3
    have h4 : ContinuousAt (fun x => A.coleft (j (β x₀)) (cV (j (β x)))) x₀ := by
      have h5 : ContinuousAt (A.coleft (j (β x₀))) (cV (j (β x₀))) :=
        ((A.contDiffOn_coleft (j (β x₀))).contDiffAt
          (cV.open_target.mem_nhds (cV.map_source hΩmem.2))).continuousAt
      have h6 : ContinuousAt (fun x => cV (j (β x))) x₀ :=
        ContinuousAt.comp (x := x₀) (f := fun x => j (β x)) (cV.continuousAt hΩmem.2)
          (hj.continuous.continuousAt.comp hβ)
      exact ContinuousAt.comp (x := x₀) (f := fun x => cV (j (β x))) h5 h6
    have h7 := h4.clm_comp hF
    have h8 : ContinuousAt (fun x => ContinuousLinearMap.coprod
        ((A.coleft (j (β x₀)) (cV (j (β x)))).comp (F x)) (fderiv ℝ τN (cN (β x)))) x₀ := by
      change ContinuousAt (fun x =>
        ((A.coleft (j (β x₀)) (cV (j (β x)))).comp (F x)).comp (ContinuousLinearMap.fst ℝ P EN) +
          (fderiv ℝ τN (cN (β x))).comp (ContinuousLinearMap.snd ℝ P EN)) x₀
      exact (h7.clm_comp continuousAt_const).add (h1.clm_comp continuousAt_const)
    exact h8.clm_comp continuousAt_const
  have hrel : ∀ x, β x ∈ cN.source → j (β x) ∈ cV.source → (∀ v, F x v ∈ A.tangent (j (β x))) →
      (G x).det = (show EV →L[ℝ] EV from mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) cV (j (β x))).det *
        (Λ x).det * ((show EN →L[ℝ] EN from mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EN) cN (β x)).det)⁻¹ := by
    intro x h1 h2 hT
    set DV : EV →L[ℝ] EV := mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) cV (j (β x)) with hDV
    set DN : EN →L[ℝ] EN := mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EN) cN (β x) with hDN
    set DNi : EN →L[ℝ] EN := mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EN) cN.symm (cN (β x)) with hDNi
    have hcN : MDifferentiableAt 𝓘(ℝ, EN) 𝓘(ℝ, EN) cN (β x) :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, EN)) (n := ∞) (x := β x₀)).contMDiffAt
        (cN.open_source.mem_nhds h1)).mdifferentiableAt (by simp)
    have hcNs : MDifferentiableAt 𝓘(ℝ, EN) 𝓘(ℝ, EN) cN.symm (cN (β x)) :=
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, EN)) (n := ∞) (x := β x₀)).contMDiffAt
        (cN.open_target.mem_nhds (cN.map_source h1))).mdifferentiableAt (by simp)
    have hsymm : cN.symm (cN (β x)) = β x := cN.left_inv h1
    have hDD : DNi.comp DN = ContinuousLinearMap.id ℝ EN := by
      have hcNs' : HasMFDerivAt 𝓘(ℝ, EN) 𝓘(ℝ, EN) cN.symm (cN (β x)) DNi := hcNs.hasMFDerivAt
      have h3 := HasMFDerivAt.comp (β x) hcNs' hcN.hasMFDerivAt
      have h4 : HasMFDerivAt 𝓘(ℝ, EN) 𝓘(ℝ, EN) (cN.symm ∘ cN) (β x)
          (ContinuousLinearMap.id ℝ EN) :=
        (hasMFDerivAt_id (β x)).congr_of_eventuallyEq (by
          filter_upwards [cN.open_source.mem_nhds h1] with z hz
          exact cN.left_inv hz)
      exact hasMFDerivAt_unique h3 h4
    have hdj : fderiv ℝ τN (cN (β x)) = DV.comp
        ((show EN →L[ℝ] EV from mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EV) j (β x)).comp DNi) := by
      have hjd : HasMFDerivAt 𝓘(ℝ, EN) 𝓘(ℝ, EV) j (cN.symm (cN (β x)))
          (mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EV) j (β x)) := by
        rw [hsymm]
        exact (hj.mdifferentiableAt (by simp)).hasMFDerivAt
      have h3 := HasMFDerivAt.comp (cN (β x)) hjd hcNs.hasMFDerivAt
      have hcVd : HasMFDerivAt 𝓘(ℝ, EV) 𝓘(ℝ, EV) cV ((j ∘ cN.symm) (cN (β x))) DV := by
        change HasMFDerivAt _ _ cV (j (cN.symm (cN (β x)))) DV
        rw [hsymm]
        exact (((contMDiffOn_chart (I := 𝓘(ℝ, EV)) (n := ∞) (x := j (β x₀))).contMDiffAt
          (cV.open_source.mem_nhds h2)).mdifferentiableAt (by simp)).hasMFDerivAt
      have h4 := HasMFDerivAt.comp (cN (β x)) hcVd h3
      have h5 := h4.mfderiv
      rw [mfderiv_eq_fderiv] at h5
      exact h5
    have hF' : (A.coleft (j (β x₀)) (cV (j (β x)))).comp (F x) =
        DV.comp ((show EuclideanSpace ℝ (Fin A.N) →L[ℝ] EV from
          A.coleft (j (β x)) (chartAt EV (j (β x)) (j (β x)))).comp (F x)) := by
      refine ContinuousLinearMap.ext fun v => ?_
      obtain ⟨u, hu⟩ := hT v
      change A.coleft (j (β x₀)) (cV (j (β x))) (F x v) =
        DV (A.lift (j (β x)) (F x v))
      have hu' : (show EV →L[ℝ] EuclideanSpace ℝ (Fin A.N) from
          mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e (j (β x))) u = F x v := hu
      rw [← hu', A.coleft_mfderiv h2, A.lift_mfderiv]
    have hGx : (G x : EV →ₗ[ℝ] EV) = (DV : EV →ₗ[ℝ] EV) ∘ₗ (Λ x : EV →ₗ[ℝ] EV) ∘ₗ
        ((e'.toLinearEquiv : (P × EN) →ₗ[ℝ] EV) ∘ₗ
          (LinearMap.prodMap LinearMap.id (DNi : EN →ₗ[ℝ] EN)) ∘ₗ
          (e'.toLinearEquiv.symm : EV →ₗ[ℝ] P × EN)) := by
      refine LinearMap.ext fun v => ?_
      set p := e'.symm v with hp
      change (A.coleft (j (β x₀)) (cV (j (β x)))) (F x p.1) + fderiv ℝ τN (cN (β x)) p.2 =
        DV ((show EuclideanSpace ℝ (Fin A.N) →L[ℝ] EV from
            A.coleft (j (β x)) (chartAt EV (j (β x)) (j (β x))))
              (F x (e'.symm (e' (p.1, DNi p.2))).1) +
          (show EN →L[ℝ] EV from mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EV) j (β x))
            (e'.symm (e' (p.1, DNi p.2))).2)
      rw [e'.symm_apply_apply, map_add, hdj]
      exact congrArg₂ (· + ·) (DFunLike.congr_fun hF' p.1) rfl
    have hdet : LinearMap.det (LinearMap.prodMap (LinearMap.id : P →ₗ[ℝ] P)
        (DNi : EN →ₗ[ℝ] EN)) = LinearMap.det (DNi : EN →ₗ[ℝ] EN) := by
      rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul]
    have hinvdet : LinearMap.det (DNi : EN →ₗ[ℝ] EN) =
        (LinearMap.det (DN : EN →ₗ[ℝ] EN))⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← LinearMap.det_comp]
      have h : (DNi : EN →ₗ[ℝ] EN) ∘ₗ (DN : EN →ₗ[ℝ] EN) = LinearMap.id :=
        congrArg ContinuousLinearMap.toLinearMap hDD
      rw [h, LinearMap.det_id]
    change LinearMap.det (G x : EV →ₗ[ℝ] EV) = LinearMap.det (DV : EV →ₗ[ℝ] EV) *
      LinearMap.det (Λ x : EV →ₗ[ℝ] EV) * (LinearMap.det (DN : EN →ₗ[ℝ] EN))⁻¹
    rw [hGx, LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_conj, hdet, hinvdet, mul_assoc]
  have hx₀T := hFT.self_of_nhds
  have hΛ0 : (Λ x₀).det ≠ 0 := by
    have hinj : Injective (Λ x₀) := (hinv.self_of_nhds).comp e'.symm.injective
    exact (LinearEquiv.ofInjectiveEndo (Λ x₀ : EV →ₗ[ℝ] EV) hinj).isUnit_det'.ne_zero
  have hG0 : G x₀ = Λ x₀ := by
    have h1 : (show EV →L[ℝ] EV from mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) cV (j (β x₀))) =
        ContinuousLinearMap.id ℝ EV := mfderiv_chart_self (E := EV) (j (β x₀))
    have h2 : (show EN →L[ℝ] EN from mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EN) cN (β x₀)) =
        ContinuousLinearMap.id ℝ EN := mfderiv_chart_self (E := EN) (β x₀)
    have h3 : fderiv ℝ τN (cN (β x₀)) =
        (show EN →L[ℝ] EV from mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EV) j (β x₀)) := by
      have hjd : MDifferentiableAt 𝓘(ℝ, EN) 𝓘(ℝ, EV) j (β x₀) := hj.mdifferentiableAt (by simp)
      change _ = (show EN →L[ℝ] EV from mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EV) j (β x₀))
      rw [hjd.mfderiv]
      change _ = fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, EN) 𝓘(ℝ, EV) (β x₀) j)
        (range 𝓘(ℝ, EN)) (cN (β x₀))
      rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
      rfl
    change (ContinuousLinearMap.coprod ((A.coleft (j (β x₀)) (cV (j (β x₀)))).comp (F x₀))
      (fderiv ℝ τN (cN (β x₀)))).comp (e'.symm : EV →L[ℝ] P × EN) = _
    rw [h3]
  have hsgn : ∀ᶠ x in 𝓝 x₀, SignType.sign (G x).det = SignType.sign (G x₀).det := by
    refine sign_eq_of_continuous_of_ne_zero ?_ (hG0.symm ▸ hΛ0)
    exact ContinuousLinearMap.continuous_det.continuousAt.comp hGc
  have hcompat : ∀ᶠ x in 𝓝 x₀, (oN.sign (β x) : ℤ) = oN.sign (β x₀) *
      (SignType.sign (show EV →L[ℝ] EV from
        mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) cV (j (β x))).det : ℤ) *
      (SignType.sign (show EN →L[ℝ] EN from
        mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EN) cN (β x)).det : ℤ) :=
    hβ.eventually (oN.compatible (β x₀))
  filter_upwards [hsrc, hFT, hsgn, hcompat] with x h1 h2 h3 h4
  change (oN.sign (β x) : ℤ) * (SignType.sign (Λ x).det : ℤ) =
    (oN.sign (β x₀) : ℤ) * (SignType.sign (Λ x₀).det : ℤ)
  have hinvsign : ∀ d : ℝ, SignType.sign d⁻¹ = SignType.sign d := by
    intro d
    rcases lt_trichotomy d 0 with h | h | h
    · rw [sign_neg h, sign_neg (inv_lt_zero.mpr h)]
    · rw [h, inv_zero]
    · rw [sign_pos h, sign_pos (inv_pos.mpr h)]
  rw [← hG0, ← h3, hrel x h1.1 h1.2 h2, sign_mul, sign_mul, hinvsign, h4]
  push_cast
  ring

end Ambient

end Novikov.SmoothCobordism.Whitney
