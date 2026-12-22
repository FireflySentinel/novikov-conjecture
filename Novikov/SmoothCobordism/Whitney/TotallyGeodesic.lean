module

public import Novikov.SmoothCobordism.Whitney.RiemannianSheets

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.SmoothCobordism.Whitney

set_option maxSynthPendingDepth 3

variable {EV V : Type*} [NormedAddCommGroup EV] [NormedSpace ℝ EV] [FiniteDimensional ℝ EV]
  [TopologicalSpace V] [ChartedSpace EV V] [IsManifold 𝓘(ℝ, EV) ∞ V]
  {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]

def prodForm (β₁ : F₁ →L[ℝ] F₁ →L[ℝ] ℝ) (β₂ : F₂ →L[ℝ] F₂ →L[ℝ] ℝ) :
    (F₁ × F₂) →L[ℝ] (F₁ × F₂) →L[ℝ] ℝ :=
  β₁.bilinearComp (ContinuousLinearMap.fst ℝ _ _) (ContinuousLinearMap.fst ℝ _ _) +
    β₂.bilinearComp (ContinuousLinearMap.snd ℝ _ _) (ContinuousLinearMap.snd ℝ _ _)

omit [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂] in
theorem prodForm_apply (β₁ : F₁ →L[ℝ] F₁ →L[ℝ] ℝ) (β₂ : F₂ →L[ℝ] F₂ →L[ℝ] ℝ)
    (a b : F₁ × F₂) : prodForm β₁ β₂ a b = β₁ a.1 b.1 + β₂ a.2 b.2 :=
  rfl

omit [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂] in
theorem isInnerForm_prodForm {β₁ : F₁ →L[ℝ] F₁ →L[ℝ] ℝ} {β₂ : F₂ →L[ℝ] F₂ →L[ℝ] ℝ}
    (h₁ : IsInnerForm β₁) (h₂ : IsInnerForm β₂) : IsInnerForm (prodForm β₁ β₂) := by
  refine ⟨fun a b => ?_, fun a ha => ?_⟩
  · rw [prodForm_apply, prodForm_apply, h₁.symm, h₂.symm a.2]
  · rw [prodForm_apply]
    have p₁ : ∀ x, 0 ≤ β₁ x x := by
      intro x
      by_cases h : x = 0
      · rw [h, map_zero]
      · exact (h₁.pos x h).le
    have p₂ : ∀ x, 0 ≤ β₂ x x := by
      intro x
      by_cases h : x = 0
      · rw [h, map_zero]
      · exact (h₂.pos x h).le
    by_cases h : a.1 = 0
    · have h' : a.2 ≠ 0 := fun h' => ha (Prod.ext h h')
      exact add_pos_of_nonneg_of_pos (p₁ _) (h₂.pos _ h')
    · exact add_pos_of_pos_of_nonneg (h₁.pos _ h) (p₂ _)

namespace Ambient

variable (A : Ambient EV V)

omit [FiniteDimensional ℝ EV] [FiniteDimensional ℝ F₁] [IsManifold 𝓘(ℝ, EV) ∞ V] in
theorem pullDeriv_param {h : F₁ → V} {k : V → F₁} {W : Set F₁}
    (hhk : IsChartEmbedding (EV := EV) h k W) {a : F₁} (ha : a ∈ W) (v : F₁) :
    A.pullDeriv k (h a) (fderiv ℝ (A.e ∘ h) a v) = v := by
  have hka : h a ∈ h '' W := mem_image_of_mem _ ha
  have h1 := (A.contDiffAt_comp_retract hhk.isOpen_image hhk.contMDiffOn_inv hka).differentiableAt
    (by simp)
  have h2 : DifferentiableAt ℝ (A.e ∘ h) a := by
    have h3 : ContMDiffOn 𝓘(ℝ, F₁) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞ (A.e ∘ h) W :=
      A.contMDiff.comp_contMDiffOn hhk.contMDiffOn
    exact ((contMDiffOn_iff_contDiffOn.mp h3).contDiffAt (hhk.isOpen.mem_nhds ha)).differentiableAt
      (by simp)
  have h4 : HasFDerivAt ((k ∘ A.retract) ∘ (A.e ∘ h))
      ((A.pullDeriv k (h a)).comp (fderiv ℝ (A.e ∘ h) a)) a :=
    HasFDerivAt.comp a (g := k ∘ A.retract) (f := A.e ∘ h) h1.hasFDerivAt h2.hasFDerivAt
  have h5 : (k ∘ A.retract) ∘ (A.e ∘ h) =ᶠ[𝓝 a] _root_.id := by
    filter_upwards [hhk.isOpen.mem_nhds ha] with x hx
    change k (A.retract (A.e (h x))) = x
    rw [A.retract_e, hhk.left_inv x hx]
  exact DFunLike.congr_fun (h4.unique ((hasFDerivAt_id a).congr_of_eventuallyEq h5)) v

omit [FiniteDimensional ℝ F₁] [IsManifold 𝓘(ℝ, EV) ∞ V] in
theorem exists_param_of_mem_tangent {h : F₁ → V} {k : V → F₁} {W : Set F₁}
    (hhk : IsChartEmbedding (EV := EV) h k W) (hdim : finrank ℝ F₁ = finrank ℝ EV) {a : F₁}
    (ha : a ∈ W) {ξ : EuclideanSpace ℝ (Fin A.N)} (hξ : ξ ∈ A.tangent (h a)) :
    fderiv ℝ (A.e ∘ h) a (A.pullDeriv k (h a) ξ) = ξ := by
  have hhd : MDifferentiableAt 𝓘(ℝ, F₁) 𝓘(ℝ, EV) h a :=
    (hhk.contMDiffOn.contMDiffAt (hhk.isOpen.mem_nhds ha)).mdifferentiableAt (by simp)
  have hmem : ∀ v, fderiv ℝ (A.e ∘ h) a v ∈ A.tangent (h a) := by
    intro v
    have h1 := mfderiv_comp (I := 𝓘(ℝ, F₁)) (I' := 𝓘(ℝ, EV))
      (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) a (g := A.e) (f := h)
      (A.contMDiff.mdifferentiableAt (by simp)) hhd
    rw [mfderiv_eq_fderiv] at h1
    exact ⟨_, (DFunLike.congr_fun h1 v).symm⟩
  set D : F₁ →ₗ[ℝ] EuclideanSpace ℝ (Fin A.N) := (fderiv ℝ (A.e ∘ h) a).toLinearMap with hD
  have hDinj : Injective D := fun v w e => by
    have := congrArg (A.pullDeriv k (h a)) e
    change A.pullDeriv k (h a) (fderiv ℝ (A.e ∘ h) a v) =
      A.pullDeriv k (h a) (fderiv ℝ (A.e ∘ h) a w) at this
    rwa [A.pullDeriv_param hhk ha, A.pullDeriv_param hhk ha] at this
  have hr : LinearMap.range D = A.tangent (h a) := by
    refine Submodule.eq_of_le_of_finrank_le (by rintro _ ⟨v, rfl⟩; exact hmem v) ?_
    rw [LinearMap.finrank_range_of_inj hDinj, hdim]
    exact LinearMap.finrank_range_le _
  rw [← hr] at hξ
  obtain ⟨v, rfl⟩ := hξ
  change fderiv ℝ (A.e ∘ h) a (A.pullDeriv k (h a) (fderiv ℝ (A.e ∘ h) a v)) =
    fderiv ℝ (A.e ∘ h) a v
  rw [A.pullDeriv_param hhk ha]

omit [FiniteDimensional ℝ F₁] [IsManifold 𝓘(ℝ, EV) ∞ V] in
theorem reflectForm_flat {β : F₁ →L[ℝ] F₁ →L[ℝ] ℝ} {h : F₁ → V} {k : V → F₁} {W : Set F₁}
    (hhk : IsChartEmbedding (EV := EV) h k W) (hdim : finrank ℝ F₁ = finrank ℝ EV)
    {B : V → EuclideanSpace ℝ (Fin A.N) →L[ℝ] EuclideanSpace ℝ (Fin A.N) →L[ℝ] ℝ} {U : Set V}
    (hflat : ∀ x ∈ U, ∀ a ∈ A.tangent x, ∀ b ∈ A.tangent x, B x a b = A.pullForm β k x a b)
    {T : V → V} {R : F₁ →L[ℝ] F₁} (hR : ∀ v w, β (R v) (R w) = β v w) {a : F₁}
    (haW : a ∈ W) (hRaW : R a ∈ W) (haU : h a ∈ U) (hRaU : h (R a) ∈ U)
    (hT : ∀ᶠ z in 𝓝 a, T (h z) = h (R z))
    (hTd : ∀ᶠ x in 𝓝 (h a), ContMDiffAt 𝓘(ℝ, EV) 𝓘(ℝ, EV) ∞ T x)
    {u v : EuclideanSpace ℝ (Fin A.N)} (hu : u ∈ A.tangent (h a)) (hv : v ∈ A.tangent (h a)) :
    A.reflectForm B T (h a) u v = B (h a) u v := by
  obtain ⟨S, hS, hSo, haS⟩ := _root_.eventually_nhds_iff.mp hTd
  have hTa : T (h a) = h (R a) := hT.self_of_nhds
  have hconj : ∀ w, fderiv ℝ (A.e ∘ T ∘ A.retract) (A.e (h a)) (fderiv ℝ (A.e ∘ h) a w) =
      fderiv ℝ (A.e ∘ h) (R a) (R w) := by
    intro w
    have h1 := (A.contDiffAt_conj hSo (fun x hx => (hS x hx).contMDiffWithinAt)
      haS).differentiableAt (by simp)
    have hd : ∀ z ∈ W, DifferentiableAt ℝ (A.e ∘ h) z := by
      intro z hz
      have h3 : ContMDiffOn 𝓘(ℝ, F₁) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞ (A.e ∘ h) W :=
        A.contMDiff.comp_contMDiffOn hhk.contMDiffOn
      exact ((contMDiffOn_iff_contDiffOn.mp h3).contDiffAt
        (hhk.isOpen.mem_nhds hz)).differentiableAt (by simp)
    have h2 : HasFDerivAt ((A.e ∘ T ∘ A.retract) ∘ (A.e ∘ h))
        ((fderiv ℝ (A.e ∘ T ∘ A.retract) (A.e (h a))).comp (fderiv ℝ (A.e ∘ h) a)) a :=
      HasFDerivAt.comp a (g := A.e ∘ T ∘ A.retract) (f := A.e ∘ h) h1.hasFDerivAt
        (hd a haW).hasFDerivAt
    have h3 : HasFDerivAt ((A.e ∘ T ∘ A.retract) ∘ (A.e ∘ h))
        ((fderiv ℝ (A.e ∘ h) (R a)).comp R) a := by
      refine (HasFDerivAt.comp a (g := A.e ∘ h) (f := R) (hd (R a) hRaW).hasFDerivAt
        R.hasFDerivAt).congr_of_eventuallyEq ?_
      filter_upwards [hT] with z hz
      change A.e (T (A.retract (A.e (h z)))) = A.e (h (R z))
      rw [A.retract_e, hz]
    exact DFunLike.congr_fun (h2.unique h3) w
  have hu' := A.exists_param_of_mem_tangent hhk hdim haW hu
  have hv' := A.exists_param_of_mem_tangent hhk hdim haW hv
  set u' := A.pullDeriv k (h a) u
  set v' := A.pullDeriv k (h a) v
  have hmem : ∀ z ∈ W, ∀ w, fderiv ℝ (A.e ∘ h) z w ∈ A.tangent (h z) := by
    intro z hz w
    have h1 := mfderiv_comp (I := 𝓘(ℝ, F₁)) (I' := 𝓘(ℝ, EV))
      (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) z (g := A.e) (f := h)
      (A.contMDiff.mdifferentiableAt (by simp))
      ((hhk.contMDiffOn.contMDiffAt (hhk.isOpen.mem_nhds hz)).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h1
    exact ⟨_, (DFunLike.congr_fun h1 w).symm⟩
  rw [← hu', ← hv']
  change B (T (h a)) (fderiv ℝ (A.e ∘ T ∘ A.retract) (A.e (h a)) (fderiv ℝ (A.e ∘ h) a u'))
    (fderiv ℝ (A.e ∘ T ∘ A.retract) (A.e (h a)) (fderiv ℝ (A.e ∘ h) a v')) = _
  rw [hconj, hconj, hTa, hflat _ hRaU _ (hmem _ hRaW _) _ (hmem _ hRaW _),
    hflat _ haU _ (hmem _ haW _) _ (hmem _ haW _)]
  change β (A.pullDeriv k (h (R a)) _) (A.pullDeriv k (h (R a)) _) =
    β (A.pullDeriv k (h a) _) (A.pullDeriv k (h a) _)
  rw [A.pullDeriv_param hhk hRaW, A.pullDeriv_param hhk hRaW, A.pullDeriv_param hhk haW,
    A.pullDeriv_param hhk haW, hR]

namespace SheetTube

variable {A} [T2Space V] {M : Type*} [TopologicalSpace M] {EM : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [ChartedSpace EM M] {r s : ℕ} {i : M → V}
  {κ : SheetModel r → M} {W₀ : Set (SheetModel r)}
  {B : V → EuclideanSpace ℝ (Fin A.N) →L[ℝ] EuclideanSpace ℝ (Fin A.N) →L[ℝ] ℝ}
  (Θ : A.SheetTube (EM := EM) (s := s) i κ W₀ B)

theorem exists_tube_flat {β₁ : F₁ →L[ℝ] F₁ →L[ℝ] ℝ} {β₂ : F₂ →L[ℝ] F₂ →L[ℝ] ℝ}
    (h₁ : IsInnerForm β₁) (h₂ : IsInnerForm β₂) {h : F₁ × F₂ → V} {k : V → F₁ × F₂}
    {W : Set (F₁ × F₂)} (hhk : IsChartEmbedding (EV := EV) h k W)
    (hdim : finrank ℝ (F₁ × F₂) = finrank ℝ EV) (hs : finrank ℝ F₂ = s + 1) (h0 : (0 : F₁ × F₂) ∈ W)
    {U : Set V} (hU : IsOpen U) (hUW : U ⊆ h '' W) (h0U : h 0 ∈ U)
    (hflat : ∀ x ∈ U, ∀ a ∈ A.tangent x, ∀ b ∈ A.tangent x,
      B x a b = A.pullForm (prodForm β₁ β₂) k x a b)
    (S : SheetModel r ≃L[ℝ] F₁) {z₀ : SheetModel r} (hz₀ : (z₀, (0 : _)) ∈ Θ.domain)
    (hsheet : ∀ᶠ z in 𝓝 z₀, i (κ z) = h (S (z - z₀), 0)) :
    ∃ L : F₁ → EuclideanSpace ℝ (Fin (s + 1)) →L[ℝ] F₂,
      (∀ᶠ X in 𝓝 0, ContDiffAt ℝ ∞ L X ∧ (L X).IsInvertible ∧
        ∀ w, Θ.normal (z₀ + S.symm X) w = fderiv ℝ (A.e ∘ h) (X, 0) (0, L X w)) ∧
      ∀ᶠ p in 𝓝 (0 : F₁ × F₂), (z₀ + S.symm p.1, (L p.1).inverse p.2) ∈ Θ.domain ∧
        Θ.tube (z₀ + S.symm p.1, (L p.1).inverse p.2) = h p := by
  have hβ := isInnerForm_prodForm h₁ h₂
  set Z : F₁ → SheetModel r := fun X => z₀ + S.symm X with hZ
  have hZc : Continuous Z := continuous_const.add S.symm.continuous
  have hZ0 : Z 0 = z₀ := by simp only [hZ, map_zero, add_zero]
  have hSZ : ∀ X, S (Z X - z₀) = X := by
    intro X
    simp only [hZ, add_sub_cancel_left, S.apply_symm_apply]
  set L : F₁ → EuclideanSpace ℝ (Fin (s + 1)) →L[ℝ] F₂ := fun X =>
    (ContinuousLinearMap.snd ℝ F₁ F₂).comp ((A.pullDeriv k (h (X, 0))).comp (Θ.normal (Z X)))
    with hL
  have hhc : ContinuousAt h (0 : F₁ × F₂) :=
    hhk.contMDiffOn.continuousOn.continuousAt (hhk.isOpen.mem_nhds h0)
  have hLc : ContinuousAt L 0 := by
    have h1 : ContinuousAt (fun X : F₁ => h (X, 0)) 0 :=
      ContinuousAt.comp (x := (0 : F₁)) (f := fun X : F₁ => (X, (0 : F₂))) hhc
        (continuous_id.prodMk continuous_const).continuousAt
    have h2 : ContinuousAt (fun x => A.pullDeriv k x) (h (0, 0)) := by
      have h3 : ContDiffAt ℝ ∞ (fderiv ℝ (k ∘ A.retract)) (A.e (h (0, 0))) :=
        (A.contDiffAt_comp_retract hhk.isOpen_image hhk.contMDiffOn_inv
          (mem_image_of_mem h h0)).fderiv_right (m := ∞) (by simp)
      exact ContinuousAt.comp (x := h (0, 0)) (g := fderiv ℝ (k ∘ A.retract)) (f := A.e)
        h3.continuousAt A.contMDiff.continuous.continuousAt
    exact continuousAt_const.clm_comp ((ContinuousAt.comp (x := (0 : F₁))
      (f := fun X : F₁ => h (X, 0)) h2 h1).clm_comp
      (Θ.contDiff_normal.continuous.comp hZc).continuousAt)
  have hev : ∀ᶠ X in 𝓝 (0 : F₁), (X, (0 : F₂)) ∈ W ∧ (Z X, (0 : _)) ∈ Θ.domain ∧
      (∀ᶠ z in 𝓝 (Z X), i (κ z) = h (S (z - z₀), 0)) ∧ h (X, 0) ∈ U := by
    have h1 : Continuous fun X : F₁ => (X, (0 : F₂)) := continuous_id.prodMk continuous_const
    have h2 : Continuous fun X : F₁ => (Z X, (0 : EuclideanSpace ℝ (Fin (s + 1)))) :=
      hZc.prodMk continuous_const
    have h3 : Tendsto Z (𝓝 0) (𝓝 z₀) := hZ0 ▸ hZc.tendsto 0
    have h4 : ContinuousAt (fun X : F₁ => h (X, 0)) 0 :=
      ContinuousAt.comp (x := (0 : F₁)) (f := fun X : F₁ => (X, (0 : F₂))) hhc h1.continuousAt
    filter_upwards [h1.continuousAt.preimage_mem_nhds (hhk.isOpen.mem_nhds h0),
      h2.continuousAt.preimage_mem_nhds (x := (0 : F₁))
        (Θ.isChartEmbedding.isOpen.mem_nhds (by rw [hZ0]; exact hz₀)),
      h3.eventually hsheet.eventually_nhds, h4.preimage_mem_nhds (hU.mem_nhds h0U)]
      with X a b c d
    exact ⟨a, b, c, d⟩
  have hkey : ∀ X, (X, (0 : F₂)) ∈ W → (Z X, (0 : _)) ∈ Θ.domain →
      (∀ᶠ z in 𝓝 (Z X), i (κ z) = h (S (z - z₀), 0)) → h (X, 0) ∈ U →
      ∀ w, Θ.normal (Z X) w = fderiv ℝ (A.e ∘ h) (X, 0) (0, L X w) := by
    intro X hXW hXd hXs hXU w
    have hx : i (κ (Z X)) = h (X, 0) := by rw [hXs.self_of_nhds, hSZ]
    have hmem : Θ.normal (Z X) w ∈ A.tangent (h (X, 0)) := hx ▸ Θ.normal_mem _ _ hXd w
    have h3 := A.exists_param_of_mem_tangent hhk hdim hXW hmem
    set v := A.pullDeriv k (h (X, 0)) (Θ.normal (Z X) w) with hv
    have hv1 : v.1 = 0 := by
      have hD : A.tangentMap (i ∘ κ) (Z X) (S.symm v.1) = fderiv ℝ (A.e ∘ h) (X, 0) (v.1, 0) := by
        have h4 : HasFDerivAt (A.e ∘ h) (fderiv ℝ (A.e ∘ h) (X, 0)) (X, 0) := by
          have h5 : ContMDiffOn 𝓘(ℝ, F₁ × F₂) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞ (A.e ∘ h) W :=
            A.contMDiff.comp_contMDiffOn hhk.contMDiffOn
          exact (((contMDiffOn_iff_contDiffOn.mp h5).contDiffAt
            (hhk.isOpen.mem_nhds hXW)).differentiableAt (by simp)).hasFDerivAt
        have h6 : HasFDerivAt (fun z => (S (z - z₀), (0 : F₂)))
            ((ContinuousLinearMap.inl ℝ F₁ F₂).comp (S : SheetModel r →L[ℝ] F₁)) (Z X) := by
          have h7 : HasFDerivAt (fun z => S (z - z₀)) (S : SheetModel r →L[ℝ] F₁) (Z X) := by
            have h8 := (S : SheetModel r →L[ℝ] F₁).hasFDerivAt.comp (Z X)
              ((hasFDerivAt_id (𝕜 := ℝ) (Z X)).sub_const z₀)
            exact h8
          exact h7.prodMk (hasFDerivAt_const _ _)
        have h9 : HasFDerivAt (A.e ∘ (i ∘ κ))
            ((fderiv ℝ (A.e ∘ h) (X, 0)).comp
              ((ContinuousLinearMap.inl ℝ F₁ F₂).comp (S : SheetModel r →L[ℝ] F₁))) (Z X) := by
          have h4' : HasFDerivAt (A.e ∘ h) (fderiv ℝ (A.e ∘ h) (X, 0))
              ((fun z => (S (z - z₀), (0 : F₂))) (Z X)) := by
            change HasFDerivAt _ _ (S (Z X - z₀), (0 : F₂))
            rw [hSZ]
            exact h4
          refine (h4'.comp (Z X) h6).congr_of_eventuallyEq ?_
          filter_upwards [hXs] with z hz
          change A.e (i (κ z)) = A.e (h (S (z - z₀), 0))
          rw [hz]
        rw [Ambient.tangentMap, h9.fderiv]
        change fderiv ℝ (A.e ∘ h) (X, 0) (S (S.symm v.1), 0) = _
        rw [S.apply_symm_apply]
      have horth := Θ.normal_orthogonal _ _ hXd w (S.symm v.1)
      rw [hD, hx] at horth
      have hm2 : fderiv ℝ (A.e ∘ h) (X, 0) (v.1, 0) ∈ A.tangent (h (X, 0)) := by
        have h1 := mfderiv_comp (I := 𝓘(ℝ, F₁ × F₂)) (I' := 𝓘(ℝ, EV))
          (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) (X, (0 : F₂)) (g := A.e) (f := h)
          (A.contMDiff.mdifferentiableAt (by simp))
          ((hhk.contMDiffOn.contMDiffAt (hhk.isOpen.mem_nhds hXW)).mdifferentiableAt (by simp))
        rw [mfderiv_eq_fderiv] at h1
        exact ⟨_, (DFunLike.congr_fun h1 (v.1, 0)).symm⟩
      rw [hflat _ hXU _ hm2 _ hmem] at horth
      change prodForm β₁ β₂ (A.pullDeriv k (h (X, 0)) (fderiv ℝ (A.e ∘ h) (X, 0) (v.1, 0)))
        v = 0 at horth
      rw [A.pullDeriv_param hhk hXW, prodForm_apply] at horth
      change β₁ v.1 v.1 + β₂ 0 v.2 = 0 at horth
      rw [map_zero, zero_apply, add_zero] at horth
      by_contra hne
      exact (h₁.pos _ hne).ne' horth
    have hv2 : v = (0, L X w) := Prod.ext hv1 rfl
    rw [← hv2]
    exact h3.symm
  have hLinj : ∀ X, (X, (0 : F₂)) ∈ W → (Z X, (0 : _)) ∈ Θ.domain →
      (∀ᶠ z in 𝓝 (Z X), i (κ z) = h (S (z - z₀), 0)) → h (X, 0) ∈ U → Injective (L X) := by
    intro X a b c d w w' e
    refine Θ.injective_normal _ _ b ?_
    rw [hkey X a b c d, hkey X a b c d, e]
  have h00 := hev.self_of_nhds
  have hinv : (L 0).IsInvertible := by
    have hinj := hLinj 0 h00.1 h00.2.1 h00.2.2.1 h00.2.2.2
    exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq (L 0 : _ →ₗ[ℝ] F₂) hinj
      (by rw [finrank_euclideanSpace_fin, hs])).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ => rfl⟩
  have hinvc : ContinuousAt (fun X => (L X).inverse) 0 := by
    have : CompleteSpace (EuclideanSpace ℝ (Fin (s + 1))) := inferInstance
    obtain ⟨e, he⟩ := hinv
    have h1 : ContinuousAt (ContinuousLinearMap.inverse :
        (EuclideanSpace ℝ (Fin (s + 1)) →L[ℝ] F₂) → _) (L 0) :=
      he ▸ (contDiffAt_map_inverse (n := 1) e).continuousAt
    exact h1.comp hLc
  set w : F₁ × F₂ → EuclideanSpace ℝ (Fin (s + 1)) := fun p => (L p.1).inverse p.2 with hw
  have hwc : ContinuousAt w 0 := by
    have h1 : ContinuousAt (fun p : F₁ × F₂ => (L p.1).inverse) 0 :=
      ContinuousAt.comp (x := (0 : F₁ × F₂)) (g := fun X => (L X).inverse) (f := Prod.fst) hinvc
        continuousAt_fst
    exact h1.clm_apply continuousAt_snd
  have hw0 : w 0 = 0 := map_zero _
  have hinvL : ∀ᶠ X in 𝓝 (0 : F₁), (L X).IsInvertible := by
    have h1 : ∀ᶠ T in 𝓝 (L 0), T.IsInvertible := by
      obtain ⟨e, he⟩ := hinv
      rw [← he]
      exact ContinuousLinearEquiv.nhds e
    exact hLc.eventually h1
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hev.and hinvL)
  obtain ⟨ε', hε', hballU⟩ : ∃ ε' > 0, ball (0 : F₁ × F₂) ε' ⊆ W ∩ h ⁻¹' U := by
    refine Metric.mem_nhds_iff.mp (Filter.inter_mem (hhk.isOpen.mem_nhds h0) ?_)
    exact hhc.preimage_mem_nhds (hU.mem_nhds h0U)
  have hfst : Tendsto (fun p : F₁ × F₂ => p.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto 0
  have hdom : ∀ᶠ p in 𝓝 (0 : F₁ × F₂), (Z p.1, w p) ∈ Θ.domain := by
    have h1 : ContinuousAt (fun p : F₁ × F₂ => (Z p.1, w p)) 0 :=
      (hZc.comp continuous_fst).continuousAt.prodMk hwc
    refine h1.preimage_mem_nhds (Θ.isChartEmbedding.isOpen.mem_nhds ?_)
    change (Z 0, w 0) ∈ Θ.domain
    rw [hZ0, hw0]
    exact hz₀
  have hLsm : ∀ᶠ X in 𝓝 (0 : F₁), ContDiffAt ℝ ∞ L X := by
    have h1 : ContDiffAt ℝ ∞ (fderiv ℝ (k ∘ A.retract)) (A.e (h (0, 0))) :=
      (A.contDiffAt_comp_retract hhk.isOpen_image hhk.contMDiffOn_inv
        (mem_image_of_mem h h0)).fderiv_right (m := ∞) (by simp)
    have h2 : ∀ X, (X, (0 : F₂)) ∈ W → ContDiffAt ℝ ∞ (fun X : F₁ => A.e (h (X, 0))) X := by
      intro X hX
      have h3 : ContMDiffOn 𝓘(ℝ, F₁ × F₂) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞ (A.e ∘ h) W :=
        A.contMDiff.comp_contMDiffOn hhk.contMDiffOn
      have h4 : ContDiffAt ℝ ∞ (A.e ∘ h) (X, (0 : F₂)) :=
        (contMDiffOn_iff_contDiffOn.mp h3).contDiffAt (hhk.isOpen.mem_nhds hX)
      have h5 : ContDiffAt ℝ ∞ (fun X : F₁ => (X, (0 : F₂))) X :=
        contDiffAt_id.prodMk contDiffAt_const
      exact ContDiffAt.comp (f := fun X : F₁ => (X, (0 : F₂))) (g := A.e ∘ h) X h4 h5
    have h3 : ∀ᶠ y in 𝓝 (A.e (h (0, 0))), ContDiffAt ℝ ∞ (k ∘ A.retract) y := by
      have h4 : ∀ᶠ y in 𝓝 (A.e (h (0, 0))), A.retract y ∈ h '' W ∧ y ∈ A.smoothSet := by
        refine Filter.inter_mem ?_ (A.isOpen_smoothSet.mem_nhds (A.e_mem_smoothSet _))
        have h5 : ContinuousAt A.retract (A.e (h (0, 0))) :=
          ((A.contMDiffAt_retract _).self_of_nhds).continuousAt
        refine h5.preimage_mem_nhds (hhk.isOpen_image.mem_nhds ?_)
        rw [A.retract_e]
        exact mem_image_of_mem h h0
      filter_upwards [h4] with y hy
      have h6 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) 𝓘(ℝ, EV) ∞ A.retract y :=
        A.contMDiffOn_retract.contMDiffAt (A.isOpen_smoothSet.mem_nhds hy.2)
      exact ((hhk.contMDiffOn_inv.contMDiffAt (hhk.isOpen_image.mem_nhds hy.1)).comp y
        h6).contDiffAt
    have h7 : ∀ᶠ X in 𝓝 (0 : F₁), (X, (0 : F₂)) ∈ W ∧
        ContDiffAt ℝ ∞ (k ∘ A.retract) (A.e (h (X, 0))) := by
      have h8 : Continuous fun X : F₁ => (X, (0 : F₂)) := continuous_id.prodMk continuous_const
      have h9 : ContinuousAt (fun X : F₁ => A.e (h (X, 0))) 0 :=
        (h2 0 h0).continuousAt
      exact Filter.inter_mem (h8.continuousAt.preimage_mem_nhds (hhk.isOpen.mem_nhds h0))
        (h9.eventually h3)
    filter_upwards [h7] with X hX
    have h10 : ContDiffAt ℝ ∞ (fun X : F₁ => A.pullDeriv k (h (X, 0))) X :=
      (hX.2.fderiv_right (m := ∞) (by simp)).comp X (h2 X hX.1)
    have h11 : ContDiffAt ℝ ∞ (fun X : F₁ => Θ.normal (Z X)) X :=
      (Θ.contDiff_normal.comp (contDiff_const.add S.symm.contDiff)).contDiffAt
    exact contDiffAt_const.clm_comp (h10.clm_comp h11)
  refine ⟨L, ?_, ?_⟩
  · filter_upwards [hev, hinvL, hLsm] with X hX hXi hXs
    exact ⟨hXs, hXi, fun w => hkey X hX.1 hX.2.1 hX.2.2.1 hX.2.2.2 w⟩
  filter_upwards [hdom, ball_mem_nhds (0 : F₁ × F₂) (show 0 < min ε (ε' / 2) from
    lt_min hε (half_pos hε'))] with p hpd hpb
  rw [mem_ball_zero_iff] at hpb
  have hp1 : ‖p.1‖ < min ε (ε' / 2) := lt_of_le_of_lt (norm_fst_le p) hpb
  have hp2 : ‖p.2‖ < min ε (ε' / 2) := lt_of_le_of_lt (norm_snd_le p) hpb
  have hX := hball p.1 (by
    rw [mem_ball_zero_iff]
    exact hp1.trans_le (min_le_left _ _))
  obtain ⟨⟨hXW, hXd, hXs, hXU⟩, hXi⟩ := hX
  have hLw : L p.1 (w p) = p.2 := hXi.self_apply_inverse _
  have hx : i (κ (Z p.1)) = h (p.1, 0) := by rw [hXs.self_of_nhds, hSZ]
  have hseg : ∀ t ∈ Ioo (-2 : ℝ) 2, (p.1, t • L p.1 (w p)) ∈ ball (0 : F₁ × F₂) ε' := by
    intro t ht
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    refine ⟨hp1.trans_le ((min_le_right _ _).trans (half_le_self hε'.le)), ?_⟩
    rw [hLw, norm_smul, Real.norm_eq_abs]
    have h1 : |t| ≤ 2 := (abs_lt.mpr ht).le
    have h2 : ‖p.2‖ < ε' / 2 := hp2.trans_le (min_le_right _ _)
    calc |t| * ‖p.2‖ ≤ 2 * ‖p.2‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ < 2 * (ε' / 2) := mul_lt_mul_of_pos_left h2 two_pos
      _ = ε' := by ring
  have hfl := A.expA_flat (β := prodForm β₁ β₂) hβ hhk Θ.isForm hU hUW hflat
    (hdim.symm) (a := (p.1, 0)) (v := (0, L p.1 (w p))) (fun t ht => by
      have h1 : (p.1, (0 : F₂)) + t • ((0 : F₁), L p.1 (w p)) = (p.1, t • L p.1 (w p)) := by
        rw [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add]
      rw [h1]
      exact hballU (hseg t ht))
  refine ⟨hpd, ?_⟩
  change Θ.tube (Z p.1, w p) = h p
  rw [Θ.tube_eq _ _ hpd, hkey p.1 hXW hXd hXs hXU, hx, hfl, Prod.mk_add_mk, add_zero, zero_add,
    hLw]

theorem eventually_flip_flat {β₁ : F₁ →L[ℝ] F₁ →L[ℝ] ℝ} {β₂ : F₂ →L[ℝ] F₂ →L[ℝ] ℝ}
    (h₁ : IsInnerForm β₁) (h₂ : IsInnerForm β₂) {h : F₁ × F₂ → V} {k : V → F₁ × F₂}
    {W : Set (F₁ × F₂)} (hhk : IsChartEmbedding (EV := EV) h k W)
    (hdim : finrank ℝ (F₁ × F₂) = finrank ℝ EV) (hs : finrank ℝ F₂ = s + 1) (h0 : (0 : F₁ × F₂) ∈ W)
    {U : Set V} (hU : IsOpen U) (hUW : U ⊆ h '' W) (h0U : h 0 ∈ U)
    (hflat : ∀ x ∈ U, ∀ a ∈ A.tangent x, ∀ b ∈ A.tangent x,
      B x a b = A.pullForm (prodForm β₁ β₂) k x a b)
    (S : SheetModel r ≃L[ℝ] F₁) {z₀ : SheetModel r} (hz₀ : (z₀, (0 : _)) ∈ Θ.domain)
    (hsheet : ∀ᶠ z in 𝓝 z₀, i (κ z) = h (S (z - z₀), 0)) :
    ∀ᶠ p in 𝓝 (0 : F₁ × F₂), h p ∈ Θ.source ∧ Θ.flip (h p) = h (p.1, -p.2) := by
  obtain ⟨L, -, htube⟩ := Θ.exists_tube_flat h₁ h₂ hhk hdim hs h0 hU hUW h0U hflat S hz₀ hsheet
  have hneg : Tendsto (fun p : F₁ × F₂ => (p.1, -p.2)) (𝓝 0) (𝓝 0) := by
    have h : Continuous fun p : F₁ × F₂ => (p.1, -p.2) := continuous_fst.prodMk continuous_snd.neg
    exact h.tendsto' 0 0 (by simp)
  filter_upwards [htube, hneg.eventually htube] with p hp hpn
  have h1 : (L p.1).inverse (-p.2) = -((L p.1).inverse p.2) := map_neg _ _
  refine ⟨⟨_, hp.1, hp.2⟩, ?_⟩
  have h2 := hpn.2
  rw [h1] at h2
  rw [← hp.2, Θ.flip_tube hp.1, h2]

end SheetTube

end Ambient

end Novikov.SmoothCobordism.Whitney
