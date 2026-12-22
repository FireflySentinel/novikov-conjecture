module

public import Novikov.SmoothCobordism.Morse
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism

universe u

namespace RelativeCobordism.MorseFunction

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}
  {f : c.MorseFunction}

namespace GradientLikeField

variable (ξ : f.GradientLikeField)

theorem field_eq_zero_of_mem_criticalPoints {p : c.total} (hp : p ∈ f.criticalPoints) :
    ξ.toFun p = 0 := by
  obtain ⟨C⟩ := ξ.criticalChart p hp
  have h := C.field ⟨0, C.zero_mem⟩
  have h0 : ((-(0 : EuclideanSpace ℝ (Fin C.index) ×
      EuclideanSpace ℝ (Fin (k + 2 - C.index))).1, (0 : EuclideanSpace ℝ (Fin C.index) ×
      EuclideanSpace ℝ (Fin (k + 2 - C.index))).2)) = 0 := by simp
  rw [h0] at h
  rw [← C.apply_zero, ← h]
  exact map_zero _

include ξ in
theorem isClosed_criticalPoints : IsClosed f.criticalPoints := by
  have hcont : Continuous fun x : c.total =>
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)
        (tangentMap (cobordismModel (k + 1)) 𝓘(ℝ) f
          (⟨x, ξ.toFun x⟩ : TangentBundle (cobordismModel (k + 1)) c.total))).2 :=
    continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).continuous.comp
      ((ContMDiff.continuous_tangentMap (f.contMDiff : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ f.toFun) (by simp)).comp ξ.contMDiff.continuous))
  have h : f.criticalPoints =
      (fun x : c.total =>
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)
          (tangentMap (cobordismModel (k + 1)) 𝓘(ℝ) f
            (⟨x, ξ.toFun x⟩ : TangentBundle (cobordismModel (k + 1)) c.total))).2) ⁻¹' {0} := by
    ext p
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · have h0 : mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) f p = 0 := hp
      change mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) f p (ξ.toFun p) = (0 : ℝ)
      rw [h0]
      rfl
    · by_contra hcrit
      have hpos := ξ.pos p hcrit
      change mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) f p (ξ.toFun p) = (0 : ℝ) at hp
      rw [hp] at hpos
      exact lt_irrefl _ hpos
  rw [h]
  exact isClosed_singleton.preimage hcont

include ξ in
theorem isDiscrete_criticalPoints : IsDiscrete f.criticalPoints := by
  refine isDiscrete_iff_forall_mem_exists_isOpen.mpr fun p hp => ?_
  obtain ⟨C⟩ := ξ.criticalChart p hp
  have hopen := C.isSmoothOpenEmbedding.isOpenEmbedding
  refine ⟨range C.toFun, hopen.isOpen_range, Set.ext fun y => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨z, rfl⟩, hy⟩
    have h0 := ξ.field_eq_zero_of_mem_criticalPoints hy
    rw [← C.field z] at h0
    have hinj : Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin C.index) ×
        EuclideanSpace ℝ (Fin (k + 2 - C.index))) (cobordismModel (k + 1)) C.toFun z) :=
      ((C.isSmoothOpenEmbedding.isLocalDiffeomorph z).mfderivToContinuousLinearEquiv
        (by simp)).injective
    have hz := (injective_iff_map_eq_zero _).mp hinj _ h0
    have h₁ : -(z : EuclideanSpace ℝ (Fin C.index) ×
        EuclideanSpace ℝ (Fin (k + 2 - C.index))).1 = 0 := congrArg Prod.fst hz
    have h₂ : (z : EuclideanSpace ℝ (Fin C.index) ×
        EuclideanSpace ℝ (Fin (k + 2 - C.index))).2 = 0 := congrArg Prod.snd hz
    have : z = ⟨0, C.zero_mem⟩ := Subtype.ext (Prod.ext (neg_eq_zero.mp h₁) h₂)
    rw [this, C.apply_zero]
    rfl
  · rintro rfl
    exact ⟨⟨_, C.apply_zero⟩, hp⟩

include ξ in
theorem finite_criticalPoints : f.criticalPoints.Finite :=
  ξ.isClosed_criticalPoints.isCompact.finite ξ.isDiscrete_criticalPoints

theorem hasMFDerivAt_opens_val {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Opens E) (y : U) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → E) y (ContinuousLinearMap.id ℝ E) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have h : writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) y (Subtype.val : U → E)
      =ᶠ[𝓝[range 𝓘(ℝ, E)] (extChartAt 𝓘(ℝ, E) y y)] id := by
    have hmem : (U : Set E) ∈ 𝓝[range 𝓘(ℝ, E)] (extChartAt 𝓘(ℝ, E) y y) := by
      refine mem_nhdsWithin_of_mem_nhds (U.isOpen.mem_nhds ?_)
      exact y.2
    filter_upwards [hmem] with z hz
    have hz' : ((chartAt E y).symm z : E) = z :=
      (U.openPartialHomeomorphSubtypeCoe ⟨y⟩).right_inv (by simpa using hz)
    simpa [writtenInExtChartAt] using hz'
  exact (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq h (h.self_of_nhdsWithin (mem_range_self _))

def chartField {a b : ℕ} :
    (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) →L[ℝ]
      (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :=
  (-(ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)

theorem CriticalChart.index_le_index {p : c.total} (C C' : f.CriticalChart ξ.toFun p) :
    C.index ≤ C'.index := by
  have h' := C'.isSmoothOpenEmbedding.isLocalDiffeomorph ⟨0, C'.zero_mem⟩
  set g := h'.localInverse with hg
  set z₀ : C.domain := ⟨0, C.zero_mem⟩ with hz₀
  have hCC : C.toFun z₀ = C'.toFun ⟨0, C'.zero_mem⟩ := by rw [hz₀, C.apply_zero, C'.apply_zero]
  have hgs : C'.toFun ⟨0, C'.zero_mem⟩ ∈ g.source := h'.localInverse_mem_source
  let Φ : C.domain → C'.domain := fun w => g (C.toFun w)
  have hCcont : Continuous C.toFun := C.isSmoothOpenEmbedding.isOpenEmbedding.continuous
  have hΦsmooth : ∀ᶠ w in 𝓝 z₀, ContMDiffAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (k + 2 - C.index)))) 𝓘(ℝ, (EuclideanSpace ℝ (Fin C'.index) × EuclideanSpace ℝ (Fin (k + 2 - C'.index)))) ∞ Φ w ∧
      (fun w => C'.toFun (Φ w)) =ᶠ[𝓝 w] C.toFun := by
    have h₁ : ∀ᶠ w in 𝓝 z₀, C.toFun w ∈ g.source :=
      hCcont.continuousAt.preimage_mem_nhds
        (h'.localInverse_open_source.mem_nhds (hCC ▸ hgs))
    have h₂ : ∀ᶠ y in 𝓝 (C.toFun z₀), C'.toFun (g y) = y := by
      rw [hCC]
      exact h'.localInverse_eventuallyEq_right
    have h₃ : ∀ᶠ w in 𝓝 z₀, C'.toFun (Φ w) = C.toFun w :=
      hCcont.continuousAt.eventually h₂
    filter_upwards [h₁.eventually_nhds, h₃.eventually_nhds] with w hw hw'
    refine ⟨?_, hw'⟩
    refine (h'.contMDiffOn_localInverse.contMDiffAt
      (h'.localInverse_open_source.mem_nhds hw.self_of_nhds)).comp w ?_
    exact C.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff w
  let φ : EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (k + 2 - C.index)) →
      EuclideanSpace ℝ (Fin C'.index) × EuclideanSpace ℝ (Fin (k + 2 - C'.index)) :=
    fun z => by
      classical
      exact if h : z ∈ C.domain then (Φ ⟨z, h⟩).1 else 0
  have hφΦ : φ ∘ Subtype.val = Subtype.val ∘ Φ := by
    funext w
    simp [φ, w.2]
  have hφsmooth : ∀ w : C.domain, ContMDiffAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (k + 2 - C.index)))) 𝓘(ℝ, (EuclideanSpace ℝ (Fin C'.index) × EuclideanSpace ℝ (Fin (k + 2 - C'.index)))) ∞ Φ w → ContDiffAt ℝ ∞ φ w.1 := by
    intro w hw
    rw [← contMDiffAt_iff_contDiffAt, ← contMDiffAt_subtype_iff]
    change ContMDiffAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (k + 2 - C.index)))) 𝓘(ℝ, (EuclideanSpace ℝ (Fin C'.index) × EuclideanSpace ℝ (Fin (k + 2 - C'.index)))) ∞ (φ ∘ Subtype.val) w
    rw [hφΦ]
    exact (contMDiff_subtype_val (Φ w)).comp w hw
  have hderiv : ∀ w : C.domain, ContMDiffAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (k + 2 - C.index)))) 𝓘(ℝ, (EuclideanSpace ℝ (Fin C'.index) × EuclideanSpace ℝ (Fin (k + 2 - C'.index)))) ∞ Φ w →
      ∀ v, mfderiv 𝓘(ℝ, (EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (k + 2 - C.index)))) 𝓘(ℝ, (EuclideanSpace ℝ (Fin C'.index) × EuclideanSpace ℝ (Fin (k + 2 - C'.index)))) Φ w v = fderiv ℝ φ w.1 v := by
    intro w hw v
    have h₁ : HasMFDerivAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (k + 2 - C.index)))) 𝓘(ℝ, (EuclideanSpace ℝ (Fin C'.index) × EuclideanSpace ℝ (Fin (k + 2 - C'.index)))) (Subtype.val ∘ Φ) w
        ((ContinuousLinearMap.id ℝ _).comp (mfderiv 𝓘(ℝ, (EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (k + 2 - C.index)))) 𝓘(ℝ, (EuclideanSpace ℝ (Fin C'.index) × EuclideanSpace ℝ (Fin (k + 2 - C'.index)))) Φ w)) :=
      (hasMFDerivAt_opens_val C'.domain (Φ w)).comp w
        (hw.mdifferentiableAt (by simp)).hasMFDerivAt
    have h₂ : HasMFDerivAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (k + 2 - C.index)))) 𝓘(ℝ, (EuclideanSpace ℝ (Fin C'.index) × EuclideanSpace ℝ (Fin (k + 2 - C'.index)))) (φ ∘ Subtype.val) w
        ((fderiv ℝ φ w.1).comp (ContinuousLinearMap.id ℝ _)) :=
      ((hφsmooth w hw).differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt.comp w
        (hasMFDerivAt_opens_val C.domain w)
    rw [hφΦ] at h₂
    exact DFunLike.congr_fun (hasMFDerivAt_unique h₁ h₂) v
  have hchain : ∀ w : C.domain, ContMDiffAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (k + 2 - C.index)))) 𝓘(ℝ, (EuclideanSpace ℝ (Fin C'.index) × EuclideanSpace ℝ (Fin (k + 2 - C'.index)))) ∞ Φ w →
      (fun w => C'.toFun (Φ w)) =ᶠ[𝓝 w] C.toFun → ∀ v,
      mfderiv 𝓘(ℝ, (EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (k + 2 - C.index)))) (cobordismModel (k + 1)) C.toFun w v =
        mfderiv 𝓘(ℝ, (EuclideanSpace ℝ (Fin C'.index) × EuclideanSpace ℝ (Fin (k + 2 - C'.index)))) (cobordismModel (k + 1)) C'.toFun (Φ w)
          (mfderiv 𝓘(ℝ, (EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (k + 2 - C.index)))) 𝓘(ℝ, (EuclideanSpace ℝ (Fin C'.index) × EuclideanSpace ℝ (Fin (k + 2 - C'.index)))) Φ w v) := by
    intro w hw he v
    have h₁ := ((C'.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff (Φ w)).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp w (hw.mdifferentiableAt (by simp)).hasMFDerivAt
    have h₂ := h₁.congr_of_eventuallyEq he.symm
    rw [h₂.mfderiv]
    rfl
  have hfield : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin C.index) ×
      EuclideanSpace ℝ (Fin (k + 2 - C.index))),
      fderiv ℝ φ z (chartField z) = chartField (φ z) := by
    have hev : ∀ᶠ w in 𝓝 z₀, fderiv ℝ φ w.1 (chartField w.1) = chartField (φ w.1) := by
      filter_upwards [hΦsmooth] with w ⟨hw, he⟩
      have hinj : Injective (mfderiv 𝓘(ℝ, (EuclideanSpace ℝ (Fin C'.index) × EuclideanSpace ℝ (Fin (k + 2 - C'.index)))) (cobordismModel (k + 1)) C'.toFun (Φ w)) :=
        ((C'.isSmoothOpenEmbedding.isLocalDiffeomorph (Φ w)).mfderivToContinuousLinearEquiv
          (by simp)).injective
      have hφw : φ w.1 = (Φ w).1 := congrFun hφΦ w
      refine (hderiv w hw _).symm.trans ?_
      rw [hφw]
      refine hinj ?_
      refine (hchain w hw he _).symm.trans ((C.field w).trans ?_)
      exact (congrArg (fun y => (ξ.toFun y : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)))
        he.self_of_nhds.symm).trans (C'.field (Φ w)).symm
    have hmap : map (Subtype.val : C.domain → _) (𝓝 z₀) = 𝓝 0 :=
      C.domain.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq z₀
    rw [← hmap, eventually_map]
    exact hev
  have h0 : ContMDiffAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (k + 2 - C.index)))) 𝓘(ℝ, (EuclideanSpace ℝ (Fin C'.index) × EuclideanSpace ℝ (Fin (k + 2 - C'.index)))) ∞ Φ z₀ := hΦsmooth.self_of_nhds.1
  have hφ0 : φ 0 = 0 := by
    refine (congrFun hφΦ z₀).trans ?_
    change (g (C.toFun z₀)).1 = 0
    rw [hCC, h'.localInverse_left_inv h'.localInverse_mem_target]
  have hd2 : DifferentiableAt ℝ (fderiv ℝ φ) 0 :=
    ((hφsmooth z₀ h0).fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).differentiableAt
      one_ne_zero
  have hL : (fderiv ℝ φ 0).comp chartField = chartField.comp (fderiv ℝ φ 0) := by
    have h₁ := hd2.hasFDerivAt.clm_apply (chartField (a := C.index)
      (b := k + 2 - C.index)).hasFDerivAt (x := 0)
    rw [map_zero, map_zero, add_zero] at h₁
    have h₂ := (chartField (a := C'.index) (b := k + 2 - C'.index)).hasFDerivAt.comp (0 :
      EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (k + 2 - C.index)))
      ((hφsmooth z₀ h0).differentiableAt (by simp)).hasFDerivAt
    exact h₁.unique (h₂.congr_of_eventuallyEq hfield)
  have hinj : Injective (fderiv ℝ φ 0) := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    have hCinj : Injective (mfderiv 𝓘(ℝ, (EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (k + 2 - C.index)))) (cobordismModel (k + 1)) C.toFun z₀) :=
      ((C.isSmoothOpenEmbedding.isLocalDiffeomorph z₀).mfderivToContinuousLinearEquiv
        (by simp)).injective
    refine hCinj (((hchain z₀ h0 hΦsmooth.self_of_nhds.2 v).trans ?_).trans (map_zero _).symm)
    refine (congrArg _ (hderiv z₀ h0 v)).trans ?_
    have hv' : fderiv ℝ φ z₀.1 v = 0 := hv
    exact (congrArg _ hv').trans (map_zero _)
  have hmaps : ∀ v : EuclideanSpace ℝ (Fin C.index),
      (fderiv ℝ φ 0 (v, 0)).2 = 0 := by
    intro v
    have h := DFunLike.congr_fun hL (v, 0)
    have hv : chartField ((v, 0) : EuclideanSpace ℝ (Fin C.index) ×
        EuclideanSpace ℝ (Fin (k + 2 - C.index))) = -(v, 0) := by
      ext <;> simp [chartField]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hv, map_neg] at h
    have h₂ := congrArg Prod.snd h
    simp only [chartField, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd',
      Prod.snd_neg] at h₂
    have h₃ : (2 : ℝ) • (fderiv ℝ φ 0 (v, 0)).2 = 0 := by
      rw [two_smul]
      nth_rw 1 [← h₂]
      exact neg_add_cancel _
    exact (smul_eq_zero.mp h₃).resolve_left two_ne_zero
  let M : EuclideanSpace ℝ (Fin C.index) →ₗ[ℝ] EuclideanSpace ℝ (Fin C'.index) :=
    (LinearMap.fst ℝ _ _).comp ((fderiv ℝ φ 0).toLinearMap.comp (LinearMap.inl ℝ _ _))
  have hM : Injective M := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    have : fderiv ℝ φ 0 (v, 0) = 0 := Prod.ext hv (hmaps v)
    exact congrArg Prod.fst (hinj (this.trans (map_zero _).symm))
  simpa using LinearMap.finrank_le_finrank_of_injective hM

theorem CriticalChart.index_eq_index {p : c.total} (C : f.CriticalChart ξ.toFun p)
    (hp : p ∈ f.criticalPoints) : C.index = ξ.index p hp :=
  le_antisymm (CriticalChart.index_le_index ξ C _) (CriticalChart.index_le_index ξ _ C)

end GradientLikeField

end RelativeCobordism.MorseFunction

end Novikov.SmoothCobordism
