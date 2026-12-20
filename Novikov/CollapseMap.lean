module

public import Novikov.SmoothTubular
public import Novikov.ThomSpace
public import Novikov.RegularZeroSet
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Geometry.Manifold.Diffeomorph

@[expose] public section

noncomputable section

open Set Function Module Filter Metric OAI.Topology.SingularHomology OAI.Topology.HomotopyGroup
open scoped ContDiff Topology InnerProductSpace Manifold

namespace Novikov

section TangentProjection

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def orthogonalRange (D : V →L[ℝ] V) : V →L[ℝ] V :=
  D * Ring.inverse (D + ContinuousLinearMap.adjoint D - 1)

theorem isUnit_add_adjoint_sub_one {D : V →L[ℝ] V} (hD : D * D = D) :
    IsUnit (D + ContinuousLinearMap.adjoint D - 1) := by
  let A := ContinuousLinearMap.adjoint D
  have hDD (v : V) : D (D v) = D v := DFunLike.congr_fun hD v
  have hinj : Injective (D + A - 1).toLinearMap := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    have h₀ : D v + A v - v = 0 := hv
    have h₁ : D (A v) = 0 := by
      have h := congrArg D h₀
      rw [map_sub, map_add, hDD, map_zero] at h
      rwa [add_sub_cancel_left] at h
    have h₂ : A v = 0 := by
      have h : ⟪A v, A v⟫_ℝ = 0 := by
        rw [ContinuousLinearMap.adjoint_inner_left, h₁, inner_zero_right]
      exact inner_self_eq_zero.mp h
    have h₃ : D v = v := by
      rwa [h₂, add_zero, sub_eq_zero] at h₀
    have h₄ : ⟪v, v⟫_ℝ = 0 := by
      have h : ⟪v, D v⟫_ℝ = 0 := by
        rw [← ContinuousLinearMap.adjoint_inner_left]
        change ⟪A v, v⟫_ℝ = 0
        rw [h₂, inner_zero_left]
      rwa [h₃] at h
    exact inner_self_eq_zero.mp h₄
  let e := (LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv
  exact ⟨ContinuousLinearEquiv.toUnit e, ContinuousLinearMap.ext fun _ => rfl⟩

theorem orthogonalRange_eq {D : V →L[ℝ] V} (hD : D * D = D) :
    orthogonalRange D = (LinearMap.range D.toLinearMap).starProjection := by
  let K := LinearMap.range D.toLinearMap
  let P := K.starProjection
  have hPD : P * D = D := by
    ext v
    exact Submodule.starProjection_eq_self_iff.mpr ⟨v, rfl⟩
  have hDP : D * P = P := by
    ext v
    obtain ⟨u, hu⟩ := K.starProjection_apply_mem v
    change D (P v) = P v
    rw [show P v = D u from hu.symm]
    exact DFunLike.congr_fun hD u
  have hPA : P * ContinuousLinearMap.adjoint D = P := by
    have hs : ContinuousLinearMap.adjoint P = P :=
      (ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_starProjection K))
    have h := congrArg ContinuousLinearMap.adjoint hDP
    change ContinuousLinearMap.adjoint (D.comp P) = ContinuousLinearMap.adjoint P at h
    rw [ContinuousLinearMap.adjoint_comp, hs] at h
    exact h
  have h : P * (D + ContinuousLinearMap.adjoint D - 1) = D := by
    rw [mul_sub, mul_add, hPD, hPA, mul_one, add_sub_cancel_right]
  calc orthogonalRange D
      = P * (D + ContinuousLinearMap.adjoint D - 1) *
          Ring.inverse (D + ContinuousLinearMap.adjoint D - 1) := by rw [h]; rfl
    _ = P := by
      rw [mul_assoc, Ring.mul_inverse_cancel _ (isUnit_add_adjoint_sub_one hD), mul_one]

theorem contDiffAt_orthogonalRange {D : V →L[ℝ] V} (hD : D * D = D) :
    ContDiffAt ℝ ∞ orthogonalRange D := by
  have hA : ContDiff ℝ ∞ fun D : V →L[ℝ] V => ContinuousLinearMap.adjoint D :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := V) (F := V)).toLinearEquiv.toLinearMap
      |> fun L : (V →L[ℝ] V) →ₗ[ℝ] (V →L[ℝ] V) => L.toContinuousLinearMap).contDiff
  have hS : ContDiff ℝ ∞ fun D : V →L[ℝ] V => D + ContinuousLinearMap.adjoint D - 1 :=
    (contDiff_id.add hA).sub contDiff_const
  obtain ⟨u, hu⟩ := isUnit_add_adjoint_sub_one hD
  have hi : ContDiffAt ℝ ∞ (Ring.inverse : (V →L[ℝ] V) → V →L[ℝ] V)
      (D + ContinuousLinearMap.adjoint D - 1) := by
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  have h : ContDiffAt ℝ ∞ (fun D : V →L[ℝ] V =>
      Ring.inverse (D + ContinuousLinearMap.adjoint D - 1)) D :=
    ContDiffAt.comp D (g := Ring.inverse) (f := fun D : V →L[ℝ] V =>
      D + ContinuousLinearMap.adjoint D - 1) hi hS.contDiffAt
  exact contDiffAt_id.mul h

end TangentProjection

namespace TubularEmbedding

variable {M : Type} [TopologicalSpace M] {n N k : ℕ} [ChartedSpace (Fin n → ℝ) M]
  (T : TubularEmbedding M n N)

local notation "E" => (Fin N → ℝ)
local notation "V" => EuclideanSpace ℝ (Fin N)

def toVector : (Fin N → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (EuclideanSpace.equiv (Fin N) ℝ).symm

def derivative (y : E) : V →L[ℝ] V :=
  (toVector : E ≃L[ℝ] V).toContinuousLinearMap.comp
    ((fderiv ℝ T.retraction y).comp (toVector : E ≃L[ℝ] V).symm.toContinuousLinearMap)

def normalProjection (y : E) : V →L[ℝ] V := 1 - orthogonalRange (T.derivative (T.retraction y))

def section' (y : E) : V := T.normalProjection y (toVector (y - T.retraction y))

theorem retraction_mem_neighbourhood (y : E) : T.retraction y ∈ T.neighbourhood := by
  obtain ⟨x, hx⟩ := T.retraction_mem y
  exact hx ▸ T.embed_mem_neighbourhood x

theorem retraction_retraction (y : E) : T.retraction (T.retraction y) = T.retraction y := by
  obtain ⟨x, hx⟩ := T.retraction_mem y
  rw [← hx, T.retraction_embed]

theorem hasFDerivAt_retraction {y : E} (hy : y ∈ T.neighbourhood) :
    HasFDerivAt T.retraction (fderiv ℝ T.retraction y) y :=
  ((T.contDiffOn_retraction.contDiffAt (T.isOpen_neighbourhood.mem_nhds hy)).differentiableAt
    (by simp)).hasFDerivAt

theorem fderiv_retraction_idem (x : M) (v : E) :
    fderiv ℝ T.retraction (T.embed x) (fderiv ℝ T.retraction (T.embed x) v) =
      fderiv ℝ T.retraction (T.embed x) v := by
  have h := T.hasFDerivAt_retraction (T.embed_mem_neighbourhood x)
  have h' : HasFDerivAt T.retraction (fderiv ℝ T.retraction (T.embed x))
      (T.retraction (T.embed x)) := by rwa [T.retraction_embed]
  have h₂ : HasFDerivAt (T.retraction ∘ T.retraction)
      ((fderiv ℝ T.retraction (T.embed x)).comp (fderiv ℝ T.retraction (T.embed x)))
      (T.embed x) := h'.comp _ h
  have he : T.retraction ∘ T.retraction = T.retraction := funext T.retraction_retraction
  rw [he] at h₂
  exact DFunLike.congr_fun (h₂.unique h) v

theorem derivative_idem (x : M) :
    T.derivative (T.embed x) * T.derivative (T.embed x) = T.derivative (T.embed x) := by
  ext1 v
  change toVector (fderiv ℝ T.retraction (T.embed x) (toVector.symm (toVector
    (fderiv ℝ T.retraction (T.embed x) (toVector.symm v))))) = _
  rw [toVector.symm_apply_apply, T.fderiv_retraction_idem]
  rfl

theorem finrank_range_derivative (x : M) :
    finrank ℝ (LinearMap.range (T.derivative (T.embed x)).toLinearMap) = n := by
  have h : LinearMap.range (T.derivative (T.embed x)).toLinearMap =
      (LinearMap.range (fderiv ℝ T.retraction (T.embed x)).toLinearMap).map
        (toVector : E ≃L[ℝ] V).toLinearEquiv.toLinearMap := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      exact ⟨_, ⟨toVector.symm v, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨toVector u, by
        change toVector (fderiv ℝ T.retraction (T.embed x) (toVector.symm (toVector u))) = _
        rw [toVector.symm_apply_apply]
        rfl⟩
  rw [h, LinearEquiv.finrank_map_eq]
  exact T.finrank_tangent x

theorem normalProjection_eq (y : E) (x : M) (hx : T.embed x = T.retraction y) :
    T.normalProjection y =
      (LinearMap.range (T.derivative (T.embed x)).toLinearMap)ᗮ.starProjection := by
  rw [normalProjection, ← hx, orthogonalRange_eq (T.derivative_idem x),
    Submodule.starProjection_orthogonal']

theorem normalProjection_data (y : E) :
    T.normalProjection y * T.normalProjection y = T.normalProjection y ∧
      ‖T.normalProjection y‖ ≤ 1 ∧
      finrank ℝ (LinearMap.range (T.normalProjection y).toLinearMap) = N - n := by
  obtain ⟨x, hx⟩ := T.retraction_mem y
  rw [T.normalProjection_eq y x hx]
  let K := (LinearMap.range (T.derivative (T.embed x)).toLinearMap)ᗮ
  refine ⟨?_, K.starProjection_norm_le, ?_⟩
  · exact K.isIdempotentElem_starProjection
  · change finrank ℝ (LinearMap.range K.starProjection.toLinearMap) = N - n
    rw [show LinearMap.range K.starProjection.toLinearMap = K from K.range_starProjection]
    have h := (LinearMap.range (T.derivative (T.embed x)).toLinearMap).finrank_add_finrank_orthogonal
    rw [T.finrank_range_derivative, finrank_euclideanSpace_fin] at h
    change n + finrank ℝ K = N at h
    change finrank ℝ K = N - n
    omega

theorem contDiffOn_normalProjection : ContDiffOn ℝ ∞ T.normalProjection T.neighbourhood := by
  intro y hy
  obtain ⟨x, hx⟩ := T.retraction_mem y
  have hr : ContDiffAt ℝ ∞ T.retraction y :=
    T.contDiffOn_retraction.contDiffAt (T.isOpen_neighbourhood.mem_nhds hy)
  have hf : ContDiffAt ℝ ∞ (fderiv ℝ T.retraction) (T.retraction y) :=
    (T.contDiffOn_retraction.contDiffAt
      (T.isOpen_neighbourhood.mem_nhds (T.retraction_mem_neighbourhood y))).fderiv_right
        (m := ∞) le_rfl
  have hd : ContDiffAt ℝ ∞ T.derivative (T.retraction y) :=
    contDiffAt_const.clm_comp (hf.clm_comp contDiffAt_const)
  have ho : ContDiffAt ℝ ∞ orthogonalRange (T.derivative (T.retraction y)) := by
    rw [← hx]
    exact contDiffAt_orthogonalRange (T.derivative_idem x)
  exact (contDiffAt_const.sub (ho.comp y (hd.comp y hr))).contDiffWithinAt

theorem contDiffOn_section : ContDiffOn ℝ ∞ T.section' T.neighbourhood :=
  T.contDiffOn_normalProjection.clm_apply
    ((toVector : E ≃L[ℝ] V).contDiff.comp_contDiffOn
      (contDiffOn_id.sub T.contDiffOn_retraction))

theorem section_embed (x : M) : T.section' (T.embed x) = 0 := by
  rw [section', T.retraction_embed, sub_self, map_zero, map_zero]

theorem normalProjection_derivative (x : M) (v : V) :
    T.normalProjection (T.embed x) (T.derivative (T.embed x) v) = 0 := by
  rw [T.normalProjection_eq (T.embed x) x (T.retraction_embed x).symm]
  refine (Submodule.starProjection_apply_eq_zero_iff _).mpr ?_
  rw [Submodule.orthogonal_orthogonal]
  exact ⟨v, rfl⟩

theorem fderiv_section (x : M) (h : E) :
    fderiv ℝ T.section' (T.embed x) h = T.normalProjection (T.embed x) (toVector h) := by
  have hU := T.embed_mem_neighbourhood x
  have hP : DifferentiableAt ℝ T.normalProjection (T.embed x) :=
    (T.contDiffOn_normalProjection.contDiffAt
      (T.isOpen_neighbourhood.mem_nhds hU)).differentiableAt (by simp)
  have hu : HasFDerivAt (fun y => toVector (y - T.retraction y))
      ((toVector : E ≃L[ℝ] V).toContinuousLinearMap.comp
        (ContinuousLinearMap.id ℝ E - fderiv ℝ T.retraction (T.embed x))) (T.embed x) :=
    (toVector : E ≃L[ℝ] V).toContinuousLinearMap.hasFDerivAt.comp (T.embed x)
      ((hasFDerivAt_id _).sub (T.hasFDerivAt_retraction hU))
  have hs : HasFDerivAt T.section' _ (T.embed x) := hP.hasFDerivAt.clm_apply hu
  have h0 : toVector (T.embed x - T.retraction (T.embed x)) = 0 := by
    rw [T.retraction_embed, sub_self, map_zero]
  rw [hs.fderiv]
  change T.normalProjection (T.embed x)
      (toVector (h - fderiv ℝ T.retraction (T.embed x) h)) +
    fderiv ℝ T.normalProjection (T.embed x) h
      (toVector (T.embed x - T.retraction (T.embed x))) = _
  have h₁ := T.normalProjection_derivative x (toVector h)
  change T.normalProjection (T.embed x) (toVector (fderiv ℝ T.retraction (T.embed x)
    (toVector.symm (toVector h)))) = 0 at h₁
  rw [toVector.symm_apply_apply] at h₁
  rw [h0, map_zero, add_zero, map_sub, map_sub, h₁, sub_zero]

theorem exists_radius [CompactSpace M] :
    ∃ δ > 0, ∀ y ∈ T.neighbourhood, infDist y (range T.embed) < δ → T.section' y = 0 →
      y ∈ range T.embed := by
  let Z := range T.embed
  have hZ : IsCompact Z := isCompact_range T.isEmbedding.continuous
  have hZU : Z ⊆ T.neighbourhood := by
    rintro _ ⟨x, rfl⟩
    exact T.embed_mem_neighbourhood x
  obtain ⟨δ₀, hδ₀, hK⟩ := hZ.exists_cthickening_subset_open T.isOpen_neighbourhood hZU
  have hKc : IsCompact (cthickening δ₀ Z) := hZ.cthickening
  have hD : ContinuousOn (fderiv ℝ T.retraction) (cthickening δ₀ Z) :=
    (T.contDiffOn_retraction.continuousOn_fderiv_of_isOpen T.isOpen_neighbourhood
      (by exact_mod_cast le_top)).mono hK
  obtain ⟨δ₁, hδ₁, hu⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hKc.uniformContinuousOn_of_continuous hD) (1 / 2) (by norm_num)
  have hr : ContinuousOn (fun y => ‖y - T.retraction y‖) T.neighbourhood :=
    (continuousOn_id.sub T.contDiffOn_retraction.continuousOn).norm
  have hO : IsOpen (T.neighbourhood ∩ (fun y => ‖y - T.retraction y‖) ⁻¹' Iio (min δ₀ δ₁)) :=
    hr.isOpen_inter_preimage T.isOpen_neighbourhood isOpen_Iio
  have hZO : Z ⊆ T.neighbourhood ∩ (fun y => ‖y - T.retraction y‖) ⁻¹' Iio (min δ₀ δ₁) := by
    rintro _ ⟨x, rfl⟩
    refine ⟨T.embed_mem_neighbourhood x, ?_⟩
    change ‖T.embed x - T.retraction (T.embed x)‖ < min δ₀ δ₁
    rw [T.retraction_embed, sub_self, norm_zero]
    exact lt_min hδ₀ hδ₁
  obtain ⟨δ, hδ, hsub⟩ := hZ.exists_thickening_subset_open hO hZO
  refine ⟨δ, hδ, fun y hy hd hs => ?_⟩
  have hyO : y ∈ thickening δ Z := by
    have hne : Z.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      obtain ⟨z, hz⟩ := T.retraction_mem y
      exact (h ▸ (show T.retraction y ∈ Z from ⟨z, hz⟩) : T.retraction y ∈ (∅ : Set E))
    exact (mem_thickening_iff_infDist_lt hne).mpr hd
  have hsmall : ‖y - T.retraction y‖ < min δ₀ δ₁ := (hsub hyO).2
  obtain ⟨x, hx⟩ := T.retraction_mem y
  let t := y - T.retraction y
  have ht : fderiv ℝ T.retraction (T.embed x) t = t := by
    have h₁ : (LinearMap.range (T.derivative (T.embed x)).toLinearMap)ᗮ.starProjection
        (toVector t) = 0 := by
      rw [← T.normalProjection_eq y x hx]
      exact hs
    have h₂ := (Submodule.starProjection_apply_eq_zero_iff _).mp h₁
    rw [Submodule.orthogonal_orthogonal] at h₂
    obtain ⟨w, hw⟩ := h₂
    have h₃ := DFunLike.congr_fun (T.derivative_idem x) w
    change T.derivative (T.embed x) (T.derivative (T.embed x) w) =
      T.derivative (T.embed x) w at h₃
    rw [show T.derivative (T.embed x) w = toVector t from hw] at h₃
    have h₄ := congrArg (toVector : E ≃L[ℝ] V).symm h₃
    change toVector.symm (toVector (fderiv ℝ T.retraction (T.embed x)
      (toVector.symm (toVector t)))) = toVector.symm (toVector t) at h₄
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using h₄
  have hzZ : T.embed x ∈ Z := ⟨x, rfl⟩
  have hball : ball (T.embed x) (min δ₀ δ₁) ⊆ cthickening δ₀ Z := fun w hw =>
    mem_cthickening_of_dist_le w (T.embed x) δ₀ Z hzZ
      (le_of_lt (lt_of_lt_of_le (mem_ball.mp hw) (min_le_left _ _)))
  have hmv : ‖T.retraction y - T.retraction (T.embed x) -
      fderiv ℝ T.retraction (T.embed x) (y - T.embed x)‖ ≤ 1 / 2 * ‖y - T.embed x‖ := by
    refine (convex_ball (T.embed x) (min δ₀ δ₁)).norm_image_sub_le_of_norm_fderiv_le'
      (φ := fderiv ℝ T.retraction (T.embed x)) (fun w hw => ?_) (fun w hw => ?_)
      (mem_ball_self (lt_min hδ₀ hδ₁)) ?_
    · exact (T.hasFDerivAt_retraction (hK (hball hw))).differentiableAt
    · have h := hu w (hball hw) (T.embed x) (hball (mem_ball_self (lt_min hδ₀ hδ₁)))
        (le_of_lt (lt_of_lt_of_le (mem_ball.mp hw) (min_le_right _ _)))
      rwa [dist_eq_norm] at h
    · rw [mem_ball, dist_eq_norm, hx]
      exact hsmall
  have hyz : y - T.embed x = t := by rw [hx]
  have h₀ : T.retraction y - T.retraction (T.embed x) = 0 := by
    rw [T.retraction_embed, hx, sub_self]
  rw [h₀, hyz, ht, zero_sub, norm_neg] at hmv
  have h₅ : ‖t‖ = 0 := by
    have := norm_nonneg t
    linarith
  refine ⟨x, ?_⟩
  rw [hx]
  exact (sub_eq_zero.mp (norm_eq_zero.mp h₅)).symm

theorem exists_collapse [CompactSpace M] [Nonempty M] (hN : N = n + k) {Y : Type}
    [TopologicalSpace Y] [Nonempty Y] (γ : C(M, OrientedPlane N k))
    (hγ : ∀ x, (γ x).projection = T.normalProjection (T.embed x)) (f : C(M, Y)) :
    ∃ (h : C(Simplex N, ThomSpace N k Y))
      (S : RegularSection (Fin N → ℝ) (EuclideanSpace ℝ (Fin N)) n k)
      (ε : ℝ) (φ : M ≃ₘ⟮𝓘(ℝ, Fin n → ℝ), 𝓘(ℝ, Fin n → ℝ)⟯ S.ZeroSet),
      0 < ε ∧ (∀ s ∈ SimplexBoundary.boundary N, h s = ThomSpace.base) ∧
      S.domain ⊆ openCoordinates N ∩ T.neighbourhood ∧
      closure S.domain ⊆ openCoordinates N ∧
      (∀ y, S.projection y = T.normalProjection y) ∧ (∀ y, S.vector y = ε⁻¹ • T.section' y) ∧
      (∀ x, (φ x).1 = T.embed x) ∧
      (∀ (y : closedCoordinates N), y.1 ∈ S.domain →
        ThomSpace.height (h (coordinatePoint y)) < 1 ∧
        ThomSpace.projection (h (coordinatePoint y)) = T.normalProjection y.1 ∧
        ThomSpace.vector (h (coordinatePoint y)) = ε⁻¹ • T.section' y.1) ∧
      (∀ (y : closedCoordinates N), y.1 ∉ S.domain →
        h (coordinatePoint y) = ThomSpace.base) ∧
      (∀ (x : M) (y : closedCoordinates N), y.1 = T.embed x →
        ThomSpace.label (h (coordinatePoint y)) = f x) ∧
      ∀ (y : closedCoordinates N), y.1 ∈ S.domain → h (coordinatePoint y) =
        ThomSpace.point (γ (T.proj y.1)) (ε⁻¹ • T.section' y.1) (f (T.proj y.1)) := by
  classical
  let Z := range T.embed
  have hZ : IsCompact Z := isCompact_range T.isEmbedding.continuous
  have hZne : Z.Nonempty := range_nonempty _
  obtain ⟨δ, hδ, hzero⟩ := T.exists_radius
  have hZG : Z ⊆ T.neighbourhood ∩ openCoordinates N ∩ thickening δ Z := by
    intro z hz
    obtain ⟨x, rfl⟩ := hz
    exact ⟨⟨T.embed_mem_neighbourhood x, T.embed_mem x⟩, self_subset_thickening hδ _ ⟨x, rfl⟩⟩
  obtain ⟨d, hd, hdG⟩ := hZ.exists_cthickening_subset_open
    ((T.isOpen_neighbourhood.inter isOpen_openCoordinates).inter isOpen_thickening) hZG
  let K := cthickening d Z
  have hKc : IsCompact K := hZ.cthickening
  have hKU : K ⊆ T.neighbourhood := fun y hy => (hdG hy).1.1
  let shell := K \ thickening (d / 2) Z
  have hshell : IsCompact shell := hKc.diff isOpen_thickening
  have hsc : ContinuousOn T.section' K := T.contDiffOn_section.continuousOn.mono hKU
  have hmin : ∃ ε > 0, ∀ y ∈ shell, 2 * ε ≤ ‖T.section' y‖ := by
    rcases shell.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun y hy => by simp [he] at hy⟩
    · obtain ⟨y₀, hy₀, hm⟩ := hshell.exists_isMinOn hne (hsc.mono sdiff_subset).norm
      have hpos : 0 < ‖T.section' y₀‖ := by
        refine norm_pos_iff.mpr fun h0 => hy₀.2 ?_
        have hmem := hdG hy₀.1
        have hz := hzero y₀ hmem.1.1 ((mem_thickening_iff_infDist_lt hZne).mp hmem.2) h0
        exact self_subset_thickening (half_pos hd) _ hz
      refine ⟨‖T.section' y₀‖ / 2, half_pos hpos, fun y hy => ?_⟩
      rw [mul_div_cancel₀ _ (two_ne_zero)]
      exact hm hy
  obtain ⟨ε, hε, hεs⟩ := hmin
  let O := thickening (d / 2) Z ∩ (fun y => ‖T.section' y‖) ⁻¹' Iio ε
  have hTK : thickening (d / 2) Z ⊆ K :=
    (thickening_mono (half_le_self hd.le) Z).trans (thickening_subset_cthickening d Z)
  have hOo : IsOpen O := (hsc.mono hTK).norm.isOpen_inter_preimage isOpen_thickening isOpen_Iio
  have hOK : closure O ⊆ K :=
    closure_minimal (inter_subset_left.trans hTK) isClosed_cthickening
  have hOU : closure O ⊆ T.neighbourhood := hOK.trans hKU
  have hle (y) (hy : y ∈ closure O) : ‖T.section' y‖ ≤ ε := by
    have h : MapsTo (fun y => ‖T.section' y‖) O (Iio ε) := fun y hy => hy.2
    have h' := h.closure_of_continuousOn ((hsc.mono hOK).norm) hy
    rw [closure_Iio] at h'
    exact h'
  let r : T.neighbourhood → M := fun y =>
    T.isEmbedding.toHomeomorph.symm ⟨T.retraction y.1, T.retraction_mem y.1⟩
  have hrc : Continuous r :=
    T.isEmbedding.toHomeomorph.symm.continuous.comp
      (T.contDiffOn_retraction.continuousOn.domRestrict.subtype_mk _)
  have hre (y : T.neighbourhood) : T.embed (r y) = T.retraction y.1 :=
    congrArg Subtype.val (T.isEmbedding.toHomeomorph.apply_symm_apply
      ⟨T.retraction y.1, T.retraction_mem y.1⟩)
  have hγr (y : T.neighbourhood) : (γ (r y)).projection = T.normalProjection y.1 := by
    rw [hγ]
    unfold normalProjection
    rw [hre, T.retraction_retraction]
  let y₀ : M := Classical.arbitrary M
  let rr : E → M := fun y => if hy : y ∈ T.neighbourhood then r ⟨y, hy⟩ else y₀
  let form : E → ThomSpace N k Y := fun y =>
    ThomSpace.point (γ (rr y)) (ε⁻¹ • T.section' y) (f (rr y))
  have hrr : ContinuousOn rr T.neighbourhood := by
    refine continuousOn_iff_continuous_domRestrict.mpr (hrc.congr fun y => ?_)
    change r y = rr y.1
    rw [show rr y.1 = r y from dite_eq_left y.2]
  have hform : ContinuousOn form (closure O) := by
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    have h₁ : Continuous fun y : closure O => rr y.1 :=
      (hrr.mono hOU).domRestrict
    have h₂ : Continuous fun y : closure O => ε⁻¹ • T.section' y.1 := by
      have h : Continuous fun y : closure O => T.section' y.1 :=
        (T.contDiffOn_section.continuousOn.mono hOU).domRestrict
      exact h.const_smul ε⁻¹
    exact ThomSpace.continuous_point (γ.continuous.comp h₁) h₂ (f.continuous.comp h₁)
  have hdata (y) (hy : y ∈ closure O) :
      (γ (rr y)).projection (ε⁻¹ • T.section' y) = ε⁻¹ • T.section' y ∧
        ‖ε⁻¹ • T.section' y‖ = ‖T.section' y‖ / ε ∧ ‖ε⁻¹ • T.section' y‖ ≤ 1 := by
    have hyU := hOU hy
    have he : rr y = r ⟨y, hyU⟩ := dite_eq_left hyU
    have hn : ‖ε⁻¹ • T.section' y‖ = ‖T.section' y‖ / ε := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hε.le, inv_mul_eq_div]
    refine ⟨?_, hn, ?_⟩
    · rw [he, hγr, map_smul]
      exact congrArg _ (DFunLike.congr_fun (T.normalProjection_data y).1
        (toVector (y - T.retraction y)))
    · rw [hn, div_le_one hε]
      exact hle y hy
  have hfront (y) (hy : y ∈ frontier O) : form y = ThomSpace.base := by
    rw [hOo.frontier_eq] at hy
    have hn : ‖T.section' y‖ = ε := by
      refine le_antisymm (hle y hy.1) (not_lt.mp fun hlt => ?_)
      have hs : y ∈ shell := ⟨hOK hy.1, fun ht => hy.2 ⟨ht, hlt⟩⟩
      linarith [hεs y hs]
    have h := hdata y hy.1
    refine (ThomSpace.exists_point h.1 h.2.2 (f (rr y))).2.1 ?_
    rw [h.2.1, hn, div_self hε.ne']
  let G : E → ThomSpace N k Y := fun y => if y ∈ O then form y else ThomSpace.base
  have hG : Continuous G :=
    continuous_if (p := fun y => y ∈ O) hfront hform continuousOn_const
  let coords : Simplex N → E := fun s i => s.1 i.succ
  have hcoords : Continuous coords :=
    continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val
  let h : C(Simplex N, ThomSpace N k Y) := ⟨G ∘ coords, hG.comp hcoords⟩
  have hhG (y : closedCoordinates N) : h (coordinatePoint y) = G y.1 := by
    change G (coords (coordinatePoint y)) = G y.1
    congr 1
  have hOcoord : O ⊆ openCoordinates N := fun y hy => (hdG (hTK hy.1)).1.2
  have hOnb : O ⊆ T.neighbourhood := subset_closure.trans hOU
  have hb : ∀ s ∈ SimplexBoundary.boundary N, h s = ThomSpace.base := by
    rintro s ⟨i, hi⟩
    refine ite_eq_right fun hs => ?_
    have hc := hOcoord hs
    cases i using Fin.cases with
    | zero =>
      have hsum : ∑ j, s.1 j = 1 := s.2.2
      rw [Fin.sum_univ_succ, show s.1 0 = 0 from hi, zero_add] at hsum
      exact hc.2.ne hsum
    | succ i => exact (hc.1 i).ne' hi
  have hZO : ∀ x, T.embed x ∈ O := by
    intro x
    refine ⟨self_subset_thickening (half_pos hd) _ ⟨x, rfl⟩, ?_⟩
    change ‖T.section' (T.embed x)‖ < ε
    rw [T.section_embed, norm_zero]
    exact hε
  have hvalue (y) : T.normalProjection y (ε⁻¹ • T.section' y) = ε⁻¹ • T.section' y := by
    rw [map_smul]
    exact congrArg _ (DFunLike.congr_fun (T.normalProjection_data y).1
      (toVector (y - T.retraction y)))
  have hzeroO (y) (hy : y ∈ O) (h0 : ε⁻¹ • T.section' y = 0) : y ∈ Z := by
    have hs : T.section' y = 0 := (smul_eq_zero.mp h0).resolve_left (inv_ne_zero hε.ne')
    have hmem := hdG (hTK hy.1)
    exact hzero y hmem.1.1 ((mem_thickening_iff_infDist_lt hZne).mp hmem.2) hs
  let S : RegularSection E (EuclideanSpace ℝ (Fin N)) n k :=
    { domain := O
      isOpen_domain := hOo
      projection := T.normalProjection
      vector := fun y => ε⁻¹ • T.section' y
      contDiffOn_projection := T.contDiffOn_normalProjection.mono hOnb
      contDiffOn_vector := (T.contDiffOn_section.mono hOnb).const_smul _
      projection_idem := fun y _ => (T.normalProjection_data y).1
      finrank_range := fun y _ => (T.normalProjection_data y).2.2.trans (by omega)
      finrank_domain := by rw [finrank_fin_fun, hN]
      regular := fun y hy h0 w hw => by
        rw [hvalue] at h0
        obtain ⟨x, rfl⟩ := hzeroO y hy h0
        have he : (fun z => T.normalProjection z (ε⁻¹ • T.section' z)) =
            fun z => ε⁻¹ • T.section' z := funext hvalue
        have hs : DifferentiableAt ℝ T.section' (T.embed x) :=
          (T.contDiffOn_section.contDiffAt
            (T.isOpen_neighbourhood.mem_nhds (T.embed_mem_neighbourhood x))).differentiableAt
              (by simp)
        refine ⟨toVector.symm (ε • w), ?_⟩
        rw [he, (hs.hasFDerivAt.fun_const_smul ε⁻¹).fderiv]
        change ε⁻¹ • fderiv ℝ T.section' (T.embed x) (toVector.symm (ε • w)) = w
        rw [T.fderiv_section, toVector.apply_symm_apply, map_smul, hw, inv_smul_smul₀ hε.ne'] }
  have hSzero (x : M) : T.embed x ∈ S.domain ∧ S.value (T.embed x) = 0 := by
    refine ⟨hZO x, ?_⟩
    change T.normalProjection (T.embed x) (ε⁻¹ • T.section' (T.embed x)) = 0
    rw [T.section_embed, smul_zero, map_zero]
  let φ₀ : M → S.ZeroSet := fun x => ⟨T.embed x, hSzero x⟩
  have hφc : Continuous φ₀ := T.isEmbedding.continuous.subtype_mk _
  have hφb : Bijective φ₀ := by
    refine ⟨fun a b hab => T.isEmbedding.injective (congrArg Subtype.val hab), fun z => ?_⟩
    have h0 : ε⁻¹ • T.section' z.1 = 0 := by
      have h := z.2.2
      change T.normalProjection z.1 (ε⁻¹ • T.section' z.1) = 0 at h
      rwa [hvalue] at h
    obtain ⟨x, hx⟩ := hzeroO z.1 z.2.1 h0
    exact ⟨x, Subtype.ext hx⟩
  have : T2Space S.ZeroSet := inferInstance
  let φ : M ≃ₜ S.ZeroSet :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ₀ hφb) hφc
  have hsymm (z : S.ZeroSet) : T.proj z.1 = φ.symm z := by
    have hz : T.embed (φ.symm z) = z.1 := congrArg Subtype.val (φ.apply_symm_apply z)
    refine T.isEmbedding.injective ?_
    rw [T.embed_proj z.1 (hOnb z.2.1), ← hz, T.retraction_embed]
  let φd : M ≃ₘ⟮𝓘(ℝ, Fin n → ℝ), 𝓘(ℝ, Fin n → ℝ)⟯ S.ZeroSet :=
    { toEquiv := φ.toEquiv
      contMDiff_toFun := fun x => S.contMDiffAt_of_val (T.contMDiff_embed x)
      contMDiff_invFun := (show ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞
          (fun z : S.ZeroSet => T.proj z.1) from fun z =>
        (T.contMDiffOn_proj.contMDiffAt
          (T.isOpen_neighbourhood.mem_nhds (hOnb z.2.1))).comp z (S.contMDiff_val z)).congr
            fun z => (hsymm z).symm }
  refine ⟨h, S, ε, φd, hε, hb, fun y hy => ⟨hOcoord hy, hOnb hy⟩,
    hOK.trans fun y hy => (hdG hy).1.2, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun y hy => ?_, fun y hy => ?_, fun x y hy => ?_, fun y hy => ?_⟩
  · have hyO : y.1 ∈ O := hy
    have he : h (coordinatePoint y) = form y.1 := (hhG y).trans (ite_eq_left hyO)
    have hd' := hdata y.1 (subset_closure hyO)
    have hlt : ‖ε⁻¹ • T.section' y.1‖ < 1 := by
      rw [hd'.2.1, div_lt_one hε]
      exact hyO.2
    have hp := ThomSpace.exists_point hd'.1 hd'.2.2 (f (rr y.1))
    rw [he]
    refine ⟨hp.1.trans_lt hlt, (hp.2.2.1 hlt).1.trans ?_, (hp.2.2.1 hlt).2⟩
    have hyU := hOnb hyO
    rw [show rr y.1 = r ⟨y.1, hyU⟩ from dite_eq_left hyU]
    exact hγr _
  · exact (hhG y).trans (ite_eq_right hy)
  · have hyO : y.1 ∈ O := hy ▸ hZO x
    have he : h (coordinatePoint y) = form y.1 := (hhG y).trans (ite_eq_left hyO)
    have hd' := hdata y.1 (subset_closure hyO)
    have hlt : ‖ε⁻¹ • T.section' y.1‖ < 1 := by
      rw [hd'.2.1, div_lt_one hε]
      exact hyO.2
    have hyU := hOnb hyO
    have hrry : rr y.1 = x := by
      rw [show rr y.1 = r ⟨y.1, hyU⟩ from dite_eq_left hyU]
      exact T.isEmbedding.injective ((hre _).trans (by
        change T.retraction y.1 = T.embed x
        rw [hy, T.retraction_embed]))
    rw [he]
    exact ((ThomSpace.exists_point hd'.1 hd'.2.2 (f (rr y.1))).2.2.2 hlt).trans (congrArg f hrry)
  · have hyO : y.1 ∈ O := hy
    have hyU := hOnb hyO
    have hrry : rr y.1 = T.proj y.1 := by
      rw [show rr y.1 = r ⟨y.1, hyU⟩ from dite_eq_left hyU]
      exact T.isEmbedding.injective ((hre _).trans (T.embed_proj y.1 hyU).symm)
    exact ((hhG y).trans (ite_eq_left hyO)).trans
      (show form y.1 = _ by rw [← hrry])

end TubularEmbedding

end Novikov
