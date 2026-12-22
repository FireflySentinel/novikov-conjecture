module

public import Novikov.Transversality.Whitney
public import Novikov.Transversality.Tubular
public import Novikov.SmoothCobordism.Whitney.Geodesic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.SmoothCobordism.Whitney

set_option maxSynthPendingDepth 3

variable (EV V : Type*) [NormedAddCommGroup EV] [NormedSpace ℝ EV] [FiniteDimensional ℝ EV]
  [TopologicalSpace V] [ChartedSpace EV V]

structure Ambient where
  N : ℕ
  e : V → EuclideanSpace ℝ (Fin N)
  contMDiff : ContMDiff 𝓘(ℝ, EV) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e
  isClosedEmbedding : IsClosedEmbedding e
  injective_mfderiv : ∀ x, Injective (mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e x)
  retract : EuclideanSpace ℝ (Fin N) → V
  retract_e : ∀ x, retract (e x) = x
  contMDiffAt_retract : ∀ x, ∀ᶠ w in 𝓝 (e x),
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 𝓘(ℝ, EV) ∞ retract w

theorem nonempty_ambient [T2Space V] [SecondCountableTopology V] [IsManifold 𝓘(ℝ, EV) ∞ V]
    [Nonempty V] : Nonempty (Ambient EV V) := by
  set m := finrank ℝ EV with hm
  let L : EV ≃L[ℝ] (Fin m → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_fin_fun])
  set Lh : OpenPartialHomeomorph EV (Fin m → ℝ) :=
    L.toHomeomorph.toOpenPartialHomeomorph with hLh
  let _ : ChartedSpace (Fin m → ℝ) V :=
    { atlas := range fun x : V => (chartAt EV x).trans Lh
      chartAt := fun x => (chartAt EV x).trans Lh
      mem_chart_source := fun x => ⟨mem_chart_source EV x, mem_univ _⟩
      chart_mem_atlas := fun x => mem_range_self x }
  have htrans : ∀ x y : V, ContDiffOn ℝ ∞ (chartChange EV x y) (chartChange EV x y).source :=
    contDiffOn_chartChange
  have _ : IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ V := by
    refine isManifold_of_contDiffOn _ _ _ ?_
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, CompTriple.comp_eq,
      preimage_id_eq, id_eq, range_id, inter_univ]
    have h : ContDiffOn ℝ ∞ (L ∘ chartChange EV x y ∘ L.symm)
        (L.symm ⁻¹' (chartChange EV x y).source) :=
      L.contDiff.comp_contDiffOn ((htrans x y).comp L.symm.contDiff.contDiffOn fun z hz => hz)
    refine h.mono fun z hz => ?_
    exact ⟨hz.1.2, hz.2.1⟩
  have hid : ContMDiff 𝓘(ℝ, EV) 𝓘(ℝ, Fin m → ℝ) ∞ (_root_.id : V → V) := by
    intro x
    rw [contMDiffAt_iff]
    refine ⟨continuousAt_id, ?_⟩
    refine (L.contDiff.contDiffAt (x := extChartAt 𝓘(ℝ, EV) x x)).contDiffWithinAt.congr_of_eventuallyEq
      ?_ ?_
    · have h : ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℝ, EV) x x), z ∈ (chartAt EV x).target := by
        refine (chartAt EV x).open_target.mem_nhds ?_
        exact mem_chart_target EV x
      refine mem_nhdsWithin_of_mem_nhds (h.mono fun z hz => ?_)
      change L (chartAt EV x ((chartAt EV x).symm z)) = L z
      rw [(chartAt EV x).right_inv hz]
    · change L (chartAt EV x ((chartAt EV x).symm (chartAt EV x x))) = L (chartAt EV x x)
      rw [(chartAt EV x).left_inv (mem_chart_source EV x)]
  have hid' : ContMDiff 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, EV) ∞ (_root_.id : V → V) := by
    intro x
    rw [contMDiffAt_iff]
    refine ⟨continuousAt_id, ?_⟩
    refine (L.symm.contDiff.contDiffAt
      (x := extChartAt 𝓘(ℝ, Fin m → ℝ) x x)).contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
    · have h : ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℝ, Fin m → ℝ) x x), L.symm z ∈ (chartAt EV x).target := by
        refine L.symm.continuous.continuousAt.preimage_mem_nhds
          ((chartAt EV x).open_target.mem_nhds ?_)
        change L.symm (L (chartAt EV x x)) ∈ (chartAt EV x).target
        rw [L.symm_apply_apply]
        exact mem_chart_target EV x
      refine mem_nhdsWithin_of_mem_nhds (h.mono fun z hz => ?_)
      change chartAt EV x ((chartAt EV x).symm (L.symm z)) = L.symm z
      rw [(chartAt EV x).right_inv hz]
    · change chartAt EV x ((chartAt EV x).symm (L.symm (L (chartAt EV x x)))) =
        L.symm (L (chartAt EV x x))
      rw [L.symm_apply_apply, (chartAt EV x).left_inv (mem_chart_source EV x)]
  obtain ⟨N, e, he, hce, hinj⟩ := Novikov.Transversality.exists_closedEmbedding (m := m) V
  obtain ⟨π, hπ, hπs⟩ := Novikov.Transversality.exists_smooth_nearestPoint (k := m) e hce he hinj
  have he' : ContMDiff 𝓘(ℝ, EV) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e := he.comp hid
  refine ⟨⟨N, e, he', hce, fun x => ?_, π, hπ, fun x => ?_⟩⟩
  · have h1 : mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e x =
        (mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e x).comp
          (mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, Fin m → ℝ) (_root_.id : V → V) x) :=
      mfderiv_comp x (he.mdifferentiableAt (by simp)) (hid.mdifferentiableAt (by simp))
    have h2 : (mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, EV) (_root_.id : V → V) x).comp
        (mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, Fin m → ℝ) (_root_.id : V → V) x) =
          ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, EV) x) := by
      have h := mfderiv_comp (I := 𝓘(ℝ, EV)) (I' := 𝓘(ℝ, Fin m → ℝ)) (I'' := 𝓘(ℝ, EV)) x
        (g := (_root_.id : V → V)) (f := (_root_.id : V → V)) (hid'.mdifferentiableAt (by simp))
        (hid.mdifferentiableAt (by simp))
      exact (h.symm.trans mfderiv_id :)
    rw [h1]
    refine (hinj x).comp (Function.LeftInverse.injective
      (g := mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, EV) (_root_.id : V → V) x) fun v => ?_)
    exact DFunLike.congr_fun h2 v
  · filter_upwards [hπs x] with w hw
    exact (hid'.contMDiffAt).comp w hw

namespace Ambient

variable {EV V} (A : Ambient EV V)

def diff (c : V) (y : EV) : EV →L[ℝ] EuclideanSpace ℝ (Fin A.N) :=
  fderiv ℝ (A.e ∘ (chartAt EV c).symm) y

variable [IsManifold 𝓘(ℝ, EV) ∞ V]

omit [FiniteDimensional ℝ EV] in
theorem contDiffOn_comp_symm (c : V) :
    ContDiffOn ℝ ∞ (A.e ∘ (chartAt EV c).symm) (chartAt EV c).target := by
  have h : ContMDiffOn 𝓘(ℝ, EV) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞ (A.e ∘ (chartAt EV c).symm)
      (chartAt EV c).target :=
    A.contMDiff.comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓘(ℝ, EV)) (x := c))
  exact contMDiffOn_iff_contDiffOn.mp h

omit [FiniteDimensional ℝ EV] in
theorem contDiffOn_diff (c : V) : ContDiffOn ℝ ∞ (A.diff c) (chartAt EV c).target :=
  (A.contDiffOn_comp_symm c).fderiv_of_isOpen (chartAt EV c).open_target (by simp)

omit [FiniteDimensional ℝ EV] in
theorem hasFDerivAt_comp_symm {c : V} {y : EV} (hy : y ∈ (chartAt EV c).target) :
    HasFDerivAt (A.e ∘ (chartAt EV c).symm) (A.diff c y) y :=
  (((A.contDiffOn_comp_symm c).contDiffAt ((chartAt EV c).open_target.mem_nhds hy)).differentiableAt
    (by simp)).hasFDerivAt

omit [FiniteDimensional ℝ EV] in
theorem diff_chartChange {c c' : V} {y : EV} (hy : y ∈ (chartChange EV c c').source) :
    A.diff c y = (A.diff c' (chartChange EV c c' y)).comp (fderiv ℝ (chartChange EV c c') y) := by
  have hτ : HasFDerivAt (chartChange EV c c') (fderiv ℝ (chartChange EV c c') y) y :=
    (((contDiffOn_chartChange c c').contDiffAt
      ((chartChange EV c c').open_source.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have h2 := A.hasFDerivAt_comp_symm (c := c') (y := chartChange EV c c' y)
    ((chartAt EV c').map_source hy.2)
  have h3 : HasFDerivAt (A.e ∘ (chartAt EV c).symm)
      ((A.diff c' (chartChange EV c c' y)).comp (fderiv ℝ (chartChange EV c c') y)) y := by
    refine (h2.comp y hτ).congr_of_eventuallyEq ?_
    filter_upwards [(chartChange EV c c').open_source.mem_nhds hy] with z hz
    change A.e ((chartAt EV c).symm z) =
      A.e ((chartAt EV c').symm (chartAt EV c' ((chartAt EV c).symm z)))
    have h : (chartAt EV c).symm z ∈ (chartAt EV c').source := hz.2
    rw [(chartAt EV c').left_inv h]
  exact (A.hasFDerivAt_comp_symm hy.1).unique h3

omit [FiniteDimensional ℝ EV] in
theorem diff_eq_mfderiv_comp {c : V} {y : EV} (hy : y ∈ (chartAt EV c).target) :
    A.diff c y = (show EV →L[ℝ] EuclideanSpace ℝ (Fin A.N) from
      mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e ((chartAt EV c).symm y)).comp
        (show EV →L[ℝ] EV from mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) (chartAt EV c).symm y) := by
  have h := mfderiv_comp (I := 𝓘(ℝ, EV)) (I' := 𝓘(ℝ, EV))
    (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) y (g := A.e) (f := (chartAt EV c).symm)
    (A.contMDiff.mdifferentiableAt (by simp))
    (((contMDiffOn_chart_symm (I := 𝓘(ℝ, EV)) (n := ∞) (x := c)).contMDiffAt
      ((chartAt EV c).open_target.mem_nhds hy)).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  exact h

omit [FiniteDimensional ℝ EV] in
theorem injective_diff {c : V} {y : EV} (hy : y ∈ (chartAt EV c).target) :
    Injective (A.diff c y) := by
  set x := (chartAt EV c).symm y with hx
  have hxs : x ∈ (chartAt EV c).source := (chartAt EV c).map_target hy
  have h := mfderiv_comp (I := 𝓘(ℝ, EV)) (I' := 𝓘(ℝ, EV)) (I'' := 𝓘(ℝ, EV)) y
    (g := chartAt EV c) (f := (chartAt EV c).symm)
    (((contMDiffOn_chart (I := 𝓘(ℝ, EV)) (n := ∞) (x := c)).contMDiffAt
      ((chartAt EV c).open_source.mem_nhds hxs)).mdifferentiableAt (by simp))
    (((contMDiffOn_chart_symm (I := 𝓘(ℝ, EV)) (n := ∞) (x := c)).contMDiffAt
      ((chartAt EV c).open_target.mem_nhds hy)).mdifferentiableAt (by simp))
  have hid : mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) (chartAt EV c ∘ (chartAt EV c).symm) y =
      ContinuousLinearMap.id ℝ EV := by
    have he : chartAt EV c ∘ (chartAt EV c).symm =ᶠ[𝓝 y] _root_.id := by
      filter_upwards [(chartAt EV c).open_target.mem_nhds hy] with z hz
      exact (chartAt EV c).right_inv hz
    rw [he.mfderiv_eq]
    exact mfderiv_id
  have hinj : Injective (show EV →L[ℝ] EV from
      mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) (chartAt EV c).symm y) := by
    refine Function.LeftInverse.injective
      (g := show EV →L[ℝ] EV from mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) (chartAt EV c) x) fun v => ?_
    exact (DFunLike.congr_fun (h.symm.trans hid) v :)
  rw [A.diff_eq_mfderiv_comp hy]
  exact (A.injective_mfderiv x).comp hinj

def tangent (x : V) : Submodule ℝ (EuclideanSpace ℝ (Fin A.N)) :=
  LinearMap.range (show EV →L[ℝ] EuclideanSpace ℝ (Fin A.N) from
    mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e x).toLinearMap

theorem range_diff {c : V} {y : EV} (hy : y ∈ (chartAt EV c).target) :
    LinearMap.range (A.diff c y).toLinearMap = A.tangent ((chartAt EV c).symm y) := by
  set x := (chartAt EV c).symm y with hx
  have hxs : x ∈ (chartAt EV c).source := (chartAt EV c).map_target hy
  have h1 : LinearMap.range (A.diff c y).toLinearMap ≤ A.tangent x := by
    rw [A.diff_eq_mfderiv_comp hy, tangent]
    exact LinearMap.range_comp_le_range _ _
  refine Submodule.eq_of_le_of_finrank_le h1 ?_
  rw [LinearMap.finrank_range_of_inj (f := (A.diff c y).toLinearMap) (A.injective_diff hy)]
  exact LinearMap.finrank_range_le _

def proj (x : V) : EuclideanSpace ℝ (Fin A.N) →L[ℝ] EuclideanSpace ℝ (Fin A.N) :=
  (A.tangent x).starProjection

variable (EV) in
def frameIso : EuclideanSpace ℝ (Fin (finrank ℝ EV)) ≃L[ℝ] EV :=
  ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin])

def diff' (c : V) (y : EV) :
    EuclideanSpace ℝ (Fin (finrank ℝ EV)) →L[ℝ] EuclideanSpace ℝ (Fin A.N) :=
  (A.diff c y).comp (frameIso EV : EuclideanSpace ℝ (Fin (finrank ℝ EV)) →L[ℝ] EV)

theorem injective_diff' {c : V} {y : EV} (hy : y ∈ (chartAt EV c).target) :
    Injective (A.diff' c y) :=
  (A.injective_diff hy).comp (frameIso EV).injective

theorem contDiffOn_diff' (c : V) : ContDiffOn ℝ ∞ (A.diff' c) (chartAt EV c).target :=
  (A.contDiffOn_diff c).clm_comp contDiffOn_const

def gram (c : V) (y : EV) :
    EuclideanSpace ℝ (Fin (finrank ℝ EV)) →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ EV)) :=
  (ContinuousLinearMap.adjoint (A.diff' c y)).comp (A.diff' c y)

theorem isInvertible_gram {c : V} {y : EV} (hy : y ∈ (chartAt EV c).target) :
    (A.gram c y).IsInvertible := by
  have hinj : Injective (A.gram c y) := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    have h : ‖A.diff' c y v‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_left]
      change ⟪A.gram c y v, v⟫ = 0
      rw [hv, inner_zero_left]
    have h' : A.diff' c y v = 0 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)
    exact A.injective_diff' hy (h'.trans (map_zero _).symm)
  exact ⟨(LinearEquiv.ofInjectiveEndo (A.gram c y : _ →ₗ[ℝ] _) hinj).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ => rfl⟩

theorem contDiffOn_inverse_gram (c : V) :
    ContDiffOn ℝ ∞ (fun y => (A.gram c y).inverse) (chartAt EV c).target := by
  intro y hy
  refine ContDiffAt.contDiffWithinAt ?_
  have h : ContDiffAt ℝ ∞ (A.gram c) y := by
    have h1 := (A.contDiffOn_diff' c).contDiffAt ((chartAt EV c).open_target.mem_nhds hy)
    exact ((ContinuousLinearMap.adjoint (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin (finrank ℝ EV)))
      (F := EuclideanSpace ℝ (Fin A.N))).toContinuousLinearEquiv.contDiff.contDiffAt.comp y
        h1).clm_comp h1
  obtain ⟨e, he⟩ := A.isInvertible_gram hy
  have h2 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (A.gram c y) := he ▸ contDiffAt_map_inverse e
  exact h2.comp y h

def coleft (c : V) (y : EV) : EuclideanSpace ℝ (Fin A.N) →L[ℝ] EV :=
  (frameIso EV : EuclideanSpace ℝ (Fin (finrank ℝ EV)) →L[ℝ] EV).comp
    ((A.gram c y).inverse.comp (ContinuousLinearMap.adjoint (A.diff' c y)))

theorem contDiffOn_coleft (c : V) : ContDiffOn ℝ ∞ (A.coleft c) (chartAt EV c).target := by
  refine contDiffOn_const.clm_comp ((A.contDiffOn_inverse_gram c).clm_comp ?_)
  exact (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (finrank ℝ EV)))
    (F := EuclideanSpace ℝ (Fin A.N))).toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (A.contDiffOn_diff' c)

theorem coleft_diff {c : V} {y : EV} (hy : y ∈ (chartAt EV c).target) (w : EV) :
    A.coleft c y (A.diff c y w) = w := by
  have h : A.diff c y w = A.diff' c y ((frameIso EV).symm w) := by
    change _ = A.diff c y (frameIso EV ((frameIso EV).symm w))
    rw [(frameIso EV).apply_symm_apply]
  rw [h]
  change frameIso EV ((A.gram c y).inverse (A.gram c y ((frameIso EV).symm w))) = w
  rw [(A.isInvertible_gram hy).inverse_apply_self, (frameIso EV).apply_symm_apply]

theorem proj_eq {c : V} {y : EV} (hy : y ∈ (chartAt EV c).target)
    (ξ : EuclideanSpace ℝ (Fin A.N)) :
    A.proj ((chartAt EV c).symm y) ξ = A.diff c y (A.coleft c y ξ) := by
  set x := (chartAt EV c).symm y with hx
  change (A.tangent x).starProjection ξ = _
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun η hη => ?_
  · rw [hx, ← A.range_diff hy]
    exact ⟨_, rfl⟩
  · rw [hx, ← A.range_diff hy] at hη
    obtain ⟨w, rfl⟩ := hη
    have h : A.diff c y w = A.diff' c y ((frameIso EV).symm w) := by
      change _ = A.diff c y (frameIso EV ((frameIso EV).symm w))
      rw [(frameIso EV).apply_symm_apply]
    change ⟪ξ - A.diff c y (A.coleft c y ξ), A.diff c y w⟫ = 0
    have h2 : A.diff c y (A.coleft c y ξ) =
        A.diff' c y ((A.gram c y).inverse (ContinuousLinearMap.adjoint (A.diff' c y) ξ)) := rfl
    rw [h, h2, inner_sub_left, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.adjoint_inner_left (A.diff' c y)
        ((frameIso EV).symm w)]
    change _ - ⟪A.gram c y ((A.gram c y).inverse (ContinuousLinearMap.adjoint (A.diff' c y) ξ)),
      (frameIso EV).symm w⟫ = 0
    rw [(A.isInvertible_gram hy).self_apply_inverse, sub_self]

theorem contMDiff_proj : ContMDiff 𝓘(ℝ, EV)
    𝓘(ℝ, EuclideanSpace ℝ (Fin A.N) →L[ℝ] EuclideanSpace ℝ (Fin A.N)) ∞ A.proj := by
  intro x
  set c := x with hc
  have h : ContDiffOn ℝ ∞ (fun y => (A.diff c y).comp (A.coleft c y)) (chartAt EV c).target :=
    (A.contDiffOn_diff c).clm_comp (A.contDiffOn_coleft c)
  have h1 : ContMDiffAt 𝓘(ℝ, EV)
      𝓘(ℝ, EuclideanSpace ℝ (Fin A.N) →L[ℝ] EuclideanSpace ℝ (Fin A.N)) ∞
      (fun z => (A.diff c (chartAt EV c z)).comp (A.coleft c (chartAt EV c z))) x := by
    refine (h.contDiffAt ((chartAt EV c).open_target.mem_nhds
      (mem_chart_target EV c))).contMDiffAt.comp x ?_
    exact (contMDiffOn_chart (I := 𝓘(ℝ, EV)) (x := c)).contMDiffAt
      ((chartAt EV c).open_source.mem_nhds (mem_chart_source EV c))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt EV c).open_source.mem_nhds (mem_chart_source EV c)] with z hz
  refine ContinuousLinearMap.ext fun ξ => ?_
  have := A.proj_eq (c := c) (y := chartAt EV c z) ((chartAt EV c).map_source hz) ξ
  rw [(chartAt EV c).left_inv hz] at this
  exact this

def metric (B : V → EuclideanSpace ℝ (Fin A.N) →L[ℝ] EuclideanSpace ℝ (Fin A.N) →L[ℝ] ℝ)
    (hB : ContMDiff 𝓘(ℝ, EV)
      𝓘(ℝ, EuclideanSpace ℝ (Fin A.N) →L[ℝ] EuclideanSpace ℝ (Fin A.N) →L[ℝ] ℝ) ∞ B)
    (hsymm : ∀ x, ∀ a ∈ A.tangent x, ∀ b ∈ A.tangent x, B x a b = B x b a)
    (hpos : ∀ x, ∀ a ∈ A.tangent x, a ≠ 0 → 0 < B x a a) : ChartMetric EV V where
  form c y := ((B ((chartAt EV c).symm y)).bilinearComp (A.diff c y) (A.diff c y))
  isMetricOn c := by
    have hmem : ∀ y ∈ (chartAt EV c).target, ∀ a, A.diff c y a ∈ A.tangent ((chartAt EV c).symm y) := by
      intro y hy a
      rw [← A.range_diff hy]
      exact ⟨a, rfl⟩
    refine ⟨?_, fun y hy a b => hsymm _ _ (hmem y hy a) _ (hmem y hy b), fun y hy a ha => ?_⟩
    · have h1 : ContDiffOn ℝ ∞ (B ∘ (chartAt EV c).symm) (chartAt EV c).target :=
        contMDiffOn_iff_contDiffOn.mp
          (hB.comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓘(ℝ, EV)) (x := c)))
      have h2 := A.contDiffOn_diff c
      have h3 : ContDiffOn ℝ ∞ (fun y => (B ((chartAt EV c).symm y)).comp (A.diff c y))
          (chartAt EV c).target := h1.clm_comp h2
      have h4 : ContDiffOn ℝ ∞ (fun y => ((B ((chartAt EV c).symm y)).comp (A.diff c y)).flip)
          (chartAt EV c).target :=
        (ContinuousLinearMap.flipₗᵢ ℝ EV (EuclideanSpace ℝ (Fin A.N)) ℝ).toContinuousLinearEquiv.contDiff.comp_contDiffOn
          h3
      exact (ContinuousLinearMap.flipₗᵢ ℝ EV EV ℝ).toContinuousLinearEquiv.contDiff.comp_contDiffOn
        (h4.clm_comp h2)
    · refine hpos _ _ (hmem y hy a) fun h => ha ?_
      exact A.injective_diff hy (h.trans (map_zero _).symm)
  compat c c' y hy a b := by
    have h : (chartAt EV c').symm (chartChange EV c c' y) = (chartAt EV c).symm y :=
      (chartAt EV c').left_inv hy.2
    change B ((chartAt EV c).symm y) (A.diff c y a) (A.diff c y b) =
      B ((chartAt EV c').symm (chartChange EV c c' y))
        (A.diff c' (chartChange EV c c' y) (fderiv ℝ (chartChange EV c c') y a))
        (A.diff c' (chartChange EV c c' y) (fderiv ℝ (chartChange EV c c') y b))
    rw [h, A.diff_chartChange hy]
    rfl

end Ambient

end Novikov.SmoothCobordism.Whitney
