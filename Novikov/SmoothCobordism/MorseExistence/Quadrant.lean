module

public import Novikov.SmoothCobordism.Morse
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas

@[expose] public section

noncomputable section

open Set Function Filter Topology Module
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.MorseExistence

universe u

section Transition

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {e e' : OpenPartialHomeomorph M H} {x : M}

omit [ChartedSpace H M] in
theorem extendCoordChange_apply_extend (hx : x ∈ e.source) :
    I.extendCoordChange e e' (e.extend I x) = e'.extend I x := by
  simp [ModelWithCorners.extendCoordChange, hx]

omit [ChartedSpace H M] in
theorem extend_mem_extendCoordChange_source (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    e.extend I x ∈ (I.extendCoordChange e e').source := by
  simp [ModelWithCorners.extendCoordChange, hx, hx']

theorem mem_interior_range_of_maximalAtlas [IsManifold I ∞ M]
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) (he' : e' ∈ IsManifold.maximalAtlas I ∞ M)
    (hx : x ∈ e.source) (hx' : x ∈ e'.source) (h : e.extend I x ∈ interior (range I)) :
    e'.extend I x ∈ interior (range I) := by
  set φ := I.extendCoordChange e e' with hφdef
  have hmem : e.extend I x ∈ φ.source := extend_mem_extendCoordChange_source hx hx'
  have hφ : ContDiffOn ℝ ∞ φ φ.source := ModelWithCorners.contDiffOn_extendCoordChange he he'
  have hsource : φ.source ∈ 𝓝 (e.extend I x) := by
    have := ModelWithCorners.extendCoordChange_source_mem_nhdsWithin' (I := I) hx hx'
    rwa [← hφdef, nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp h)] at this
  have hinv := ModelWithCorners.isInvertible_fderivWithin_extendCoordChange (n := ∞) (I := I) (by simp) he he' hmem
  rw [fderivWithin_of_mem_nhds hsource] at hinv
  rw [← extendCoordChange_apply_extend (I := I) (e' := e') hx]
  have hd : DifferentiableAt ℝ φ (e.extend I x) :=
    (hφ.differentiableOn (by simp)).differentiableAt hsource
  refine hd.mem_interior_convex_of_surjective_fderiv hsource I.convex_range I.isClosed_range
    I.nonempty_interior (fun z hz => ?_) hinv.surjective
  have := φ.map_source hz
  rw [hφdef] at this ⊢
  simp only [ModelWithCorners.extendCoordChange, PartialEquiv.trans_target] at this
  exact e'.extend_target_subset_range this.1

theorem isInteriorPoint_iff_of_maximalAtlas [IsManifold I ∞ M]
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) (hx : x ∈ e.source) :
    I.IsInteriorPoint x ↔ e.extend I x ∈ interior (range I) :=
  ⟨mem_interior_range_of_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) he
      (mem_chart_source H x) hx,
    mem_interior_range_of_maximalAtlas he (IsManifold.chart_mem_maximalAtlas x) hx
      (mem_chart_source H x)⟩

theorem fderivWithin_transition_apply_eq_zero {s : Set E} {τ : E → E} {z v : E}
    (hτ : DifferentiableWithinAt ℝ τ s z) (γ : E →L[ℝ] ℝ)
    (hv : ∀ᶠ r : ℝ in 𝓝 0, z + r • v ∈ s) (hγ : ∀ᶠ y in 𝓝[s] z, 0 ≤ γ (τ y))
    (h0 : γ (τ z) = 0) : γ (fderivWithin ℝ τ s z v) = 0 := by
  set t : Set ℝ := {r | z + r • v ∈ s} with ht
  have htn : t ∈ 𝓝 (0 : ℝ) := hv
  have hline : HasDerivAt (fun r : ℝ => z + r • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z
  have hz : z + (0 : ℝ) • v = z := by simp
  have hcomp : HasDerivWithinAt (fun r : ℝ => γ (τ (z + r • v)))
      (γ (fderivWithin ℝ τ s z v)) t 0 := by
    have h1 : HasFDerivWithinAt τ (fderivWithin ℝ τ s z) s (z + (0 : ℝ) • v) := by
      rw [hz]; exact hτ.hasFDerivWithinAt
    have h2 := h1.comp_hasDerivWithinAt (0 : ℝ) (hline.hasDerivWithinAt (s := t))
      (fun r hr => hr)
    exact γ.hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) h2
  have hmin : IsLocalMin (fun r : ℝ => γ (τ (z + r • v))) 0 := by
    have hc : Tendsto (fun r : ℝ => z + r • v) (𝓝 0) (𝓝[s] z) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, hv⟩
      simpa [hz] using hline.continuousAt.tendsto
    filter_upwards [hc.eventually hγ] with r hr
    simpa [h0] using hr
  exact hmin.hasDerivAt_eq_zero (hcomp.hasDerivAt htn)

end Transition

abbrev Model (k : ℕ) := (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)

def coord (k : ℕ) : Fin 2 → (Model k →L[ℝ] ℝ) :=
  ![(ContinuousLinearMap.proj (0 : Fin (k + 1))).comp (ContinuousLinearMap.fst ℝ _ _),
    (EuclideanSpace.proj (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ _ _)]

def axis (k : ℕ) : Fin 2 → Model k :=
  ![(Pi.single 0 1, 0), (0, EuclideanSpace.single 0 1)]

theorem coord_axis (k : ℕ) (i j : Fin 2) : coord k i (axis k j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [coord, axis]

theorem coord_axis_self (k : ℕ) (i : Fin 2) : coord k i (axis k i) = 1 := by simp [coord_axis]

theorem finrank_model (k : ℕ) : finrank ℝ (Model k) = k + 2 := by simp [Model]

theorem range_manifoldModel (m : ℕ) :
    range (manifoldModel (m + 1)) = {v : Fin (m + 1) → ℝ | 0 ≤ v 0} := by
  have h : range (manifoldModel (m + 1)) = {v | ∀ i : Fin (m + 1), i.val = 0 → 0 ≤ v i} := by
    ext v
    exact ⟨fun ⟨x, hx⟩ => hx ▸ x.2, fun hv => ⟨⟨v, hv⟩, rfl⟩⟩
  rw [h]
  ext v
  exact ⟨fun hv => hv 0 rfl, fun hv i hi => (show i = 0 from Fin.ext hi) ▸ hv⟩

theorem range_cobordismModel (k : ℕ) :
    range (cobordismModel (k + 1)) = {v : Model k | ∀ i, 0 ≤ coord k i v} := by
  have h : range (cobordismModel (k + 1)) =
      range (manifoldModel (k + 1)) ×ˢ range (𝓡∂ 1) := ModelWithCorners.range_prod
  rw [h, range_manifoldModel, range_modelWithCornersEuclideanHalfSpace]
  ext v
  simp [Fin.forall_fin_two, coord, mem_prod]

theorem mem_interior_range_cobordismModel (k : ℕ) (v : Model k) :
    v ∈ interior (range (cobordismModel (k + 1))) ↔ ∀ i, 0 < coord k i v := by
  have h : range (cobordismModel (k + 1)) =
      range (manifoldModel (k + 1)) ×ˢ range (𝓡∂ 1) := ModelWithCorners.range_prod
  have h1 : interior {w : Fin (k + 1) → ℝ | 0 ≤ w 0} = {w | 0 < w 0} := by
    have := (isOpenMap_eval (X := fun _ : Fin (k + 1) => ℝ) 0).preimage_interior_eq_interior_preimage
      (continuous_apply (A := fun _ : Fin (k + 1) => ℝ) 0) (Ici (0 : ℝ))
    rw [interior_Ici] at this
    exact this.symm
  rw [h, interior_prod_eq, range_manifoldModel, h1,
    interior_range_modelWithCornersEuclideanHalfSpace]
  simp [Fin.forall_fin_two, coord, mem_prod]

section Total

variable {k : ℕ} {W : Type*} [TopologicalSpace W]
  [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) W]
  [IsManifold (cobordismModel (k + 1)) ∞ W]
  {e : OpenPartialHomeomorph W (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1))}
  {x : W}

omit [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) W]
  [IsManifold (cobordismModel (k + 1)) ∞ W] in
theorem coord_extend_nonneg (i : Fin 2) (x : W) :
    0 ≤ coord k i (e.extend (cobordismModel (k + 1)) x) := by
  have : e.extend (cobordismModel (k + 1)) x ∈ range (cobordismModel (k + 1)) :=
    ⟨e x, rfl⟩
  rw [range_cobordismModel] at this
  exact this i

theorem mem_boundary_iff (he : e ∈ IsManifold.maximalAtlas (cobordismModel (k + 1)) ∞ W)
    (hx : x ∈ e.source) :
    x ∈ (cobordismModel (k + 1)).boundary W ↔
      ∃ i, coord k i (e.extend (cobordismModel (k + 1)) x) = 0 := by
  have h : x ∈ (cobordismModel (k + 1)).boundary W ↔
      ¬(cobordismModel (k + 1)).IsInteriorPoint x := by
    rw [← (cobordismModel (k + 1)).compl_interior]
    rfl
  rw [h, isInteriorPoint_iff_of_maximalAtlas he hx, mem_interior_range_cobordismModel]
  push Not
  exact exists_congr fun i =>
    ⟨fun hi => le_antisymm hi (coord_extend_nonneg i x), fun hi => hi.le⟩

theorem eventually_add_smul_mem_range {z v : Model k} {j : Fin 2}
    (hz : z ∈ range (cobordismModel (k + 1))) (hj : 0 < coord k j.rev z)
    (hv : coord k j v = 0) : ∀ᶠ r : ℝ in 𝓝 0, z + r • v ∈ range (cobordismModel (k + 1)) := by
  rw [range_cobordismModel] at hz
  have hline : Continuous fun r : ℝ => coord k j.rev (z + r • v) := by fun_prop
  have h : ∀ᶠ r : ℝ in 𝓝 0, 0 < coord k j.rev (z + r • v) :=
    (hline.tendsto 0).eventually (lt_mem_nhds (by simpa using hj))
  filter_upwards [h] with r hr
  rw [range_cobordismModel]
  intro i
  obtain rfl | rfl : i = j ∨ i = j.rev := by
    fin_cases i <;> fin_cases j <;> decide
  · simpa [hv] using hz i
  · exact hr.le

theorem not_forall_coord_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (hV : finrank ℝ V = k + 1) (L : V →ₗ[ℝ] Model k) (hL : Injective L) :
    ¬∀ v j, coord k j (L v) = 0 := by
  intro h
  set P : Model k →ₗ[ℝ] ℝ × ℝ := (coord k 0).toLinearMap.prod (coord k 1).toLinearMap
    with hP
  have hsurj : Surjective P := fun q => by
    refine ⟨q.1 • axis k 0 + q.2 • axis k 1, ?_⟩
    simp [hP, coord_axis]
  have hker : finrank ℝ (LinearMap.ker P) = k := by
    have := P.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_model, finrank_prod,
      finrank_self] at this
    omega
  have hmem : ∀ v, L v ∈ LinearMap.ker P := fun v => by
    simp [hP, h v 0, h v 1]
  have := LinearMap.finrank_le_finrank_of_injective (f := L.codRestrict _ hmem)
    (fun a b hab => hL (congrArg Subtype.val hab))
  omega

theorem finrank_ker_coord (j : Fin 2) : finrank ℝ (LinearMap.ker (coord k j).toLinearMap) = k + 1 := by
  have hsurj : Surjective (coord k j).toLinearMap := fun r =>
    ⟨r • axis k j, by simp [coord_axis_self]⟩
  have := (coord k j).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_model, finrank_self] at this
  omega

theorem coord_extend_eq_zero_of_isCorner
    (he : e ∈ IsManifold.maximalAtlas (cobordismModel (k + 1)) ∞ W) (hx : x ∈ e.source)
    (hc : IsCorner (n := k + 1) x) (i : Fin 2) :
    coord k i (e.extend (cobordismModel (k + 1)) x) = 0 := by
  set I := cobordismModel (k + 1) with hI
  set e' := chartAt (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) x with he'def
  have hx' : x ∈ e'.source := mem_chart_source _ x
  have he' : e' ∈ IsManifold.maximalAtlas I ∞ W := IsManifold.chart_mem_maximalAtlas x
  have hc0 : ∀ j, coord k j (e'.extend I x) = 0 := by
    have h1 : frontier (range (manifoldModel (k + 1))) =
        {w : Fin (k + 1) → ℝ | w 0 = 0} := by
      have := (isOpenMap_eval (X := fun _ : Fin (k + 1) => ℝ) 0).preimage_frontier_eq_frontier_preimage
        (continuous_apply (A := fun _ : Fin (k + 1) => ℝ) 0) (Ici (0 : ℝ))
      rw [frontier_Ici] at this
      rw [range_manifoldModel]
      exact this.symm
    have h2 := hc.2
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h2
    have h3 := hc.1
    change manifoldModel (k + 1) (e' x).1 ∈ frontier (range (manifoldModel (k + 1))) at h3
    rw [h1] at h3
    intro j
    fin_cases j
    · exact h3
    · exact h2.symm
  by_contra hne
  set z := e.extend I x with hz
  set φ := I.extendCoordChange e e' with hφdef
  have hmem : z ∈ φ.source := extend_mem_extendCoordChange_source hx hx'
  have hφ : ContDiffOn ℝ ∞ φ φ.source := ModelWithCorners.contDiffOn_extendCoordChange he he'
  have hφz : φ z = e'.extend I x := extendCoordChange_apply_extend hx
  have hsn : φ.source ∈ 𝓝[range I] z :=
    ModelWithCorners.extendCoordChange_source_mem_nhdsWithin' (I := I) hx hx'
  have hsub : φ.source ⊆ range I := fun y hy => by
    rw [hφdef] at hy
    simp only [ModelWithCorners.extendCoordChange, PartialEquiv.trans_source,
      PartialEquiv.symm_source] at hy
    exact e.extend_target_subset_range hy.1
  have himage : ∀ y ∈ φ.source, φ y ∈ range I := fun y hy => by
    have := φ.map_source hy
    rw [hφdef] at this ⊢
    simp only [ModelWithCorners.extendCoordChange, PartialEquiv.trans_target] at this
    exact e'.extend_target_subset_range this.1
  have hpos : 0 < coord k i z := lt_of_le_of_ne (hz ▸ coord_extend_nonneg i x) (Ne.symm hne)
  have hinv := ModelWithCorners.isInvertible_fderivWithin_extendCoordChange (n := ∞) (I := I) (by simp) he he' hmem
  have hker : ∀ v ∈ LinearMap.ker (coord k i.rev).toLinearMap, ∀ j,
      coord k j (fderivWithin ℝ φ φ.source z v) = 0 := by
    intro v hv j
    refine fderivWithin_transition_apply_eq_zero
      ((hφ.differentiableOn (by simp)) z hmem) (coord k j) ?_ ?_ (by rw [hφz]; exact hc0 j)
    · have hrange := eventually_add_smul_mem_range (k := k) (z := z) (v := v) (j := i.rev)
        (hsub hmem) (by simpa using hpos) hv
      have hline : Tendsto (fun r : ℝ => z + r • v) (𝓝 0) (𝓝 z) := by
        have : Continuous fun r : ℝ => z + r • v := by fun_prop
        simpa using this.tendsto 0
      exact (tendsto_nhdsWithin_iff.mpr ⟨hline, hrange⟩).eventually hsn
    · refine Eventually.mono self_mem_nhdsWithin fun y hy => ?_
      have := himage y hy
      rw [range_cobordismModel] at this
      exact this j
  refine not_forall_coord_eq_zero (finrank_ker_coord (k := k) i.rev)
    ((fderivWithin ℝ φ φ.source z).toLinearMap.comp
      (LinearMap.ker (coord k i.rev).toLinearMap).subtype)
    (hinv.injective.comp Subtype.val_injective) fun v j => hker v.1 v.2 j

end Total

end Novikov.SmoothCobordism.MorseExistence
