module

public import Novikov.SmoothCobordism.Basic
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Normal

universe u

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization)

variable {k : ℕ}

def onFace (u : Fin k → ℝ) : ManifoldHalfSpace (k + 1) :=
  ⟨Fin.cons 0 u, fun i hi => by
    obtain rfl : i = 0 := Fin.ext hi
    exact le_rfl⟩

theorem continuous_onFace : Continuous (onFace : (Fin k → ℝ) → _) :=
  Continuous.subtype_mk (Continuous.finCons (A := fun _ => ℝ) continuous_const continuous_id) _

theorem onFace_tail (y : ManifoldHalfSpace (k + 1)) (h : y.1 0 = 0) : onFace (Fin.tail y.1) = y :=
  Subtype.ext ((congrArg (fun a => (Fin.cons a (Fin.tail y.1) : Fin (k + 1) → ℝ)) h.symm).trans
    (Fin.cons_self_tail y.1))

theorem frontier_range_manifoldModel_succ :
    frontier (range (manifoldModel (k + 1))) = {w : Fin (k + 1) → ℝ | w 0 = 0} := by
  have hr : range (manifoldModel (k + 1)) = (fun w : Fin (k + 1) → ℝ => w 0) ⁻¹' Ici 0 := by
    refine (manifoldModel (k + 1)).target_eq.symm.trans ?_
    exact Set.ext fun w => ⟨fun h => h 0 rfl, fun h i hi => by
      obtain rfl : i = 0 := Fin.ext hi
      exact h⟩
  rw [hr]
  have := (isOpenMap_eval (X := fun _ : Fin (k + 1) => ℝ) 0).preimage_frontier_eq_frontier_preimage
    (continuous_apply (A := fun _ : Fin (k + 1) => ℝ) 0) (Ici (0 : ℝ))
  rw [frontier_Ici] at this
  exact this.symm

section Boundary

variable {V : Type u} [TopologicalSpace V] [ChartedSpace (ManifoldHalfSpace (k + 1)) V]
  [IsManifold (manifoldModel (k + 1)) ∞ V]

theorem mem_boundary_iff_chart {x y : V} (hy : y ∈ (chartAt (ManifoldHalfSpace (k + 1)) x).source) :
    y ∈ (manifoldModel (k + 1)).boundary V ↔
      (chartAt (ManifoldHalfSpace (k + 1)) x y).1 0 = 0 := by
  have h := (manifoldModel (k + 1)).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
    (chart_mem_atlas (ManifoldHalfSpace (k + 1)) x) hy
  change (manifoldModel (k + 1)).IsBoundaryPoint y ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint, h]
  set e := chartAt (ManifoldHalfSpace (k + 1)) x with he
  have hz : e.extend (manifoldModel (k + 1)) y ∈ range (manifoldModel (k + 1)) := mem_range_self _
  change e.extend (manifoldModel (k + 1)) y ∉ interior (e.extend (manifoldModel (k + 1))).target ↔
    e.extend (manifoldModel (k + 1)) y 0 = 0
  have hmem : e.extend (manifoldModel (k + 1)) y ∈ (e.extend (manifoldModel (k + 1))).target :=
    (e.extend (manifoldModel (k + 1))).map_source (by rwa [e.extend_source])
  have htar : e.extend (manifoldModel (k + 1)) y ∈
      interior (e.extend (manifoldModel (k + 1))).target ↔
        e.extend (manifoldModel (k + 1)) y ∈ interior (range (manifoldModel (k + 1))) := by
    refine ⟨fun h => interior_mono e.extend_target_subset_range h, fun h => ?_⟩
    rw [mem_interior_iff_mem_nhds] at h ⊢
    have hn := e.extend_target_mem_nhdsWithin (I := manifoldModel (k + 1)) hy
    rwa [nhdsWithin_eq_nhds.2 h] at hn
  rw [htar]
  have hf : e.extend (manifoldModel (k + 1)) y ∈ frontier (range (manifoldModel (k + 1))) ↔
      e.extend (manifoldModel (k + 1)) y ∉ interior (range (manifoldModel (k + 1))) :=
    ⟨fun h => h.2, fun h => ⟨subset_closure hz, h⟩⟩
  rw [← hf, frontier_range_manifoldModel_succ]
  rfl

abbrev BoundaryPoints (k : ℕ) (V : Type u) [TopologicalSpace V]
    [ChartedSpace (ManifoldHalfSpace (k + 1)) V] : Type u :=
  (manifoldModel (k + 1)).boundary V

theorem onFace_mem (x : V) {u : Fin k → ℝ}
    (hu : onFace u ∈ (chartAt (ManifoldHalfSpace (k + 1)) x).target) :
    (chartAt (ManifoldHalfSpace (k + 1)) x).symm (onFace u) ∈
      (manifoldModel (k + 1)).boundary V := by
  refine (mem_boundary_iff_chart (x := x) ((chartAt (ManifoldHalfSpace (k + 1)) x).map_target
    hu)).2 ?_
  rw [(chartAt (ManifoldHalfSpace (k + 1)) x).right_inv hu]
  rfl

open Classical in
def faceChart (b : BoundaryPoints k V) :
    OpenPartialHomeomorph (BoundaryPoints k V) (Fin k → ℝ) :=
  let e := chartAt (ManifoldHalfSpace (k + 1)) b.1
  { toFun := fun c => Fin.tail (e c.1).1
    invFun := fun u => if h : onFace u ∈ e.target then ⟨e.symm (onFace u), onFace_mem b.1 h⟩ else b
    source := Subtype.val ⁻¹' e.source
    target := onFace ⁻¹' e.target
    map_source' := fun c (hc : c.1 ∈ e.source) => by
      change onFace (Fin.tail (e c.1).1) ∈ e.target
      rw [onFace_tail _ ((mem_boundary_iff_chart hc).1 c.2)]
      exact e.map_source hc
    map_target' := fun u (hu : onFace u ∈ e.target) => by
      rw [dite_eq_left hu]
      exact e.map_target hu
    left_inv' := fun c (hc : c.1 ∈ e.source) => by
      have h₁ : onFace (Fin.tail (e c.1).1) = e c.1 :=
        onFace_tail _ ((mem_boundary_iff_chart hc).1 c.2)
      have h₂ : onFace (Fin.tail (e c.1).1) ∈ e.target := h₁.symm ▸ e.map_source hc
      rw [dite_eq_left h₂]
      refine Subtype.ext ?_
      change e.symm (onFace (Fin.tail (e c.1).1)) = c.1
      rw [h₁, e.left_inv hc]
    right_inv' := fun u (hu : onFace u ∈ e.target) => by
      rw [dite_eq_left hu]
      change Fin.tail (e (e.symm (onFace u))).1 = u
      rw [e.right_inv hu]
      rfl
    open_source := e.open_source.preimage continuous_subtype_val
    open_target := e.open_target.preimage continuous_onFace
    continuousOn_toFun := by
      have h : ContinuousOn (fun c : BoundaryPoints k V => (e c.1).1)
          (Subtype.val ⁻¹' e.source) :=
        continuous_subtype_val.comp_continuousOn
          (e.continuousOn.comp continuous_subtype_val.continuousOn fun c hc => hc)
      exact (continuous_pi fun i : Fin k =>
        continuous_apply (A := fun _ : Fin (k + 1) => ℝ) i.succ).comp_continuousOn h
    continuousOn_invFun := by
      rw [IsInducing.subtypeVal.continuousOn_iff]
      refine (e.continuousOn_symm.comp continuous_onFace.continuousOn fun u hu => hu).congr
        fun u hu => ?_
      change Subtype.val (dite _ _ _) = e.symm (onFace u)
      rw [dite_eq_left (show onFace u ∈ e.target from hu)] }

instance : ChartedSpace (Fin k → ℝ) (BoundaryPoints k V) where
  atlas := range faceChart
  chartAt := faceChart
  mem_chart_source b := mem_chart_source (ManifoldHalfSpace (k + 1)) b.1
  chart_mem_atlas b := mem_range_self b

instance : IsManifold (closedModel k) ∞ (BoundaryPoints k V) := by
  classical
  refine isManifold_of_contDiffOn _ _ _ fun a a' ha ha' => ?_
  obtain ⟨b, rfl⟩ := ha
  obtain ⟨b', rfl⟩ := ha'
  set e := chartAt (ManifoldHalfSpace (k + 1)) b.1 with he
  set e' := chartAt (ManifoldHalfSpace (k + 1)) b'.1 with he'
  have h := (HasGroupoid.compatible (G := contDiffGroupoid ∞ (manifoldModel (k + 1)))
    (chart_mem_atlas (ManifoldHalfSpace (k + 1)) b.1)
    (chart_mem_atlas (ManifoldHalfSpace (k + 1)) b'.1)).1
  rw [← he, ← he'] at h
  have hcons : ContDiff ℝ ∞ fun u : Fin k → ℝ => (Fin.cons 0 u : Fin (k + 1) → ℝ) := by
    refine contDiff_pi.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · exact contDiff_const
    · exact contDiff_pi.1 contDiff_id j
  have htail : ContDiff ℝ ∞ fun w : Fin (k + 1) → ℝ => Fin.tail w :=
    contDiff_pi.2 fun i => contDiff_pi.1 contDiff_id i.succ
  have hsymm : ∀ u : Fin k → ℝ, (manifoldModel (k + 1)).symm (Fin.cons 0 u) = onFace u :=
    fun u => (manifoldModel (k + 1)).left_inv (onFace u)
  have hdom : ∀ u ∈ (closedModel k).symm ⁻¹' ((faceChart b).symm.trans (faceChart b')).source ∩
      range (closedModel k), onFace u ∈ e.target ∧ e.symm (onFace u) ∈ e'.source := by
    rintro u ⟨⟨h₁, h₂⟩, _⟩
    have h₁' : onFace u ∈ e.target := h₁
    refine ⟨h₁', ?_⟩
    change ((faceChart b).symm u).1 ∈ e'.source at h₂
    change Subtype.val (dite _ _ _) ∈ e'.source at h₂
    rwa [dite_eq_left (show onFace u ∈ (chartAt (ManifoldHalfSpace (k + 1)) b.1).target from h₁')]
      at h₂
  refine (htail.comp_contDiffOn (h.comp hcons.contDiffOn fun u hu => ?_)).congr fun u hu => ?_
  · obtain ⟨h₁, h₂⟩ := hdom u hu
    refine ⟨?_, ⟨onFace u, rfl⟩⟩
    rw [mem_preimage, hsymm]
    exact ⟨h₁, h₂⟩
  · obtain ⟨h₁, h₂⟩ := hdom u hu
    change Fin.tail (e' ((faceChart b).symm u).1).1 =
      Fin.tail ((manifoldModel (k + 1)) (e' (e.symm ((manifoldModel (k + 1)).symm
        (Fin.cons 0 u)))))
    have h₃ : ((faceChart b).symm u).1 = e.symm (onFace u) := by
      change Subtype.val (dite _ _ _) = _
      rw [dite_eq_left (show onFace u ∈ (chartAt (ManifoldHalfSpace (k + 1)) b.1).target from h₁)]
    rw [h₃, hsymm]
    rfl

theorem isSmoothEmbedding_boundary [T2Space V] [CompactSpace V] :
    Manifold.IsSmoothEmbedding (closedModel k) (manifoldModel (k + 1)) ∞
      (Subtype.val : BoundaryPoints k V → V) := by
  classical
  refine ⟨?_, IsEmbedding.subtypeVal⟩
  refine Manifold.IsImmersionOfComplement.isImmersion (F := ℝ) fun b => ?_
  set e := chartAt (ManifoldHalfSpace (k + 1)) b.1 with he
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
    continuous_subtype_val.continuousAt
    ((ContinuousLinearEquiv.prodComm ℝ (Fin k → ℝ) ℝ).trans
      (LinearEquiv.toContinuousLinearEquiv (Fin.consLinearEquiv ℝ fun _ : Fin (k + 1) => ℝ)))
    (faceChart b) e (mem_chart_source (ManifoldHalfSpace (k + 1)) b.1)
    (mem_chart_source (ManifoldHalfSpace (k + 1)) b.1)
    (IsManifold.chart_mem_maximalAtlas (I := closedModel k) (n := ∞) b)
    (IsManifold.chart_mem_maximalAtlas b.1) fun u hu => ?_
  have hu' : onFace u ∈ e.target := by
    rw [OpenPartialHomeomorph.extend_target] at hu
    exact hu.1
  change (manifoldModel (k + 1)) (e ((faceChart b).symm u).1) = Fin.cons 0 u
  have h₃ : ((faceChart b).symm u).1 = e.symm (onFace u) := by
    change Subtype.val (dite _ _ _) = _
    rw [dite_eq_left (show onFace u ∈ (chartAt (ManifoldHalfSpace (k + 1)) b.1).target from hu')]
  rw [h₃, e.right_inv hu']
  rfl

end Boundary

theorem exists_boundaryManifold (V : CompactManifold.{u} (manifoldModel (k + 1))) :
    ∃ B : CompactManifold.{u} (closedModel k), Nonempty (BoundaryParametrization B V) := by
  have hc : IsClosed ((manifoldModel (k + 1)).boundary V) :=
    (manifoldModel (k + 1)).isClosed_boundary (M := V) (n := ∞) (by simp)
  have : CompactSpace (BoundaryPoints k V.carrier) := isCompact_iff_compactSpace.1 hc.isCompact
  let B : CompactManifold.{u} (closedModel k) := { carrier := BoundaryPoints k V.carrier }
  exact ⟨B, ⟨⟨Subtype.val, isSmoothEmbedding_boundary, Subtype.range_coe⟩⟩⟩

end Novikov.WallSurgery.Normal
