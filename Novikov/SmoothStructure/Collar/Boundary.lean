module

public import Novikov.HomotopySphere.Collar

@[expose] public section

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff

namespace Novikov.Collaring

open Novikov.HomotopySphere
open SmoothCobordism (closedModel)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace (n + 1)) M]

def boundaryPoint (u : Fin n → ℝ) : ManifoldHalfSpace (n + 1) :=
  ⟨Fin.cons 0 u, fun i hi => by
    obtain rfl : i = 0 := Fin.ext hi
    simp⟩

theorem continuous_boundaryPoint : Continuous (boundaryPoint (n := n)) :=
  (continuous_pi fun i => by
    induction i using Fin.cases with
    | zero => exact continuous_const
    | succ i => exact continuous_apply i).subtype_mk _

theorem boundaryPoint_tail {z : ManifoldHalfSpace (n + 1)} (h : z.1 0 = 0) :
    boundaryPoint (Fin.tail z.1) = z := by
  refine Subtype.ext ?_
  change Fin.cons 0 (Fin.tail z.1) = z.1
  funext i
  induction i using Fin.cases with
  | zero => exact h.symm
  | succ i => rfl

theorem manifoldModel_symm_cons (u : Fin n → ℝ) :
    (manifoldModel (n + 1)).symm (Fin.cons 0 u) = boundaryPoint u :=
  (manifoldModel (n + 1)).left_inv (boundaryPoint u)

theorem cons_mem_range (u : Fin n → ℝ) : Fin.cons 0 u ∈ range (manifoldModel (n + 1)) :=
  ⟨boundaryPoint u, rfl⟩

variable [IsManifold (manifoldModel (n + 1)) ∞ M]

theorem isClosed_manifoldBoundary : IsClosed ((manifoldModel (n + 1)).boundary M) := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  set c := chartAt (ManifoldHalfSpace (n + 1)) x with hc
  have cx : x ∈ c.source := mem_chart_source _ x
  have pos : 0 < (c x).1 0 :=
    ((c x).2 0 rfl).lt_of_ne fun h =>
      hx ((mem_boundary_iff_coordinate (chart_mem_atlas _ x) cx).2 h.symm)
  have cont : ContinuousAt (fun y => (c y).1 0) x :=
    ((continuous_apply 0).comp continuous_subtype_val).continuousAt.comp (c.continuousAt cx)
  filter_upwards [c.open_source.mem_nhds cx, cont.eventually (lt_mem_nhds pos)] with y hy h
  exact fun k => h.ne' ((mem_boundary_iff_coordinate (chart_mem_atlas _ x) hy).1 k)

theorem chart_symm_boundaryPoint_mem {c : OpenPartialHomeomorph M (ManifoldHalfSpace (n + 1))}
    (hc : c ∈ atlas (ManifoldHalfSpace (n + 1)) M) {u : Fin n → ℝ}
    (hu : boundaryPoint u ∈ c.target) :
    c.symm (boundaryPoint u) ∈ (manifoldModel (n + 1)).boundary M := by
  refine (mem_boundary_iff_coordinate hc (c.map_target hu)).2 ?_
  rw [c.right_inv hu]
  rfl

def boundaryChart (x : (manifoldModel (n + 1)).boundary M) :
    OpenPartialHomeomorph ((manifoldModel (n + 1)).boundary M) (Fin n → ℝ) :=
  letI c := chartAt (ManifoldHalfSpace (n + 1)) x.1
  haveI hc : c ∈ atlas (ManifoldHalfSpace (n + 1)) M := chart_mem_atlas _ x.1
  letI inv : (Fin n → ℝ) → (manifoldModel (n + 1)).boundary M := fun u =>
    open Classical in
    if h : boundaryPoint u ∈ c.target then
      ⟨c.symm (boundaryPoint u), chart_symm_boundaryPoint_mem hc h⟩ else x
  have val_inv : ∀ u, boundaryPoint u ∈ c.target → (inv u).1 = c.symm (boundaryPoint u) :=
    fun u h => by simp only [inv, dite_eq_left h]
  have z : ∀ b : (manifoldModel (n + 1)).boundary M, b.1 ∈ c.source →
      boundaryPoint (Fin.tail (c b.1).1) = c b.1 := fun b hb =>
    boundaryPoint_tail ((mem_boundary_iff_coordinate hc hb).1 b.2)
  { toFun := fun b => Fin.tail (c b.1).1
    invFun := inv
    source := Subtype.val ⁻¹' c.source
    target := boundaryPoint ⁻¹' c.target
    map_source' := fun b hb => by
      rw [mem_preimage, z b hb]
      exact c.map_source hb
    map_target' := fun u hu => by
      rw [mem_preimage, val_inv u hu]
      exact c.map_target hu
    left_inv' := fun b hb => by
      refine Subtype.ext ?_
      have m : boundaryPoint (Fin.tail (c b.1).1) ∈ c.target := by
        rw [z b hb]
        exact c.map_source hb
      rw [val_inv _ m, z b hb]
      exact c.left_inv hb
    right_inv' := fun u hu => by
      change Fin.tail (c (inv u).1).1 = u
      rw [val_inv u hu, c.right_inv hu]
      exact Fin.tail_cons _ _
    open_source := c.open_source.preimage continuous_subtype_val
    open_target := c.open_target.preimage continuous_boundaryPoint
    continuousOn_toFun := by
      have h : ContinuousOn (fun b : (manifoldModel (n + 1)).boundary M => (c b.1).1)
          (Subtype.val ⁻¹' c.source) :=
        continuous_subtype_val.comp_continuousOn
          (c.continuousOn.comp continuous_subtype_val.continuousOn fun _ h => h)
      exact continuous_id.finTail.comp_continuousOn h
    continuousOn_invFun := by
      refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
      exact (c.continuousOn_symm.comp continuous_boundaryPoint.continuousOn fun _ h => h).congr
        val_inv }

theorem boundaryChart_symm_val (x : (manifoldModel (n + 1)).boundary M) {u : Fin n → ℝ}
    (h : boundaryPoint u ∈ (chartAt (ManifoldHalfSpace (n + 1)) x.1).target) :
    ((boundaryChart x).symm u).1 =
      (chartAt (ManifoldHalfSpace (n + 1)) x.1).symm (boundaryPoint u) := by
  classical
  exact congrArg Subtype.val (dite_eq_left h)

instance boundaryChartedSpace :
    ChartedSpace (Fin n → ℝ) ((manifoldModel (n + 1)).boundary M) where
  atlas := range boundaryChart
  chartAt := boundaryChart
  mem_chart_source x := mem_chart_source (ManifoldHalfSpace (n + 1)) x.1
  chart_mem_atlas x := mem_range_self x

instance boundary_isManifold :
    IsManifold (closedModel n) ∞ ((manifoldModel (n + 1)).boundary M) := by
  refine isManifold_of_contDiffOn (closedModel n) ∞ _ ?_
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  set c := chartAt (ManifoldHalfSpace (n + 1)) x.1 with hc
  set c' := chartAt (ManifoldHalfSpace (n + 1)) y.1 with hc'
  have h := (HasGroupoid.compatible (G := contDiffGroupoid ∞ (manifoldModel (n + 1)))
    (chart_mem_atlas (ManifoldHalfSpace (n + 1)) x.1)
    (chart_mem_atlas (ManifoldHalfSpace (n + 1)) y.1)).1
  rw [← hc, ← hc'] at h
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
    preimage_id_eq, id_eq, Function.comp_id, Function.id_comp]
  have mem : ∀ u ∈ ((boundaryChart x).symm.trans (boundaryChart y)).source,
      boundaryPoint u ∈ (c.symm.trans c').source := by
    intro u hu
    have h1 : boundaryPoint u ∈ c.target := hu.1
    have h2 : ((boundaryChart x).symm u).1 ∈ c'.source := hu.2
    have e : ((boundaryChart x).symm u).1 = c.symm (boundaryPoint u) := boundaryChart_symm_val x h1
    rw [e] at h2
    exact ⟨h1, h2⟩
  have cons : ContDiff ℝ ∞ fun u : Fin n → ℝ => (Fin.cons 0 u : Fin (n + 1) → ℝ) :=
    contDiff_pi.2 fun i => by
      induction i using Fin.cases with
      | zero => exact contDiff_const
      | succ i => exact contDiff_apply ℝ (fun _ => ℝ) i
  have tail : ContDiff ℝ ∞ fun v : Fin (n + 1) → ℝ => Fin.tail v :=
    contDiff_pi.2 fun i => contDiff_apply ℝ (fun _ => ℝ) i.succ
  refine (tail.comp_contDiffOn (h.comp cons.contDiffOn fun u hu => ?_)).congr fun u hu => ?_
  · refine ⟨?_, cons_mem_range u⟩
    rw [mem_preimage, manifoldModel_symm_cons]
    exact mem u hu
  · have e : ((boundaryChart x).symm u).1 = c.symm (boundaryPoint u) :=
      boundaryChart_symm_val x (mem u hu).1
    change Fin.tail (c' ((boundaryChart x).symm u).1).1 =
      Fin.tail (c' (c.symm ((manifoldModel (n + 1)).symm (Fin.cons 0 u)))).1
    rw [e, manifoldModel_symm_cons]

def consEquiv (n : ℕ) : ((Fin n → ℝ) × ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => Fin.cons p.2 p.1
      invFun := fun v => (Fin.tail v, v 0)
      map_add' := fun p q => by
        funext i
        induction i using Fin.cases <;> simp
      map_smul' := fun a p => by
        funext i
        induction i using Fin.cases <;> simp
      left_inv := fun p => by simp
      right_inv := fun v => by simp }

theorem boundary_isSmoothEmbedding :
    Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞
      (Subtype.val : (manifoldModel (n + 1)).boundary M → M) := by
  refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F := ℝ) fun x => ?_, .subtypeVal⟩
  set c := chartAt (ManifoldHalfSpace (n + 1)) x.1 with hc
  refine Manifold.IsImmersionAtOfComplement.mk_of_charts (consEquiv n) (boundaryChart x) c
    (mem_chart_source (Fin n → ℝ) x) (mem_chart_source _ x.1)
    (IsManifold.subset_maximalAtlas (mem_range_self x))
    (IsManifold.chart_mem_maximalAtlas x.1) (fun _ h => h) fun u hu => ?_
  have hu' : boundaryPoint u ∈ c.target := by
    rw [OpenPartialHomeomorph.extend_target] at hu
    exact hu.1
  have e : ((boundaryChart x).symm u).1 = c.symm (boundaryPoint u) := boundaryChart_symm_val x hu'
  change (manifoldModel (n + 1)) (c ((boundaryChart x).symm u).1) = Fin.cons 0 u
  rw [e, c.right_inv hu']
  rfl

end Novikov.Collaring
