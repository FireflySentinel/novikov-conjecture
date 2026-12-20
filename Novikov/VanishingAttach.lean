module

public import Novikov.VanishingCube

@[expose] public section

noncomputable section

open scoped Classical
open Set Filter Topology Metric

namespace Novikov.Cut

variable {Y P : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [Fintype P]

structure CellAttachment (Y P : Type*) [TopologicalSpace Y] where
  previous : Set Y
  previous_closed : IsClosed previous
  coord : P→Type
  [finiteCoord : ∀ p, Fintype (coord p)]
  chart : ∀ p, C(Cube (coord p),Y)
  boundary : ∀ p (x : Cube (coord p)), ‖x.val‖=1 → chart p x∈previous
  interior : ∀ p (x : Cube (coord p)), ‖x.val‖<1 → chart p x∉previous
  interior_unique : ∀ p q (x : Cube (coord p)) (y : Cube (coord q)),
    ‖x.val‖<1 → ‖y.val‖<1 → chart p x=chart q y → (⟨p,x⟩ : Σ k, Cube (coord k))=⟨q,y⟩

attribute [instance] CellAttachment.finiteCoord

namespace CellAttachment

variable (D : CellAttachment Y P)

def attached : Set Y := D.previous ∪ ⋃ p, Set.range (D.chart p)

omit [CompactSpace Y] [T2Space Y] [Fintype P] in
theorem previous_subset_attached : D.previous⊆D.attached := Set.subset_union_left

omit [CompactSpace Y] [T2Space Y] [Fintype P] in
theorem chart_mem_attached (p : P) (x : Cube (D.coord p)) : D.chart p x∈D.attached :=
  Or.inr (Set.mem_iUnion.mpr ⟨p,Set.mem_range_self x⟩)

omit [CompactSpace Y] [T2Space Y] [Fintype P] in
theorem cube_mem_norm (p : P) (x : Cube (D.coord p)) : ‖x.val‖≤1 := by
  have h : dist x.val 0 ≤ (1:ℝ) := x.property
  rwa [dist_zero_right] at h

omit [CompactSpace Y] [T2Space Y] [Fintype P] in
theorem chart_interior_iff (p : P) (x : Cube (D.coord p)) : D.chart p x∉D.previous ↔ ‖x.val‖<1 := by
  constructor
  · intro h
    exact lt_of_le_of_ne (D.cube_mem_norm p x) (fun he=>h (D.boundary p x he))
  · exact D.interior p x

def inclusion : D.previous→D.attached := Set.inclusion D.previous_subset_attached

def chartIn (p : P) : Cube (D.coord p)→D.attached := fun x=>⟨D.chart p x,D.chart_mem_attached p x⟩

omit [CompactSpace Y] [T2Space Y] [Fintype P] in
theorem chartIn_continuous (p : P) : Continuous (D.chartIn p) := (D.chart p).continuous.subtype_mk _

def gluingMap : D.previous ⊕ (Σ p, Cube (D.coord p)) → D.attached :=
  Sum.elim D.inclusion (fun px=>D.chartIn px.1 px.2)

omit [CompactSpace Y] [T2Space Y] [Fintype P] in
theorem gluingMap_continuous : Continuous D.gluingMap := by
  apply continuous_sum_dom.mpr
  constructor
  · exact continuous_inclusion D.previous_subset_attached
  · apply continuous_sigma_iff.mpr
    exact D.chartIn_continuous

omit [CompactSpace Y] [T2Space Y] [Fintype P] in
theorem gluingMap_surjective : Function.Surjective D.gluingMap := by
  intro y
  rcases y.property with h|h
  · exact ⟨Sum.inl ⟨y.val,h⟩,Subtype.ext rfl⟩
  · obtain ⟨p,x,hx⟩ := Set.mem_iUnion.mp h
    exact ⟨Sum.inr ⟨p,x⟩,Subtype.ext hx⟩

theorem gluingMap_quotient : IsQuotientMap D.gluingMap := by
  let _ : CompactSpace D.previous := isCompact_iff_compactSpace.mp D.previous_closed.isCompact
  let _ (p : P) : CompactSpace (Cube (D.coord p)) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact IsQuotientMap.of_surjective_continuous D.gluingMap_surjective D.gluingMap_continuous

def gluingMapC : C(D.previous ⊕ (Σ p, Cube (D.coord p)),D.attached) :=
  ⟨D.gluingMap,D.gluingMap_continuous⟩

theorem gluingMapC_quotient : IsQuotientMap (D.gluingMapC : _→_) := D.gluingMap_quotient

section Extend

variable {E : Type*} [TopologicalSpace E]

def patchFunctions (f : C(D.previous,E)) (b : ∀ p, C(Cube (D.coord p),E)) :
    D.previous ⊕ (Σ p, Cube (D.coord p))→E := Sum.elim f (fun px=>b px.1 px.2)

omit [CompactSpace Y] [T2Space Y] [Fintype P] in
theorem patchFunctions_continuous (f : C(D.previous,E)) (b : ∀ p, C(Cube (D.coord p),E)) :
    Continuous (D.patchFunctions f b) := by
  apply continuous_sum_dom.mpr
  exact ⟨f.continuous,continuous_sigma_iff.mpr fun p=>(b p).continuous⟩

omit [CompactSpace Y] [T2Space Y] [Fintype P] in
theorem patchFunctions_fiber (f : C(D.previous,E)) (b : ∀ p, C(Cube (D.coord p),E))
    (hb : ∀ p (x : Cube (D.coord p)) (h : D.chart p x∈D.previous), b p x=f ⟨D.chart p x,h⟩)
    (u v : D.previous ⊕ (Σ p, Cube (D.coord p))) (h : D.gluingMap u=D.gluingMap v) :
    D.patchFunctions f b u = D.patchFunctions f b v := by
  rcases u with x|⟨p,x⟩ <;> rcases v with y|⟨q,y⟩
  · have he : x=y := Subtype.ext (congrArg (fun a : D.attached=>a.val) h)
    simp [he]
  · have he : x.val=D.chart q y := congrArg (fun a : D.attached=>a.val) h
    have h' : D.chart q y∈D.previous := he ▸ x.property
    change f x=b q y
    rw [hb q y h']
    exact congrArg f (Subtype.ext he)
  · have he : D.chart p x=y.val := congrArg (fun a : D.attached=>a.val) h
    have h' : D.chart p x∈D.previous := he.symm ▸ y.property
    change b p x=f y
    rw [hb p x h']
    exact congrArg f (Subtype.ext he)
  · have he : D.chart p x=D.chart q y := congrArg (fun a : D.attached=>a.val) h
    by_cases hp : D.chart p x∈D.previous
    · have hq : D.chart q y∈D.previous := he ▸ hp
      change b p x=b q y
      rw [hb p x hp,hb q y hq]
      exact congrArg f (Subtype.ext he)
    · have hq : D.chart q y∉D.previous := fun hq=>hp (he.symm ▸ hq)
      have hEq := D.interior_unique p q x y ((D.chart_interior_iff p x).mp hp) ((D.chart_interior_iff q y).mp hq) he
      exact congrArg (fun a : Σ p, Cube (D.coord p)=>b a.1 a.2) hEq

def patch (f : C(D.previous,E)) (b : ∀ p, C(Cube (D.coord p),E))
    (hb : ∀ p (x : Cube (D.coord p)) (h : D.chart p x∈D.previous), b p x=f ⟨D.chart p x,h⟩) : C(D.attached,E) :=
  D.gluingMapC_quotient.lift ⟨D.patchFunctions f b,D.patchFunctions_continuous f b⟩ (fun _ _ h => D.patchFunctions_fiber f b hb _ _ h)

theorem patch_old (f : C(D.previous,E)) (b : ∀ p, C(Cube (D.coord p),E))
    (hb : ∀ p (x : Cube (D.coord p)) (h : D.chart p x∈D.previous), b p x=f ⟨D.chart p x,h⟩)
    (x : D.previous) : D.patch f b hb (D.inclusion x)=f x := by
  change D.patch f b hb (D.gluingMap (Sum.inl x))=D.patchFunctions f b (Sum.inl x)
  have H : (D.patch f b hb).comp D.gluingMapC =
      (⟨D.patchFunctions f b,D.patchFunctions_continuous f b⟩ : C(D.previous ⊕ (Σ p, Cube (D.coord p)),E)) :=
    D.gluingMapC_quotient.lift_comp _ _
  simpa only [ContinuousMap.comp_apply,ContinuousMap.coe_mk,gluingMapC] using DFunLike.congr_fun H (Sum.inl x)

theorem patch_cell (f : C(D.previous,E)) (b : ∀ p, C(Cube (D.coord p),E))
    (hb : ∀ p (x : Cube (D.coord p)) (h : D.chart p x∈D.previous), b p x=f ⟨D.chart p x,h⟩)
    (p : P) (x : Cube (D.coord p)) : D.patch f b hb (D.chartIn p x)=b p x := by
  change D.patch f b hb (D.gluingMap (Sum.inr ⟨p,x⟩))=D.patchFunctions f b (Sum.inr ⟨p,x⟩)
  have H : (D.patch f b hb).comp D.gluingMapC =
      (⟨D.patchFunctions f b,D.patchFunctions_continuous f b⟩ : C(D.previous ⊕ (Σ p, Cube (D.coord p)),E)) :=
    D.gluingMapC_quotient.lift_comp _ _
  simpa only [ContinuousMap.comp_apply,ContinuousMap.coe_mk,gluingMapC] using DFunLike.congr_fun H (Sum.inr ⟨p,x⟩)

end Extend

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def boundaryMap (p : P) : CubeBoundary (D.coord p)→D.previous :=
  fun x=>⟨D.chart p ⟨x.val,by have h := x.property; rw [Metric.mem_sphere] at h; exact h.le⟩,
    D.boundary p _ (by simp)⟩

omit [CompactSpace Y] [T2Space Y] [Fintype P] in
theorem boundaryMap_continuous (p : P) : Continuous (D.boundaryMap p) := by
  apply Continuous.subtype_mk
  exact (D.chart p).continuous.comp (continuous_subtype_val.subtype_mk _)

def radialOnCell (f : C(D.previous,E)) (p : P) : C(Cube (D.coord p),E) :=
  let b : C(CubeBoundary (D.coord p),E) := ⟨fun x=>f (D.boundaryMap p x),f.continuous.comp (D.boundaryMap_continuous p)⟩
  ⟨fun x=>extendRadial b x.val,(extendRadial_continuous b).comp continuous_subtype_val⟩

omit [CompactSpace Y] [T2Space Y] [Fintype P] in
theorem radialOnCell_old (f : C(D.previous,E)) (p : P) (x : Cube (D.coord p))
    (h : D.chart p x∈D.previous) : D.radialOnCell f p x=f ⟨D.chart p x,h⟩ := by
  have hn : ‖x.val‖=1 := le_antisymm (D.cube_mem_norm p x) (le_of_not_gt fun hx=>D.interior p x hx h)
  let u : CubeBoundary (D.coord p) := ⟨x.val,by simpa [Metric.mem_sphere,dist_zero_right] using hn⟩
  change extendRadial ⟨fun x=>f (D.boundaryMap p x),_⟩ u.val = _
  exact extendRadial_boundary _ u

def extend (f : C(D.previous,E)) : C(D.attached,E) := D.patch f (D.radialOnCell f) (D.radialOnCell_old f)

theorem extend_old (f : C(D.previous,E)) (x : D.previous) : D.extend f (D.inclusion x)=f x :=
  D.patch_old f _ _ x

theorem extend_cell (f : C(D.previous,E)) (p : P) (x : Cube (D.coord p)) :
    D.extend f (D.chartIn p x)=D.radialOnCell f p x := D.patch_cell f _ _ p x

theorem extend_cell_mem (f : C(D.previous,E)) (p : P) (S : Submodule ℝ E)
    (h : ∀ x, f (D.boundaryMap p x)∈S) (x : Cube (D.coord p)) : D.extend f (D.chartIn p x)∈S := by
  rw [D.extend_cell]
  change extendRadial ⟨fun x=>f (D.boundaryMap p x),_⟩ x.val∈S
  unfold extendRadial
  split
  · exact S.zero_mem
  · exact S.smul_mem _ (h _)

end Normed

end CellAttachment
end Novikov.Cut
