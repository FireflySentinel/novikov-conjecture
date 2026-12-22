module

public import Novikov.WallSurgery.Odd.LagrangianEvenTraceCover

@[expose] public section

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.WallSurgery.Normal
open Novikov.SmoothCobordism
open WithLp

universe u v

section Trace

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (2 * k + 1))}
  {B : CompactManifold.{u} (closedModel (2 * k))} {T : SurgeryTube V (k + 1) k} {s : Surgery T V'}
  {c : RelativeCobordism V V' B} (τ : SurgeryTrace T s c)

attribute [local irreducible] bodyMap

theorem traceCollar_mem_boundary (x : V) (t : unitInterval) :
    traceCollar τ (x, t) ∈ (cobordismModel (2 * k + 1)).boundary c.total ↔
      t = 0 ∨ x ∈ (manifoldModel (2 * k + 1)).boundary V ∨
        (t = 1 ∧ x ∉ openTubes fun _ : Fin 1 => tubeMap T) := by
  have hbd_prod : ∀ z : V × unitInterval,
      z ∈ ((manifoldModel (2 * k + 1)).prod (𝓡∂ 1)).boundary (V × unitInterval) ↔
        z.2 ∈ ({⊥, ⊤} : Set unitInterval) ∨ (manifoldModel (2 * k + 1)).IsBoundaryPoint z.1 := by
    intro z
    rw [ModelWithCorners.boundary_prod, boundary_Icc]
    exact ⟨fun hz => hz.imp (fun hz => hz.2) (fun hz => hz.1),
      fun hz => hz.imp (fun hz => ⟨mem_univ _, hz⟩) (fun hz => ⟨hz, mem_univ _⟩)⟩
  have hbd_old : ∀ a : τ.tube.complement,
      τ.handle.old a ∈ (cobordismModel (2 * k + 1)).boundary c.total ↔
        (show V × unitInterval from a.1) ∈
          ((manifoldModel (2 * k + 1)).prod (𝓡∂ 1)).boundary (V × unitInterval) := by
    intro a
    refine ((τ.handle.old_isSmoothOpenEmbedding.isLocalDiffeomorph a).isBoundaryPoint_iff
      (by simp)).symm.trans ?_
    exact (cobordismModel (2 * k + 1)).isBoundaryPoint_iff_isBoundaryPoint_val
  have tubes : ∀ y, y ∈ openTubes (fun _ : Fin 1 => tubeMap T) ↔
      ∃ a b, ‖b‖ < 1 ∧ T.toFun (a, b) = y := by
    intro y
    constructor
    · intro h
      obtain ⟨i, ⟨a, b⟩, ⟨-, hb⟩, e⟩ := mem_iUnion.1 h
      exact ⟨a, b, mem_ball_zero_iff.1 hb, e⟩
    · rintro ⟨a, b, hb, e⟩
      exact mem_iUnion.2 ⟨0, (a, b), ⟨mem_univ _, mem_ball_zero_iff.2 hb⟩, e⟩
  refine (hbd_old _).trans ?_
  change cylinderPush τ (x, t) ∈ ((manifoldModel (2 * k + 1)).prod (𝓡∂ 1)).boundary
    (V × unitInterval) ↔ _
  by_cases h : (x, t) ∈ range (cylinderChart τ)
  swap
  · rw [cylinderPush_of_notMem τ h, hbd_prod]
    have out : t = 1 → x ∉ openTubes fun _ : Fin 1 => tubeMap T := by
      intro ht hx
      obtain ⟨a, b, -, e⟩ := (tubes x).1 hx
      refine h ⟨(a, halfPack 0 le_rfl b), ?_⟩
      rw [cylinderChart_halfPack_zero, e, ht]
    constructor
    · rintro ((h0 | h1) | hx)
      · exact Or.inl h0
      · exact Or.inr (Or.inr ⟨h1, out h1⟩)
      · exact Or.inr (Or.inl hx)
    · rintro (h0 | hx | ⟨h1, -⟩)
      · exact Or.inl (Or.inl h0)
      · exact Or.inr hx
      · exact Or.inl (Or.inr h1)
  obtain ⟨⟨a, v⟩, hv⟩ := h
  have hA : IsLocalDiffeomorph ((𝓡 (k + 1 - 1)).prod (manifoldModel (k + 2)))
      (cobordismModel (2 * k + 1)) ∞ τ.tube.toFun := τ.tube.isSmoothOpenEmbedding.isLocalDiffeomorph
  have hbd_chart : ∀ u : ManifoldHalfSpace (k + 2),
      cylinderChart τ (a, u) ∈
          ((manifoldModel (2 * k + 1)).prod (𝓡∂ 1)).boundary (V × unitInterval) ↔
        u.1 0 = 0 := by
    intro u
    refine ((hA (a, u)).isBoundaryPoint_iff (by simp)).symm.trans ?_
    change (a, u) ∈ ((𝓡 (k + 1 - 1)).prod (manifoldModel (k + 2))).boundary
      (HandleSphere (k + 1) × ManifoldHalfSpace (k + 2)) ↔ _
    rw [ModelWithCorners.boundary_of_boundaryless_left]
    exact ⟨fun hz => (mem_boundary_halfSpace u).1 hz.2,
      fun hz => ⟨mem_univ _, (mem_boundary_halfSpace u).2 hz⟩⟩
  rw [← hv, cylinderPush_chart, hbd_chart, halfPush_apply_zero_eq_zero]
  rw [cylinderChart_apply] at hv
  obtain ⟨hx, ht⟩ := Prod.ext_iff.1 hv
  change T.toFun (a, halfTail v) = x at hx
  change collarTime (v.1 0) (v.2 0 rfl) = t at ht
  have t0 : t ≠ 0 := by
    intro h0
    have h := half_lt_collarTime (v.1 0) (v.2 0 rfl)
    rw [ht, h0] at h
    norm_num at h
  have xi : x ∉ (manifoldModel (2 * k + 1)).boundary V := fun hb =>
    (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hb
      (by
        rw [← hx]
        exact isInteriorPoint_tube (a, halfTail v))
  have t1 : t = 1 ↔ v.1 0 = 0 := by
    have h0 : 0 ≤ v.1 0 := v.2 0 rfl
    have hpos : (0 : ℝ) < 2 * (1 + v.1 0) := by linarith
    rw [← ht, Subtype.ext_iff]
    change 1 - v.1 0 / (2 * (1 + v.1 0)) = 1 ↔ _
    rw [sub_eq_self, div_eq_zero_iff, or_iff_left hpos.ne']
  have xu : x ∈ openTubes (fun _ : Fin 1 => tubeMap T) ↔ ‖halfTail v‖ < 1 := by
    rw [tubes]
    constructor
    · rintro ⟨a', b, hb, e⟩
      have h := T.isSmoothOpenEmbedding.isOpenEmbedding.injective (e.trans hx.symm)
      have h2 := congrArg Prod.snd h
      change b = halfTail v at h2
      rwa [← h2]
    · exact fun hb => ⟨a, halfTail v, hb, hx⟩
  rw [or_iff_right t0, or_iff_right xi, t1, xu, not_lt]

end Trace

theorem exists_handlePresentation_of_surgeryTrace {k : ℕ}
    {V V' : CompactManifold.{u} (manifoldModel (2 * k + 1))}
    {B : CompactManifold.{u} (closedModel (2 * k))} {T : SurgeryTube V (k + 1) k}
    {s : Surgery T V'} {c : RelativeCobordism V V' B} (τ : SurgeryTrace T s c) :
    ∃ H : HandlePresentation c.total (fun _ : Fin 1 => tubeMap T),
      (∀ x, H.collar (x, 0) = c.lower x) ∧
        ∀ a : T.complement, a.1 ∉ range T.toFun → c.upper (s.old a) = H.collar (a.1, 1) := by
  have low : ∀ x : V, ((0 : unitInterval) : ℝ) ≤ 1 / 2 := fun _ => by norm_num
  refine ⟨{
    collar := traceCollar τ
    handle := fun _ => traceHandle τ
    collar_injective := fun w w' e => injective_cylinderPush τ (congrArg Subtype.val
      (τ.handle.old_isSmoothOpenEmbedding.isOpenEmbedding.injective e))
    handle_injective := fun _ => injective_traceHandle τ
    handle_disjoint := fun i j h => absurd (Subsingleton.elim i j) h
    handle_eq_collar := fun _ => traceHandle_eq_collar τ
    covers := by
      rw [iUnion_const]
      exact range_traceCollar_union_range_traceHandle τ
    collar_mem_boundary := traceCollar_mem_boundary τ
    handle_mem_boundary := fun _ p => (bodyMap_mem_boundary τ (traceArg p).1 (traceArg p).2).trans
      (norm_discShrink_eq_one (mem_closedBall_zero_iff.1 p.2.2)) }, fun x => ?_, fun a ha => ?_⟩
  · have e : cylinderPush τ (x, 0) = (x, 0) := cylinderPush_of_le_half τ x (low x)
    have hm : (show (cylinder V).carrier from (x, (0 : unitInterval))) ∈ τ.tube.complement :=
      by
        have h := cylinderPush_mem_complement τ (x, 0)
        rwa [e] at h
    exact (congrArg τ.handle.old (Subtype.ext e)).trans (τ.lower_eq x hm).symm
  · have e : cylinderPush τ (a.1, 1) = (a.1, 1) := cylinderPush_of_notMem_range τ ha 1
    have hm : (show (cylinder V).carrier from (a.1, (1 : unitInterval))) ∈ τ.tube.complement :=
      by
        have h := cylinderPush_mem_complement τ (a.1, 1)
        rwa [e] at h
    exact (τ.upper_old a hm).trans (congrArg τ.handle.old (Subtype.ext e.symm))

end Novikov.WallSurgery.Odd
