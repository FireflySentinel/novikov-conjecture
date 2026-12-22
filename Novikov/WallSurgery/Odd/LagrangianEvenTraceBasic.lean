module

public import Novikov.WallSurgery.Odd.LagrangianEvenDefs

@[expose] public section

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.WallSurgery.Normal
open Novikov.SmoothCobordism

universe u v

def openTubes {k : ℕ} {M : Type u} [TopologicalSpace M] {ι : Type}
    (g : ι → C(HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)), M)) : Set M :=
  ⋃ i, g i '' (univ ×ˢ ball 0 1)

structure HandlePresentation {k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace (2 * k + 1)) M] (W : Type u) [TopologicalSpace W]
    [ChartedSpace (ModelProd (ManifoldHalfSpace (2 * k + 1)) (EuclideanHalfSpace 1)) W]
    {ι : Type} (g : ι → C(HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)), M)) where
  collar : C(M × unitInterval, W)
  handle : ι → C(handleDisc k × handleDisc k, W)
  collar_injective : Injective collar
  handle_injective : ∀ i, Injective (handle i)
  handle_disjoint : Pairwise fun i j => Disjoint (range (handle i)) (range (handle j))
  handle_eq_collar : ∀ (i : ι) (p : handleDisc k × handleDisc k) (x : M) (t : unitInterval),
    handle i p = collar (x, t) ↔
      t = 1 ∧ ∃ s : HandleSphere (k + 1), s.1 = p.1.1 ∧ x = g i (s, p.2.1)
  covers : range collar ∪ ⋃ i, range (handle i) = univ
  collar_mem_boundary : ∀ (x : M) (t : unitInterval),
    collar (x, t) ∈ (cobordismModel (2 * k + 1)).boundary W ↔
      t = 0 ∨ x ∈ (manifoldModel (2 * k + 1)).boundary M ∨ (t = 1 ∧ x ∉ openTubes g)
  handle_mem_boundary : ∀ (i : ι) (p : handleDisc k × handleDisc k),
    handle i p ∈ (cobordismModel (2 * k + 1)).boundary W ↔ ‖p.2.1‖ = 1

namespace HandlePresentation

variable {k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace (2 * k + 1)) M]
  {W : Type u} [TopologicalSpace W]
  [ChartedSpace (ModelProd (ManifoldHalfSpace (2 * k + 1)) (EuclideanHalfSpace 1)) W]
  {ι κ : Type} {g : ι → C(HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)), M)}

def reindex (H : HandlePresentation W g) (e : κ ≃ ι) : HandlePresentation W (fun i => g (e i)) where
  collar := H.collar
  handle i := H.handle (e i)
  collar_injective := H.collar_injective
  handle_injective i := H.handle_injective (e i)
  handle_disjoint _ _ h := H.handle_disjoint (e.injective.ne h)
  handle_eq_collar i := H.handle_eq_collar (e i)
  covers := by
    rw [e.surjective.iUnion_comp fun i => range (H.handle i)]
    exact H.covers
  collar_mem_boundary x t := by
    have h : openTubes (fun i => g (e i)) = openTubes g :=
      e.surjective.iUnion_comp fun i => g i '' (univ ×ˢ ball 0 1)
    rw [h]
    exact H.collar_mem_boundary x t
  handle_mem_boundary i := H.handle_mem_boundary (e i)

theorem boundary_eq (H : HandlePresentation W g) :
    (cobordismModel (2 * k + 1)).boundary W =
      range (fun x => H.collar (x, 0)) ∪
        H.collar '' ((manifoldModel (2 * k + 1)).boundary M ×ˢ univ) ∪
        H.collar '' {q | q.2 = 1 ∧ q.1 ∉ ⋃ i, g i '' (univ ×ˢ ball 0 1)} ∪
        ⋃ i, H.handle i '' {p | ‖p.2.1‖ = 1} := by
  ext w
  constructor
  · intro hw
    have hc : w ∈ range H.collar ∪ ⋃ i, range (H.handle i) := H.covers ▸ mem_univ w
    rcases hc with ⟨⟨x, t⟩, rfl⟩ | hc
    · rcases (H.collar_mem_boundary x t).1 hw with h | h | ⟨h, h'⟩
      · subst h
        exact Or.inl (Or.inl (Or.inl ⟨x, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨(x, t), ⟨h, mem_univ _⟩, rfl⟩))
      · exact Or.inl (Or.inr ⟨(x, t), ⟨h, h'⟩, rfl⟩)
    · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hc
      exact Or.inr (mem_iUnion.2 ⟨i, p, (H.handle_mem_boundary i p).1 hw, rfl⟩)
  · rintro (((⟨x, rfl⟩ | ⟨⟨x, t⟩, ⟨h, -⟩, rfl⟩) | ⟨⟨x, t⟩, ⟨h, h'⟩, rfl⟩) | hw)
    · exact (H.collar_mem_boundary x 0).2 (Or.inl rfl)
    · exact (H.collar_mem_boundary x t).2 (Or.inr (Or.inl h))
    · exact (H.collar_mem_boundary x t).2 (Or.inr (Or.inr ⟨h, h'⟩))
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hw
      exact (H.handle_mem_boundary i p).2 hp

end HandlePresentation

def HandlePresentation.toHandleTrace {k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace (2 * k + 1)) M] {Y : Type v} [TopologicalSpace Y]
    {φ : C(M, Y)} {ξ : ProjectionBundle Y} {ι : Type}
    {g : ι → C(HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)), M)}
    {total : CompactManifold.{u} (cobordismModel (2 * k + 1))} (H : HandlePresentation total g)
    (map : C(total, Y)) (stab : ℕ)
    (framing : StableFraming (cobordismModel (2 * k + 1)) (ξ.pullback map) stab)
    (h : ∀ x, map (H.collar (x, 0)) = φ x) : HandleTrace.{u} φ ξ g where
  total := total
  map := map
  stab := stab
  framing := framing
  collar := H.collar
  handle := H.handle
  map_collar := h
  collar_injective := H.collar_injective
  handle_injective := H.handle_injective
  handle_disjoint := H.handle_disjoint
  handle_eq_collar := H.handle_eq_collar
  covers := H.covers
  boundary_eq := H.boundary_eq

end Novikov.WallSurgery.Odd
