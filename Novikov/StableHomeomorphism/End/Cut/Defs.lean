module

public import Novikov.SmoothCobordism.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

@[expose] public section

noncomputable section

open Set Function Topology
open Novikov.SmoothCobordism
open scoped Manifold ContDiff

namespace Novikov.EndCollar

universe u

variable {m : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (Fin (m + 2) → ℝ) W]

structure Cut (m : ℕ) (W : Type u) [TopologicalSpace W] [ChartedSpace (Fin (m + 2) → ℝ) W] where
  S : CompactManifold.{u} (closedModel (m + 1))
  map : S × ℝ → W
  smooth : IsSmoothOpenEmbedding ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) (closedModel (m + 2)) map
  side : Set W
  isClosed : IsClosed side
  preimage_side : map ⁻¹' side = univ ×ˢ Ici (0 : ℝ)
  frontier_side : frontier side = range fun s => map (s, 0)

namespace Cut

variable (c : Cut m W)

def coside : Set W := (interior c.side)ᶜ

def level : Set W := range fun s => c.map (s, 0)

theorem isClosed_coside : IsClosed c.coside := isOpen_interior.isClosed_compl

theorem mem_side (s : c.S) (t : ℝ) : c.map (s, t) ∈ c.side ↔ 0 ≤ t := by
  change (s, t) ∈ c.map ⁻¹' c.side ↔ _
  rw [c.preimage_side]
  simp

theorem mem_interior_side (s : c.S) (t : ℝ) : c.map (s, t) ∈ interior c.side ↔ 0 < t := by
  change (s, t) ∈ c.map ⁻¹' interior c.side ↔ _
  rw [c.smooth.isOpenEmbedding.isOpenMap.preimage_interior_eq_interior_preimage
    c.smooth.isOpenEmbedding.continuous, c.preimage_side, interior_prod_eq, interior_univ,
    interior_Ici]
  simp

theorem mem_coside (s : c.S) (t : ℝ) : c.map (s, t) ∈ c.coside ↔ t ≤ 0 :=
  (not_congr (c.mem_interior_side s t)).trans not_lt

theorem level_subset_side : c.level ⊆ c.side := by
  rintro _ ⟨s, rfl⟩
  exact (c.mem_side s 0).2 le_rfl

theorem level_subset_coside : c.level ⊆ c.coside := by
  rintro _ ⟨s, rfl⟩
  exact (c.mem_coside s 0).2 le_rfl

theorem mem_level {x : W} (h : x ∈ c.side) (h' : x ∈ c.coside) : x ∈ c.level := by
  rw [level, ← c.frontier_side, c.isClosed.frontier_eq]
  exact ⟨h, h'⟩

theorem side_union_coside : c.side ∪ c.coside = univ := by
  refine eq_univ_of_forall fun x => ?_
  by_cases h : x ∈ interior c.side
  · exact Or.inl (interior_subset h)
  · exact Or.inr h

theorem continuous_level : Continuous fun s => c.map (s, 0) :=
  c.smooth.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const)

theorem injective_level : Injective fun s => c.map (s, 0) := fun _ _ h =>
  congrArg Prod.fst (c.smooth.isOpenEmbedding.injective h)

def toSide : C(c.S, c.side) :=
  ⟨fun s => ⟨c.map (s, 0), (c.mem_side s 0).2 le_rfl⟩, c.continuous_level.subtype_mk _⟩

def toCoside : C(c.S, c.coside) :=
  ⟨fun s => ⟨c.map (s, 0), (c.mem_coside s 0).2 le_rfl⟩, c.continuous_level.subtype_mk _⟩

structure IsHomotopyCut : Prop where
  side_equiv : ∃ e : ContinuousMap.HomotopyEquiv c.S c.side, e.toFun = c.toSide
  coside_equiv : ∃ e : ContinuousMap.HomotopyEquiv c.S c.coside, e.toFun = c.toCoside

end Cut

def Cut.sideLevel (c : Cut m W) : Set c.side := Subtype.val ⁻¹' c.level

def Cut.IsEnd (c : Cut m W) (p : W → ℝ) (r : ℝ) : Prop :=
  c.side ⊆ {x | r ≤ p x} ∧ ∃ b : ℝ, {x | b ≤ p x} ⊆ c.side

def Cut.IsSimplyConnected (c : Cut m W) : Prop :=
  SimplyConnectedSpace c.S ∧ SimplyConnectedSpace c.side ∧ SimplyConnectedSpace c.coside

end Novikov.EndCollar
