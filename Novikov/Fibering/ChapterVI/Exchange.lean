module

public import Novikov.Fibering.ChapterVI.Triple

@[expose] public section

noncomputable section

open Set Function Topology OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism Novikov.LefschetzDuality
open scoped Manifold ContDiff

namespace Novikov.Fibering.Splitting

universe u

variable {k : ℕ} {M : CompactManifold.{u} (manifoldModel (k + 1))} {f : C(M, Circle)}
  {B : CompactManifold.{u} (closedModel k)} {β : BoundaryParametrization B M}
  {C : CircleCover f} (S : Splitting β C)

def belowT : Set C.total := {x | S.height x ≤ 2 * Real.pi}

theorem invariant_belowT : C.Invariant S.belowT :=
  ⟨fun g x hx => by
    change S.height ((g : C.group) • x) ≤ 2 * Real.pi
    rw [S.height_smul_ker]
    exact hx⟩

theorem below_subset_belowT : S.below ⊆ S.belowT := fun x hx =>
  le_trans (show S.height x ≤ 0 from hx) (by positivity)

theorem height_t_smul (x : C.total) : S.height (C.t • x) = S.height x + 2 * Real.pi := by
  rw [S.height_smul, C.degree_t]
  simp

theorem height_tinv_smul_eq (x : C.total) :
    S.height (C.tinv • x) = S.height x - 2 * Real.pi := by
  rw [S.height_smul, C.degree_tinv]
  simp
  ring

theorem mapsTo_belowT_below : MapsTo (translate C.group C.tinv) S.belowT S.below := fun x hx => by
  change S.height (C.tinv • x) ≤ 0
  rw [height_tinv_smul_eq]
  have : S.height x ≤ 2 * Real.pi := hx
  linarith

theorem mapsTo_below_belowT : MapsTo (translate C.group C.t) S.below S.belowT := fun x hx => by
  change S.height (C.t • x) ≤ 2 * Real.pi
  rw [height_t_smul]
  have : S.height x ≤ 0 := hx
  linarith

abbrev PHT (i : ℕ) : Type u :=
  C.PH S.below S.belowT S.invariant_below S.invariant_belowT i

structure Exchange (s : ℕ) (y : S.PHT (s + 1)) where
  next : Splitting β C
  below_le : S.below ⊆ next.below
  le_belowT : next.below ⊆ S.belowT
  above_le : next.above ⊆ S.above
  simplyConnected : SimplyConnectedSpace next.fibre
  vanishing : ∀ i, i ≠ s + 1 →
    Subsingleton (C.PH S.below next.below S.invariant_below next.invariant_below i)
  generator : C.PH S.below next.below S.invariant_below next.invariant_below (s + 1)
  free : Bijective fun a : C.Ring => a • generator
  image : C.pairInc S.invariant_below next.invariant_below S.invariant_below S.invariant_belowT
    subset_rfl le_belowT (s + 1) generator = y
  above_vanishing : ∀ i, i ≠ k - s →
    Subsingleton (C.PH next.above S.above next.invariant_above S.invariant_above i)

end Novikov.Fibering.Splitting
