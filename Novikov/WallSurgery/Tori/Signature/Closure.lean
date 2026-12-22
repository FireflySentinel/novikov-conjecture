module

public import Novikov.WallSurgery.Tori.Signature.ClosureBoundary
public import Novikov.WallSurgery.Tori.Signature.ClosureClass
public import Novikov.TopologicalBordism.BordismFilling

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

variable {k n : ℕ} {y : StructureRep k n} {c : Cobordism y y}

theorem Cobordism.nonempty_closure (h : 5 ≤ k + n) (he : Even (k + n)) (m : c.Marking) :
    Nonempty (Cobordism.Closure m) := by
  obtain ⟨Z, _, _, glue, _, _, _, _, hs, hg, hsm, hi, hc, torus, ht⟩ :=
    Cobordism.exists_closureData m h
  obtain ⟨w, hw, hw₁, z, hz, hzw⟩ :=
    Cobordism.exists_closure_cycle m h he glue hs hg torus ht
  exact ⟨{
    manifold := closedOrientedManifoldOfCycle (k + n + 1) Z w hw hw₁
    smooth := inferInstanceAs (IsManifold 𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞ Z)
    glue := glue
    surjective := hs
    glue_eq_iff := hg
    glue_smooth := hsm
    glue_immersion := hi
    corner := hc
    torus := torus
    torus_glue := ht
    fundamental := ⟨z, w, hw, hz, LinearEquiv.apply_symm_apply _ _, hzw⟩ }⟩

end Novikov.WallSurgery.Tori
