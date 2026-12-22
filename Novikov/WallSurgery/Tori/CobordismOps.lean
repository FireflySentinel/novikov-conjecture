module

public import Novikov.WallSurgery.Tori.CobordismEquiv
public import Novikov.WallSurgery.Tori.Signature.Glued

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

variable {k n : ℕ} {y y' y'' : StructureRep k n}

theorem Cobordism.trans (h : 5 ≤ k + n) (c : Cobordism y y')
    (c' : Cobordism y' y'') {θ θ' : WallL (FreeAbelian n) (k + n + 1)} (hc : c.HasObstruction θ)
    (hc' : c'.HasObstruction θ') :
    ∃ c'' : Cobordism y y'', c''.HasObstruction (θ + θ') := by
  obtain ⟨m⟩ := c.nonempty_marking
  obtain ⟨m'⟩ := c'.nonempty_marking
  obtain ⟨d, -, -, hd⟩ := Cobordism.exists_glued h m m' hc hc'
  exact ⟨d, hd⟩

theorem Cobordism.symm (h : 5 ≤ k + n) (c : Cobordism y y')
    {θ : WallL (FreeAbelian n) (k + n + 1)} (hc : c.HasObstruction θ) :
    ∃ c' : Cobordism y' y, c'.HasObstruction (-θ) :=
  ⟨c.reverse, c.reverse_hasObstruction h hc⟩

end Novikov.WallSurgery.Tori
