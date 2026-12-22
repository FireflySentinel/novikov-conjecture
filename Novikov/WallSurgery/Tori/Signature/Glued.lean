module

public import Novikov.WallSurgery.Tori.Signature.Marking
public import Novikov.WallSurgery.Tori.CobordismSum
public import Novikov.WallSurgery.Tori.CobordismPasting
public import Novikov.WallSurgery.Tori.CobordismFace

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

variable {k n : ℕ} {y y' y'' : StructureRep k n}

theorem Cobordism.exists_glued (h : 5 ≤ k + n) {c : Cobordism y y'}
    {c' : Cobordism y' y''} (m : c.Marking) (m' : c'.Marking)
    {θ θ' : WallL (FreeAbelian n) (k + n + 1)} (hc : c.HasObstruction θ)
    (hc' : c'.HasObstruction θ') :
    ∃ (d : Cobordism y y'') (md : d.Marking),
      Nonempty (Cobordism.IsGlued m m' md) ∧ d.HasObstruction (θ + θ') := by
  obtain ⟨d, md, ⟨P⟩⟩ := Cobordism.exists_pasting m m'
  obtain ⟨z, z', zd, hz, hz', hzd, hs⟩ := P.exists_chain h
  refine ⟨d, md, ⟨{ left := P.left.incl, right := P.right.incl
                    injective_left := P.injective_left, injective_right := P.injective_right
                    range_union := P.range_union, eq_iff := P.eq_iff
                    lower_eq := P.lower_eq, upper_eq := P.upper_eq
                    torus_left := fun p => ?_, torus_right := fun p => ?_
                    chain := ⟨z, z', zd, hz, hz', hzd, hs⟩ }⟩,
    P.hasObstruction_add h hc hc'⟩
  · rw [P.left.map_incl, P.left.torus_fold]
  · rw [P.right.map_incl, P.right.torus_fold]

theorem Cobordism.exists_reversed (h : 5 ≤ k + n) (he : Even (k + n)) {c : Cobordism y y'}
    (m : c.Marking) {θ : WallL (FreeAbelian n) (k + n + 1)} (hc : c.HasObstruction θ) :
    ∃ (d : Cobordism y' y) (md : d.Marking),
      Nonempty (Cobordism.IsReversed m md) ∧ d.HasObstruction (-θ) := by
  obtain ⟨z, zd, hz, hzd, hs⟩ := c.exists_reverse_chain h he
  refine ⟨c.reverse, m.reverse,
    ⟨{ equiv := Homeomorph.refl _
       equiv_lower := fun _ => rfl
       equiv_upper := fun _ => rfl
       torus := fun _ => rfl
       chain := ⟨z, zd, hz, hzd, ?_⟩ }⟩, c.reverse_hasObstruction h hc⟩
  have e : push ℤ ((Homeomorph.refl c.data.2.manifold : c.data.2.manifold ≃ₜ c.data.2.manifold) :
      C(c.data.2.manifold, c.data.2.manifold)) (k + n + 1) zd = zd := by
    change push ℤ (ContinuousMap.id _) (k + n + 1) zd = zd
    rw [push_id]
  exact e.symm ▸ hs

end Novikov.WallSurgery.Tori
