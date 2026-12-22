module

public import Novikov.WallSurgery.Tori.CobordismGlueSides
public import Novikov.WallSurgery.Tori.CobordismAlign
public import Novikov.WallSurgery.Tori.CobordismFaceCollar

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

variable {k n : ℕ} {y y' y'' : StructureRep k n}

theorem Cobordism.exists_pasting {c : Cobordism y y'} {c' : Cobordism y' y''}
    (m : c.Marking) (m' : c'.Marking) :
    ∃ (d : Cobordism y y'') (md : d.Marking), Nonempty (Cobordism.Pasting m m' md) := by
  obtain ⟨κ, hκ⟩ := m.exists_isFaceCollar
  obtain ⟨κ', hκ'⟩ := m'.reverse.exists_isFaceCollar
  set D : GlueData c c' := ⟨m, m', κ, hκ, κ', hκ'⟩ with hD
  obtain ⟨η, s, F, F', hstd, hstd', ⟨hiso⟩, ⟨hiso'⟩, hal⟩ :=
    Cobordism.exists_aligned m m' hκ hκ'
  exact ⟨D.glued η F F' hal hstd hstd', D.marking (glueCoefficient η) s
    (D.glueFraming η F F' hal hstd hstd') (D.glueFraming_collar η F F' hal hstd hstd'),
    ⟨{ left := D.leftSide η F F' hal hstd hstd' hiso
       right := D.rightSide η F F' hal hstd hstd' hiso'
       injective_left := D.inl_injective
       injective_right := D.inr_injective
       range_union := D.range_inl_union
       eq_iff := fun _ _ => D.inl_eq_inr
       lower_eq := fun _ => rfl
       upper_eq := fun _ => rfl }⟩⟩

end Novikov.WallSurgery.Tori
