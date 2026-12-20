module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Basic.Finite.Defs

@[expose] public section

namespace Novikov

abbrev FiniteSubgroup (G : Type*) [Group G] := {H : Subgroup G // Finite H}

end Novikov
