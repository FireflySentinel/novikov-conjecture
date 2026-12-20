module

public import NovikovDefinitions.CrossedRestriction
public import NovikovDefinitions.ReducedProjectiveL

@[expose] public section

open Bost TopologicalSpace

namespace Novikov

theorem vanishing
    (G : Type) [Group G] [Countable G]
    (A : Type) [NonUnitalCStarAlgebra A] [SeparableSpace A]
    (α : IsometricAction ℂ G A) [α.PreservesStar] :
    (∀ H : Subgroup G, Finite H →
      ∀ j : ℤ, Subsingleton (ReducedProjectiveRationalL (CrossedProduct (α.restrict H.subtype)) j)) →
    ∀ j : ℤ, Subsingleton (ReducedProjectiveRationalL (CrossedProduct α) j) := by
  sorry

end Novikov
