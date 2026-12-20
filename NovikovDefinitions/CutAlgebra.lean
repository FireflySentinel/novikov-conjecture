module

public import NovikovDefinitions.CrossedProduct
public import NovikovDefinitions.UnitizationStar

@[expose] public section

noncomputable section

open Bost WithLp

namespace Novikov.Cut

variable {G A : Type*} [Group G] [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [CompleteSpace A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  {α : IsometricAction ℂ G A}

abbrev CutAlgebra (α : IsometricAction ℂ G A) := WithLp 1 (Unitization ℂ (CrossedProduct α))

end Novikov.Cut
