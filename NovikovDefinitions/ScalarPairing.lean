module

public import NovikovDefinitions.CutAlgebra

@[expose] public section

noncomputable section

open Bost Novikov.Cut

namespace Novikov.Moment

variable {G A ι : Type*} [Group G] [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [CompleteSpace A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  {α : IsometricAction ℂ G A} [Fintype ι] [DecidableEq ι]

local notation "B" => CutAlgebra α
def scalarPairing (J : Matrix ι ι ℂ) : Matrix ι ι B := J.map (algebraMap ℂ B)

end Novikov.Moment
