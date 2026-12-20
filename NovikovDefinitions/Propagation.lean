module

public import NovikovDefinitions.CutAlgebra
public import NovikovDefinitions.Positions

@[expose] public section

noncomputable section

open Bost WithLp
open scoped Matrix.Norms.Operator

namespace Novikov.Cut

variable {G A : Type*} [Group G] [NonUnitalNormedRing A] [NormedSpace ℂ A]
  {α : IsometricAction ℂ G A}
  {ι : Type*}

def entryActive (a : CutAlgebra α) (g : G) : Prop :=
  (g = 1 ∧ (ofLp a).fst ≠ 0) ∨ (ofLp a).snd g ≠ 0

def displacements (z : ι → EFin G) (a : Matrix ι ι (CutAlgebra α)) : Set ℝ :=
  insert 0 {d | ∃ i k g, entryActive (a i k) g ∧ d = dist1 (z i) (translate g (z k))}

def propagation (z : ι → EFin G) (a : Matrix ι ι (CutAlgebra α)) : ℝ :=
  sSup (displacements z a)

end Novikov.Cut
