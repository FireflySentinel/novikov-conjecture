module

public import Novikov.VanishingCells
public import Novikov.SuspendedMatching

@[expose] public section

noncomputable section

open Bost WithLp Set Topology
open scoped Classical Matrix Pointwise

namespace Novikov.Cut

variable {G A ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
  [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A} [α.PreservesStar]

theorem cutIdeal_vanish_of_finite_stabilizer_suspensions {m : ℕ} (z : ι→EFin G)
    (h : ∀ (n : ℕ) (H : Subgroup G), Finite H → Subsingleton (ReducedRationalWitt
      (onePointVanishing (Fin n→ℝ) (CrossedProduct (α.restrict H.subtype))))) :
    Subsingleton (ReducedRationalWitt (matchingSectionIdeal α (cutLabels z) (cutZeroSet m))) := by
  apply cutIdeal_vanish_of_suspensions z
  intro k p
  apply cellMatching_suspension_vanishes α p.val z p.property.1
  intro H hH
  let n := Fintype.card (CellCoord p.val)
  let e : (CellCoord p.val→ℝ) ≃ₜ (Fin n→ℝ) :=
    Homeomorph.piCongrLeft (Y:=fun _=>ℝ) (Fintype.equivFin (CellCoord p.val))
  let _ := h n H hH
  exact (reducedRationalWittEquiv (onePointVanishingCongr (E:=CrossedProduct (α.restrict H.subtype)) e)).symm.injective.subsingleton

end Novikov.Cut
