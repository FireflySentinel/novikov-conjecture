module

public import Novikov.VanishingSectionForm
public import Novikov.WittMorita
public import Novikov.BottExistence

@[expose] public section

noncomputable section

open Bost WithLp
open scoped Classical Pointwise Matrix

set_option backward.isDefEq.respectTransparency false

namespace Novikov.Cut

variable {G A ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
  [NonUnitalCStarAlgebra A]
  {α : IsometricAction ℂ G A} [α.PreservesStar]

variable {m : ℕ} {z : ι→EFin G} {J : Matrix ι ι (CutAlgebra α)}

theorem cutProjectionSection_mem (a : CutProjectionData α ι m z J) :
    sectionMatrix a.form.projection ∈ matchingSectionAlgebra α
      (cutLabels (fun i : IndexCopies ι m => z (original m i))) (cutZeroSet m) :=
  cutProjectionSection_mem_of_match (ι := IndexCopies ι m) (α := α) (m := m)
    (fun i => z (original m i)) a.form.projection a.matching a.scalarLow a.scalarInfinity

theorem cutPairingSection_mem (a : CutProjectionData α ι m z J) (hJ : Isolated z Set.univ J) :
    sectionMatrix a.pairing ∈ matchingSectionAlgebra α
      (cutLabels (fun i : IndexCopies ι m => z (original m i))) (cutZeroSet m) := by
  apply cutPairingSection_mem_of_scalar (ι := IndexCopies ι m) (α := α) (m := m)
  · intro s i j
    rw [a.pairing_eq]
    exact (blockPairing_isolated hJ m i j (Or.inl (Set.mem_univ _))).1
  · exact a.pairing_respects


theorem cutPairing_star (a : CutProjectionData α ι m z J) (hJstar : Jᴴ=J) : a.pairingᴴ=a.pairing := by
  rw [a.pairing_eq,constantMatrix_star (blockPairing_star hJstar m)]

theorem cutPairing_sq (a : CutProjectionData α ι m z J) (hJJ : J*J=1) : a.pairing*a.pairing=1 := by
  rw [a.pairing_eq,constantMatrix_sq (blockPairing_sq hJJ m)]

end Novikov.Cut
