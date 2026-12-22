module

public import Novikov.WallSurgery.Tori.Laurent.ProjectiveForm

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori.EvenResidue

open _root_.Novikov.Wall
open Matrix
open scoped Matrix

variable {n k r : ℕ}

local notation "A" => LaurentCoeff n

local notation "R" => LaurentCoeff (n + 1)

theorem isIsometric_reindex_of_qEquiv {m N : ℕ} {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {M M' : Matrix I I (LaurentCoeff m)}
    (E E' : Matrix I I (LaurentCoeff m)) (hE : E * E' = 1) (hE' : E' * E = 1)
    (q : QEquiv N (Eᴴ * M * E) M') (f : I ≃ J) :
    ((HermitianForm.ofMatrix (w := (1 : FreeAbelian m →* ℤˣ)) N M).reindex f).IsIsometric
      ((HermitianForm.ofMatrix (w := (1 : FreeAbelian m →* ℤˣ)) N M').reindex f) := by
  have iso := isIsometric_of_matrix (k := N) E E' hE hE' q
  exact (HermitianForm.isIsometric_reindex _ f).symm.trans
    (iso.symm.trans (HermitianForm.isIsometric_reindex _ f))

end Novikov.WallSurgery.Tori.EvenResidue
