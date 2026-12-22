module

public import Novikov.WallSurgery.Tori.Laurent.EvenExact
public import Novikov.WallSurgery.Tori.Laurent.Odd
public import Novikov.WallSurgery.Tori.Laurent.Transfer

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.Wall

def residueAux (n : ℕ) : ∀ m k : ℕ,
    WallLAux (FreeAbelian (n + 1)) (m + 1) k →+ WallLAux (FreeAbelian n) m k
  | 0, k => residueOdd n k
  | 1, k => EvenResidue.residueEven n k
  | m + 2, k => residueAux n m (k + 1)

theorem exists_include_of_residueAux_eq_zero (n : ℕ) : ∀ (m k : ℕ)
    (c : WallLAux (FreeAbelian (n + 1)) (m + 1) k), residueAux n m k c = 0 →
      ∃ a, wallMapAux (freeIncl n) (m + 1) k a = c
  | 0, k, c, h => exists_include_of_residueOdd_eq_zero n k c h
  | 1, k, c, h => EvenResidue.exists_include_of_residueEven_eq_zero n k c h
  | m + 2, k, c, h => exists_include_of_residueAux_eq_zero n m (k + 1) c h

theorem residueAux_transfer (n : ℕ) (l : Fin (n + 1) → ℕ) (hl : ∀ i, l i ≠ 0) :
    ∀ (m k : ℕ) (c : WallLAux (FreeAbelian (n + 1)) (m + 1) k),
      residueAux n m k ((transferRep l hl).lMap (m + 1) k c) =
        (transferRep (Fin.init l) fun i => hl i.castSucc).lMap m k (residueAux n m k c)
  | 0, k, c => residueOdd_transfer n k l hl c
  | 1, _, c => EvenResidue.residueEven_transfer l hl c
  | m + 2, k, c => residueAux_transfer n l hl m (k + 1) c

theorem exists_residue (n m : ℕ) :
    ∃ B : WallL (FreeAbelian (n + 1)) (m + 1) →+ WallL (FreeAbelian n) m,
      (∀ c, B c = 0 → ∃ a, inclusion (m + 1) a = c) ∧
        ∀ (l : Fin (n + 1) → ℕ) (hl : ∀ i, l i ≠ 0) (c : WallL (FreeAbelian (n + 1)) (m + 1)),
          B (transfer l hl (m + 1) c) =
            transfer (Fin.init l) (fun i => hl i.castSucc) m (B c) :=
  ⟨residueAux n m 0, exists_include_of_residueAux_eq_zero n m 0,
    fun l hl => residueAux_transfer n l hl m 0⟩

end Novikov.WallSurgery.Tori
