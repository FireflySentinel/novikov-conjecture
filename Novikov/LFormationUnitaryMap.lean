module

public import Novikov.LFormationUnitaryRow

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix

namespace Novikov

variable {S R : Type} [Ring S] [StarRing S] [Ring R] [StarRing R]
  {ι : Type} [Fintype ι]
  (f : S →⋆ₙ+* R) (hf : f 1=1)

include hf in
theorem formationMatrix_map_one {κ : Type} [DecidableEq κ] :
    (1 : Matrix κ κ S).map f=1 := by
  exact Matrix.map_one f (map_zero f) hf

include hf in
omit [Fintype ι] in
theorem formationMatrix_map_hyperbolic :
    (freeHyperbolicPairing : Matrix (ι⊕ι) (ι⊕ι) S).map f=
      (freeHyperbolicPairing : Matrix (ι⊕ι) (ι⊕ι) R) := by
  simp [freeHyperbolicPairing,fromBlocks_map,formationMatrix_map_one f hf]

def MatrixHyperbolicUnitary.map (a : MatrixHyperbolicUnitary S ι) : MatrixHyperbolicUnitary R ι where
  forward := a.forward.map f
  backward := a.backward.map f
  inv_mul := by rw [← Matrix.map_mul, a.inv_mul,formationMatrix_map_one f hf]
  mul_inv := by rw [← Matrix.map_mul, a.mul_inv,formationMatrix_map_one f hf]
  pairing := by
    rw [← formationMatrix_map_hyperbolic f hf,
      ← Matrix.conjTranspose_map,← Matrix.map_mul,← Matrix.map_mul,a.pairing]
    intro x
    exact map_star f x

end Novikov
