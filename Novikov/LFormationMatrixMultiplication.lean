module

public import Novikov.LFormationMatrixGroup

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents Matrix
open scoped Classical Matrix

namespace Novikov

open Banach ProjectiveLFunctor AdditiveAdjoint

variable {R : Type} [Ring R] [StarRing R] {κ : Type} [Fintype κ]

set_option backward.isDefEq.respectTransparency false in
theorem MatrixHyperbolicUnitary.iso_mul (a b : MatrixHyperbolicUnitary R κ) :
    (a.mul b).iso=b.iso≪≫a.iso := by
  apply Iso.ext
  apply projectiveMorphismMatrix_injective
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem freeUnitaryOfMatrix_mul {P : Karoubi (RingFree R)} (hP : projectiveMatrix P=1)
    (a b : MatrixHyperbolicUnitary R P.X.ι) :
    freeUnitaryOfMatrix hP (a.mul b)=freeUnitaryOfMatrix hP b≪≫freeUnitaryOfMatrix hP a := by
  unfold freeUnitaryOfMatrix
  rw [MatrixHyperbolicUnitary.iso_mul]
  apply Iso.ext
  simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.inv_hom_id_assoc]

end Novikov
