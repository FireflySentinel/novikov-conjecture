module

public import Novikov.LFormationCanonicalNaturality
public import Novikov.LFormationFree

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive Matrix
open scoped Classical Matrix

namespace Novikov

open Banach ProjectiveLFunctor AdditiveAdjoint AdditiveAdjoint.SplitFormation

variable {R : Type} [Ring R] [StarRing R] {κ : Type} [Fintype κ]

def MatrixHyperbolicUnitary.one : MatrixHyperbolicUnitary R κ :=
  ⟨1,1,one_mul _,one_mul _,by rw [conjTranspose_one,one_mul,mul_one]⟩

def MatrixHyperbolicUnitary.inv (a : MatrixHyperbolicUnitary R κ) : MatrixHyperbolicUnitary R κ where
  forward := a.backward
  backward := a.forward
  inv_mul := a.mul_inv
  mul_inv := a.inv_mul
  pairing := by
    calc
      _ = a.backward*(a.forward*freeHyperbolicPairing*a.forwardᴴ)*a.backwardᴴ := by rw [a.pairing]
      _ = (a.backward*a.forward)*freeHyperbolicPairing*(a.backward*a.forward)ᴴ := by rw [conjTranspose_mul]; noncomm_ring
      _ = _ := by rw [a.inv_mul,conjTranspose_one,one_mul,mul_one]

def MatrixHyperbolicUnitary.mul (a b : MatrixHyperbolicUnitary R κ) : MatrixHyperbolicUnitary R κ where
  forward := a.forward*b.forward
  backward := b.backward*a.backward
  inv_mul := by
    rw [← mul_assoc,mul_assoc b.backward,a.inv_mul,mul_one,b.inv_mul]
  mul_inv := by
    rw [← mul_assoc,mul_assoc a.forward,b.mul_inv,mul_one,a.mul_inv]
  pairing := by
    rw [conjTranspose_mul]
    calc
      _ = a.forward*(b.forward*freeHyperbolicPairing*b.forwardᴴ)*a.forwardᴴ := by noncomm_ring
      _ = _ := by rw [b.pairing,a.pairing]

@[ext] theorem MatrixHyperbolicUnitary.ext_data (a b : MatrixHyperbolicUnitary R κ)
    (hF : a.forward=b.forward) (hB : a.backward=b.backward) : a=b := by
  cases a
  cases b
  cases hF
  cases hB
  rfl

theorem MatrixHyperbolicUnitary.mul_inv_cancel (a : MatrixHyperbolicUnitary R κ) :
    a.mul a.inv=MatrixHyperbolicUnitary.one :=
  a.mul_inv |> fun h => MatrixHyperbolicUnitary.ext_data _ _ h h

theorem MatrixHyperbolicUnitary.inv_mul_cancel (a : MatrixHyperbolicUnitary R κ) :
    a.inv.mul a=MatrixHyperbolicUnitary.one :=
  MatrixHyperbolicUnitary.ext_data _ _ a.inv_mul a.inv_mul

set_option backward.isDefEq.respectTransparency false in
theorem freeMatrixFormation_one : freeMatrixFormation (MatrixHyperbolicUnitary.one (R:=R) (κ:=κ))=0 := by
  let d := ringAdjoint R
  let P := formationMatrixFreeObject (R:=R) κ
  let hP := projectiveMatrix_free P rfl
  let a : MatrixHyperbolicUnitary R κ := MatrixHyperbolicUnitary.one
  let x := freeFormationOfMatrix hP a
  let y := zeroBalanced d P
  have hf : y.differential=0 := by
    change eqToHom (projectiveDualObj_dual d P).symm≫0≫𝟙 _=0
    rw [zero_comp,comp_zero]
  have hb : y.pairing=𝟙 _ := by
    change projectiveAdjoint d (eqToHom (projectiveDualObj_dual d P))≫
      (eqToHom (projectiveDualObj_dual d (projectiveDualObj d P))≫𝟙 _)≫𝟙 _=𝟙 _
    rw [projectiveAdjoint_eqToHom,Category.comp_id,Category.comp_id,eqToHom_trans,eqToHom_refl]
  have hxf : x.differential=0 := by
    apply projectiveMorphismMatrix_injective
    rw [freeFormationOfMatrix_differential]
    change fromCols (1 : Matrix κ κ R) (0 : Matrix κ κ R)*(1 : Matrix (κ⊕κ) (κ⊕κ) R)*fromRows (0 : Matrix κ κ R) (1 : Matrix κ κ R)=0
    rw [Matrix.mul_one,fromCols_mul_fromRows]
    simp
  have hxb : x.pairing=𝟙 _ := by
    apply projectiveMorphismMatrix_injective
    rw [freeFormationOfMatrix_pairing]
    change fromCols (1 : Matrix κ κ R) (0 : Matrix κ κ R)*(1 : Matrix (κ⊕κ) (κ⊕κ) R)*fromRows (1 : Matrix κ κ R) (0 : Matrix κ κ R)=
      projectiveMatrix (projectiveDualObj d P)
    rw [Matrix.mul_one,fromCols_mul_fromRows,projectiveMatrix_dual_free hP]
    simp
  exact (class_congr x y (hxf.trans hf.symm) (hxb.trans hb.symm)).trans (zeroBalanced_class d P)

end Novikov
