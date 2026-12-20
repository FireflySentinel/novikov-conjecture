module

public import Novikov.LFormationFreeMatrixPairing

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive Matrix
open scoped Classical Matrix

namespace Novikov

open Banach ProjectiveLFunctor AdditiveAdjoint AdditiveAdjoint.SplitFormation

variable {R : Type} [Ring R] [StarRing R] {ι : Type} [Fintype ι]

structure MatrixHyperbolicUnitary (R : Type) [Ring R] [StarRing R] (ι : Type) [Fintype ι] where
  forward : Matrix (ι⊕ι) (ι⊕ι) R
  backward : Matrix (ι⊕ι) (ι⊕ι) R
  inv_mul : backward*forward=1
  mul_inv : forward*backward=1
  pairing : forward*freeHyperbolicPairing*forwardᴴ=freeHyperbolicPairing

theorem matrixHyperbolicUnitary_of_adjoint (u v : Matrix (ι⊕ι) (ι⊕ι) R)
    (huv : u*v=1) (h : uᴴ*freeHyperbolicPairing=freeHyperbolicPairing*v) :
    u*freeHyperbolicPairing*uᴴ=freeHyperbolicPairing := by
  let J := freeHyperbolicPairing (R:=R) (ι:=ι)
  have hJ : J*J=1 := freeHyperbolicPairing_sq
  have h' : uᴴ=J*v*J := by
    calc
      _ = (uᴴ*J)*J := by rw [mul_assoc,hJ,mul_one]
      _ = _ := by rw [h]
  change u*J*uᴴ=J
  rw [h']
  calc
    _ = u*(J*J)*v*J := by noncomm_ring
    _ = _ := by rw [hJ,mul_one,huv,one_mul]

def MatrixHyperbolicUnitary.iso (a : MatrixHyperbolicUnitary R ι) :
    formationMatrixFreeObject (R:=R) (ι⊕ι) ≅ formationMatrixFreeObject (R:=R) (ι⊕ι) where
  hom := projectiveMorphismOfFreeMatrix (projectiveMatrix_free _ rfl) (projectiveMatrix_free _ rfl) a.forward
  inv := projectiveMorphismOfFreeMatrix (projectiveMatrix_free _ rfl) (projectiveMatrix_free _ rfl) a.backward
  hom_inv_id := by
    apply projectiveMorphismMatrix_injective
    change a.backward*a.forward=projectiveMatrix (formationMatrixFreeObject (R:=R) (ι⊕ι))
    rw [a.inv_mul,projectiveMatrix_free _ rfl]
    exact matrix_one_decEq_independent (R:=R) (κ:=ι⊕ι) _ _
  inv_hom_id := by
    apply projectiveMorphismMatrix_injective
    change a.forward*a.backward=projectiveMatrix (formationMatrixFreeObject (R:=R) (ι⊕ι))
    rw [a.mul_inv,projectiveMatrix_free _ rfl]
    exact matrix_one_decEq_independent (R:=R) (κ:=ι⊕ι) _ _

theorem MatrixHyperbolicUnitary.iso_hom (a : MatrixHyperbolicUnitary R ι) :
    projectiveMorphismMatrix a.iso.hom=a.forward := rfl

theorem MatrixHyperbolicUnitary.iso_inv (a : MatrixHyperbolicUnitary R ι) :
    projectiveMorphismMatrix a.iso.inv=a.backward := rfl

end Novikov
