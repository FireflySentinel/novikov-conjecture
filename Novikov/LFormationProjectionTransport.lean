module

public import Novikov.WittProjection

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix

namespace Novikov.HermitianFormData

variable {R : Type*} [Ring R] [StarRing R] {ι : Type} [Fintype ι]
  (p q J u v : Matrix ι ι R) (hp : p*p=p) (hq : q*q=q)
  (hJ : Jᴴ=J) (hJJ : J*J=1)
  (hpJ : pᴴ*J=J*p) (hqJ : qᴴ*J=J*q)
  (huv : u*v=1) (hvu : v*u=1) (huJ : uᴴ*J*u=J)
  (hcarry : u*p=q*u)

def carriedProjectionIsometry :
    (projectionForm p J hp hJ hJJ hpJ).Isometry (projectionForm q J hq hJ hJJ hqJ) := by
  apply projectionIsometry p J q J hp hJ hJJ hpJ hq hJ hJJ hqJ (u*p) (p*v)
  · rw [Matrix.mul_assoc,hp]
  · rw [← Matrix.mul_assoc,hp]
  · calc
      p*v*(u*p)=p*(v*u)*p := by noncomm_ring
      _ = p := by rw [hvu,Matrix.mul_one,hp]
  · calc
      u*p*(p*v) = (u*(p*p))*v := by noncomm_ring
      _ = q := by rw [hp,hcarry,Matrix.mul_assoc,huv,Matrix.mul_one]
  · have hu : uᴴ*J=J*v := by
      calc
        _ = (uᴴ*J*u)*v := by rw [Matrix.mul_assoc,huv,Matrix.mul_one]
        _ = _ := by rw [huJ]
    symm
    calc
      _ = J*pᴴ*(uᴴ*J) := by rw [conjTranspose_mul]; noncomm_ring
      _ = J*(pᴴ*J)*v := by rw [hu]; noncomm_ring
      _ = (J*J)*p*v := by rw [hpJ]; noncomm_ring
      _ = _ := by rw [hJJ,Matrix.one_mul]

@[simp] theorem carriedProjectionIsometry_forward :
    (carriedProjectionIsometry p q J u v hp hq hJ hJJ hpJ hqJ huv hvu huJ hcarry).forward=u*p := rfl

@[simp] theorem carriedProjectionIsometry_backward :
    (carriedProjectionIsometry p q J u v hp hq hJ hJJ hpJ hqJ huv hvu huJ hcarry).backward=p*v := rfl

end Novikov.HermitianFormData
