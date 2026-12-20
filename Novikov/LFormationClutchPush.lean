module

public import Novikov.WittStable

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix

namespace Novikov.HermitianFormData

variable {R : Type*} [Ring R] [StarRing R] {ι : Type*} [Fintype ι]

theorem eq_of_projection_gram {a b : HermitianFormData R ι}
    (hp : a.projection=b.projection) (hg : a.gram=b.gram) : a=b := by
  apply HermitianFormData.ext' hp hg
  calc
    a.inverse = a.inverse*a.projectionᴴ := a.inverse_projection_star.symm
    _ = a.inverse*(b.gram*b.inverse) := by rw [hp,b.gram_inverse]
    _ = b.projection*b.inverse := by rw [← Matrix.mul_assoc,← hg,a.inverse_gram,hp]
    _ = b.inverse := b.projection_inverse

variable (a : HermitianFormData R ι) (U V : Matrix ι ι R) (hVU : V*U=1)

def pushByInverse : HermitianFormData R ι where
  projection := U*a.projection*V
  gram := Vᴴ*a.gram*V
  inverse := U*a.inverse*Uᴴ
  projection_sq := by
    rw [show (U*a.projection*V)*(U*a.projection*V)=U*a.projection*(V*U)*a.projection*V by noncomm_ring,
      hVU,Matrix.mul_one,Matrix.mul_assoc U a.projection a.projection,a.projection_sq]
  gram_corner := by
    have hs : Uᴴ*Vᴴ=1 := by rw [← Matrix.conjTranspose_mul,hVU,Matrix.conjTranspose_one]
    simp only [Matrix.conjTranspose_mul]
    calc
      _ = Vᴴ*a.projectionᴴ*(Uᴴ*Vᴴ)*a.gram*(V*U)*a.projection*V := by noncomm_ring
      _ = Vᴴ*(a.projectionᴴ*a.gram*a.projection)*V := by rw [hs,hVU]; noncomm_ring
      _ = _ := by rw [a.gram_corner]
  gram_selfAdjoint := by
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,a.gram_selfAdjoint,Matrix.mul_assoc]
  inverse_corner := by
    have hs : Uᴴ*Vᴴ=1 := by rw [← Matrix.conjTranspose_mul,hVU,Matrix.conjTranspose_one]
    simp only [Matrix.conjTranspose_mul]
    calc
      _ = U*a.projection*(V*U)*a.inverse*(Uᴴ*Vᴴ)*a.projectionᴴ*Uᴴ := by noncomm_ring
      _ = U*(a.projection*a.inverse*a.projectionᴴ)*Uᴴ := by rw [hs,hVU]; noncomm_ring
      _ = _ := by rw [a.inverse_corner]
  inverse_gram := by
    have hs : Uᴴ*Vᴴ=1 := by rw [← Matrix.conjTranspose_mul,hVU,Matrix.conjTranspose_one]
    calc
      _ = U*a.inverse*(Uᴴ*Vᴴ)*a.gram*V := by noncomm_ring
      _ = U*(a.inverse*a.gram)*V := by rw [hs,Matrix.mul_one,Matrix.mul_assoc U a.inverse a.gram]
      _ = _ := by rw [a.inverse_gram]
  gram_inverse := by
    simp only [Matrix.conjTranspose_mul]
    calc
      _ = Vᴴ*a.gram*(V*U)*a.inverse*Uᴴ := by noncomm_ring
      _ = Vᴴ*(a.gram*a.inverse)*Uᴴ := by rw [hVU,Matrix.mul_one,Matrix.mul_assoc Vᴴ a.gram a.inverse]
      _ = _ := by rw [a.gram_inverse]; noncomm_ring

def pushByInverseIso : a.Isometry (pushByInverse a U V hVU) where
  forward := U*a.projection
  backward := a.projection*V
  forward_corner := by
    change (U*a.projection*V)*(U*a.projection)*a.projection=U*a.projection
    rw [show (U*a.projection*V)*(U*a.projection)*a.projection=U*a.projection*(V*U)*a.projection*a.projection by noncomm_ring,hVU,Matrix.mul_one]
    simp [Matrix.mul_assoc,a.projection_sq]
  backward_corner := by
    change a.projection*(a.projection*V)*(U*a.projection*V)=a.projection*V
    rw [show a.projection*(a.projection*V)*(U*a.projection*V)=a.projection*a.projection*(V*U)*a.projection*V by noncomm_ring,hVU,Matrix.mul_one,a.projection_sq,a.projection_sq]
  backward_forward := by
    rw [show (a.projection*V)*(U*a.projection)=a.projection*(V*U)*a.projection by noncomm_ring,hVU,Matrix.mul_one,a.projection_sq]
  forward_backward := by
    change (U*a.projection)*(a.projection*V)=U*a.projection*V
    rw [show (U*a.projection)*(a.projection*V)=U*(a.projection*a.projection)*V by noncomm_ring,a.projection_sq]
  preserves_gram := by
    have hs : Uᴴ*Vᴴ=1 := by rw [← Matrix.conjTranspose_mul,hVU,Matrix.conjTranspose_one]
    change (U*a.projection)ᴴ*(Vᴴ*a.gram*V)*(U*a.projection)=a.gram
    rw [Matrix.conjTranspose_mul]
    calc
      _ = a.projectionᴴ*(Uᴴ*Vᴴ)*a.gram*(V*U)*a.projection := by noncomm_ring
      _ = _ := by rw [hs,hVU,Matrix.mul_one,Matrix.mul_one,a.gram_corner]

variable (E : a.Isometry a)

def extendForward : Matrix ι ι R := E.forward+(1-a.projection)
def extendBackward : Matrix ι ι R := E.backward+(1-a.projection)

theorem extend_inverse :
    a.extendForward E*a.extendBackward E=1 ∧
      a.extendBackward E*a.extendForward E=1 := by
  have h1 := E.forward_projection
  have h2 := E.projection_forward
  have h3 := E.backward_projection
  have h4 := E.projection_backward
  constructor <;>
    simp only [extendForward,extendBackward,Matrix.add_mul,Matrix.mul_add,Matrix.mul_sub,
      Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,h1,h2,h3,h4,E.forward_backward,E.backward_forward,
      a.projection_sq,sub_self,add_zero] <;> abel

theorem extendForward_projection : a.extendForward E*a.projection=E.forward := by
  simp [extendForward,Matrix.add_mul,Matrix.sub_mul,E.forward_projection,a.projection_sq]

theorem projection_extendBackward : a.projection*a.extendBackward E=E.backward := by
  simp [extendBackward,Matrix.mul_add,Matrix.mul_sub,E.projection_backward,a.projection_sq]

theorem extend_push :
    pushByInverse a (a.extendForward E) (a.extendBackward E) (a.extend_inverse E).2=a := by
  apply eq_of_projection_gram
  · change a.extendForward E*a.projection*a.extendBackward E=a.projection
    rw [extendForward_projection]
    simp [extendBackward,Matrix.mul_add,Matrix.mul_sub,E.forward_backward,E.forward_projection]
  · change (a.extendBackward E)ᴴ*a.gram*a.extendBackward E=a.gram
    have hc : (a.extendBackward E)ᴴ*a.gram*a.extendBackward E=E.backwardᴴ*a.gram*E.backward := by
      calc
        _ = (a.extendBackward E)ᴴ*(a.projectionᴴ*a.gram*a.projection)*a.extendBackward E := by rw [a.gram_corner]
        _ = (a.projection*a.extendBackward E)ᴴ*a.gram*(a.projection*a.extendBackward E) := by rw [Matrix.conjTranspose_mul]; noncomm_ring
        _ = _ := by rw [projection_extendBackward]
    rw [hc]
    exact E.symm.preserves_gram

end Novikov.HermitianFormData
