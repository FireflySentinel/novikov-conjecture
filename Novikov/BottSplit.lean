module

public import Novikov.BottProduct

@[expose] public section

noncomputable section

open scoped Classical Matrix
open Matrix

namespace Novikov

variable {K S : Type*} [CommRing K] [Ring S] [Algebra K S] [StarRing K] [StarRing S] [StarModule K S]

section SplitClass

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

open HermitianFormData Cut

omit [DecidableEq ι] [DecidableEq κ] in
omit [StarRing K] [StarRing S] [StarModule K S] in
theorem tensor_idem_of_idem {e : Matrix ι ι K} {p : Matrix κ κ S}
    (he : e*e=e) (hp : p*p=p) : scalarTensor e p * scalarTensor e p = scalarTensor e p := by
  rw [← scalarTensor_mul,he,hp]

omit [DecidableEq ι] [DecidableEq κ] in
omit [StarRing K] [StarRing S] [StarModule K S] in
theorem tensor_cross_zero {e f : Matrix ι ι K} {p q : Matrix κ κ S}
    (hpq : p*q=0) : scalarTensor e p * scalarTensor f q = 0 := by
  rw [← scalarTensor_mul,hpq,scalarTensor_zero_right]

omit [DecidableEq ι] [DecidableEq κ] in
theorem tensor_orthogonal {e J : Matrix ι ι K} {p L : Matrix κ κ S}
    (heJ : eᴴ*J=J*e) (hpL : pᴴ*L=L*p) :
    (scalarTensor e p)ᴴ * scalarTensor J L = scalarTensor J L * scalarTensor e p := by
  rw [scalarTensor_star,← scalarTensor_mul,← scalarTensor_mul,heJ,hpL]

def splitProjectionForm
    (e f J : Matrix ι ι K) (p L : Matrix κ κ S)
    (he : e*e=e) (hf : f*f=f) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (heJ : eᴴ*J=J*e) (hfJ : fᴴ*J=J*f)
    (hp : p*p=p) (hL : Lᴴ=L) (hLL : L*L=1) (hpL : pᴴ*L=L*p) :
    HermitianFormData S (ι×κ) :=
  let q := 1-p
  have hq : q*q=q := by dsimp [q]; noncomm_ring [hp]
  have hpq : p*q=0 := by dsimp [q]; rw [mul_sub,mul_one,hp,sub_self]
  have hqp : q*p=0 := by dsimp [q]; rw [sub_mul,one_mul,hp,sub_self]
  have hqL : qᴴ*L=L*q := by dsimp [q]; simp [Matrix.conjTranspose_sub,hpL,sub_mul,mul_sub]
  projectionForm (scalarTensor e p + scalarTensor f q) (scalarTensor J L)
    (orthogonal_projection_sum (tensor_idem_of_idem he hp) (tensor_idem_of_idem hf hq)
      (tensor_cross_zero hpq) (tensor_cross_zero hqp))
    (by rw [scalarTensor_star,hJ,hL]) (by rw [← scalarTensor_mul,hJJ,hLL,scalarTensor_one])
    (orthogonal_projection_sum_orth (tensor_orthogonal heJ hpL) (tensor_orthogonal hfJ hqL))

theorem splitProjectionForm_class
    (e f J : Matrix ι ι K) (p L : Matrix κ κ S)
    (he : e*e=e) (hf : f*f=f) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (heJ : eᴴ*J=J*e) (hfJ : fᴴ*J=J*f)
    (hp : p*p=p) (hL : Lᴴ=L) (hLL : L*L=1) (hpL : pᴴ*L=L*p) :
    Witt.ofData (splitProjectionForm e f J p L he hf hJ hJJ heJ hfJ hp hL hLL hpL) -
      Witt.ofData (splitProjectionForm f f J p L hf hf hJ hJJ hfJ hfJ hp hL hLL hpL) =
    Witt.ofData ((projectionForm e J he hJ hJJ heJ).exteriorProduct
      (projectionForm p L hp hL hLL hpL)) -
    Witt.ofData ((projectionForm f J hf hJ hJJ hfJ).exteriorProduct
      (projectionForm p L hp hL hLL hpL)) := by
  let q := 1-p
  have hq : q*q=q := by dsimp [q]; noncomm_ring [hp]
  have hpq : p*q=0 := by dsimp [q]; rw [mul_sub,mul_one,hp,sub_self]
  have hqp : q*p=0 := by dsimp [q]; rw [sub_mul,one_mul,hp,sub_self]
  have hqL : qᴴ*L=L*q := by dsimp [q]; simp [Matrix.conjTranspose_sub,hpL,sub_mul,mul_sub]
  have hP := orthogonalProjectionSum_class (scalarTensor e p) (scalarTensor f q) (scalarTensor J L)
    (tensor_idem_of_idem he hp) (tensor_idem_of_idem hf hq)
    (tensor_cross_zero hpq) (tensor_cross_zero hqp)
    (by rw [scalarTensor_star,hJ,hL]) (by rw [← scalarTensor_mul,hJJ,hLL,scalarTensor_one])
    (tensor_orthogonal heJ hpL) (tensor_orthogonal hfJ hqL)
  have hQ := orthogonalProjectionSum_class (scalarTensor f p) (scalarTensor f q) (scalarTensor J L)
    (tensor_idem_of_idem hf hp) (tensor_idem_of_idem hf hq)
    (tensor_cross_zero hpq) (tensor_cross_zero hqp)
    (by rw [scalarTensor_star,hJ,hL]) (by rw [← scalarTensor_mul,hJJ,hLL,scalarTensor_one])
    (tensor_orthogonal hfJ hpL) (tensor_orthogonal hfJ hqL)
  rw [exteriorProduct_orthogonalProjection,exteriorProduct_orthogonalProjection]
  unfold splitProjectionForm
  dsimp only
  rw [hP,hQ]
  abel

theorem splitProjectionForm_reference
    (f J : Matrix ι ι K) (p L : Matrix κ κ S)
    (hf : f*f=f) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hfJ : fᴴ*J=J*f)
    (hp : p*p=p) (hL : Lᴴ=L) (hLL : L*L=1) (hpL : pᴴ*L=L*p) :
    splitProjectionForm f f J p L hf hf hJ hJJ hfJ hfJ hp hL hLL hpL =
      projectionForm (scalarTensor f (1 : Matrix κ κ S)) (scalarTensor J L)
        (by rw [← scalarTensor_mul,hf,mul_one]) (by rw [scalarTensor_star,hJ,hL])
        (by rw [← scalarTensor_mul,hJJ,hLL,scalarTensor_one])
        (tensor_orthogonal hfJ (by simp)) := by
  have h : scalarTensor f p + scalarTensor f (1-p) = scalarTensor f 1 := by
    rw [← scalarTensor_add_right,add_sub_cancel]
  apply HermitianFormData.ext'
  · exact h
  · exact congrArg (fun a => scalarTensor J L * a) h
  · exact congrArg (fun a => a * scalarTensor J L) h

end SplitClass

end Novikov
