module

public import Novikov.LFormationCircleWitt

@[expose] public section

noncomputable section

open scoped Classical Matrix
open Matrix

namespace Novikov.BottIndex

variable {R : Type*} [Ring R] [StarRing R]

theorem oneDimForm_projection_sum_class (p q J : R) (hp : p*p=p) (hq : q*q=q)
    (hpq : p*q=0) (hqp : q*p=0) (hJ : star J=J) (hJJ : J*J=1)
    (hpJ : star p*J=J*p) (hqJ : star q*J=J*q) :
    Witt.ofData (oneDimForm (p+q) J (by simp [mul_add,add_mul,hp,hq,hpq,hqp]) hJ hJJ
      (by rw [star_add,add_mul,hpJ,hqJ,mul_add])) =
        Witt.ofData (oneDimForm p J hp hJ hJJ hpJ)+Witt.ofData (oneDimForm q J hq hJ hJJ hqJ) := by
  let P : Matrix (Fin 1) (Fin 1) R := diagonal (fun _=>p)
  let Q : Matrix (Fin 1) (Fin 1) R := diagonal (fun _=>q)
  let K : Matrix (Fin 1) (Fin 1) R := diagonal (fun _=>J)
  have hP : P*P=P := by simp only [P,Matrix.diagonal_mul_diagonal,hp]
  have hQ : Q*Q=Q := by simp only [Q,Matrix.diagonal_mul_diagonal,hq]
  have hPQ : P*Q=0 := by simp only [P,Q,Matrix.diagonal_mul_diagonal,hpq,Matrix.diagonal_zero]
  have hQP : Q*P=0 := by simp only [P,Q,Matrix.diagonal_mul_diagonal,hqp,Matrix.diagonal_zero]
  have hK : Kᴴ=K := by
    change (diagonal (fun _ : Fin 1=>J))ᴴ=diagonal (fun _=>J)
    rw [Matrix.diagonal_conjTranspose]
    exact congrArg diagonal (funext fun _=>hJ)
  have hKK : K*K=1 := by simp only [K,Matrix.diagonal_mul_diagonal,hJJ,Matrix.diagonal_one]
  have hPK : Pᴴ*K=K*P := by
    unfold P K
    rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun _=>hpJ)
  have hQK : Qᴴ*K=K*Q := by
    unfold Q K
    rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun _=>hqJ)
  have h := Cut.orthogonalProjectionSum_class P Q K hP hQ hPQ hQP hK hKK hPK hQK
  have he : P+Q=diagonal (fun _ : Fin 1=>p+q) := Matrix.diagonal_add _ _
  simp only [oneDimForm]
  have he' : HermitianFormData.projectionForm (P+Q) K (Cut.orthogonal_projection_sum hP hQ hPQ hQP)
      hK hKK (Cut.orthogonal_projection_sum_orth hPK hQK)=
    oneDimForm (p+q) J (by simp [mul_add,add_mul,hp,hq,hpq,hqp]) hJ hJJ
      (by rw [star_add,add_mul,hpJ,hqJ,mul_add]) := by
    apply HermitianFormData.ext' he
    · change K*(P+Q)=K*diagonal (fun _ : Fin 1=>p+q)
      rw [he]
    · change (P+Q)*K=diagonal (fun _ : Fin 1=>p+q)*K
      rw [he]
  rw [he'] at h
  exact h

theorem oneDimForm_eq_of_conjugate (p q J u v : R) (hp : p*p=p) (hq : q*q=q)
    (hJ : star J=J) (hJJ : J*J=1) (hpJ : star p*J=J*p) (hqJ : star q*J=J*q)
    (huv : u*v=1) (hvu : v*u=1) (huJ : star u*J*u=J) (h : q=u*p*v) :
    Witt.ofData (oneDimForm p J hp hJ hJJ hpJ)=Witt.ofData (oneDimForm q J hq hJ hJJ hqJ) := by
  let F := u*p
  let G := p*v
  have hFp : F*p=F := by dsimp [F]; rw [mul_assoc,hp]
  have hpG : p*G=G := by dsimp [G]; rw [← mul_assoc,hp]
  have hGF : G*F=p := by dsimp [G,F]; rw [show p*v*(u*p)=p*(v*u)*p by noncomm_ring,hvu,mul_one,hp]
  have hFG : F*G=q := by dsimp [F,G]; rw [show u*p*(p*v)=u*(p*p)*v by noncomm_ring,hp,← h]
  have hu' : star u*J=J*v := by
    calc
      _ = (star u*J*u)*v := by rw [mul_assoc,huv,mul_one]
      _ = _ := by rw [huJ]
  have hG : G=J*star F*J := by
    symm
    calc
      _ = J*star p*(star u*J) := by dsimp [F]; rw [star_mul]; noncomm_ring
      _ = J*(star p*J)*v := by rw [hu']; noncomm_ring
      _ = (J*J)*p*v := by rw [hpJ]; noncomm_ring
      _ = _ := by rw [hJJ,one_mul]
  let pp : Matrix (Fin 1) (Fin 1) R := diagonal (fun _=>p)
  let qq : Matrix (Fin 1) (Fin 1) R := diagonal (fun _=>q)
  let K : Matrix (Fin 1) (Fin 1) R := diagonal (fun _=>J)
  let FF : Matrix (Fin 1) (Fin 1) R := diagonal (fun _=>F)
  let GG : Matrix (Fin 1) (Fin 1) R := diagonal (fun _=>G)
  have hpp : pp*pp=pp := by simp only [pp,Matrix.diagonal_mul_diagonal,hp]
  have hqq : qq*qq=qq := by simp only [qq,Matrix.diagonal_mul_diagonal,hq]
  have hK : Kᴴ=K := by
    change (diagonal (fun _ : Fin 1=>J))ᴴ=diagonal (fun _=>J)
    rw [Matrix.diagonal_conjTranspose]
    exact congrArg diagonal (funext fun _=>hJ)
  have hKK : K*K=1 := by simp only [K,Matrix.diagonal_mul_diagonal,hJJ,Matrix.diagonal_one]
  have hpK : ppᴴ*K=K*pp := by
    unfold pp K
    rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun _=>hpJ)
  have hqK : qqᴴ*K=K*qq := by
    unfold qq K
    rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun _=>hqJ)
  exact Witt.ofData_isometry _ _ (HermitianFormData.projectionIsometry pp K qq K
    hpp hK hKK hpK hqq hK hKK hqK FF GG
    (by simp only [FF,pp,Matrix.diagonal_mul_diagonal,hFp])
    (by simp only [GG,pp,Matrix.diagonal_mul_diagonal,hpG])
    (by simp only [GG,FF,pp,Matrix.diagonal_mul_diagonal,hGF])
    (by simp only [FF,GG,qq,Matrix.diagonal_mul_diagonal,hFG])
    (by
      unfold GG K FF
      simp only [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
      exact congrArg diagonal (funext fun _=>hG)))

theorem oneDimForm_map_of_products {S : Type*} [Ring S] [StarRing S]
    (f : R →⋆ₙ+* S) (p J : R) (q K : S)
    (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1) (hpJ : star p*J=J*p)
    (hq : q*q=q) (hK : star K=K) (hKK : K*K=1) (hqK : star q*K=K*q)
    (he : f p=q) (hg : f (J*p)=K*q) (hi : f (p*J)=q*K) :
    (oneDimForm p J hp hJ hJJ hpJ).map f=oneDimForm q K hq hK hKK hqK := by
  apply HermitianFormData.ext'
  · change (diagonal (fun _ : Fin 1=>p)).map f=diagonal (fun _ : Fin 1=>q)
    ext i j : 1
    fin_cases i
    fin_cases j
    simpa only [Matrix.map_apply,Matrix.diagonal_apply_eq] using he
  · change (diagonal (fun _ : Fin 1=>J)*diagonal (fun _ : Fin 1=>p)).map f=
      diagonal (fun _ : Fin 1=>K)*diagonal (fun _ : Fin 1=>q)
    rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    ext i j : 1
    fin_cases i
    fin_cases j
    simpa only [Matrix.map_apply,Matrix.diagonal_apply_eq] using hg
  · change (diagonal (fun _ : Fin 1=>p)*diagonal (fun _ : Fin 1=>J)).map f=
      diagonal (fun _ : Fin 1=>q)*diagonal (fun _ : Fin 1=>K)
    rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    ext i j : 1
    fin_cases i
    fin_cases j
    simpa only [Matrix.map_apply,Matrix.diagonal_apply_eq] using hi

theorem oneDimForm_map_class_of_products {S : Type*} [Ring S] [StarRing S]
    (f : R →⋆ₙ+* S) (p J : R) (q K : S)
    (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1) (hpJ : star p*J=J*p)
    (hq : q*q=q) (hK : star K=K) (hKK : K*K=1) (hqK : star q*K=K*q)
    (he : f p=q) (hg : f (J*p)=K*q) (hi : f (p*J)=q*K) :
    Witt.map f (Witt.ofData (oneDimForm p J hp hJ hJJ hpJ))=
      Witt.ofData (oneDimForm q K hq hK hKK hqK) := by
  rw [Witt.map_ofData,oneDimForm_map_of_products f p J q K hp hJ hJJ hpJ hq hK hKK hqK he hg hi]

end Novikov.BottIndex
