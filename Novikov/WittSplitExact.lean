module

public import Novikov.WittStableContinuity
public import Novikov.WittEquiv

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix

namespace Novikov

variable {R : Type*} [Ring R] [StarRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace HermitianFormData

def projectionConjugateIsometry (p q J u v : Matrix ι ι R)
    (hp : p*p=p) (hq : q*q=q) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hpJ : pᴴ*J=J*p) (hqJ : qᴴ*J=J*q)
    (huv : u*v=1) (hvu : v*u=1) (hup : u*p=q*u) (huJ : uᴴ*J=J*v) :
    (projectionForm p J hp hJ hJJ hpJ).Isometry (projectionForm q J hq hJ hJJ hqJ) := by
  have hpv : p*v=v*q := by
    calc
      p*v = v*u*p*v := by rw [hvu,Matrix.one_mul]
      _ = v*(u*p)*v := by simp only [Matrix.mul_assoc]
      _ = v*(q*u)*v := by rw [hup]
      _ = v*q*(u*v) := by simp only [Matrix.mul_assoc]
      _ = v*q := by rw [huv,Matrix.mul_one]
  have hpstar : J*pᴴ=p*J := by
    calc
      J*pᴴ = J*pᴴ*(J*J) := by rw [hJJ,Matrix.mul_one]
      _ = J*(pᴴ*J)*J := by simp only [Matrix.mul_assoc]
      _ = J*(J*p)*J := by rw [hpJ]
      _ = p*J := by rw [← Matrix.mul_assoc J J p,hJJ,Matrix.one_mul]
  have hvs : v=J*uᴴ*J := by rw [Matrix.mul_assoc J uᴴ J,huJ,← Matrix.mul_assoc,hJJ,Matrix.one_mul]
  refine projectionIsometry p J q J hp hJ hJJ hpJ hq hJ hJJ hqJ (u*p) (p*v) ?_ ?_ ?_ ?_ ?_
  · rw [Matrix.mul_assoc,hp]
  · rw [← Matrix.mul_assoc,hp]
  · calc
      p*v*(u*p)=p*(v*u)*p := by simp only [Matrix.mul_assoc]
      _=p := by rw [hvu,Matrix.mul_one,hp]
  · calc
      u*p*(p*v)=u*p*v := by rw [Matrix.mul_assoc,← Matrix.mul_assoc p p v,hp,← Matrix.mul_assoc]
      _=q := by rw [hup,Matrix.mul_assoc,huv,Matrix.mul_one]
  · rw [hvs,Matrix.conjTranspose_mul]
    calc
      p*(J*uᴴ*J)=(p*J)*uᴴ*J := by simp only [Matrix.mul_assoc]
      _=J*(pᴴ*uᴴ)*J := by rw [← hpstar,Matrix.mul_assoc J pᴴ uᴴ]

def switchUnitary (p : Matrix ι ι R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  fromBlocks p (1-p) (1-p) p

def pairJ (J : Matrix ι ι R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R := fromBlocks J 0 0 J

omit [StarRing R] in
theorem switchUnitary_sq (p : Matrix ι ι R) (hp : p*p=p) : switchUnitary p * switchUnitary p = 1 := by
  have h1 : (1-p)*(1-p)=1-p := by rw [sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hp,sub_self,sub_zero]
  have h2 : p*(1-p)=0 := by rw [Matrix.mul_sub,Matrix.mul_one,hp,sub_self]
  have h3 : (1-p)*p=0 := by rw [sub_mul,Matrix.one_mul,hp,sub_self]
  simp only [switchUnitary,fromBlocks_multiply,hp,h1,h2,h3,add_zero,add_sub_cancel,sub_add_cancel]
  exact (Matrix.fromBlocks_one (l := ι) (m := ι) (α := R))

theorem switchUnitary_relative (p J : Matrix ι ι R) (hpJ : pᴴ*J=J*p) :
    (switchUnitary p)ᴴ * pairJ J = pairJ J * switchUnitary p := by
  simp [switchUnitary,pairJ,fromBlocks_multiply,fromBlocks_conjTranspose,conjTranspose_sub,Matrix.mul_sub,sub_mul,hpJ]

omit [Fintype ι] [DecidableEq ι] in
theorem pairJ_selfAdjoint (J : Matrix ι ι R) (hJ : Jᴴ=J) : (pairJ J)ᴴ=pairJ J := by
  simp [pairJ,fromBlocks_conjTranspose,hJ]

omit [StarRing R] in
theorem pairJ_sq (J : Matrix ι ι R) (hJJ : J*J=1) : pairJ J * pairJ J=1 := by simp [pairJ,fromBlocks_multiply,hJJ]

def differenceProjection (p p0 : Matrix ι ι R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  switchUnitary p0 * fromBlocks p 0 0 (1-p0) * switchUnitary p0

omit [StarRing R] in
theorem differenceProjection_sq (p p0 : Matrix ι ι R) (hp : p*p=p) (hp0 : p0*p0=p0) :
    differenceProjection p p0 * differenceProjection p p0 = differenceProjection p p0 := by
  let A := fromBlocks p 0 0 (1-p0)
  let U := switchUnitary p0
  have hA : A*A=A := by
    have h : (1-p0)*(1-p0)=1-p0 := by rw [sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hp0,sub_self,sub_zero]
    simp [A,fromBlocks_multiply,hp,h]
  change U*A*U*(U*A*U)=U*A*U
  calc
    U*A*U*(U*A*U)=U*A*(U*U)*A*U := by simp only [Matrix.mul_assoc]
    _=U*A*U := by rw [switchUnitary_sq p0 hp0,Matrix.mul_one,Matrix.mul_assoc U A A,hA]

theorem differenceProjection_relative (p p0 J : Matrix ι ι R) (hpJ : pᴴ*J=J*p) (hp0J : p0ᴴ*J=J*p0) :
    (differenceProjection p p0)ᴴ*pairJ J=pairJ J*differenceProjection p p0 := by
  let A := fromBlocks p 0 0 (1-p0)
  let U := switchUnitary p0
  have hA : Aᴴ*pairJ J=pairJ J*A := by
    simp [A,pairJ,fromBlocks_conjTranspose,fromBlocks_multiply,conjTranspose_sub,Matrix.mul_sub,sub_mul,hpJ,hp0J]
  have hU := switchUnitary_relative p0 J hp0J
  change (U*A*U)ᴴ*pairJ J=pairJ J*(U*A*U)
  have hU' : Uᴴ * pairJ J = pairJ J * U := hU
  calc
    (U*A*U)ᴴ*pairJ J=Uᴴ*(Aᴴ*(Uᴴ*pairJ J)) := by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _=Uᴴ*(Aᴴ*(pairJ J*U)) := by rw [hU']
    _=Uᴴ*((Aᴴ*pairJ J)*U) := by simp only [Matrix.mul_assoc]
    _=Uᴴ*((pairJ J*A)*U) := by rw [hA]
    _=(Uᴴ*pairJ J)*(A*U) := by simp only [Matrix.mul_assoc]
    _=pairJ J*(U*A*U) := by rw [hU']; simp only [Matrix.mul_assoc]

omit [StarRing R] in
theorem differenceProjection_self (p : Matrix ι ι R) (hp : p*p=p) : differenceProjection p p=fromBlocks 1 0 0 0 := by
  have h1 : (1-p)*(1-p)=1-p := by rw [sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hp,sub_self,sub_zero]
  have h2 : p*(1-p)=0 := by rw [Matrix.mul_sub,Matrix.mul_one,hp,sub_self]
  have h3 : (1-p)*p=0 := by rw [sub_mul,Matrix.one_mul,hp,sub_self]
  simp [differenceProjection,switchUnitary,fromBlocks_multiply,hp,h1,h2,h3]

theorem differenceProjection_class (p p0 J : Matrix ι ι R)
    (hp : p*p=p) (hp0 : p0*p0=p0) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hpJ : pᴴ*J=J*p) (hp0J : p0ᴴ*J=J*p0) :
    Witt.ofData (projectionForm (differenceProjection p p0) (pairJ J)
      (differenceProjection_sq p p0 hp hp0) (pairJ_selfAdjoint J hJ) (pairJ_sq J hJJ)
      (differenceProjection_relative p p0 J hpJ hp0J)) -
    Witt.ofData (projectionForm p J hp hJ hJJ hpJ) =
    Witt.ofData (projectionForm 1 J (by simp) hJ hJJ (by simp)) -
    Witt.ofData (projectionForm p0 J hp0 hJ hJJ hp0J) := by
  let A := fromBlocks p 0 0 (1-p0)
  let U := switchUnitary p0
  let Q := differenceProjection p p0
  have h1 : (1-p0)*(1-p0)=1-p0 := by rw [sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hp0,sub_self,sub_zero]
  have h2 : (1-p0)ᴴ*J=J*(1-p0) := by rw [conjTranspose_sub,conjTranspose_one,sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hp0J]
  have hA : A*A=A := by simp [A,fromBlocks_multiply,hp,h1]
  have hAJ : Aᴴ*pairJ J=pairJ J*A := by
    simp [A,pairJ,fromBlocks_multiply,fromBlocks_conjTranspose,hpJ,sub_mul,Matrix.mul_sub,hp0J]
  have hU := switchUnitary_sq p0 hp0
  have hUP : U*A=Q*U := by
    change U*A=U*A*U*U
    rw [Matrix.mul_assoc (U*A) U U,hU,Matrix.mul_one]
  have h := Witt.ofData_isometry _ _ (projectionConjugateIsometry A Q (pairJ J) U U hA
    (differenceProjection_sq p p0 hp hp0) (pairJ_selfAdjoint J hJ) (pairJ_sq J hJJ)
    hAJ (differenceProjection_relative p p0 J hpJ hp0J) hU hU hUP
    (switchUnitary_relative p0 J hp0J))
  have hh := projectionForm_sum p J (1-p0) J hp hJ hJJ hpJ h1 hJ hJJ h2
  change projectionForm A (pairJ J) hA (pairJ_selfAdjoint J hJ) (pairJ_sq J hJJ) hAJ = _ at hh
  rw [hh,Witt.ofData_sum] at h
  have hc := Witt.ofData_isometry _ _ (projectionComplementIsometry p0 J hp0 hJ hJJ hp0J)
  rw [Witt.ofData_sum] at hc
  change Witt.ofData _ + Witt.ofData (projectionForm (1-p0) J h1 hJ hJJ h2) = _ at hc
  change Witt.ofData _ - Witt.ofData _ = _ - Witt.ofData _
  rw [← h,← hc]
  abel

theorem differenceProjection_map {T : Type*} [Ring T] [StarRing T]
    (f : R →⋆ₙ+* T) (hf : f 1 = 1) (p p0 : Matrix ι ι R) :
    (differenceProjection p p0).map f = differenceProjection (p.map f) (p0.map f) := by
  have h (q : Matrix ι ι R) : (1-q).map f = 1-q.map f := by
    ext i j
    simp only [Matrix.map_apply,Matrix.sub_apply,map_sub]
    by_cases hij : i=j <;> simp [Matrix.one_apply,hij,hf]
  simp only [differenceProjection,switchUnitary,Matrix.map_mul,fromBlocks_map,h,Matrix.map_zero _ (map_zero f)]

omit [Fintype ι] [DecidableEq ι] in
theorem pairJ_map {T : Type*} [Ring T] [StarRing T]
    (f : R →⋆ₙ+* T) (J : Matrix ι ι R) :
    (pairJ J).map f = pairJ (J.map f) := by
  simp [pairJ,fromBlocks_map,Matrix.map_zero _ (map_zero f)]

end HermitianFormData

end Novikov
