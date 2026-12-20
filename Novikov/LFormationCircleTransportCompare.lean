module

public import Novikov.LFormationCircleMonodromy
public import Novikov.LFormationCircleWitt

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator unitInterval
open Matrix

namespace Novikov.BottIndex

variable {A : Type*} [NormedRing A] [StarRing A] [ContinuousStar A]

def circleProjectionForm (p : C(LoopCircle,A)) (J : A) (hp:p*p=p)
    (hJ:star J=J) (hJJ:J*J=1) (hpJ:∀ t,star (p t)*J=J*p t) : HermitianFormData C(LoopCircle,A) (Fin 1) :=
  oneDimForm p (ContinuousMap.const LoopCircle J) hp
    (ContinuousMap.ext fun _=>hJ) (ContinuousMap.ext fun _=>hJJ)
    (ContinuousMap.ext hpJ)

variable {p q : C(LoopCircle,A)} {J : A}
  (a : CircleProjectionTransport p J) (b : CircleProjectionTransport q J)
  (hBase : p 0=q 0)

namespace CircleProjectionTransport

omit [ContinuousStar A] in
theorem initialInv (a : CircleProjectionTransport p J) : a.V 0=1 := by
  have h := (a.inverse 0).1
  rwa [a.initial,one_mul] at h

omit [ContinuousStar A] in
theorem projectionTransport (a : CircleProjectionTransport p J) (t : I) :
    a.U t*p 0*a.V t=circleInterval p t := by
  rw [a.carries,mul_assoc,(a.inverse t).1,mul_one]

omit [ContinuousStar A] in
theorem inversePairing (a : CircleProjectionTransport p J) (t : I) :
    star (a.U t)*J=J*a.V t := by
  calc
    _ = (star (a.U t)*J*a.U t)*a.V t := by rw [mul_assoc,(a.inverse t).1,mul_one]
    _ = _ := by rw [a.unitary]

omit [ContinuousStar A] in
theorem inverseUnitary (a : CircleProjectionTransport p J) (t : I) :
    star (a.V t)*J*a.V t=J := by
  calc
    _ = star (a.V t)*(star (a.U t)*J*a.U t)*a.V t := congrArg (fun z=>star (a.V t)*z*a.V t) (a.unitary t).symm
    _ = star (a.U t*a.V t)*J*(a.U t*a.V t) := by rw [star_mul]; noncomm_ring
    _ = _ := by rw [(a.inverse t).1,star_one,one_mul,mul_one]

omit [ContinuousStar A] in
theorem inverseInversePairing (a : CircleProjectionTransport p J) (t : I) :
    star (a.V t)*J=J*a.U t := by
  calc
    _ = (star (a.V t)*J*a.V t)*a.U t := by rw [mul_assoc,(a.inverse t).2,mul_one]
    _ = _ := by rw [a.inverseUnitary]

end CircleProjectionTransport

def circlePartialForward : C(I,A) :=
  ⟨fun t=>b.U t*p 0*a.V t,(b.U.continuous.mul continuous_const).mul a.V.continuous⟩

def circlePartialBackward : C(I,A) :=
  ⟨fun t=>a.U t*p 0*b.V t,(a.U.continuous.mul continuous_const).mul b.V.continuous⟩

omit [ContinuousStar A] in
theorem circlePartialForward_zero : circlePartialForward a b 0=p 0 := by
  change b.U 0*p 0*a.V 0=_
  rw [b.initial,a.initialInv,one_mul,mul_one]

omit [ContinuousStar A] in
theorem circlePartialBackward_zero : circlePartialBackward a b 0=p 0 := by
  change a.U 0*p 0*b.V 0=_
  rw [a.initial,b.initialInv,one_mul,mul_one]

variable (hEnd : b.U 1*p 0=a.U 1*p 0)

include hEnd in
omit [ContinuousStar A] in
theorem circlePartialForward_one : circlePartialForward a b 1=p 0 := by
  change b.U 1*p 0*a.V 1=_
  rw [hEnd,a.projectionTransport,circleInterval_one]

include hBase hEnd in
omit [ContinuousStar A] in
theorem circlePartialBackward_one : circlePartialBackward a b 1=p 0 := by
  change a.U 1*p 0*b.V 1=_
  rw [← hEnd,hBase,b.projectionTransport,circleInterval_one]

def circlePartialIsoForward : C(LoopCircle,A) :=
  descendLoop (circlePartialForward a b) ((circlePartialForward_zero a b).trans (circlePartialForward_one a b hEnd).symm)

def circlePartialIsoBackward : C(LoopCircle,A) :=
  descendLoop (circlePartialBackward a b) ((circlePartialBackward_zero a b).trans (circlePartialBackward_one a b hBase hEnd).symm)

omit [ContinuousStar A] in
theorem circlePartialIsoForward_apply (t : I) :
    circlePartialIsoForward a b hEnd ((t:ℝ):LoopCircle)=circlePartialForward a b t :=
  descendLoop_apply _ _ t

omit [ContinuousStar A] in
theorem circlePartialIsoBackward_apply (t : I) :
    circlePartialIsoBackward a b hBase hEnd ((t:ℝ):LoopCircle)=circlePartialBackward a b t :=
  descendLoop_apply _ _ t

include hBase hEnd in
omit [ContinuousStar A] in
theorem circlePartialIso_inverse (hp : p*p=p) :
    circlePartialIsoForward a b hEnd*p=circlePartialIsoForward a b hEnd ∧
    p*circlePartialIsoBackward a b hBase hEnd=circlePartialIsoBackward a b hBase hEnd ∧
    circlePartialIsoBackward a b hBase hEnd*circlePartialIsoForward a b hEnd=p ∧
    circlePartialIsoForward a b hEnd*circlePartialIsoBackward a b hBase hEnd=q := by
  let E := p 0
  have hE : E*E=E := congrArg (fun f : C(LoopCircle,A)=>f 0) hp
  have hP (t : I) : p ((t:ℝ):LoopCircle)=a.U t*E*a.V t := (a.projectionTransport t).symm
  have hQ (t : I) : q ((t:ℝ):LoopCircle)=b.U t*E*b.V t := by
    rw [show E=q 0 from hBase]
    exact (b.projectionTransport t).symm
  refine ⟨?_,?_,?_,?_⟩
  · apply ContinuousMap.ext
    intro y
    obtain ⟨t,rfl⟩ := loopCircle_surjective y
    change circlePartialIsoForward a b hEnd ((t:ℝ):LoopCircle)*p ((t:ℝ):LoopCircle)=_
    rw [circlePartialIsoForward_apply,hP]
    change b.U t*E*a.V t*(a.U t*E*a.V t)=b.U t*E*a.V t
    rw [show b.U t*E*a.V t*(a.U t*E*a.V t)=b.U t*E*(a.V t*a.U t)*E*a.V t by noncomm_ring,
      (a.inverse t).2,mul_one,mul_assoc (b.U t) E E,hE]
  · apply ContinuousMap.ext
    intro y
    obtain ⟨t,rfl⟩ := loopCircle_surjective y
    change p ((t:ℝ):LoopCircle)*circlePartialIsoBackward a b hBase hEnd ((t:ℝ):LoopCircle)=_
    rw [circlePartialIsoBackward_apply,hP]
    change a.U t*E*a.V t*(a.U t*E*b.V t)=a.U t*E*b.V t
    rw [show a.U t*E*a.V t*(a.U t*E*b.V t)=a.U t*E*(a.V t*a.U t)*E*b.V t by noncomm_ring,
      (a.inverse t).2,mul_one,mul_assoc (a.U t) E E,hE]
  · apply ContinuousMap.ext
    intro y
    obtain ⟨t,rfl⟩ := loopCircle_surjective y
    change circlePartialIsoBackward a b hBase hEnd ((t:ℝ):LoopCircle)*
      circlePartialIsoForward a b hEnd ((t:ℝ):LoopCircle)=_
    rw [circlePartialIsoBackward_apply,circlePartialIsoForward_apply,hP]
    change a.U t*E*b.V t*(b.U t*E*a.V t)=a.U t*E*a.V t
    rw [show a.U t*E*b.V t*(b.U t*E*a.V t)=a.U t*E*(b.V t*b.U t)*E*a.V t by noncomm_ring,
      (b.inverse t).2,mul_one,mul_assoc (a.U t) E E,hE]
  · apply ContinuousMap.ext
    intro y
    obtain ⟨t,rfl⟩ := loopCircle_surjective y
    change circlePartialIsoForward a b hEnd ((t:ℝ):LoopCircle)*
      circlePartialIsoBackward a b hBase hEnd ((t:ℝ):LoopCircle)=_
    rw [circlePartialIsoForward_apply,circlePartialIsoBackward_apply,hQ]
    change b.U t*E*a.V t*(a.U t*E*b.V t)=b.U t*E*b.V t
    rw [show b.U t*E*a.V t*(a.U t*E*b.V t)=b.U t*E*(a.V t*a.U t)*E*b.V t by noncomm_ring,
      (a.inverse t).2,mul_one,mul_assoc (b.U t) E E,hE]

include hBase hEnd in
theorem circlePartialIso_adjoint (hJJ : J*J=1) (hpJ : star (p 0)*J=J*p 0) :
    circlePartialIsoBackward a b hBase hEnd=
      ContinuousMap.const LoopCircle J*star (circlePartialIsoForward a b hEnd)*ContinuousMap.const LoopCircle J := by
  apply ContinuousMap.ext
  intro y
  obtain ⟨t,rfl⟩ := loopCircle_surjective y
  change circlePartialIsoBackward a b hBase hEnd ((t:ℝ):LoopCircle)=
    J*star (circlePartialIsoForward a b hEnd ((t:ℝ):LoopCircle))*J
  rw [circlePartialIsoBackward_apply,circlePartialIsoForward_apply]
  change a.U t*p 0*b.V t=J*star (b.U t*p 0*a.V t)*J
  symm
  calc
    _ = J*star (a.V t)*star (p 0)*(star (b.U t)*J) := by rw [star_mul,star_mul]; noncomm_ring
    _ = J*star (a.V t)*(star (p 0)*J)*b.V t := by rw [b.inversePairing]; noncomm_ring
    _ = J*(star (a.V t)*J)*p 0*b.V t := by rw [hpJ]; noncomm_ring
    _ = _ := by rw [a.inverseInversePairing,← mul_assoc J J (a.U t),hJJ,one_mul]

include hBase hEnd in
theorem circleProjectionForm_eq_of_transport (hp : p*p=p) (hq : q*q=q)
    (hJ : star J=J) (hJJ : J*J=1) (hpJ : ∀ t,star (p t)*J=J*p t)
    (hqJ : ∀ t,star (q t)*J=J*q t) :
    Witt.ofData (circleProjectionForm p J hp hJ hJJ hpJ) =
      Witt.ofData (circleProjectionForm q J hq hJ hJJ hqJ) := by
  let pp : Matrix (Fin 1) (Fin 1) C(LoopCircle,A) := diagonal (fun _=>p)
  let qq : Matrix (Fin 1) (Fin 1) C(LoopCircle,A) := diagonal (fun _=>q)
  let K : Matrix (Fin 1) (Fin 1) C(LoopCircle,A) :=
    diagonal (fun _=>ContinuousMap.const LoopCircle J)
  let F : Matrix (Fin 1) (Fin 1) C(LoopCircle,A) := diagonal (fun _=>circlePartialIsoForward a b hEnd)
  let G : Matrix (Fin 1) (Fin 1) C(LoopCircle,A) := diagonal (fun _=>circlePartialIsoBackward a b hBase hEnd)
  have h := circlePartialIso_inverse a b hBase hEnd hp
  have hz := circlePartialIso_adjoint a b hBase hEnd hJJ (hpJ 0)
  let J₀ : C(LoopCircle,A) := ContinuousMap.const LoopCircle J
  have hJs : star J₀=J₀ := ContinuousMap.ext fun _=>hJ
  have hJ₂ : J₀*J₀=1 := ContinuousMap.ext fun _=>hJJ
  have hPJ : star p*J₀=J₀*p := ContinuousMap.ext hpJ
  have hQJ : star q*J₀=J₀*q := ContinuousMap.ext hqJ
  have hpp : pp*pp=pp := by simp only [pp,Matrix.diagonal_mul_diagonal,hp]
  have hqq : qq*qq=qq := by simp only [qq,Matrix.diagonal_mul_diagonal,hq]
  have hK : Kᴴ=K := by
    change (diagonal (fun _ : Fin 1=>J₀))ᴴ=diagonal (fun _=>J₀)
    rw [Matrix.diagonal_conjTranspose]
    exact congrArg diagonal (funext fun _=>hJs)
  have hKK : K*K=1 := by
    change diagonal (fun _ : Fin 1=>J₀)*diagonal (fun _=>J₀)=1
    simp only [Matrix.diagonal_mul_diagonal,hJ₂,Matrix.diagonal_one]
  have hpK : ppᴴ*K=K*pp := by
    change (diagonal (fun _ : Fin 1=>p))ᴴ*diagonal (fun _=>J₀)=diagonal (fun _=>J₀)*diagonal (fun _=>p)
    rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun _=>hPJ)
  have hqK : qqᴴ*K=K*qq := by
    change (diagonal (fun _ : Fin 1=>q))ᴴ*diagonal (fun _=>J₀)=diagonal (fun _=>J₀)*diagonal (fun _=>q)
    rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun _=>hQJ)
  have hFp : F*pp=F := by simp only [F,pp,Matrix.diagonal_mul_diagonal,h.1]
  have hpG : pp*G=G := by simp only [pp,G,Matrix.diagonal_mul_diagonal,h.2.1]
  have hGF : G*F=pp := by simp only [G,F,pp,Matrix.diagonal_mul_diagonal,h.2.2.1]
  have hFG : F*G=qq := by simp only [F,G,qq,Matrix.diagonal_mul_diagonal,h.2.2.2]
  have hG : G=K*Fᴴ*K := by
    change diagonal (fun _ : Fin 1=>circlePartialIsoBackward a b hBase hEnd)=
      diagonal (fun _=>J₀)*(diagonal (fun _=>circlePartialIsoForward a b hEnd))ᴴ*diagonal (fun _=>J₀)
    simp only [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
    exact congrArg (fun x => diagonal (fun _ : Fin 1=>x)) hz
  exact Witt.ofData_isometry _ _ (HermitianFormData.projectionIsometry pp K qq K
    hpp hK hKK hpK hqq hK hKK hqK F G hFp hpG hGF hFG hG)

end Novikov.BottIndex
