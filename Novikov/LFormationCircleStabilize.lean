module

public import Novikov.LFormationCircleTransportCompare

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator unitInterval

namespace Novikov.BottIndex

variable {A : Type*} [NormedRing A] [StarRing A]

local notation "M" => Matrix (Fin 2) (Fin 2) A

def swapComplement (p : A) : M := blockTwo p (1-p) (1-p) p

omit [StarRing A] in
theorem swapComplement_sq (p : A) (hp : p*p=p) : swapComplement p*swapComplement p=1 := by
  have h₁ : p*(1-p)=0 := by rw [mul_sub,mul_one,hp,sub_self]
  have h₂ : (1-p)*p=0 := by rw [sub_mul,one_mul,hp,sub_self]
  have h₃ : (1-p)*(1-p)=1-p := by rw [mul_sub,mul_one,h₂,sub_zero]
  simp [swapComplement,blockTwo_mul,hp,h₁,h₂,h₃,blockTwo_one]

theorem swapComplement_adjoint (p J : A) (hpJ : star p*J=J*p) :
    star (swapComplement p)*circleClutchPairing J=circleClutchPairing J*swapComplement p := by
  have hqJ : star (1-p)*J=J*(1-p) := by rw [star_sub,star_one,sub_mul,one_mul,hpJ,mul_sub,mul_one]
  simp only [swapComplement,blockTwo_star,blockTwo_mul,mul_zero,zero_mul,add_zero,zero_add,hpJ,hqJ]

theorem swapComplement_unitary (p J : A) (hp : p*p=p) (hpJ : star p*J=J*p) :
    star (swapComplement p)*circleClutchPairing J*swapComplement p=circleClutchPairing J := by
  rw [swapComplement_adjoint p J hpJ,mul_assoc,swapComplement_sq p hp,mul_one]

omit [StarRing A] in
theorem swapComplement_base (p : A) (hp : p*p=p) :
    swapComplement p*blockTwo p 0 0 (1-p)*swapComplement p=circleClutchBase := by
  have h₁ : p*(1-p)=0 := by rw [mul_sub,mul_one,hp,sub_self]
  have h₂ : (1-p)*p=0 := by rw [sub_mul,one_mul,hp,sub_self]
  have h₃ : (1-p)*(1-p)=1-p := by rw [mul_sub,mul_one,h₂,sub_zero]
  simp [swapComplement,blockTwo_mul,hp,h₁,h₂,h₃]

omit [StarRing A] in
theorem swapComplement_endpoint (p u : A) (hp : p*p=p) (hu : Commute u p) :
    swapComplement p*blockTwo u 0 0 1*swapComplement p*circleClutchBase=
      blockTwo (projectedUnitary u p) 0 0 0 := by
  have h₁ : p*(1-p)=0 := by rw [mul_sub,mul_one,hp,sub_self]
  have h₂ : (1-p)*p=0 := by rw [sub_mul,one_mul,hp,sub_self]
  have h₃ : (1-p)*(1-p)=1-p := by rw [mul_sub,mul_one,h₂,sub_zero]
  have h₄ : p*u*p=u*p := by rw [← hu.eq,mul_assoc,hp]
  have h₅ : (1-p)*u*p=0 := by rw [mul_assoc,hu.eq,← mul_assoc,h₂,zero_mul]
  simp [swapComplement,projectedUnitary,blockTwo_mul,h₁,h₂,h₃,h₄,h₅,add_sub_assoc]

variable (p : C(LoopCircle,A))

def circleStabilized : C(LoopCircle,M) :=
  ⟨fun t=>blockTwo (p t) 0 0 (1-p 0),
    continuous_blockTwo p.continuous continuous_const continuous_const continuous_const⟩

def circleStabilizedConj : C(LoopCircle,M) :=
  ContinuousMap.const LoopCircle (swapComplement (p 0))*circleStabilized p*
    ContinuousMap.const LoopCircle (swapComplement (p 0))

omit [StarRing A] in
theorem circleStabilizedConj_zero (hp : p*p=p) :
    circleStabilizedConj p 0=circleClutchBase := swapComplement_base (p 0)
      (congrArg (fun f : C(LoopCircle,A)=>f 0) hp)

end Novikov.BottIndex
