module

public import Novikov.BottLoopPair
public import Novikov.BottLaurent
public import Novikov.BottClutchTransport
public import Novikov.BottPeriodicity

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator unitInterval
open Matrix

namespace Novikov.BottIndex

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A]

abbrev circleClutchBase : Matrix (Fin 2) (Fin 2) A := blockTwo 1 0 0 0

abbrev circleClutchPairing (J : A) : Matrix (Fin 2) (Fin 2) A := blockTwo J 0 0 J

def intervalReverse (t : I) : I := ⟨1-t,by constructor <;> linarith [t.property.1,t.property.2]⟩

theorem intervalReverse_continuous : Continuous intervalReverse :=
  (continuous_const.sub continuous_subtype_val).subtype_mk _

@[simp] theorem intervalReverse_zero : intervalReverse 0=1 := by ext; simp [intervalReverse]

@[simp] theorem intervalReverse_one : intervalReverse 1=0 := by ext; simp [intervalReverse]

variable {J : A} (x : RelativePair J)

def circleClutchTransport : C(I,Matrix (Fin 2) (Fin 2) A) :=
  ⟨fun t => cancelPair x.u x.v (intervalReverse t),
    (continuous_cancelPair x.u x.v).comp intervalReverse_continuous⟩

def circleClutchTransportInv : C(I,Matrix (Fin 2) (Fin 2) A) :=
  ⟨fun t => cancelPairInv x.u x.v (intervalReverse t),
    (continuous_cancelPairInv x.u x.v).comp intervalReverse_continuous⟩

theorem circleClutchTransport_inverse (t : I) :
    circleClutchTransport x t*circleClutchTransportInv x t=1 ∧
      circleClutchTransportInv x t*circleClutchTransport x t=1 :=
  cancelPair_inverse x.u x.v x.uv x.vu _

theorem circleClutchTransport_unitary [StarModule ℝ A] (t : I) :
    star (circleClutchTransport x t)*circleClutchPairing J*circleClutchTransport x t =
      circleClutchPairing J :=
  cancelPair_unitary x.u x.v J x.unitary x.inverse_unitary _

@[simp] theorem circleClutchTransport_zero : circleClutchTransport x 0=1 := by
  change cancelPair x.u x.v (intervalReverse 0)=1
  rw [intervalReverse_zero,cancelPair_one _ _ x.uv]

@[simp] theorem circleClutchTransport_one : circleClutchTransport x 1=blockTwo x.u 0 0 x.v := by
  change cancelPair x.u x.v (intervalReverse 1)=_
  rw [intervalReverse_one,cancelPair_zero]

@[simp] theorem circleClutchTransportInv_zero : circleClutchTransportInv x 0=1 := by
  have h := (circleClutchTransport_inverse x 0).1
  rwa [circleClutchTransport_zero,one_mul] at h

@[simp] theorem circleClutchTransportInv_one : circleClutchTransportInv x 1=blockTwo x.v 0 0 x.u := by
  have h := (circleClutchTransport_inverse x 1).1
  rw [circleClutchTransport_one] at h
  have hi : blockTwo x.v 0 0 x.u*blockTwo x.u 0 0 x.v=1 := by
    simp [blockTwo_mul,blockTwo_one,x.uv,x.vu]
  calc
    _ = (blockTwo x.v 0 0 x.u*blockTwo x.u 0 0 x.v)*circleClutchTransportInv x 1 := by rw [hi,one_mul]
    _ = _ := by rw [mul_assoc,h,mul_one]

def circleClutchInterval (x : RelativePair J) : C(I,Matrix (Fin 2) (Fin 2) A) :=
  ⟨fun t => circleClutchTransport x t*circleClutchBase*circleClutchTransportInv x t,
    (circleClutchTransport x).continuous.mul continuous_const |>.mul (circleClutchTransportInv x).continuous⟩

theorem circleClutchInterval_idem (t : I) :
    circleClutchInterval x t*circleClutchInterval x t=circleClutchInterval x t := by
  set U := circleClutchTransport x t
  set V := circleClutchTransportInv x t
  let E : Matrix (Fin 2) (Fin 2) A := circleClutchBase
  have hE : E*E=E := by simp [E,blockTwo_mul]
  have hVU : V*U=1 := (circleClutchTransport_inverse x t).2
  change U*E*V*(U*E*V)=U*E*V
  calc
    _ = U*E*(V*U)*E*V := by noncomm_ring
    _ = _ := by rw [hVU,mul_one,mul_assoc U E E,hE]

theorem circleClutchInterval_orthogonal [StarModule ℝ A] (t : I) :
    star (circleClutchInterval x t)*circleClutchPairing J =
      circleClutchPairing J*circleClutchInterval x t := by
  set U := circleClutchTransport x t
  set V := circleClutchTransportInv x t
  let E : Matrix (Fin 2) (Fin 2) A := circleClutchBase
  let K := circleClutchPairing J
  have hK : star U*K*U=K := circleClutchTransport_unitary x t
  have hUV : U*V=1 := (circleClutchTransport_inverse x t).1
  have hVE : star V*K=K*U := by
    calc
      _ = star V*(star U*K*U) := congrArg (star V*·) hK.symm
      _ = star (U*V)*K*U := by rw [star_mul]; noncomm_ring
      _ = _ := by rw [hUV,star_one,one_mul]
  have hUE : star U*K=K*V := by
    calc
      _ = (star U*K*U)*V := by rw [mul_assoc,hUV,mul_one]
      _ = _ := by rw [hK]
  have hE : star E*K=K*E := by simp [E,K,blockTwo_star,blockTwo_mul]
  change star (U*E*V)*K=K*(U*E*V)
  calc
    _ = star V*star E*(star U*K) := by rw [star_mul,star_mul]; noncomm_ring
    _ = star V*(star E*K)*V := by rw [hUE]; noncomm_ring
    _ = (star V*K)*E*V := by rw [hE]; noncomm_ring
    _ = _ := by rw [hVE]; noncomm_ring

@[simp] theorem circleClutchInterval_zero : circleClutchInterval x 0=circleClutchBase := by
  change circleClutchTransport x 0*circleClutchBase*circleClutchTransportInv x 0=_
  rw [circleClutchTransport_zero,circleClutchTransportInv_zero,one_mul,mul_one]

@[simp] theorem circleClutchInterval_one : circleClutchInterval x 1=circleClutchBase := by
  change circleClutchTransport x 1*circleClutchBase*circleClutchTransportInv x 1=_
  simp [blockTwo_mul,x.uv]

def circleClutch : C(LoopCircle,Matrix (Fin 2) (Fin 2) A) :=
  descendLoop (circleClutchInterval x) ((circleClutchInterval_zero x).trans (circleClutchInterval_one x).symm)

theorem circleClutch_apply (t : I) :
    circleClutch x ((t : ℝ) : LoopCircle)=circleClutchInterval x t :=
  descendLoop_apply _ _ t

@[simp] theorem circleClutch_zero : circleClutch x (0 : LoopCircle)=circleClutchBase :=
  (circleClutch_apply x 0).trans (circleClutchInterval_zero x)

theorem circleClutch_idem : circleClutch x*circleClutch x=circleClutch x := by
  apply ContinuousMap.ext
  intro y
  obtain ⟨t,rfl⟩ := loopCircle_surjective y
  change circleClutch x ((t:ℝ):LoopCircle)*circleClutch x ((t:ℝ):LoopCircle)=_
  rw [circleClutch_apply]
  exact circleClutchInterval_idem x t

theorem circleClutch_orthogonal [StarModule ℝ A] [ContinuousStar A] :
    star (circleClutch x)*ContinuousMap.const LoopCircle (circleClutchPairing J)=
      ContinuousMap.const LoopCircle (circleClutchPairing J)*circleClutch x := by
  apply ContinuousMap.ext
  intro y
  obtain ⟨t,rfl⟩ := loopCircle_surjective y
  change star (circleClutch x ((t:ℝ):LoopCircle))*circleClutchPairing J=
    circleClutchPairing J*circleClutch x ((t:ℝ):LoopCircle)
  rw [circleClutch_apply]
  exact circleClutchInterval_orthogonal x t

theorem circleClutchTransport_monodromy :
    projectedUnitary (circleClutchTransport x 1) (circleClutchBase : Matrix (Fin 2) (Fin 2) A)=
      blockTwo x.u 0 0 1 := by
  rw [circleClutchTransport_one]
  unfold projectedUnitary
  simp only [blockTwo_mul,_root_.mul_one,mul_zero,add_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blockTwo]

end Novikov.BottIndex
