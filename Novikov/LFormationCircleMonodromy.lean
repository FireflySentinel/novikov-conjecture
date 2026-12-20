module

public import Novikov.LFormationCircleClutch

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator unitInterval

namespace Novikov.BottIndex

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [StarRing A] [StarModule ℝ A] [ContinuousStar A]

def circleInterval (p : C(LoopCircle,A)) : C(I,A) :=
  ⟨fun t => p ((t:ℝ):LoopCircle),p.continuous.comp ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_subtype_val)⟩

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A] [StarModule ℝ A] [ContinuousStar A] in
@[simp] theorem circleInterval_zero (p : C(LoopCircle,A)) : circleInterval p 0=p 0 := rfl

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A] [StarModule ℝ A] [ContinuousStar A] in
@[simp] theorem circleInterval_one (p : C(LoopCircle,A)) : circleInterval p 1=p 0 := by
  have hz : ((1:ℝ):LoopCircle)=((0:ℝ):LoopCircle) := by simp
  exact congrArg p hz

structure CircleProjectionTransport (p : C(LoopCircle,A)) (J : A) where
  U : C(I,A)
  V : C(I,A)
  inverse : ∀ t,U t*V t=1 ∧ V t*U t=1
  carries : ∀ t,U t*p 0=circleInterval p t*U t
  unitary : ∀ t,star (U t)*J*U t=J
  initial : U 0=1

variable (p : C(LoopCircle,A)) (J : A)
  (hp : p*p=p) (hpJ : ∀ t,star (p t)*J=J*p t)

include hp hpJ in
theorem exists_circleProjectionTransport : Nonempty (CircleProjectionTransport p J) := by
  let q : C(I × Unit,A) := ⟨fun w => circleInterval p w.1,(circleInterval p).continuous.comp continuous_fst⟩
  have hq (w : I × Unit) : q w*q w=q w := congrArg (fun f : C(LoopCircle,A) => f ((w.1:ℝ):LoopCircle)) hp
  have hqJ (w : I × Unit) : star (q w)*J=J*q w := hpJ ((w.1:ℝ):LoopCircle)
  obtain ⟨U,V,hUV,hU,hUJ,hU0,_⟩ := exists_hermitian_projection_transport q hq J hqJ
  exact ⟨{
    U := ⟨fun t => U (t,()),U.continuous.comp (continuous_id.prodMk continuous_const)⟩
    V := ⟨fun t => V (t,()),V.continuous.comp (continuous_id.prodMk continuous_const)⟩
    inverse t := hUV (t,())
    carries t := hU (t,())
    unitary t := hUJ (t,())
    initial := hU0 () }⟩

namespace CircleProjectionTransport

variable {p J}

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℝ A] [ContinuousStar A] in
theorem endpoint_commute (a : CircleProjectionTransport p J) : Commute (a.U 1) (p 0) := by
  change a.U 1*p 0=p 0*a.U 1
  simpa only [circleInterval_one] using a.carries 1

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A] [StarModule ℝ A] [ContinuousStar A] in
theorem reference_idem (hp : p*p=p) : p 0*p 0=p 0 :=
  congrArg (fun f : C(LoopCircle,A) => f 0) hp

def monodromy (a : CircleProjectionTransport p J) (hp : p*p=p)
    (hJ : star J=J) (hJJ : J*J=1) (hpJ : star (p 0)*J=J*p 0) : RelativePair J := by
  let z := projectedUnitary (a.U 1) (p 0)
  let w := projectedUnitary (a.V 1) (p 0)
  have hP := reference_idem hp
  have hUV := a.inverse 1
  have hc := a.endpoint_commute
  have hz := projectedUnitary_inverse (a.U 1) (a.V 1) (p 0) hP hUV.1 hUV.2 hc
  have hJ' := projectedUnitary_orthogonal (a.U 1) (a.V 1) (p 0) J hP hJ hJJ hpJ
    hUV.1 hUV.2 hc (a.unitary 1)
  change star z*J=J*w at hJ'
  refine ⟨(z,w),hz.1,hz.2,?_⟩
  rw [hJ',mul_assoc,hz.2,mul_one]

end CircleProjectionTransport

end Novikov.BottIndex
