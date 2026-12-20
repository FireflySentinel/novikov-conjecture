module

public import Novikov.LFormationCircleMonodromy

@[expose] public section

noncomputable section

open scoped Classical unitInterval

namespace Novikov.BottIndex

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [StarRing A] [StarModule ℝ A] [ContinuousStar A]

theorem exists_circleProjectionTransport_commuting (p : C(LoopCircle,A)) (J E : A)
    (hp : p*p=p) (hpJ : ∀ t,star (p t)*J=J*p t) (hE : ∀ t,Commute E (p t)) :
    ∃ a : CircleProjectionTransport p J,∀ t,Commute E (a.U t) := by
  let q : C(I×Unit,A) := ⟨fun w=>circleInterval p w.1,(circleInterval p).continuous.comp continuous_fst⟩
  have hq (w : I×Unit) : q w*q w=q w :=
    congrArg (fun f : C(LoopCircle,A)=>f ((w.1:ℝ):LoopCircle)) hp
  have hqJ (w : I×Unit) : star (q w)*J=J*q w := hpJ ((w.1:ℝ):LoopCircle)
  have hqE (w : I×Unit) : Commute E (q w) := hE ((w.1:ℝ):LoopCircle)
  obtain ⟨U,V,hUV,hU,hUJ,hU0,_,hEU⟩ := exists_hermitian_projection_transport_commuting q hq J hqJ E hqE
  refine ⟨{
    U := ⟨fun t=>U (t,()),U.continuous.comp (continuous_id.prodMk continuous_const)⟩
    V := ⟨fun t=>V (t,()),V.continuous.comp (continuous_id.prodMk continuous_const)⟩
    inverse t := hUV (t,())
    carries t := hU (t,())
    unitary t := hUJ (t,())
    initial := hU0 () },?_⟩
  intro t
  exact hEU (t,())

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℝ A] [ContinuousStar A] in
theorem CircleProjectionTransport.commute_inverse {p : C(LoopCircle,A)} {J E : A}
    (a : CircleProjectionTransport p J) (t : I) (h : Commute E (a.U t)) :
    Commute E (a.V t) := by
  change E*a.V t=a.V t*E
  have h' := congrArg (fun z=>a.V t*z*a.V t) h.eq
  calc
    E*a.V t=(a.V t*a.U t)*E*a.V t := by rw [(a.inverse t).2,one_mul]
    _ = a.V t*(a.U t*E)*a.V t := by noncomm_ring
    _ = a.V t*(E*a.U t)*a.V t := h'.symm
    _ = a.V t*E*(a.U t*a.V t) := by noncomm_ring
    _ = a.V t*E := by rw [(a.inverse t).1,mul_one]

end Novikov.BottIndex
