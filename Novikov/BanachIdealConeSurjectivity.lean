module

public import Novikov.BanachIdealConeLift
public import Novikov.BanachPathLift

@[expose] public section

noncomputable section

open Set
open scoped Classical unitInterval Topology

namespace Novikov.Banach

open Novikov.LTheory Novikov.KK

variable {A B : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [StarRing A] [ContinuousStar A] [StarModule ℂ A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [StarRing B] [ContinuousStar B] [StarModule ℂ B]
  (f : A →⋆ₙₐ[ℂ] B)

variable [CompleteSpace A] [CompleteSpace B]

def idealConeLiftTarget (v : PathSuspension (PathCone B)) : C(I,B) :=
  ⟨fun t => (v.val t).val 0,(pathBoundaryEvaluation_continuous {1} 0).comp v.val.continuous⟩

omit [CompleteSpace B] in
theorem idealConeLiftTarget_at_one (v : PathSuspension (PathCone B)) : idealConeLiftTarget v 1=0 :=
  congrArg (fun z : PathCone B => z.val 0) (pathSuspension_at_one v)

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [ContinuousStar A] [StarModule ℂ A] in
theorem idealConeLiftTarget_exists (hc : Continuous f) (hf : Function.Surjective f) (v : PathSuspension (PathCone B)) :
    ∃ w : C(I,A), (∀ t, f (w t)=(v.val t).val 0) ∧ w 1=0 :=
  liftPath_at_one f hc hf (idealConeLiftTarget v) (idealConeLiftTarget_at_one v)

omit [CompleteSpace A] [CompleteSpace B] in
theorem idealConeLift_exists (v : PathSuspension (PathCone B)) (h : ∃ w : C(I,A), (∀ t, f (w t)=(v.val t).val 0) ∧ w 1=0) :
    ∃ a : IdealCone f, idealConeToSuspension f a=v :=
  h.elim fun w hw => ⟨idealConeLift f v w hw.1 hw.2,idealConeLift_projection f v w hw.1 hw.2⟩

theorem idealConeToSuspension_surjective (hc : Continuous f) (hf : Function.Surjective f) : Function.Surjective (idealConeToSuspension f) :=
  fun v => idealConeLift_exists f v (idealConeLiftTarget_exists f hc hf v)

end Novikov.Banach
