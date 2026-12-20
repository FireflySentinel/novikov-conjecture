module

public import Novikov.BanachIdealCone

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

def idealConeLiftPath (v : PathSuspension (PathCone B)) (w : C(I,A))
    (hq : ∀ t, f (w t)=(v.val t).val 0) : C(I,MappingCone f) :=
  ⟨fun t => ⟨(w t,v.val t),hq t⟩,(w.continuous.prodMk v.val.continuous).subtype_mk _⟩

def idealConeLiftBase (v : PathSuspension (PathCone B)) (w : C(I,A))
    (hq : ∀ t, f (w t)=(v.val t).val 0) : nonUnitalKernel f :=
  ⟨w 0,by
    change f (w 0)=0
    rw [hq,pathSuspension_at_zero]
    rfl⟩

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [ContinuousStar A] [StarModule ℂ A] in
theorem idealConeLiftPath_at_one (v : PathSuspension (PathCone B)) (w : C(I,A))
    (hq : ∀ t, f (w t)=(v.val t).val 0) (hw : w 1=0) : idealConeLiftPath f v w hq 1=0 :=
  Subtype.ext (Prod.ext hw (pathSuspension_at_one v))

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [ContinuousStar A] [StarModule ℂ A] in
theorem idealConeLiftPath_at_zero (v : PathSuspension (PathCone B)) (w : C(I,A))
    (hq : ∀ t, f (w t)=(v.val t).val 0) :
    mappingConeIdealInclusion f (idealConeLiftBase f v w hq)=idealConeLiftPath f v w hq 0 :=
  Subtype.ext (Prod.ext rfl (pathSuspension_at_zero v).symm)

def idealConeLift (v : PathSuspension (PathCone B)) (w : C(I,A))
    (hq : ∀ t, f (w t)=(v.val t).val 0) (hw : w 1=0) : IdealCone f :=
  ⟨(idealConeLiftBase f v w hq,⟨idealConeLiftPath f v w hq,fun _ ht =>
    (congrArg (idealConeLiftPath f v w hq) (Set.mem_singleton_iff.mp ht)).trans (idealConeLiftPath_at_one f v w hq hw)⟩),
    idealConeLiftPath_at_zero f v w hq⟩

theorem idealConeLift_projection (v : PathSuspension (PathCone B)) (w : C(I,A))
    (hq : ∀ t, f (w t)=(v.val t).val 0) (hw : w 1=0) : idealConeToSuspension f (idealConeLift f v w hq hw)=v :=
  Subtype.ext (ContinuousMap.ext fun _ => rfl)

end Novikov.Banach
