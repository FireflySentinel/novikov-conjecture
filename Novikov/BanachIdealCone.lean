module

public import Novikov.BanachConeBasic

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

def IdealCone : NonUnitalStarSubalgebra ℂ (↥(nonUnitalKernel f) × PathCone (MappingCone f)) :=
  MappingCone (A:=↥(nonUnitalKernel f)) (B:=↥(MappingCone f)) (mappingConeIdealInclusion f)

instance idealConeNormedRing : NonUnitalNormedRing (IdealCone f) := NonUnitalSubringClass.toNonUnitalNormedRing (IdealCone f)
instance idealConeNormedSpace : NormedSpace ℂ (IdealCone f) := SubmoduleClass.toNormedSpace (IdealCone f)
instance idealConeRing : NonUnitalRing (IdealCone f) := (IdealCone f).toNonUnitalRing
instance idealConeModule : Module ℂ (IdealCone f) := (IdealCone f).instModule
instance idealConeStarRing : StarRing (IdealCone f) := StarMemClass.instStarRing (IdealCone f)
instance idealConeStarModule : StarModule ℂ (IdealCone f) := StarMemClass.instStarModule ℂ (IdealCone f)
instance idealConeScalarTower : IsScalarTower ℂ (IdealCone f) (IdealCone f) := (IdealCone f).instIsScalarTower
instance idealConeSmulComm : SMulCommClass ℂ (IdealCone f) (IdealCone f) := (IdealCone f).instSMulCommClass

instance idealConeContinuousStar : ContinuousStar (IdealCone f) :=
  ⟨(continuous_star.comp continuous_subtype_val).subtype_mk _⟩

def idealConeSuspensionFunction (a : IdealCone f) : C(I,PathCone B) :=
  ⟨fun t => mappingConeSecond f (a.val.2.val t),
    (mappingConeSecond_continuous f).comp a.val.2.val.continuous⟩

theorem idealConeSuspensionFunction_at_zero (a : IdealCone f) : idealConeSuspensionFunction f a 0=0 := by
  change mappingConeSecond f (a.val.2.val 0)=0
  have hp := a.property
  change mappingConeIdealInclusion f a.val.1=a.val.2.val 0 at hp
  rw [← hp]
  rfl

theorem idealConeSuspensionFunction_at_one (a : IdealCone f) : idealConeSuspensionFunction f a 1=0 := by
  change mappingConeSecond f (a.val.2.val 1)=0
  exact (congrArg (mappingConeSecond f) (pathCone_at_one a.val.2)).trans (map_zero _)

theorem idealConeSuspensionFunction_boundary (a : IdealCone f) (t : I) (ht : t∈({0,1}:Set I)) :
    idealConeSuspensionFunction f a t=0 := by
  rcases Set.mem_insert_iff.mp ht with h|h
  · exact (congrArg (idealConeSuspensionFunction f a) h).trans (idealConeSuspensionFunction_at_zero f a)
  · exact (congrArg (idealConeSuspensionFunction f a) (Set.mem_singleton_iff.mp h)).trans
      (idealConeSuspensionFunction_at_one f a)

def idealConeToSuspension : IdealCone f →⋆ₙₐ[ℂ] PathSuspension (PathCone B) where
  toFun a := ⟨idealConeSuspensionFunction f a,idealConeSuspensionFunction_boundary f a⟩
  map_zero' := Subtype.ext (ContinuousMap.ext fun _ => rfl)
  map_add' _ _ := Subtype.ext (ContinuousMap.ext fun _ => rfl)
  map_mul' _ _ := Subtype.ext (ContinuousMap.ext fun _ => rfl)
  map_smul' _ _ := Subtype.ext (ContinuousMap.ext fun _ => rfl)
  map_star' _ := Subtype.ext (ContinuousMap.ext fun _ => rfl)

end Novikov.Banach
