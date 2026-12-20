module

public import Novikov.BanachPathCone
public import Novikov.BanachSectionLift
public import Novikov.NonUnitalKernel
public import Novikov.NonUnitalPullback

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

def MappingCone : NonUnitalStarSubalgebra ℂ (A×PathCone B) := pullbackAlgebra f (pathBoundaryEvaluation (A:=B) {1} 0)

instance mappingConeNormedRing : NonUnitalNormedRing (MappingCone f) := NonUnitalSubringClass.toNonUnitalNormedRing (MappingCone f)
instance mappingConeNormedSpace : NormedSpace ℂ (MappingCone f) := SubmoduleClass.toNormedSpace (MappingCone f)
instance mappingConeRing : NonUnitalRing (MappingCone f) := (MappingCone f).toNonUnitalRing
instance mappingConeModule : Module ℂ (MappingCone f) := (MappingCone f).instModule
instance mappingConeStarRing : StarRing (MappingCone f) := StarMemClass.instStarRing (MappingCone f)
instance mappingConeStarModule : StarModule ℂ (MappingCone f) := StarMemClass.instStarModule ℂ (MappingCone f)
instance mappingConeScalarTower : IsScalarTower ℂ (MappingCone f) (MappingCone f) := (MappingCone f).instIsScalarTower
instance mappingConeSmulComm : SMulCommClass ℂ (MappingCone f) (MappingCone f) := (MappingCone f).instSMulCommClass

instance kernelNormedRing : NonUnitalNormedRing (nonUnitalKernel f) := NonUnitalSubringClass.toNonUnitalNormedRing (nonUnitalKernel f)
instance kernelNormedSpace : NormedSpace ℂ (nonUnitalKernel f) := SubmoduleClass.toNormedSpace (nonUnitalKernel f)
instance kernelRing : NonUnitalRing (nonUnitalKernel f) := (nonUnitalKernel f).toNonUnitalRing
instance kernelModule : Module ℂ (nonUnitalKernel f) := (nonUnitalKernel f).instModule
instance kernelStarRing : StarRing (nonUnitalKernel f) := StarMemClass.instStarRing (nonUnitalKernel f)
instance kernelStarModule : StarModule ℂ (nonUnitalKernel f) := StarMemClass.instStarModule ℂ (nonUnitalKernel f)
instance kernelScalarTower : IsScalarTower ℂ (nonUnitalKernel f) (nonUnitalKernel f) := (nonUnitalKernel f).instIsScalarTower
instance kernelSmulComm : SMulCommClass ℂ (nonUnitalKernel f) (nonUnitalKernel f) := (nonUnitalKernel f).instSMulCommClass

abbrev mappingConeFirst : MappingCone f →⋆ₙₐ[ℂ] A := pullbackFst f (pathBoundaryEvaluation {1} 0)
abbrev mappingConeSecond : MappingCone f →⋆ₙₐ[ℂ] PathCone B := pullbackSnd f (pathBoundaryEvaluation {1} 0)

instance mappingConeContinuousStar : ContinuousStar (MappingCone f) :=
  ⟨(continuous_star.comp continuous_subtype_val).subtype_mk _⟩

instance nonUnitalKernelContinuousStar : ContinuousStar (nonUnitalKernel f) :=
  ⟨(continuous_star.comp continuous_subtype_val).subtype_mk _⟩

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [ContinuousStar A] [StarModule ℂ A] in
theorem mappingCone_closed (hf : Continuous f) : IsClosed (MappingCone f : Set (A×PathCone B)) :=
  isClosed_eq (hf.comp continuous_fst) ((pathBoundaryEvaluation_continuous {1} 0).comp continuous_snd)

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [ContinuousStar A] [StarModule ℂ A] in
theorem mappingCone_complete [CompleteSpace A] [CompleteSpace B] (hf : Continuous f) : CompleteSpace (MappingCone f) :=
  (mappingCone_closed f hf).completeSpace_coe

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [ContinuousStar A] [StarModule ℂ A] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [ContinuousStar B] [StarModule ℂ B] in
theorem nonUnitalKernel_complete [CompleteSpace A] (hf : Continuous f) : CompleteSpace (nonUnitalKernel f) :=
  (isClosed_singleton.preimage hf).completeSpace_coe

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [ContinuousStar A] [StarModule ℂ A] in
theorem mappingConeFirst_continuous : Continuous (mappingConeFirst f) := continuous_fst.comp continuous_subtype_val
omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [ContinuousStar A] [StarModule ℂ A] in
theorem mappingConeSecond_continuous : Continuous (mappingConeSecond f) := continuous_snd.comp continuous_subtype_val

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [ContinuousStar A] [StarModule ℂ A] in
theorem mappingConeFirst_surjective : Function.Surjective (mappingConeFirst f) := by
  intro a
  obtain ⟨v,hv⟩ := pathConeEvaluation_surjective (A:=B) (f a)
  exact ⟨⟨(a,v),hv.symm⟩,rfl⟩

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [ContinuousStar A] [StarModule ℂ A] in
theorem mappingConeSecond_surjective (hf : Function.Surjective f) : Function.Surjective (mappingConeSecond f) := by
  intro v
  obtain ⟨a,ha⟩ := hf (v.val 0)
  exact ⟨⟨(a,v),ha⟩,rfl⟩

def mappingConeIdealInclusion : nonUnitalKernel f →⋆ₙₐ[ℂ] MappingCone f where
  toFun a := ⟨(a.val,0),a.property⟩
  map_zero' := rfl
  map_add' _ _ := Subtype.ext (Prod.ext rfl (zero_add 0).symm)
  map_mul' _ _ := Subtype.ext (Prod.ext rfl (zero_mul 0).symm)
  map_smul' r _ := Subtype.ext (Prod.ext rfl (smul_zero r).symm)
  map_star' _ := Subtype.ext (Prod.ext rfl (star_zero _).symm)

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [ContinuousStar A] [StarModule ℂ A] in
theorem mappingConeIdealInclusion_continuous : Continuous (mappingConeIdealInclusion f) :=
  (continuous_subtype_val.prodMk continuous_const).subtype_mk _

def mappingConeIdealKernelEquiv : nonUnitalKernel f ≃⋆ₐ[ℂ] nonUnitalKernel (mappingConeSecond f) where
  toFun a := ⟨mappingConeIdealInclusion f a,rfl⟩
  invFun v := ⟨v.val.val.1,by
    have h := v.val.property
    change f v.val.val.1=(v.val.val.2).val 0 at h
    have hv : v.val.val.2=0 := v.property
    rw [hv] at h
    exact h⟩
  left_inv _ := rfl
  right_inv v := Subtype.ext (Subtype.ext (Prod.ext rfl v.property.symm))
  map_add' a b := Subtype.ext (map_add (mappingConeIdealInclusion f) a b)
  map_mul' a b := Subtype.ext (map_mul (mappingConeIdealInclusion f) a b)
  map_smul' r a := Subtype.ext (map_smul (mappingConeIdealInclusion f) r a)
  map_star' a := Subtype.ext (map_star (mappingConeIdealInclusion f) a)

end Novikov.Banach
