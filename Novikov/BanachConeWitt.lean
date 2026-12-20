module

public import Novikov.BanachIdealConeWittZero

@[expose] public section

noncomputable section

open scoped Classical unitInterval

namespace Novikov.Banach

open Novikov.LTheory Novikov.KK

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [StarRing A] [ContinuousStar A] [StarModule ℂ A] [CompleteSpace A]

variable {B : Type*} [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [StarRing B] [ContinuousStar B] [StarModule ℂ B] [CompleteSpace B]
  (f : A →⋆ₙₐ[ℂ] B)

omit [CompleteSpace A] [ContinuousStar A] in
theorem mappingConeIdealWitt_surjective (hf : Function.Surjective f) :
    Function.Surjective (reducedRationalWittMap (mappingConeIdealInclusion f)) := by
  intro x
  let : Subsingleton (ReducedRationalWitt (PathCone B)) := pathConeWitt_subsingleton (A:=B)
  have hz : reducedRationalWittMap (mappingConeSecond f) x=0 := Subsingleton.elim _ _
  exact (reducedWitt_kernel_exact_equiv (A:=MappingCone f) (B:=PathCone B) (C:=nonUnitalKernel f) (mappingConeSecond f) (mappingConeSecond_surjective f hf)
    (mappingConeIdealKernelEquiv f) (mappingConeIdealInclusion f) rfl x).mp hz

theorem mappingConeIdealWitt_injective (hc : Continuous f) (hf : Function.Surjective f) :
    Function.Injective (reducedRationalWittMap (mappingConeIdealInclusion f)) := by
  let : CompleteSpace (MappingCone f) := mappingCone_complete f hc
  exact mappingConeWittMap_injective_of_cone_zero (A:=nonUnitalKernel f) (B:=MappingCone f)
    (mappingConeIdealInclusion f) (idealConeWitt_subsingleton f hc hf)

def mappingConeIdealWittEquiv (hc : Continuous f) (hf : Function.Surjective f) :
    ReducedRationalWitt (nonUnitalKernel f) ≃+ ReducedRationalWitt (MappingCone f) :=
  AddEquiv.ofBijective (reducedRationalWittMap (mappingConeIdealInclusion f))
    ⟨mappingConeIdealWitt_injective f hc hf,mappingConeIdealWitt_surjective f hf⟩

end Novikov.Banach
