module

public import Novikov.BanachIdealConeSurjectivity
public import Novikov.BanachConeKernel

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

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [ContinuousStar A] [StarModule ℂ A] in
theorem mappingConeIdealKernelEquiv_symm_continuous : Continuous (mappingConeIdealKernelEquiv f).symm := by
  apply Continuous.subtype_mk
  exact continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)

def idealConeKernelEquiv : PathCone (nonUnitalKernel f) ≃⋆ₐ[ℂ]
    nonUnitalKernel (A:=IdealCone f) (D:=PathSuspension (PathCone B)) (idealConeToSuspension f) :=
  coneKernelEquiv (K:=nonUnitalKernel f) (C:=MappingCone f) (D:=PathCone B)
    (mappingConeIdealInclusion f) (mappingConeSecond f) (mappingConeSecond_continuous f) (fun _ => rfl)
    (mappingConeIdealKernelEquiv f) (fun _ => rfl) (mappingConeIdealKernelEquiv_symm_continuous f)
    (mappingConeIdealInclusion_continuous f)

end Novikov.Banach
