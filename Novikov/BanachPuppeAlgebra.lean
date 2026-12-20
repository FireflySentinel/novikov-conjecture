module

public import Novikov.BanachPuppeSection

@[expose] public section

noncomputable section

open Set
open scoped Classical unitInterval Topology

namespace Novikov.Banach

open LTheory

variable {A B : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [StarRing A] [ContinuousStar A] [StarModule ℂ A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [StarRing B] [ContinuousStar B] [StarModule ℂ B]
  (f : A →⋆ₙₐ[ℂ] B)

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [ContinuousStar A] [StarModule ℂ A] in
theorem suspensionConeKernelEquiv_symm_continuous : Continuous (suspensionConeKernelEquiv f).symm := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))

abbrev rotationKernelEquiv :=
  coneKernelEquiv (K:=PathSuspension B) (C:=MappingCone f) (D:=A)
    (suspensionConeInclusion f) (mappingConeFirst f) (mappingConeFirst_continuous f) (fun _ => rfl)
    (suspensionConeKernelEquiv f) (fun _ => rfl) (suspensionConeKernelEquiv_symm_continuous f)
    (suspensionConeInclusion_continuous f)

end Novikov.Banach
