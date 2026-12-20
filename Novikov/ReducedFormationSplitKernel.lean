module

public import Novikov.ReducedFormationExactness
public import Novikov.SuspensionSplitKernel
public import Novikov.LFormationSuspensionUnitization

@[expose] public section

noncomputable section

open scoped ZeroAtInfty

namespace Novikov

open LTheory

section SplitKernel

open Banach KK

variable {A D : Type} [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] [StarModule ℂ A] [ContinuousStar A]
  [NonUnitalNormedRing D] [NormedSpace ℂ D] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D]
  [StarRing D] [StarModule ℂ D] [ContinuousStar D]
variable [CompleteSpace A]

theorem reducedFormation_split_kernel_injective_one
    (f : A →⋆ₙₐ[ℂ] D) (s : D →⋆ₙₐ[ℂ] A)
    (hs : f.comp s=NonUnitalStarAlgHom.id ℂ D) (hf : Continuous f) (hc : Continuous s) :
    Function.Injective (reducedProjectiveRationalLMap (nonUnitalKernelInclusion f) 1) := by
  let : CompleteSpace (nonUnitalKernel f) := nonUnitalKernel_complete f hf
  intro x y hxy
  apply (reducedOddSuspensionEquiv (nonUnitalKernel f)).injective
  apply formationSuspensionKernelWitt_injective f hf s hs hc
  have hx := reducedOddSuspensionEquiv_natural (nonUnitalKernelInclusion f) continuous_subtype_val x
  have hy := reducedOddSuspensionEquiv_natural (nonUnitalKernelInclusion f) continuous_subtype_val y
  exact hx.symm.trans ((congrArg (reducedOddSuspensionEquiv A) hxy).trans hy)

theorem reducedFormation_split_kernel_injective_odd
    (f : A →⋆ₙₐ[ℂ] D) (s : D →⋆ₙₐ[ℂ] A)
    (hs : f.comp s=NonUnitalStarAlgHom.id ℂ D) (hf : Continuous f) (hc : Continuous s) (k : ℤ) :
    Function.Injective (reducedProjectiveRationalLMap (nonUnitalKernelInclusion f) (1+2*k)) := by
  intro x y hxy
  obtain ⟨a,rfl⟩ := (reducedComplexProjectiveLOddEquiv (nonUnitalKernel f) k).surjective x
  obtain ⟨b,rfl⟩ := (reducedComplexProjectiveLOddEquiv (nonUnitalKernel f) k).surjective y
  rw [reducedComplexProjectiveLOddEquiv_natural,reducedComplexProjectiveLOddEquiv_natural] at hxy
  have hab := reducedFormation_split_kernel_injective_one f s hs hf hc
    ((reducedComplexProjectiveLOddEquiv A k).injective hxy)
  exact congrArg (reducedComplexProjectiveLOddEquiv (nonUnitalKernel f) k) hab

theorem reducedProjectiveL_split_kernel_injective
    (f : A →⋆ₙₐ[ℂ] D) (s : D →⋆ₙₐ[ℂ] A)
    (hs : f.comp s=NonUnitalStarAlgHom.id ℂ D) (hf : Continuous f) (hc : Continuous s) (n : ℤ) :
    Function.Injective (reducedProjectiveRationalLMap (nonUnitalKernelInclusion f) n) := by
  by_cases h : n%2=0
  · obtain ⟨k,rfl⟩ : ∃ k : ℤ, n=2*k := ⟨n/2,by omega⟩
    intro x y hxy
    obtain ⟨a,rfl⟩ := (reducedWittEvenEquiv (nonUnitalKernel f) k).surjective x
    obtain ⟨b,rfl⟩ := (reducedWittEvenEquiv (nonUnitalKernel f) k).surjective y
    rw [reducedWittEvenEquiv_natural,reducedWittEvenEquiv_natural] at hxy
    have hab := SplitWitt.reduced_split_kernel_injective f s hs
      ((reducedWittEvenEquiv A k).injective hxy)
    exact congrArg (reducedWittEvenEquiv (nonUnitalKernel f) k) hab
  · obtain ⟨k,rfl⟩ : ∃ k : ℤ, n=1+2*k := ⟨n/2,by omega⟩
    exact reducedFormation_split_kernel_injective_odd f s hs hf hc k

end SplitKernel

end Novikov
