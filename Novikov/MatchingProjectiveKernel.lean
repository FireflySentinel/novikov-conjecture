module

public import Novikov.LabelledReducedStage

@[expose] public section

noncomputable section

open Bost Bost.CrossedProduct
open scoped Classical TensorProduct

namespace Novikov

open ProjectiveLFunctor LTheory

section Unital

variable {R S : Type} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]
    [Ring S] [StarRing S] [Algebra ℂ S] [StarModule ℂ S]

theorem reducedProjectiveRationalUnitalEquiv_natural (f : R →⋆ₙₐ[ℂ] S) (n : ℤ)
    (a : ReducedProjectiveRationalL R n) :
    rationalRingLMap (NonUnitalStarRingHom.ofClass f) n (reducedProjectiveRationalUnitalEquiv R n a)=
      reducedProjectiveRationalUnitalEquiv S n (reducedProjectiveRationalLMap f n a) := by
  apply (reducedProjectiveRationalUnitalEquiv S n).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  have h := reducedProjectiveRationalUnitalEquiv_symm_natural R f n
    (reducedProjectiveRationalUnitalEquiv R n a)
  rw [LinearEquiv.symm_apply_apply] at h
  exact h.symm

def unitalProjectiveKernelEquiv (f : R →⋆ₐ[ℂ] S) (n : ℤ) :
    (reducedProjectiveRationalLMap f.toNonUnitalStarAlgHom n).ker ≃ₗ[ℤ]
      (rationalProjectiveRingLMap f.toRingHom (map_star f) n).ker :=
  linearKernelEquiv _ _ (reducedProjectiveRationalUnitalEquiv R n)
    (reducedProjectiveRationalUnitalEquiv S n) (fun a => by
      rw [← rationalRingLMap_of_unital]
      exact reducedProjectiveRationalUnitalEquiv_natural f.toNonUnitalStarAlgHom n a)

end Unital

section Matching

open FiniteTransportProjectives

variable {G S A : Type} [Group G] [MulAction G S] [NonUnitalCStarAlgebra A]
    (α : IsometricAction ℂ G A) [α.PreservesStar] {ι : Type} [Fintype ι] (x : ι → S)

def matchingUnitizationNonUnitalKernelEquiv : matchingAlgebra α x ≃⋆ₐ[ℂ]
    nonUnitalKernel (matchingUnitizationAugmentation α x).toNonUnitalStarAlgHom :=
  (matchingUnitizationKernelEquiv α x).trans (kernelUnitalToNonUnitalEquiv (matchingUnitizationAugmentation α x))

theorem matchingUnitizationNonUnital_split :
    (matchingUnitizationAugmentation α x).toNonUnitalStarAlgHom.comp
      (matchingUnitizationScalar α x).toNonUnitalStarAlgHom=NonUnitalStarAlgHom.id ℂ _ := by
  apply NonUnitalStarAlgHom.ext
  intro a
  exact DFunLike.congr_fun (matchingUnitization_split α x) a

end Matching
end Novikov
