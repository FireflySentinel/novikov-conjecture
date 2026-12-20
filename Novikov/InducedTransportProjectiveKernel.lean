module

public import Novikov.InducedTransportProjectiveMatching
public import Novikov.ReducedFormationSplitKernel

@[expose] public section

noncomputable section

open Bost Bost.CrossedProduct
open scoped Classical Matrix.Norms.Operator

namespace Novikov.InducedTransportProjective

open FiniteTransportProjectives LTheory

section SplitKernel

variable {R S : Type}
  [NonUnitalNormedRing R] [NormedSpace ℂ R] [completeR : CompleteSpace R] [StarRing R] [starR : ContinuousStar R]
  [IsScalarTower ℂ R R] [SMulCommClass ℂ R R] [StarModule ℂ R]
  [NonUnitalNormedRing S] [NormedSpace ℂ S] [StarRing S] [starS : ContinuousStar S]
  [IsScalarTower ℂ S S] [SMulCommClass ℂ S S] [StarModule ℂ S]

variable (f : R →⋆ₙₐ[ℂ] S) (s : S →⋆ₙₐ[ℂ] R) (hs : f.comp s=NonUnitalStarAlgHom.id ℂ S)
    (hf : Continuous f) (hc : Continuous s) (n : ℤ)

def splitKernelEquiv : ReducedProjectiveRationalL (nonUnitalKernel f) n ≃ₗ[ℤ]
    (reducedProjectiveRationalLMap f n).ker :=
  LinearEquiv.ofBijective (splitKernelMap f s hs n)
    ⟨fun _ _ h => reducedProjectiveL_split_kernel_injective f s hs hf hc n (congrArg Subtype.val h),
      splitKernelMap_surjective f s hs n⟩

variable {P : Type}
  [NonUnitalRing P] [StarRing P] [Module ℂ P] [IsScalarTower ℂ P P] [SMulCommClass ℂ P P] [StarModule ℂ P]

include s hs hf hc completeR starR starS in
private theorem mapToReducedKernel_injective (j : P →⋆ₙₐ[ℂ] R) (hj : f.comp j=0)
    (E : P ≃⋆ₐ[ℂ] nonUnitalKernel f) (hE : (nonUnitalKernelInclusion f).comp E.toNonUnitalStarAlgHom=j) :
    Function.Injective (mapToReducedKernel f n j hj) := by
  let Q := (mapEquiv E n).trans (splitKernelEquiv f s hs hf hc n)
  have hQ : mapToReducedKernel f n j hj=Q.toLinearMap := by
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    exact (mapEquiv_comp_apply_eq E (nonUnitalKernelInclusion f) j hE n a).symm
  rw [hQ]
  exact Q.injective

end SplitKernel

section ReducedMatching

variable {G S A ι : Type} [Group G] [MulAction G S] [NonUnitalCStarAlgebra A] [Fintype ι]
  (α : IsometricAction ℂ G A) [α.PreservesStar] (x : ι → S)

theorem matchingReducedKernelMap_injective (n : ℤ) : Function.Injective (matchingReducedKernelMap α x n) := by
  let R : Type := matchingUnitalAlgebra (cstarUnitizationAction α) x
  let T : Type := matchingUnitalAlgebra (AlgebraicTransport.trivialAction (G:=G)) x
  let P : Type := matchingAlgebra α x
  have hcomplete : CompleteSpace R := matchingUnitalComplete (cstarUnitizationAction α) x
  have hstarR : ContinuousStar R := matchingUnitalStar (cstarUnitizationAction α) x
  have hstarT : ContinuousStar T := matchingUnitalStar (AlgebraicTransport.trivialAction (G:=G)) x
  let f : R →⋆ₙₐ[ℂ] T := (matchingUnitizationAugmentation α x).toNonUnitalStarAlgHom
  let k : T →⋆ₙₐ[ℂ] R := (matchingUnitizationScalar α x).toNonUnitalStarAlgHom
  let E : P ≃⋆ₐ[ℂ] nonUnitalKernel f := matchingUnitizationNonUnitalKernelEquiv α x
  let j : P →⋆ₙₐ[ℂ] R := matchingUnitizationInclusion α x
  have h : f.comp k=NonUnitalStarAlgHom.id ℂ T := matchingUnitizationNonUnital_split α x
  have hj : f.comp j=0 := matchingInclusion_comp_aug α x
  have hE : (nonUnitalKernelInclusion f).comp E.toNonUnitalStarAlgHom=j := rfl
  have hf : Continuous f :=
    matchingCoefficient_continuous (cstarUnitizationAction α) (AlgebraicTransport.trivialAction (G:=G)) x
      transportUnitizationAugmentation (transportUnitizationAugmentation_equivariant α)
  have hc : Continuous k :=
    matchingCoefficient_continuous (AlgebraicTransport.trivialAction (G:=G)) (cstarUnitizationAction α) x
      transportUnitizationScalar (transportUnitizationScalar_equivariant α)
  let hinj := mapToReducedKernel_injective (P:=P) (R:=R) (S:=T) (completeR:=hcomplete)
    (starR:=hstarR) (starS:=hstarT) f k h hf hc n j hj E hE
  change Function.Injective (mapToReducedKernel f n j hj)
  exact hinj

theorem labelledProjectiveMap_injective (n : ℤ) : Function.Injective (labelledProjectiveMap α x n) :=
  (labelledReducedStageKernelEquiv α x n).symm.injective.comp
    ((unitalProjectiveKernelEquiv (matchingUnitizationAugmentation α x) n).injective.comp
      (matchingReducedKernelMap_injective α x n))

end ReducedMatching
end Novikov.InducedTransportProjective
