module

public import Novikov.LabelledReducedStage
public import Novikov.FiniteCategoryRationalSupport

@[expose] public section

noncomputable section

open CategoryTheory Bost Bost.CrossedProduct
open scoped Classical TensorProduct

namespace Novikov

open FiniteTransportProjectives ProjectiveLFunctor

variable {G S A : Type} [Group G] [MulAction G S]

section Lift

variable [CStarAlgebra A] (α : IsometricAction ℂ G A) [α.PreservesStar]

theorem transportAdjoint_I (P Q : TransportCategory.Obj α S) (f : P ⟶ Q) :
    (transportAdjointData α).adj P Q (Complex.I • f)=-(Complex.I • (transportAdjointData α).adj P Q f) := by
  change TransportCategory.adjoint (Complex.I • f)=-(Complex.I • TransportCategory.adjoint f)
  rw [TransportCategory.adjoint_smul,Complex.star_def,Complex.conj_I,neg_smul]

theorem labelledTransportRational_lift (n : ℤ) (a : ℚ ⊗[ℤ] TransportProjectiveL (S:=S) α n) :
    ∃ F : Finset (TransportCategory.Obj α S), ∃ b,
      labelledAmbientRationalLMap α (finiteTransportStageLabels α (F:=F)) n b=a := by
  obtain ⟨F,b,hb⟩ := finiteStageRational_lift (transportAdjointData α) (transportAdjoint_I α) n a
  refine ⟨F,(fullStageToLabelledLMap α F n).toIntLinearMap.lTensor ℚ b,?_⟩
  have h : (labelledAmbientRationalLMap α (finiteTransportStageLabels α (F:=F)) n).comp
      ((fullStageToLabelledLMap α F n).toIntLinearMap.lTensor ℚ)=
        finiteStageAmbientRationalLMap (transportAdjointData α) F n := by
    apply TensorProduct.ext'
    intro q c
    exact congrArg (q ⊗ₜ[ℤ] ·) (DFunLike.congr_fun (fullStageToLabelledLMap_ambient α F n) c)
  exact (DFunLike.congr_fun h b).trans hb

end Lift

section MapSplit

universe u

variable {R S : Type u} [Ring R] [StarRing R] [Algebra ℂ R]
    [Ring S] [StarRing S] [Algebra ℂ S] (m : R →⋆ₐ[ℂ] S) (s : S →⋆ₐ[ℂ] R)

theorem rationalProjectiveRingLMap_split (h : m.comp s=StarAlgHom.id ℂ S) (n : ℤ)
    (a : rationalProjectiveRingL S n) :
    rationalProjectiveRingLMap m.toRingHom (map_star m) n
      (rationalProjectiveRingLMap s.toRingHom (map_star s) n a)=a := by
  rw [← rationalRingLMap_of_unital,← rationalRingLMap_of_unital]
  have he : (NonUnitalStarRingHom.ofClass m).comp (NonUnitalStarRingHom.ofClass s)=
      NonUnitalStarRingHom.id S := by
    apply NonUnitalStarRingHom.ext
    intro b
    exact DFunLike.congr_fun h b
  change rationalRingLMap (NonUnitalStarRingHom.ofClass m) n
    (rationalRingLMap (NonUnitalStarRingHom.ofClass s) n a)=a
  have hmap : (rationalRingLMap (NonUnitalStarRingHom.ofClass m) n).comp
      (rationalRingLMap (NonUnitalStarRingHom.ofClass s) n)=LinearMap.id := by
    rw [← rationalRingLMap_comp,he,rationalRingLMap_id]
  exact DFunLike.congr_fun hmap (show ℚ ⊗[ℤ] RingL S n from a)

end MapSplit

section Split

variable [NonUnitalCStarAlgebra A] (α : IsometricAction ℂ G A) [α.PreservesStar]
    {ι : Type} [Fintype ι] (x : ι → S)

theorem labelledAugmentationLMap_split (n : ℤ) (a : ℚ ⊗[ℤ]
    (labelledTransportAdjoint (AlgebraicTransport.trivialAction (G:=G)) x).matrixAdjointData.ProjectiveSymmetricL n) :
    labelledAugmentationLMap α x n (labelledAugmentationSectionLMap α x n a)=a := by
  let E := labelledTransportRationalLEquiv (AlgebraicTransport.trivialAction (G:=G)) x n
  let U := cstarUnitizationAction α
  let C := AlgebraicTransport.trivialAction (G:=G)
  let m := matchingUnitizationAugmentation α x
  let s := matchingUnitizationScalar α x
  let M := rationalProjectiveRingLMap m.toRingHom (map_star m) n
  apply E.injective
  have h₀ := labelledTransportRationalLEquiv_natural U C x transportUnitizationAugmentation
    (transportUnitizationAugmentation_equivariant α) n (labelledAugmentationSectionLMap α x n a)
  have h₁ := labelledTransportRationalLEquiv_natural C U x transportUnitizationScalar
    (transportUnitizationScalar_equivariant α) n a
  exact h₀.symm.trans ((congrArg M h₁.symm).trans
    (rationalProjectiveRingLMap_split m s (matchingUnitization_split α x) n (E a)))

theorem labelledReduced_lift (n : ℤ) (a : ReducedTransportRationalL (S:=S) α n) :
    ∃ F : Finset (TransportCategory.Obj (cstarUnitizationAction α) S), ∃ b,
      labelledReducedAmbientLMap α (finiteTransportStageLabels _ (F:=F)) n b=a := by
  obtain ⟨F,b,hb⟩ := labelledTransportRational_lift (cstarUnitizationAction α) n a.val
  let y := finiteTransportStageLabels (cstarUnitizationAction α) (F:=F)
  let m := labelledAugmentationLMap α y n
  let s := labelledAugmentationSectionLMap α y n
  let j := labelledAmbientRationalLMap (cstarUnitizationAction α) y n
  have h₀ : m (b-s (m b))=0 := by
    rw [map_sub,labelledAugmentationLMap_split α y n,sub_self]
  refine ⟨F,⟨b-s (m b),h₀⟩,Subtype.ext ?_⟩
  change j (b-s (m b))=a.val
  have h₁ : labelledAmbientRationalLMap (AlgebraicTransport.trivialAction (G:=G)) y n (m b)=0 := by
    have h := DFunLike.congr_fun (labelledAmbientRationalLMap_natural (cstarUnitizationAction α)
      (AlgebraicTransport.trivialAction (G:=G)) y transportUnitizationAugmentation
      (transportUnitizationAugmentation_equivariant α) n) b
    change transportAugmentationLMap α n (j b)=
      labelledAmbientRationalLMap (AlgebraicTransport.trivialAction (G:=G)) y n (m b) at h
    exact h.symm.trans ((congrArg (transportAugmentationLMap α n) hb).trans a.property)
  have h₂ : j (s (m b))=0 := by
    have h := DFunLike.congr_fun (labelledAmbientRationalLMap_natural (AlgebraicTransport.trivialAction (G:=G))
      (cstarUnitizationAction α) y transportUnitizationScalar
      (transportUnitizationScalar_equivariant α) n) (m b)
    change transportAugmentationSectionLMap α n
      (labelledAmbientRationalLMap (AlgebraicTransport.trivialAction (G:=G)) y n (m b))=j (s (m b)) at h
    exact h.symm.trans ((congrArg (transportAugmentationSectionLMap α n) h₁).trans (map_zero _))
  rw [map_sub,h₂,sub_zero,hb]

end Split
end Novikov
