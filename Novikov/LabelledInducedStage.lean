module

public import Novikov.MatchingWittNaturality
public import Novikov.LabelledSubgroup
public import Novikov.ReducedInducedTransportMap
public import Novikov.BaseTransportCorner

@[expose] public section

noncomputable section

open CategoryTheory Bost Bost.CrossedProduct
open scoped Classical TensorProduct

namespace Novikov

open FiniteTransportProjectives ProjectiveLFunctor

variable {G A S : Type} [Group G] [NonUnitalCStarAlgebra A] [MulAction G S]
    (H : Subgroup G) (β : IsometricAction ℂ H A) [β.PreservesStar]
    {ι : Type} [Fintype ι] (x : ι → S)

def matchingInducedCornerHom :
    matchingUnitalAlgebra (cstarUnitizationAction β) x →⋆ₐ[ℂ]
      matchingUnitalAlgebra (cstarUnitizationAction (inducedAction H β)) x :=
  (matchingSubgroupHom (cstarUnitizationAction (inducedAction H β)) H x).comp
    (matchingUnitalCoefficientHom (cstarUnitizationAction β)
      ((cstarUnitizationAction (inducedAction H β)).restrict H.subtype) x
      (inductionTransportCoefficient H) (inductionTransportCoefficient_equivariant H β))

set_option backward.isDefEq.respectTransparency false in
theorem matchingInducedCornerHom_augmentation :
    (matchingUnitizationAugmentation (inducedAction H β) x).comp (matchingInducedCornerHom H β x)=
      (matchingSubgroupHom (AlgebraicTransport.trivialAction (G:=G)) H x).comp
        (matchingUnitizationAugmentation β x) := by
  apply StarAlgHom.ext
  intro a
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  apply CrossedProduct.ext
  intro g
  by_cases hg : g∈H.subtype.range
  · obtain ⟨k,rfl⟩ := hg
    change transportUnitizationAugmentation
      (mapDomain H.subtype H.subtype_injective
        (unitalCrossedCoefficientMap (cstarUnitizationAction β)
          ((cstarUnitizationAction (inducedAction H β)).restrict H.subtype)
          (inductionTransportCoefficient H) (inductionTransportCoefficient_equivariant H β) (a.val i j))
        (H.subtype k)) =
      mapDomain H.subtype H.subtype_injective
        (unitalCrossedCoefficientMap (cstarUnitizationAction β) (AlgebraicTransport.trivialAction (G:=H))
          transportUnitizationAugmentation (transportUnitizationAugmentation_equivariant β) (a.val i j)) (H.subtype k)
    let U := cstarUnitizationAction (inducedAction H β)
    let C := AlgebraicTransport.trivialAction (G:=G)
    let P := unitalCrossedCoefficientMap (cstarUnitizationAction β) (U.restrict H.subtype)
      (inductionTransportCoefficient H) (inductionTransportCoefficient_equivariant H β) (a.val i j)
    let Q := unitalCrossedCoefficientMap (cstarUnitizationAction β) (AlgebraicTransport.trivialAction (G:=H))
      transportUnitizationAugmentation (transportUnitizationAugmentation_equivariant β) (a.val i j)
    have hP := mapDomain_apply (α:=U) H.subtype H.subtype_injective P k
    have hQ := mapDomain_apply (α:=C) H.subtype H.subtype_injective Q k
    exact (congrArg transportUnitizationAugmentation hP).trans
      ((inductionTransportCoefficient_fst H (a.val i j k)).trans hQ.symm)
  · change transportUnitizationAugmentation (mapDomain H.subtype H.subtype_injective _ g)=
      mapDomain H.subtype H.subtype_injective _ g
    let U := cstarUnitizationAction (inducedAction H β)
    let C := AlgebraicTransport.trivialAction (G:=G)
    let P := unitalCrossedCoefficientMap (cstarUnitizationAction β) (U.restrict H.subtype)
      (inductionTransportCoefficient H) (inductionTransportCoefficient_equivariant H β) (a.val i j)
    let Q := unitalCrossedCoefficientMap (cstarUnitizationAction β) (AlgebraicTransport.trivialAction (G:=H))
      transportUnitizationAugmentation (transportUnitizationAugmentation_equivariant β) (a.val i j)
    have hP := mapDomain_apply_of_notMem (α:=U) H.subtype H.subtype_injective P hg
    have hQ := mapDomain_apply_of_notMem (α:=C) H.subtype H.subtype_injective Q hg
    exact (congrArg transportUnitizationAugmentation hP).trans ((map_zero _).trans hQ.symm)

private theorem inductionTransportCoefficient_inr (a : A) :
    inductionTransportCoefficient (A:=A) H (Unitization.inr a)=
      Unitization.inr (baseCorner (A:=A) H a) := by
  let f : A →⋆ₙₐ[ℂ] InducedAlgebra H (A:=A) := baseCornerStar H
  change Unitization.starMap f (Unitization.inr a)=Unitization.inr (f a)
  exact Unitization.starMap_inr f a

set_option backward.isDefEq.respectTransparency false in
theorem matchingInducedCornerHom_inclusion :
    (matchingInducedCornerHom H β x).toNonUnitalStarAlgHom.comp (matchingUnitizationInclusion β x)=
      (matchingUnitizationInclusion (inducedAction H β) x).comp (baseTransportMatrixMap H β x) := by
  apply NonUnitalStarAlgHom.ext
  intro a
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  apply CrossedProduct.ext
  intro g
  by_cases hg : g∈H.subtype.range
  · obtain ⟨k,rfl⟩ := hg
    change mapDomain H.subtype H.subtype_injective
        (unitalCrossedCoefficientMap (cstarUnitizationAction β)
          ((cstarUnitizationAction (inducedAction H β)).restrict H.subtype)
          (inductionTransportCoefficient H) (inductionTransportCoefficient_equivariant H β)
          (crossedCStarUnitizationInclusion β (a.val i j))) (H.subtype k) =
      Unitization.inr (R:=ℂ) (cornerCrossedMap H β (a.val i j) k.val)
    let U := cstarUnitizationAction (inducedAction H β)
    let P := unitalCrossedCoefficientMap (cstarUnitizationAction β) (U.restrict H.subtype)
      (inductionTransportCoefficient H) (inductionTransportCoefficient_equivariant H β)
      (crossedCStarUnitizationInclusion β (a.val i j))
    have hP := mapDomain_apply (α:=U) H.subtype H.subtype_injective P k
    have hQ := cornerCrossedMap_apply_in H β (a.val i j) k
    have hP' : P k=inductionTransportCoefficient H (Unitization.inr (a.val i j k)) := rfl
    have hQ' := congrArg (Unitization.inr (R:=ℂ) (A:=InducedAlgebra H (A:=A))) hQ
    exact hP.trans (hP'.trans ((inductionTransportCoefficient_inr H (a.val i j k)).trans hQ'.symm))
  · change mapDomain H.subtype H.subtype_injective _ g=
      Unitization.inr (R:=ℂ) (cornerCrossedMap H β (a.val i j) g)
    let U := cstarUnitizationAction (inducedAction H β)
    let P := unitalCrossedCoefficientMap (cstarUnitizationAction β) (U.restrict H.subtype)
      (inductionTransportCoefficient H) (inductionTransportCoefficient_equivariant H β)
      (crossedCStarUnitizationInclusion β (a.val i j))
    have hP := mapDomain_apply_of_notMem (α:=U) H.subtype H.subtype_injective P hg
    have hQ := cornerCrossedMap_apply_out H β (a.val i j) (fun h=>hg ⟨⟨g,h⟩,rfl⟩)
    have hQ' := congrArg (Unitization.inr (R:=ℂ) (A:=InducedAlgebra H (A:=A))) hQ
    exact hP.trans ((hQ'.trans (Unitization.inr_zero ℂ)).symm)

def labelledInducedRationalLMap (n : ℤ) :
    (ℚ ⊗[ℤ] (labelledTransportAdjoint (cstarUnitizationAction β) x).matrixAdjointData.ProjectiveSymmetricL n) →ₗ[ℤ]
      (ℚ ⊗[ℤ] (labelledTransportAdjoint (cstarUnitizationAction (inducedAction H β)) x).matrixAdjointData.ProjectiveSymmetricL n) :=
  (labelledSubgroupRationalLMap (cstarUnitizationAction (inducedAction H β)) H x n).comp
    (labelledCoefficientRationalLMap (cstarUnitizationAction β)
      ((cstarUnitizationAction (inducedAction H β)).restrict H.subtype) x
      (inductionTransportCoefficient H) (inductionTransportCoefficient_equivariant H β) n)

theorem labelledInducedRationalLMap_matching (n : ℤ) (a :
    ℚ ⊗[ℤ] (labelledTransportAdjoint (cstarUnitizationAction β) x).matrixAdjointData.ProjectiveSymmetricL n) :
    labelledTransportRationalLEquiv (cstarUnitizationAction (inducedAction H β)) x n
      (labelledInducedRationalLMap H β x n a)=
    rationalProjectiveRingLMap (matchingInducedCornerHom H β x).toRingHom
      (map_star (matchingInducedCornerHom H β x)) n
      (labelledTransportRationalLEquiv (cstarUnitizationAction β) x n a) := by
  let U := cstarUnitizationAction (inducedAction H β)
  let R := U.restrict H.subtype
  let V := cstarUnitizationAction β
  let f := inductionTransportCoefficient H (A:=A)
  let m := matchingUnitalCoefficientHom V R x f (inductionTransportCoefficient_equivariant H β)
  let s := matchingSubgroupHom U H x
  let b := labelledCoefficientRationalLMap V R x f (inductionTransportCoefficient_equivariant H β) n a
  calc
    _ = rationalProjectiveRingLMap s.toRingHom (map_star s) n (labelledTransportRationalLEquiv R x n b) :=
      (labelledTransportRationalLEquiv_subgroup U H x n b).symm
    _ = rationalProjectiveRingLMap s.toRingHom (map_star s) n
      (rationalProjectiveRingLMap m.toRingHom (map_star m) n (labelledTransportRationalLEquiv V x n a)) :=
      congrArg (rationalProjectiveRingLMap s.toRingHom (map_star s) n)
        (labelledTransportRationalLEquiv_natural V R x f (inductionTransportCoefficient_equivariant H β) n a).symm
    _ = _ := (DFunLike.congr_fun (rationalProjectiveRingLMap_comp m.toRingHom s.toRingHom
      (map_star m) (map_star s) n) (labelledTransportRationalLEquiv V x n a)).symm

theorem labelledReducedInducedLMap_mem (n : ℤ) (a : ReducedLabelledTransportL β x n) :
    labelledAugmentationLMap (inducedAction H β) x n (labelledInducedRationalLMap H β x n a.val)=0 := by
  let U := cstarUnitizationAction (inducedAction H β)
  let V := cstarUnitizationAction β
  let C := AlgebraicTransport.trivialAction (G:=G)
  let D := AlgebraicTransport.trivialAction (G:=H)
  let m := matchingInducedCornerHom H β x
  let f := matchingUnitizationAugmentation β x
  let g := matchingUnitizationAugmentation (inducedAction H β) x
  let s := matchingSubgroupHom C H x
  let A₀ := labelledTransportRationalLEquiv V x n a.val
  have h₀ : rationalProjectiveRingLMap f.toRingHom (map_star f) n A₀=0 :=
    (labelledTransportRationalLEquiv_natural V D x transportUnitizationAugmentation
      (transportUnitizationAugmentation_equivariant β) n a.val).trans
        ((congrArg (labelledTransportRationalLEquiv D x n) a.property).trans (map_zero _))
  have h₁ : rationalProjectiveRingLMap g.toRingHom (map_star g) n
      (rationalProjectiveRingLMap m.toRingHom (map_star m) n A₀)=
      rationalProjectiveRingLMap s.toRingHom (map_star s) n
      (rationalProjectiveRingLMap f.toRingHom (map_star f) n A₀) := by
    have h : g.toRingHom.comp m.toRingHom=s.toRingHom.comp f.toRingHom :=
      congrArg (fun z : matchingUnitalAlgebra V x →⋆ₐ[ℂ] matchingUnitalAlgebra C x => z.toRingHom)
        (matchingInducedCornerHom_augmentation H β x)
    exact (DFunLike.congr_fun (rationalProjectiveRingLMap_comp m.toRingHom g.toRingHom
      (map_star m) (map_star g) n) A₀).symm.trans
      ((DFunLike.congr_fun (rationalProjectiveRingLMap_congr h _ _ n) A₀).trans
        (DFunLike.congr_fun (rationalProjectiveRingLMap_comp f.toRingHom s.toRingHom
          (map_star f) (map_star s) n) A₀))
  apply (labelledTransportRationalLEquiv C x n).injective
  rw [map_zero]
  exact (labelledTransportRationalLEquiv_natural U C x transportUnitizationAugmentation
    (transportUnitizationAugmentation_equivariant (inducedAction H β)) n
    (labelledInducedRationalLMap H β x n a.val)).symm.trans
    ((congrArg (rationalProjectiveRingLMap g.toRingHom (map_star g) n)
      (labelledInducedRationalLMap_matching H β x n a.val)).trans
      (h₁.trans ((congrArg (rationalProjectiveRingLMap s.toRingHom (map_star s) n) h₀).trans (map_zero _))))

def labelledReducedInducedLMap (n : ℤ) :
    ReducedLabelledTransportL β x n →ₗ[ℤ] ReducedLabelledTransportL (inducedAction H β) x n :=
  (labelledInducedRationalLMap H β x n).restrict (fun a ha => labelledReducedInducedLMap_mem H β x n ⟨a,ha⟩)

end Novikov
