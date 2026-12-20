module

public import Novikov.TransportIsotropyAugmentation
public import Novikov.InducedTransportProjectiveKernel

@[expose] public section

noncomputable section

open CategoryTheory Bost Bost.CrossedProduct
open scoped Classical TensorProduct

namespace Novikov

variable {G A S : Type} [Group G] [NonUnitalCStarAlgebra A] [MulAction G S] [MulAction.IsPretransitive G S]
    (α : IsometricAction ℂ G A) [α.PreservesStar]

abbrev isotropyCrossedAugmentation (s : S) := crossedCStarUnitizationAugmentation (α.restrict (MulAction.stabilizer G s).subtype)

set_option backward.isDefEq.respectTransparency false in
theorem transportAugmentation_isotropyRational_natural (s : S) (n : ℤ)
    (x : rationalProjectiveRingL (CrossedProduct (cstarUnitizationAction (α.restrict (MulAction.stabilizer G s).subtype))) n) :
    transportAugmentationLMap (S:=S) α n
      (isotropyRationalLGroupEquiv (cstarUnitizationAction α) (isotropyUnitizationObj α s) n x)=
    isotropyRationalLGroupEquiv (AlgebraicTransport.trivialAction (G:=G)) (isotropyScalarObj (G:=G) s) n
      (rationalProjectiveRingLMap (isotropyCrossedAugmentation α s).toRingHom (map_star (isotropyCrossedAugmentation α s)) n x) := by
  let E : rationalProjectiveRingL (CrossedProduct (cstarUnitizationAction (α.restrict (MulAction.stabilizer G s).subtype))) n ≃ₗ[ℤ]
      (ℚ ⊗[ℤ] TransportProjectiveL (S:=S) (cstarUnitizationAction α) n) :=
    isotropyRationalLGroupEquiv (cstarUnitizationAction α) (isotropyUnitizationObj α s) n
  let F : rationalProjectiveRingL (CrossedProduct (AlgebraicTransport.trivialAction (G:=MulAction.stabilizer G s))) n ≃ₗ[ℤ]
      (ℚ ⊗[ℤ] TransportProjectiveL (S:=S) (AlgebraicTransport.trivialAction (G:=G)) n) :=
    isotropyRationalLGroupEquiv (AlgebraicTransport.trivialAction (G:=G)) (isotropyScalarObj (G:=G) s) n
  let f := rationalProjectiveRingLMap (isotropyCrossedAugmentation α s).toRingHom (map_star (isotropyCrossedAugmentation α s)) n
  let g := transportAugmentationLMap (S:=S) α n
  have h : g.comp E.toLinearMap=F.toLinearMap.comp f := by
    apply TensorProduct.ext'
    intro q y
    exact congrArg (fun z => q ⊗ₜ[ℤ] z) (DFunLike.congr_fun (transportAugmentation_isotropyLMap_commutes α s n) y)
  exact DFunLike.congr_fun h x

set_option backward.isDefEq.respectTransparency false in
def isotropyReducedAugmentationKernelEquiv (s : S) (n : ℤ) :
    (rationalProjectiveRingLMap (isotropyCrossedAugmentation α s).toRingHom (map_star (isotropyCrossedAugmentation α s)) n).ker ≃ₗ[ℤ]
      ReducedTransportRationalL (S:=S) α n := by
  let E : rationalProjectiveRingL (CrossedProduct (cstarUnitizationAction (α.restrict (MulAction.stabilizer G s).subtype))) n ≃ₗ[ℤ]
      (ℚ ⊗[ℤ] TransportProjectiveL (S:=S) (cstarUnitizationAction α) n) :=
    isotropyRationalLGroupEquiv (cstarUnitizationAction α) (isotropyUnitizationObj α s) n
  let F : rationalProjectiveRingL (CrossedProduct (AlgebraicTransport.trivialAction (G:=MulAction.stabilizer G s))) n ≃ₗ[ℤ]
      (ℚ ⊗[ℤ] TransportProjectiveL (S:=S) (AlgebraicTransport.trivialAction (G:=G)) n) :=
    isotropyRationalLGroupEquiv (AlgebraicTransport.trivialAction (G:=G)) (isotropyScalarObj (G:=G) s) n
  let f := rationalProjectiveRingLMap (isotropyCrossedAugmentation α s).toRingHom (map_star (isotropyCrossedAugmentation α s)) n
  let g := transportAugmentationLMap (S:=S) α n
  have h (x) : g (E x)=F (f x) := transportAugmentation_isotropyRational_natural α s n x
  exact {
    toFun x := ⟨E x.val,by change g (E x.val)=0; rw [h,x.property,map_zero]⟩
    invFun y := ⟨E.symm y.val,by
      change f (E.symm y.val)=0
      apply F.injective
      rw [← h,E.apply_symm_apply,y.property,map_zero]⟩
    left_inv x := Subtype.ext (E.symm_apply_apply x.val)
    right_inv y := Subtype.ext (E.apply_symm_apply y.val)
    map_add' x y := Subtype.ext (map_add E x.val y.val)
    map_smul' r x := Subtype.ext (map_smul E r x.val) }

theorem crossedCStarUnitizationAugmentation_continuous :
    Continuous (crossedCStarUnitizationAugmentation α) :=
  CrossedProduct.continuous_coefficientLinearMap
    (transportUnitizationAugmentation (A:=A)).toNonUnitalStarAlgHom.toNonUnitalAlgHom
    (NonUnitalStarAlgHom.norm_apply_le transportUnitizationAugmentation)

theorem crossedCStarUnitizationSection_continuous :
    Continuous (crossedCStarUnitizationSection α) :=
  CrossedProduct.continuous_coefficientLinearMap (transportUnitizationScalar (A:=A)).toNonUnitalStarAlgHom.toNonUnitalAlgHom
    (NonUnitalStarAlgHom.norm_apply_le transportUnitizationScalar)

def isotropyReducedProjectiveEquiv (s : S) (n : ℤ) :
    ReducedProjectiveRationalL (CrossedProduct (α.restrict (MulAction.stabilizer G s).subtype)) n ≃ₗ[ℤ]
      ReducedTransportRationalL (S:=S) α n := by
  let β := α.restrict (MulAction.stabilizer G s).subtype
  let f := crossedCStarUnitizationAugmentation β
  let k := crossedCStarUnitizationSection β
  let E := crossedCStarUnitizationKernelEquiv β
  have hs : f.toNonUnitalStarAlgHom.comp k.toNonUnitalStarAlgHom=NonUnitalStarAlgHom.id ℂ _ := by
    apply NonUnitalStarAlgHom.ext
    intro x
    exact DFunLike.congr_fun (crossedCStarUnitization_split β) x
  exact (InducedTransportProjective.mapEquiv E n).trans
    ((InducedTransportProjective.splitKernelEquiv f.toNonUnitalStarAlgHom k.toNonUnitalStarAlgHom hs
      (crossedCStarUnitizationAugmentation_continuous β) (crossedCStarUnitizationSection_continuous β) n).trans
      ((unitalProjectiveKernelEquiv f n).trans (isotropyReducedAugmentationKernelEquiv α s n)))

end Novikov
