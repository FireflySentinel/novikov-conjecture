module

public import Novikov.LabelledTransportAmbient
public import Novikov.LabelledMatchingNaturality

@[expose] public section

noncomputable section

open CategoryTheory Bost Bost.CrossedProduct
open scoped Classical TensorProduct

namespace Novikov

section Kernel

universe u v w z

variable {X : Type u} {Y : Type v} {U : Type w} {V : Type z} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup U] [AddCommGroup V]

def linearKernelEquiv (m : X →ₗ[ℤ] Y) (n : U →ₗ[ℤ] V)
    (E : X ≃ₗ[ℤ] U) (F : Y ≃ₗ[ℤ] V) (h : ∀ a, n (E a)=F (m a)) :
    m.ker ≃ₗ[ℤ] n.ker where
  toFun a := ⟨E a.val,by change n (E a.val)=0; rw [h,a.property,map_zero]⟩
  invFun b := ⟨E.symm b.val,by
    change m (E.symm b.val)=0
    apply F.injective
    rw [← h,E.apply_symm_apply,b.property,map_zero]⟩
  left_inv a := Subtype.ext (E.symm_apply_apply a.val)
  right_inv b := Subtype.ext (E.apply_symm_apply b.val)
  map_add' a b := Subtype.ext (map_add E a.val b.val)
  map_smul' r a := Subtype.ext (map_smul E r a.val)

end Kernel

section Labels

open FiniteTransportProjectives

variable {G S A B : Type} [Group G] [MulAction G S] [CStarAlgebra A] [CStarAlgebra B]
    (α : IsometricAction ℂ G A) (β : IsometricAction ℂ G B) [α.PreservesStar] [β.PreservesStar]
    {ι : Type} [Fintype ι] (x : ι → S) (f : A →⋆ₐ[ℂ] B) (hf : ∀ g a, f (α g a)=β g (f a))

theorem labelledTransportRationalLEquiv_natural (n : ℤ) (a :
    ℚ ⊗[ℤ] (labelledTransportAdjoint α x).matrixAdjointData.ProjectiveSymmetricL n) :
    rationalProjectiveRingLMap (matchingUnitalCoefficientHom α β x f hf).toRingHom
      (map_star (matchingUnitalCoefficientHom α β x f hf)) n (labelledTransportRationalLEquiv α x n a)=
    labelledTransportRationalLEquiv β x n (labelledCoefficientRationalLMap α β x f hf n a) := by
  let m := rationalProjectiveRingLMap (matchingUnitalCoefficientHom α β x f hf).toRingHom
    (map_star (matchingUnitalCoefficientHom α β x f hf)) n
  have h : m.comp (labelledTransportRationalLEquiv α x n).toLinearMap=
      (labelledTransportRationalLEquiv β x n).toLinearMap.comp (labelledCoefficientRationalLMap α β x f hf n) := by
    apply TensorProduct.ext'
    intro q a
    exact congrArg (q ⊗ₜ[ℤ] ·) (labelledTransportLEquiv_natural α β x f hf n a)
  exact DFunLike.congr_fun h a

end Labels

section Reduced

open FiniteTransportProjectives

variable {G S A : Type} [Group G] [MulAction G S] [NonUnitalCStarAlgebra A]
    (α : IsometricAction ℂ G A) [α.PreservesStar] {ι : Type} [Fintype ι] (x : ι → S)

abbrev labelledAugmentationLMap (n : ℤ) :=
  labelledCoefficientRationalLMap (cstarUnitizationAction α) (AlgebraicTransport.trivialAction (G:=G)) x
    transportUnitizationAugmentation (transportUnitizationAugmentation_equivariant α) n

abbrev labelledAugmentationSectionLMap (n : ℤ) :=
  labelledCoefficientRationalLMap (AlgebraicTransport.trivialAction (G:=G)) (cstarUnitizationAction α) x
    transportUnitizationScalar (transportUnitizationScalar_equivariant α) n

abbrev ReducedLabelledTransportL (n : ℤ) := (labelledAugmentationLMap α x n).ker

def labelledReducedStageKernelEquiv (n : ℤ) : ReducedLabelledTransportL α x n ≃ₗ[ℤ]
    (rationalProjectiveRingLMap (matchingUnitizationAugmentation α x).toRingHom
      (map_star (matchingUnitizationAugmentation α x)) n).ker :=
  linearKernelEquiv _ _ (labelledTransportRationalLEquiv (cstarUnitizationAction α) x n)
    (labelledTransportRationalLEquiv (AlgebraicTransport.trivialAction (G:=G)) x n)
    (labelledTransportRationalLEquiv_natural _ _ x _ _ n)

def labelledReducedAmbientLMap (n : ℤ) :
    ReducedLabelledTransportL α x n →ₗ[ℤ] ReducedTransportRationalL (S:=S) α n :=
  (labelledAmbientRationalLMap (cstarUnitizationAction α) x n).restrict (fun a ha => by
    change transportAugmentationLMap α n (labelledAmbientRationalLMap (cstarUnitizationAction α) x n a)=0
    change labelledAugmentationLMap α x n a=0 at ha
    have h := DFunLike.congr_fun (labelledAmbientRationalLMap_natural (cstarUnitizationAction α)
      (AlgebraicTransport.trivialAction (G:=G)) x transportUnitizationAugmentation
      (transportUnitizationAugmentation_equivariant α) n) a
    exact h.trans (by rw [LinearMap.comp_apply,ha,map_zero]))

end Reduced
end Novikov
