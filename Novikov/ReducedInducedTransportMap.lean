module

public import Novikov.InducedTransportAugmentation

@[expose] public section

noncomputable section

open CategoryTheory Bost Bost.CrossedProduct
open scoped Classical TensorProduct

namespace Novikov

variable {G A S : Type} [Group G] [NonUnitalCStarAlgebra A] [MulAction G S]
    (H : Subgroup G) (β : IsometricAction ℂ H A) [β.PreservesStar]

set_option backward.isDefEq.respectTransparency false in
theorem inducedTransportCornerAugmentationLMap (n : ℤ) :
    (transportCoefficientLMap (S:=S) (cstarUnitizationAction (inducedAction H β)) (AlgebraicTransport.trivialAction (G:=G))
      transportUnitizationAugmentation (transportUnitizationAugmentation_equivariant (inducedAction H β)) n).comp
      (inducedTransportCornerLMap (S:=S) H β n) =
    (transportSubgroupLMap (S:=S) (AlgebraicTransport.trivialAction (G:=G)) H n).comp
      (transportCoefficientLMap (S:=S) (cstarUnitizationAction β) (AlgebraicTransport.trivialAction (G:=H))
        transportUnitizationAugmentation (transportUnitizationAugmentation_equivariant β) n) := by
  let a := cstarUnitizationAction β
  let b := cstarUnitizationAction (inducedAction H β)
  let c := AlgebraicTransport.trivialAction (G:=H)
  let e := AlgebraicTransport.trivialAction (G:=G)
  let F := inducedTransportCornerFunctor (S:=S) H β
  let K := transportCoefficientFunctor (S:=S) b e transportUnitizationAugmentation (transportUnitizationAugmentation_equivariant (inducedAction H β))
  let F' := transportCoefficientFunctor (S:=S) a c transportUnitizationAugmentation (transportUnitizationAugmentation_equivariant β)
  let K' := transportSubgroupFunctor (S:=S) e H
  let d₀ := transportAdjointData (S:=S) a
  let d₁ := transportAdjointData (S:=S) b
  let d₂ := transportAdjointData (S:=S) c
  let d₃ := transportAdjointData (S:=S) e
  have hF {X Y : TransportCategory.Obj a S} (f : X ⟶ Y) : F.map (d₀.adj X Y f)=d₁.adj (F.obj X) (F.obj Y) (F.map f) :=
    inducedTransportCornerFunctor_adjoint H β f
  have hK {X Y : TransportCategory.Obj b S} (f : X ⟶ Y) : K.map (d₁.adj X Y f)=d₃.adj (K.obj X) (K.obj Y) (K.map f) :=
    transportCoefficientFunctor_adjoint b e transportUnitizationAugmentation (transportUnitizationAugmentation_equivariant (inducedAction H β)) f
  have hF' {X Y : TransportCategory.Obj a S} (f : X ⟶ Y) : F'.map (d₀.adj X Y f)=d₂.adj (F'.obj X) (F'.obj Y) (F'.map f) :=
    transportCoefficientFunctor_adjoint a c transportUnitizationAugmentation (transportUnitizationAugmentation_equivariant β) f
  have hK' {X Y : TransportCategory.Obj c S} (f : X ⟶ Y) : K'.map (d₂.adj X Y f)=d₃.adj (K'.obj X) (K'.obj Y) (K'.map f) :=
    transportSubgroupFunctor_adjoint e H f
  let _ : K'.Additive := transportSubgroupFunctor_additive e H
  have h₀ := projectiveSymmetricLMap_comp d₀ F K d₁ d₃ hF hK n
  have h₁ := projectiveSymmetricLMap_comp d₀ F' K' d₂ d₃ hF' hK' n
  have hc : F⋙K=F'⋙K' := inducedTransportCornerAugmentationFunctor H β
  exact h₀.symm.trans ((projectiveSymmetricLMap_congr d₀ hc d₃
    (compAdjointCompatible d₀ F K d₁ d₃ hF hK) (compAdjointCompatible d₀ F' K' d₂ d₃ hF' hK') n).trans h₁)

theorem rationalInducedTransportCornerAugmentationLMap (n : ℤ) :
    (transportAugmentationLMap (S:=S) (inducedAction H β) n).comp
      (rationalInducedTransportCornerLMap (S:=S) H β n) =
    (rationalTransportSubgroupLMap (S:=S) (AlgebraicTransport.trivialAction (G:=G)) H n).comp
      (transportAugmentationLMap (S:=S) β n) := by
  apply TensorProduct.ext'
  intro q x
  exact congrArg (fun z => q ⊗ₜ[ℤ] z) (DFunLike.congr_fun (inducedTransportCornerAugmentationLMap (S:=S) H β n) x)

set_option backward.isDefEq.respectTransparency false in
def reducedInducedTransportLMap (n : ℤ) : ReducedTransportRationalL (S:=S) β n →ₗ[ℤ] ReducedTransportRationalL (S:=S) (inducedAction H β) n :=
  (rationalInducedTransportCornerLMap H β n).restrict (fun x hx => by
    change transportAugmentationLMap (S:=S) (inducedAction H β) n (rationalInducedTransportCornerLMap H β n x)=0
    change transportAugmentationLMap (S:=S) β n x=0 at hx
    have h := DFunLike.congr_fun (rationalInducedTransportCornerAugmentationLMap (S:=S) H β n) x
    change transportAugmentationLMap (S:=S) (inducedAction H β) n (rationalInducedTransportCornerLMap H β n x)=
      rationalTransportSubgroupLMap (S:=S) (AlgebraicTransport.trivialAction (G:=G)) H n (transportAugmentationLMap (S:=S) β n x) at h
    rw [h,hx,map_zero])

end Novikov
