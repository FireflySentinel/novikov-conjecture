module

public import Novikov.LabelledInducedStage
public import Novikov.LabelledReducedLift
public import Novikov.InductionStageExtension

@[expose] public section

noncomputable section

open CategoryTheory Bost Bost.CrossedProduct
open scoped Classical TensorProduct

namespace Novikov

variable {G A S : Type} [Group G] [NonUnitalCStarAlgebra A] [MulAction G S]
    (H : Subgroup G) (β : IsometricAction ℂ H A) [β.PreservesStar]

set_option backward.isDefEq.respectTransparency false in
theorem inducedTransportCornerLMap_comp (n : ℤ) :
    (transportSubgroupLMap (S:=S) (cstarUnitizationAction (inducedAction H β)) H n).comp
      (transportCoefficientLMap (S:=S) (cstarUnitizationAction β)
        ((cstarUnitizationAction (inducedAction H β)).restrict H.subtype)
        (inductionTransportCoefficient H) (inductionTransportCoefficient_equivariant H β) n)=
    inducedTransportCornerLMap (S:=S) H β n := by
  let U := cstarUnitizationAction (inducedAction H β)
  let V := cstarUnitizationAction β
  let R := U.restrict H.subtype
  exact (projectiveSymmetricLMap_comp (transportAdjointData (S:=S) V)
    (transportCoefficientFunctor V R (inductionTransportCoefficient H) (inductionTransportCoefficient_equivariant H β))
    (transportSubgroupFunctor U H) (transportAdjointData R) (transportAdjointData U)
    (transportCoefficientFunctor_adjoint V R (inductionTransportCoefficient H) (inductionTransportCoefficient_equivariant H β))
      (transportSubgroupFunctor_adjoint U H) n).symm

theorem rationalInducedTransportCornerLMap_comp (n : ℤ) :
    (rationalTransportSubgroupLMap (S:=S) (cstarUnitizationAction (inducedAction H β)) H n).comp
      (rationalTransportCoefficientLMap (S:=S) (cstarUnitizationAction β)
        ((cstarUnitizationAction (inducedAction H β)).restrict H.subtype)
        (inductionTransportCoefficient H) (inductionTransportCoefficient_equivariant H β) n)=
    rationalInducedTransportCornerLMap (S:=S) H β n := by
  apply TensorProduct.ext'
  intro q a
  exact congrArg (q ⊗ₜ[ℤ] ·) (DFunLike.congr_fun (inducedTransportCornerLMap_comp (S:=S) H β n) a)

variable {ι : Type} [Fintype ι] (x : ι → S)

set_option backward.isDefEq.respectTransparency false in
omit [Fintype ι] in
theorem labelledInducedRationalLMap_ambient (n : ℤ) :
    (labelledAmbientRationalLMap (cstarUnitizationAction (inducedAction H β)) x n).comp
      (labelledInducedRationalLMap H β x n)=
    (rationalInducedTransportCornerLMap (S:=S) H β n).comp
      (labelledAmbientRationalLMap (cstarUnitizationAction β) x n) := by
  let U := cstarUnitizationAction (inducedAction H β)
  let V := cstarUnitizationAction β
  let R := U.restrict H.subtype
  let F := labelledCoefficientRationalLMap V R x (inductionTransportCoefficient H)
    (inductionTransportCoefficient_equivariant H β) n
  let K := labelledSubgroupRationalLMap U H x n
  let F' := rationalTransportCoefficientLMap (S:=S) V R (inductionTransportCoefficient H)
    (inductionTransportCoefficient_equivariant H β) n
  let K' := rationalTransportSubgroupLMap (S:=S) U H n
  change (labelledAmbientRationalLMap U x n).comp (K.comp F)=
    (rationalInducedTransportCornerLMap H β n).comp (labelledAmbientRationalLMap V x n)
  calc
    _ = ((labelledAmbientRationalLMap U x n).comp K).comp F := (LinearMap.comp_assoc _ _ _).symm
    _ = (K'.comp (labelledAmbientRationalLMap R x n)).comp F :=
      congrArg (fun m => m.comp F) (labelledSubgroupRationalLMap_ambient U H x n)
    _ = K'.comp ((labelledAmbientRationalLMap R x n).comp F) := LinearMap.comp_assoc _ _ _
    _ = K'.comp (F'.comp (labelledAmbientRationalLMap V x n)) :=
      congrArg (K'.comp ·) (labelledAmbientRationalLMap_natural V R x (inductionTransportCoefficient H)
        (inductionTransportCoefficient_equivariant H β) n).symm
    _ = (K'.comp F').comp (labelledAmbientRationalLMap V x n) := (LinearMap.comp_assoc _ _ _).symm
    _ = _ := congrArg (fun m => m.comp (labelledAmbientRationalLMap V x n))
      (rationalInducedTransportCornerLMap_comp (S:=S) H β n)

theorem labelledReducedInducedLMap_ambient (n : ℤ) (a : ReducedLabelledTransportL β x n) :
    labelledReducedAmbientLMap (inducedAction H β) x n (labelledReducedInducedLMap H β x n a)=
      reducedInducedTransportLMap (S:=S) H β n (labelledReducedAmbientLMap β x n a) :=
  Subtype.ext (DFunLike.congr_fun (labelledInducedRationalLMap_ambient H β x n) a.val)

end Novikov
