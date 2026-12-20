module

public import Novikov.InducedTransportCorner
public import Novikov.TransportCoefficientComposition

@[expose] public section

noncomputable section

open CategoryTheory Bost Bost.CrossedProduct
open scoped Classical TensorProduct

namespace Novikov

variable {G A S : Type} [Group G] [NonUnitalCStarAlgebra A] [MulAction G S]
    (H : Subgroup G) (β : IsometricAction ℂ H A) [β.PreservesStar]

theorem inductionTransportCoefficient_fst (a : Unitization ℂ A) :
    (inductionTransportCoefficient H a).fst=a.fst := by
  induction a using Unitization.ind with
  | inl_add_inr r a => simp [inductionTransportCoefficient,Unitization.algebraMap_eq_inl]

theorem inducedTransportCornerFunctor_adjoint {s t : TransportCategory.Obj (cstarUnitizationAction β) S} (f : s ⟶ t) :
    (inducedTransportCornerFunctor (S:=S) H β).map (TransportCategory.adjoint f)=
      TransportCategory.adjoint ((inducedTransportCornerFunctor (S:=S) H β).map f) := by
  let a := cstarUnitizationAction β
  let b := cstarUnitizationAction (inducedAction H β)
  let F := transportCoefficientFunctor (S:=S) a (b.restrict H.subtype)
    (inductionTransportCoefficient H) (inductionTransportCoefficient_equivariant H β)
  let K := transportSubgroupFunctor (S:=S) b H
  change K.map (F.map (TransportCategory.adjoint f))=TransportCategory.adjoint (K.map (F.map f))
  exact (congrArg K.map (transportCoefficientFunctor_adjoint a (b.restrict H.subtype)
    (inductionTransportCoefficient H) (inductionTransportCoefficient_equivariant H β) f)).trans
      (transportSubgroupFunctor_adjoint b H (F.map f))

def inducedTransportCornerLMap (n : ℤ) :
    TransportProjectiveL (S:=S) (cstarUnitizationAction β) n →+
      TransportProjectiveL (S:=S) (cstarUnitizationAction (inducedAction H β)) n :=
  projectiveSymmetricLMap (inducedTransportCornerFunctor (S:=S) H β)
    (transportAdjointData (cstarUnitizationAction β))
    (transportAdjointData (cstarUnitizationAction (inducedAction H β)))
    (fun f => inducedTransportCornerFunctor_adjoint H β f) n

def rationalInducedTransportCornerLMap (n : ℤ) :
    (ℚ ⊗[ℤ] TransportProjectiveL (S:=S) (cstarUnitizationAction β) n) →ₗ[ℤ]
      (ℚ ⊗[ℤ] TransportProjectiveL (S:=S) (cstarUnitizationAction (inducedAction H β)) n) :=
  TensorProduct.map (LinearMap.id (R:=ℤ) (M:=ℚ)) (inducedTransportCornerLMap (S:=S) H β n).toIntLinearMap

set_option backward.isDefEq.respectTransparency false in
theorem inducedTransportCornerAugmentationFunctor :
    inducedTransportCornerFunctor (S:=S) H β ⋙ transportCoefficientFunctor
      (cstarUnitizationAction (inducedAction H β)) (AlgebraicTransport.trivialAction (G:=G))
      transportUnitizationAugmentation (transportUnitizationAugmentation_equivariant (inducedAction H β)) =
    transportCoefficientFunctor (cstarUnitizationAction β) (AlgebraicTransport.trivialAction (G:=H))
      transportUnitizationAugmentation (transportUnitizationAugmentation_equivariant β) ⋙
      transportSubgroupFunctor (S:=S) (AlgebraicTransport.trivialAction (G:=G)) H := by
  fapply CategoryTheory.Functor.ext
  · intro s
    rfl
  · intro s t a
    simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
    apply Subtype.ext
    ext g
    by_cases hg : g∈H.subtype.range
    · obtain ⟨k,rfl⟩ := hg
      dsimp only [inducedTransportCornerFunctor,Functor.comp_map,transportCoefficientFunctor,transportSubgroupFunctor]
      change transportUnitizationAugmentation
        (mapDomain H.subtype Subtype.val_injective
          (unitalCrossedCoefficientMap (cstarUnitizationAction β) ((cstarUnitizationAction (inducedAction H β)).restrict H.subtype)
            (inductionTransportCoefficient H) (inductionTransportCoefficient_equivariant H β) a.val) (H.subtype k)) =
        mapDomain H.subtype Subtype.val_injective
            (unitalCrossedCoefficientMap (cstarUnitizationAction β) (AlgebraicTransport.trivialAction (G:=H))
              transportUnitizationAugmentation (transportUnitizationAugmentation_equivariant β) a.val) (H.subtype k)
      rw [mapDomain_apply,mapDomain_apply]
      exact inductionTransportCoefficient_fst H (a.val k)
    · dsimp only [inducedTransportCornerFunctor,Functor.comp_map,transportCoefficientFunctor,transportSubgroupFunctor]
      change transportUnitizationAugmentation (mapDomain H.subtype Subtype.val_injective _ g)=mapDomain H.subtype Subtype.val_injective _ g
      rw [mapDomain_apply_of_notMem _ _ _ hg,mapDomain_apply_of_notMem _ _ _ hg,map_zero]

end Novikov
