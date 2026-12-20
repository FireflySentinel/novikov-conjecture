module

public import Novikov.TransportSubgroupFunctor
public import Novikov.ReducedTransportSplit
public import Novikov.Induced

@[expose] public section

noncomputable section

open CategoryTheory Bost Bost.CrossedProduct
open scoped Classical TensorProduct

namespace Novikov

variable {G A S : Type} [Group G] [NonUnitalCStarAlgebra A] [MulAction G S]
    (H : Subgroup G) (β : IsometricAction ℂ H A) [β.PreservesStar]

def baseCornerStar : A →⋆ₙₐ[ℂ] InducedAlgebra H (A:=A) where
  __ := baseCorner H
  map_star' a := by
    ext q
    change singletonCoefficient H (coset H 1) (star a) q=star (singletonCoefficient H (coset H 1) a q)
    simp only [singletonCoefficient_apply]
    split_ifs <;> simp

def inductionTransportCoefficient : Unitization ℂ A →⋆ₐ[ℂ] Unitization ℂ (InducedAlgebra H (A:=A)) :=
  Unitization.starMap (baseCornerStar H)

theorem inductionTransportCoefficient_equivariant (h : H) (a : Unitization ℂ A) :
    inductionTransportCoefficient H (cstarUnitizationAction β h a)=
      ((cstarUnitizationAction (inducedAction H β)).restrict H.subtype) h (inductionTransportCoefficient H a) := by
  induction a using Unitization.ind with
  | inl_add_inr r x =>
    change inductionTransportCoefficient H (cstarUnitizationActionHom β h (Unitization.inl r+Unitization.inr x)) =
      cstarUnitizationActionHom (inducedAction H β) h.val (inductionTransportCoefficient H (Unitization.inl r+Unitization.inr x))
    simp only [map_add,inductionTransportCoefficient,cstarUnitizationActionHom,Unitization.starMap_inl,
      Unitization.starMap_inr,AlgHomClass.commutes]
    congr 1
    change (Unitization.inr (baseCorner H (β h x)) : Unitization ℂ (InducedAlgebra H (A:=A)))=
      Unitization.inr (inducedAction H β h.val (baseCorner H x))
    rw [baseCorner_equivariant]

def inducedTransportCornerFunctor :
    TransportCategory.Obj (cstarUnitizationAction β) S ⥤
      TransportCategory.Obj (cstarUnitizationAction (inducedAction H β)) S :=
  transportCoefficientFunctor (S:=S) (cstarUnitizationAction β)
    ((cstarUnitizationAction (inducedAction H β)).restrict H.subtype)
      (inductionTransportCoefficient H) (inductionTransportCoefficient_equivariant H β) ⋙
    transportSubgroupFunctor (S:=S) (cstarUnitizationAction (inducedAction H β)) H

instance inducedTransportCornerFunctor_additive : (inducedTransportCornerFunctor (S:=S) H β).Additive :=
  inferInstanceAs (Functor.Additive (_ ⋙ _))

end Novikov
