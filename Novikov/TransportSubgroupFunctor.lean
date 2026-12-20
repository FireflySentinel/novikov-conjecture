module

public import Novikov.TransportCoefficientNaturality
public import Novikov.CrossedProduct.StarSubgroup

@[expose] public section

noncomputable section

open CategoryTheory Bost Bost.CrossedProduct
open scoped Classical TensorProduct

namespace Novikov

variable {G S T A : Type} [Group G] [MulAction G S] [MulAction G T] [CStarAlgebra A]
    (α : IsometricAction ℂ G A) [α.PreservesStar] (H : Subgroup G)

def transportSubgroupFunctor :
    TransportCategory.Obj (α.restrict H.subtype) S ⥤ TransportCategory.Obj α S where
  obj s := ⟨s.point⟩
  map {s t} a := ⟨subgroupInclusion α H a.val,fun g hg => by
    by_cases h : g∈H.subtype.range
    · obtain ⟨k,rfl⟩ := h
      exact (mapDomain_apply H.subtype Subtype.val_injective a.val k).trans (a.property k hg)
    · exact mapDomain_apply_of_notMem H.subtype Subtype.val_injective a.val h⟩
  map_id _ := Subtype.ext (map_one (subgroupInclusion α H))
  map_comp a b := Subtype.ext (map_mul (subgroupInclusion α H) b.val a.val)

instance transportSubgroupFunctor_additive : (transportSubgroupFunctor (S:=S) α H).Additive where
  map_add := by intros; exact Subtype.ext (map_add (subgroupInclusion α H) _ _)

theorem transportSubgroupFunctor_adjoint {s t : TransportCategory.Obj (α.restrict H.subtype) S} (a : s ⟶ t) :
    (transportSubgroupFunctor (S:=S) α H).map ((transportAdjointData (α.restrict H.subtype)).adj s t a)=
    (transportAdjointData α).adj _ _ ((transportSubgroupFunctor (S:=S) α H).map a) :=
  Subtype.ext (extend_star α H.subtype Subtype.val_injective a.val)

def transportSubgroupLMap (n : ℤ) :
    TransportProjectiveL (S:=S) (α.restrict H.subtype) n →+ TransportProjectiveL (S:=S) α n := by
  let F := transportSubgroupFunctor (S:=S) α H
  letI : F.Additive := transportSubgroupFunctor_additive α H
  exact projectiveSymmetricLMap F (transportAdjointData (α.restrict H.subtype)) (transportAdjointData α)
    (fun a => transportSubgroupFunctor_adjoint α H a) n

def rationalTransportSubgroupLMap (n : ℤ) :
    (ℚ ⊗[ℤ] TransportProjectiveL (S:=S) (α.restrict H.subtype) n) →ₗ[ℤ]
      (ℚ ⊗[ℤ] TransportProjectiveL (S:=S) α n) :=
  TensorProduct.map (LinearMap.id (R:=ℤ) (M:=ℚ)) (transportSubgroupLMap (S:=S) α H n).toIntLinearMap

end Novikov
