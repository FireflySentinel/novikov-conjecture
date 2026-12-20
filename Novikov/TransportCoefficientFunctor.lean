module

public import NovikovDefinitions.OrbitCoefficient

public import Novikov.CStarTransportUnitization

@[expose] public section

noncomputable section

open CategoryTheory Bost Bost.CrossedProduct
open scoped Classical TensorProduct

namespace Novikov

variable {G S T A B : Type} [Group G] [MulAction G S] [MulAction G T]
    [CStarAlgebra A] [CStarAlgebra B]
    (α : IsometricAction ℂ G A) (β : IsometricAction ℂ G B) [α.PreservesStar] [β.PreservesStar]
    (f : A →⋆ₐ[ℂ] B) (hf : ∀ g a, f (α g a)=β g (f a))

theorem unitalCrossedCoefficientMap_one : unitalCrossedCoefficientMap α β f hf 1=1 := by
  ext g
  change f ((1 : CrossedProduct α) g)=(1 : CrossedProduct β) g
  rw [CrossedProduct.one_apply,CrossedProduct.one_apply]
  split_ifs <;> simp only [map_one,map_zero]

theorem transportCoefficientFunctor_adjoint {s t : TransportCategory.Obj α S} (a : s ⟶ t) :
    (transportCoefficientFunctor (S:=S) α β f hf).map ((transportAdjointData α).adj s t a)=
      (transportAdjointData β).adj _ _ ((transportCoefficientFunctor (S:=S) α β f hf).map a) :=
  Subtype.ext (map_star _ a.val)

set_option backward.isDefEq.respectTransparency false in
def transportCoefficientLMap (n : ℤ) : TransportProjectiveL (S:=S) α n →+ TransportProjectiveL (S:=S) β n := by
  let F := transportCoefficientFunctor (S:=S) α β f hf
  letI : F.Additive := transportCoefficientFunctor_additive α β f hf
  let h {X Y : TransportCategory.Obj α S} (a : X ⟶ Y) :
      F.map ((transportAdjointData α).adj X Y a)=(transportAdjointData β).adj (F.obj X) (F.obj Y) (F.map a) :=
    transportCoefficientFunctor_adjoint α β f hf a
  exact projectiveSymmetricLMap F (transportAdjointData (S:=S) α) (transportAdjointData (S:=S) β) h n

def rationalTransportCoefficientLMap (n : ℤ) :
    (ℚ ⊗[ℤ] TransportProjectiveL (S:=S) α n) →ₗ[ℤ] (ℚ ⊗[ℤ] TransportProjectiveL (S:=S) β n) :=
  TensorProduct.map (LinearMap.id (R:=ℤ) (M:=ℚ)) (transportCoefficientLMap (S:=S) α β f hf n).toIntLinearMap

end Novikov
