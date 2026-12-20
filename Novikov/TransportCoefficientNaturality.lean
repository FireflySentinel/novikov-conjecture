module

public import Novikov.TransportCoefficientFunctor

@[expose] public section

noncomputable section

open CategoryTheory Bost Bost.CrossedProduct
open scoped Classical TensorProduct

namespace Novikov

variable {G S T A B : Type} [Group G] [MulAction G S] [MulAction G T]
    [CStarAlgebra A] [CStarAlgebra B]
    (α : IsometricAction ℂ G A) (β : IsometricAction ℂ G B) [α.PreservesStar] [β.PreservesStar]
    (f : A →⋆ₐ[ℂ] B) (hf : ∀ g a, f (α g a)=β g (f a))

set_option backward.isDefEq.respectTransparency false in
theorem transportCoefficientLMap_natural (m : S →[G] T) (n : ℤ) :
    (transportLMap β m n).comp (transportCoefficientLMap (S:=S) α β f hf n) =
      (transportCoefficientLMap (S:=T) α β f hf n).comp (transportLMap α m n) := by
  let F := transportCoefficientFunctor (S:=S) α β f hf
  let K := TransportCategory.mapObjects (α:=β) m
  let F' := TransportCategory.mapObjects (α:=α) m
  let K' := transportCoefficientFunctor (S:=T) α β f hf
  let _ : K.Additive := ⟨by intro X Y a b; exact Subtype.ext rfl⟩
  let _ : F'.Additive := ⟨by intro X Y a b; exact Subtype.ext rfl⟩
  have hF {X Y : TransportCategory.Obj α S} (a : X ⟶ Y) :
      F.map ((transportAdjointData α).adj X Y a)=(transportAdjointData β).adj (F.obj X) (F.obj Y) (F.map a) :=
    transportCoefficientFunctor_adjoint α β f hf a
  have hK := fun {X Y : TransportCategory.Obj β S} (a : X ⟶ Y) => show K.map (TransportCategory.adjoint a)=TransportCategory.adjoint (K.map a) from Subtype.ext rfl
  have hF' := fun {X Y : TransportCategory.Obj α S} (a : X ⟶ Y) => show F'.map (TransportCategory.adjoint a)=TransportCategory.adjoint (F'.map a) from Subtype.ext rfl
  have hK' {X Y : TransportCategory.Obj α T} (a : X ⟶ Y) :
      K'.map ((transportAdjointData α).adj X Y a)=(transportAdjointData β).adj (K'.obj X) (K'.obj Y) (K'.map a) :=
    transportCoefficientFunctor_adjoint α β f hf a
  have h₀ := projectiveSymmetricLMap_comp (transportAdjointData α) F K (transportAdjointData β) (transportAdjointData β) hF hK n
  have h₁ := projectiveSymmetricLMap_comp (transportAdjointData α) F' K' (transportAdjointData α) (transportAdjointData β) hF' hK' n
  exact h₀.symm.trans h₁

def rationalTransportLMap (m : S →[G] T) (n : ℤ) :
    (ℚ ⊗[ℤ] TransportProjectiveL (S:=S) α n) →ₗ[ℤ] (ℚ ⊗[ℤ] TransportProjectiveL (S:=T) α n) :=
  TensorProduct.map (LinearMap.id (R:=ℤ) (M:=ℚ)) (transportLMap α m n).toIntLinearMap

theorem rationalTransportCoefficientLMap_natural (m : S →[G] T) (n : ℤ) :
    (rationalTransportLMap β m n).comp (rationalTransportCoefficientLMap (S:=S) α β f hf n) =
      (rationalTransportCoefficientLMap (S:=T) α β f hf n).comp (rationalTransportLMap α m n) := by
  apply TensorProduct.ext'
  intro q x
  exact congrArg (fun a => q ⊗ₜ[ℤ] a) (DFunLike.congr_fun (transportCoefficientLMap_natural α β f hf m n) x)

end Novikov
