module

public import Novikov.ReducedInducedTransportMap
public import Novikov.OrbitRepresentative

@[expose] public section

noncomputable section

open CategoryTheory Bost Bost.CrossedProduct
open scoped Classical TensorProduct

namespace Novikov

variable {G A S T : Type} [Group G] [NonUnitalCStarAlgebra A] [MulAction G S] [MulAction G T]
    (H : Subgroup G) (β : IsometricAction ℂ H A) [β.PreservesStar]

theorem inducedTransportCornerFunctor_natural (f : S →[G] T) :
    inducedTransportCornerFunctor (S:=S) H β ⋙ TransportCategory.mapObjects (α:=cstarUnitizationAction (inducedAction H β)) f =
    TransportCategory.mapObjects (α:=cstarUnitizationAction β) (restrictTransportObjectMap H f) ⋙
      inducedTransportCornerFunctor (S:=T) H β := rfl

set_option backward.isDefEq.respectTransparency false in
theorem inducedTransportCornerLMap_natural (f : S →[G] T) (n : ℤ) :
    (transportLMap (cstarUnitizationAction (inducedAction H β)) f n).comp (inducedTransportCornerLMap (S:=S) H β n) =
    (inducedTransportCornerLMap (S:=T) H β n).comp (transportLMap (cstarUnitizationAction β) (restrictTransportObjectMap H f) n) := by
  let a := cstarUnitizationAction β
  let b := cstarUnitizationAction (inducedAction H β)
  let F := inducedTransportCornerFunctor (S:=S) H β
  let K := TransportCategory.mapObjects (α:=b) f
  let F' := TransportCategory.mapObjects (α:=a) (restrictTransportObjectMap H f)
  let K' := inducedTransportCornerFunctor (S:=T) H β
  let d₀ := transportAdjointData (S:=S) a
  let d₁ := transportAdjointData (S:=S) b
  let d₂ := transportAdjointData (S:=T) a
  let d₃ := transportAdjointData (S:=T) b
  let _ : K.Additive := ⟨by intro X Y p q; exact Subtype.ext rfl⟩
  let _ : F'.Additive := ⟨by intro X Y p q; exact Subtype.ext rfl⟩
  have hF {X Y : TransportCategory.Obj a S} (p : X ⟶ Y) : F.map (d₀.adj X Y p)=d₁.adj (F.obj X) (F.obj Y) (F.map p) :=
    inducedTransportCornerFunctor_adjoint H β p
  have hK {X Y : TransportCategory.Obj b S} (p : X ⟶ Y) : K.map (d₁.adj X Y p)=d₃.adj (K.obj X) (K.obj Y) (K.map p) :=
    Subtype.ext rfl
  have hF' {X Y : TransportCategory.Obj a S} (p : X ⟶ Y) : F'.map (d₀.adj X Y p)=d₂.adj (F'.obj X) (F'.obj Y) (F'.map p) :=
    Subtype.ext rfl
  have hK' {X Y : TransportCategory.Obj a T} (p : X ⟶ Y) : K'.map (d₂.adj X Y p)=d₃.adj (K'.obj X) (K'.obj Y) (K'.map p) :=
    inducedTransportCornerFunctor_adjoint H β p
  have h₀ := projectiveSymmetricLMap_comp d₀ F K d₁ d₃ hF hK n
  have h₁ := projectiveSymmetricLMap_comp d₀ F' K' d₂ d₃ hF' hK' n
  have hc : F⋙K=F'⋙K' := inducedTransportCornerFunctor_natural H β f
  exact h₀.symm.trans ((projectiveSymmetricLMap_congr d₀ hc d₃
    (compAdjointCompatible d₀ F K d₁ d₃ hF hK) (compAdjointCompatible d₀ F' K' d₂ d₃ hF' hK') n).trans h₁)

theorem rationalInducedTransportCornerLMap_natural (f : S →[G] T) (n : ℤ) :
    (rationalTransportLMap (cstarUnitizationAction (inducedAction H β)) f n).comp (rationalInducedTransportCornerLMap (S:=S) H β n) =
    (rationalInducedTransportCornerLMap (S:=T) H β n).comp (rationalTransportLMap (cstarUnitizationAction β) (restrictTransportObjectMap H f) n) := by
  apply TensorProduct.ext'
  intro q x
  exact congrArg (fun z => q ⊗ₜ[ℤ] z) (DFunLike.congr_fun (inducedTransportCornerLMap_natural H β f n) x)

theorem reducedInducedTransportLMap_natural (f : S →[G] T) (n : ℤ) :
    (reducedTransportLMap (inducedAction H β) f n).comp (reducedInducedTransportLMap (S:=S) H β n) =
    (reducedInducedTransportLMap (S:=T) H β n).comp (reducedTransportLMap β (restrictTransportObjectMap H f) n) := by
  ext x
  exact DFunLike.congr_fun (rationalInducedTransportCornerLMap_natural H β f n) x.val

end Novikov
