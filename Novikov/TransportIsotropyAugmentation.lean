module

public import Novikov.CrossedUnitizationKernel
public import Novikov.ReducedTransportSplit

@[expose] public section

noncomputable section

open CategoryTheory Bost Bost.CrossedProduct
open scoped Classical TensorProduct

namespace Novikov

variable {G A : Type} [Group G] [NonUnitalCStarAlgebra A] (α : IsometricAction ℂ G A) [α.PreservesStar]

theorem cstarUnitizationAction_restrict (H : Subgroup G) :
    (cstarUnitizationAction α).restrict H.subtype=cstarUnitizationAction (α.restrict H.subtype) := rfl

set_option backward.isDefEq.respectTransparency false in
theorem crossedUnitizationAugmentation_subgroup (H : Subgroup G) (a : CrossedProduct (cstarUnitizationAction (α.restrict H.subtype))) :
    crossedCStarUnitizationAugmentation α
      (subgroupInclusion (cstarUnitizationAction α) H a)=
    subgroupInclusion (AlgebraicTransport.trivialAction (G:=G)) H
      (crossedCStarUnitizationAugmentation (α.restrict H.subtype) a) := by
  ext g
  by_cases h : g ∈ H.subtype.range
  · obtain ⟨k,rfl⟩ := h
    change transportUnitizationAugmentation
      (mapDomain H.subtype Subtype.val_injective a (H.subtype k))=
        mapDomain H.subtype Subtype.val_injective (crossedCStarUnitizationAugmentation (α.restrict H.subtype) a) (H.subtype k)
    rw [mapDomain_apply (α:=cstarUnitizationAction α) H.subtype Subtype.val_injective,
      mapDomain_apply (α:=AlgebraicTransport.trivialAction (G:=G)) H.subtype Subtype.val_injective]
    rfl
  · change transportUnitizationAugmentation (mapDomain H.subtype Subtype.val_injective a g)=
      mapDomain H.subtype Subtype.val_injective (crossedCStarUnitizationAugmentation (α.restrict H.subtype) a) g
    rw [mapDomain_apply_of_notMem (α:=cstarUnitizationAction α) H.subtype Subtype.val_injective _ h,
      mapDomain_apply_of_notMem (α:=AlgebraicTransport.trivialAction (G:=G)) H.subtype Subtype.val_injective _ h,map_zero]

variable {S : Type} [MulAction G S]

abbrev isotropyUnitizationObj (s : S) : TransportCategory.Obj (cstarUnitizationAction α) S := ⟨s⟩
abbrev isotropyScalarObj (s : S) : TransportCategory.Obj (AlgebraicTransport.trivialAction (G:=G)) S := ⟨s⟩

set_option backward.isDefEq.respectTransparency false in
theorem transportAugmentation_isotropyFunctor_commutes (s : S) :
    TransportCategory.isotropyFunctor (isotropyUnitizationObj α s) ⋙
      transportCoefficientFunctor (cstarUnitizationAction α) (AlgebraicTransport.trivialAction (G:=G))
        transportUnitizationAugmentation (transportUnitizationAugmentation_equivariant α) =
    ringFunctor (crossedCStarUnitizationAugmentation (α.restrict (MulAction.stabilizer G s).subtype)).toRingHom ⋙
      TransportCategory.isotropyFunctor (isotropyScalarObj (G:=G) s) := by
  fapply CategoryTheory.Functor.ext
  · intro x
    rfl
  · intro X Y a
    simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
    apply Subtype.ext
    exact crossedUnitizationAugmentation_subgroup α (MulAction.stabilizer G s) a


set_option backward.isDefEq.respectTransparency false in
theorem transportAugmentation_isotropyLMap_commutes (s : S) (n : ℤ) :
    (transportCoefficientLMap (S:=S) (cstarUnitizationAction α) (AlgebraicTransport.trivialAction (G:=G))
      transportUnitizationAugmentation (transportUnitizationAugmentation_equivariant α) n).comp
        (isotropyLMap (cstarUnitizationAction α) (isotropyUnitizationObj α s) n) =
    (isotropyLMap (AlgebraicTransport.trivialAction (G:=G)) (isotropyScalarObj (G:=G) s) n).comp
      (projectiveRingLMap (crossedCStarUnitizationAugmentation (α.restrict (MulAction.stabilizer G s).subtype)).toRingHom
        (map_star (crossedCStarUnitizationAugmentation (α.restrict (MulAction.stabilizer G s).subtype))) n) := by
  let a := cstarUnitizationAction α
  let b := AlgebraicTransport.trivialAction (G:=G)
  let h := MulAction.stabilizer G s
  let r := CrossedProduct (a.restrict h.subtype)
  let t := CrossedProduct (b.restrict h.subtype)
  let F := TransportCategory.isotropyFunctor (isotropyUnitizationObj α s)
  let K := transportCoefficientFunctor (S:=S) a b transportUnitizationAugmentation (transportUnitizationAugmentation_equivariant α)
  let g := crossedCStarUnitizationAugmentation (α.restrict h.subtype)
  let F' := ringFunctor g.toRingHom
  let K' := TransportCategory.isotropyFunctor (isotropyScalarObj (G:=G) s)
  let d₀ := singleObjAdjointData r
  let d₁ := transportAdjointData (S:=S) a
  let d₂ := singleObjAdjointData t
  let d₃ := transportAdjointData (S:=S) b
  have hF {X Y : SingleObj r} (f : X ⟶ Y) : F.map (d₀.adj X Y f)=d₁.adj (F.obj X) (F.obj Y) (F.map f) :=
    isotropyFunctor_adjoint a (isotropyUnitizationObj α s) f
  have hK {X Y : TransportCategory.Obj a S} (f : X ⟶ Y) : K.map (d₁.adj X Y f)=d₃.adj (K.obj X) (K.obj Y) (K.map f) :=
    transportCoefficientFunctor_adjoint a b transportUnitizationAugmentation (transportUnitizationAugmentation_equivariant α) f
  have hF' {X Y : SingleObj r} (f : X ⟶ Y) : F'.map (d₀.adj X Y f)=d₂.adj (F'.obj X) (F'.obj Y) (F'.map f) := map_star g f
  have hK' {X Y : SingleObj t} (f : X ⟶ Y) : K'.map (d₂.adj X Y f)=d₃.adj (K'.obj X) (K'.obj Y) (K'.map f) :=
    isotropyFunctor_adjoint b (isotropyScalarObj (G:=G) s) f
  let _ : F.Additive := ⟨by intro X Y f g; exact congrArg End.asHom (map_add (TransportCategory.isotropyEndEquiv (isotropyUnitizationObj α s)) f g)⟩
  let _ : K'.Additive := ⟨by intro X Y f g; exact congrArg End.asHom (map_add (TransportCategory.isotropyEndEquiv (isotropyScalarObj (G:=G) s)) f g)⟩
  have h₀ := projectiveSymmetricLMap_comp d₀ F K d₁ d₃ hF hK n
  have h₁ := projectiveSymmetricLMap_comp d₀ F' K' d₂ d₃ hF' hK' n
  have hc := projectiveSymmetricLMap_congr d₀ (transportAugmentation_isotropyFunctor_commutes α s) d₃
    (compAdjointCompatible d₀ F K d₁ d₃ hF hK) (compAdjointCompatible d₀ F' K' d₂ d₃ hF' hK') n
  exact h₀.symm.trans (hc.trans h₁)

end Novikov
