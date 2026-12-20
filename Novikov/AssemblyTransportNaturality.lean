module

public import Novikov.ReducedOrbitIsotropy

@[expose] public section

noncomputable section

open CategoryTheory Bost Bost.CrossedProduct
open scoped TensorProduct

namespace Novikov

variable {G A B S : Type} [Group G] [CStarAlgebra A] [CStarAlgebra B] [MulAction G S]
    (α : IsometricAction ℂ G A) (β : IsometricAction ℂ G B) [α.PreservesStar] [β.PreservesStar]
    (f : A →⋆ₐ[ℂ] B) (hf : ∀ g a, f (α g a) = β g (f a))

def crossedUnitalCoefficientHom : CrossedProduct α →⋆ₐ[ℂ] CrossedProduct β where
  toFun := unitalCrossedCoefficientMap α β f hf
  map_zero' := map_zero _
  map_add' := map_add _
  map_mul' := map_mul _
  map_one' := unitalCrossedCoefficientMap_one α β f hf
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change unitalCrossedCoefficientMap α β f hf (r • 1) = r • 1
    rw [map_smul, unitalCrossedCoefficientMap_one]
  map_star' := map_star _

abbrev restrictCrossedUnitalCoefficientHom (H : Subgroup G) :=
  crossedUnitalCoefficientHom (α.restrict H.subtype) (β.restrict H.subtype) f (fun g => hf g)

theorem crossedUnitalCoefficientHom_subgroup (H : Subgroup G)
    (a : CrossedProduct (α.restrict H.subtype)) :
    crossedUnitalCoefficientHom α β f hf (subgroupInclusion α H a) =
      subgroupInclusion β H (restrictCrossedUnitalCoefficientHom α β f hf H a) := by
  ext g
  by_cases h : g ∈ H.subtype.range
  · obtain ⟨k, rfl⟩ := h
    change f (mapDomain H.subtype Subtype.val_injective a (H.subtype k)) =
      mapDomain H.subtype Subtype.val_injective (restrictCrossedUnitalCoefficientHom α β f hf H a)
        (H.subtype k)
    rw [mapDomain_apply (α:=α) H.subtype Subtype.val_injective,
      mapDomain_apply (α:=β) H.subtype Subtype.val_injective]
    rfl
  · change f (mapDomain H.subtype Subtype.val_injective a g) =
      mapDomain H.subtype Subtype.val_injective (restrictCrossedUnitalCoefficientHom α β f hf H a) g
    rw [mapDomain_apply_of_notMem (α:=α) H.subtype Subtype.val_injective _ h,
      mapDomain_apply_of_notMem (α:=β) H.subtype Subtype.val_injective _ h, map_zero]

abbrev isotropyCoefficientObj {R : Type} [CStarAlgebra R] (γ : IsometricAction ℂ G R)
    (s : S) : TransportCategory.Obj γ S := ⟨s⟩

theorem transportCoefficient_isotropyFunctor_commutes (s : S) :
    TransportCategory.isotropyFunctor (isotropyCoefficientObj α s) ⋙
      transportCoefficientFunctor α β f hf =
    ringFunctor (restrictCrossedUnitalCoefficientHom α β f hf (MulAction.stabilizer G s)).toRingHom ⋙
      TransportCategory.isotropyFunctor (isotropyCoefficientObj β s) := by
  fapply CategoryTheory.Functor.ext
  · intro x
    rfl
  · intro X Y a
    change (transportCoefficientFunctor α β f hf).map
        ((TransportCategory.isotropyFunctor (isotropyCoefficientObj α s)).map a) =
      𝟙 _ ≫ ((TransportCategory.isotropyFunctor (isotropyCoefficientObj β s)).map
        ((ringFunctor (restrictCrossedUnitalCoefficientHom α β f hf (MulAction.stabilizer G s)).toRingHom).map a)) ≫
        𝟙 _
    rw [Category.id_comp, Category.comp_id]
    apply Subtype.ext
    exact crossedUnitalCoefficientHom_subgroup α β f hf (MulAction.stabilizer G s) a

theorem transportCoefficient_isotropyLMap_commutes (s : S) (n : ℤ) :
    (transportCoefficientLMap (S:=S) α β f hf n).comp
      (isotropyLMap α (isotropyCoefficientObj α s) n) =
    (isotropyLMap β (isotropyCoefficientObj β s) n).comp
      (projectiveRingLMap
        (restrictCrossedUnitalCoefficientHom α β f hf (MulAction.stabilizer G s)).toRingHom
        (map_star (restrictCrossedUnitalCoefficientHom α β f hf (MulAction.stabilizer G s))) n) := by
  let H := MulAction.stabilizer G s
  let R := CrossedProduct (α.restrict H.subtype)
  let T := CrossedProduct (β.restrict H.subtype)
  let g := restrictCrossedUnitalCoefficientHom α β f hf H
  let F := TransportCategory.isotropyFunctor (isotropyCoefficientObj α s)
  let K := transportCoefficientFunctor (S:=S) α β f hf
  let F' := ringFunctor g.toRingHom
  let K' := TransportCategory.isotropyFunctor (isotropyCoefficientObj β s)
  let d₀ := singleObjAdjointData R
  let d₁ := transportAdjointData (S:=S) α
  let d₂ := singleObjAdjointData T
  let d₃ := transportAdjointData (S:=S) β
  have hF {X Y : SingleObj R} (p : X ⟶ Y) : F.map (d₀.adj X Y p) = d₁.adj _ _ (F.map p) :=
    isotropyFunctor_adjoint α (isotropyCoefficientObj α s) p
  have hK {X Y : TransportCategory.Obj α S} (p : X ⟶ Y) : K.map (d₁.adj X Y p) = d₃.adj _ _ (K.map p) :=
    transportCoefficientFunctor_adjoint α β f hf p
  have hF' {X Y : SingleObj R} (p : X ⟶ Y) : F'.map (d₀.adj X Y p) = d₂.adj _ _ (F'.map p) :=
    map_star g p
  have hK' {X Y : SingleObj T} (p : X ⟶ Y) : K'.map (d₂.adj X Y p) = d₃.adj _ _ (K'.map p) :=
    isotropyFunctor_adjoint β (isotropyCoefficientObj β s) p
  let _ : F.Additive := ⟨by
    intro X Y a b
    exact congrArg End.asHom (map_add (TransportCategory.isotropyEndEquiv (isotropyCoefficientObj α s)) a b)⟩
  let _ : K'.Additive := ⟨by
    intro X Y a b
    exact congrArg End.asHom (map_add (TransportCategory.isotropyEndEquiv (isotropyCoefficientObj β s)) a b)⟩
  have h₀ := projectiveSymmetricLMap_comp d₀ F K d₁ d₃ hF hK n
  have h₁ := projectiveSymmetricLMap_comp d₀ F' K' d₂ d₃ hF' hK' n
  have h := projectiveSymmetricLMap_congr d₀ (transportCoefficient_isotropyFunctor_commutes α β f hf s) d₃
    (compAdjointCompatible d₀ F K d₁ d₃ hF hK) (compAdjointCompatible d₀ F' K' d₂ d₃ hF' hK') n
  exact h₀.symm.trans (h.trans h₁)

variable [MulAction.IsPretransitive G S]

theorem transportCoefficient_isotropyRational_natural (s : S) (n : ℤ)
    (x : rationalProjectiveRingL (CrossedProduct (α.restrict (MulAction.stabilizer G s).subtype)) n) :
    rationalTransportCoefficientLMap (S:=S) α β f hf n
      (isotropyRationalLGroupEquiv α (isotropyCoefficientObj α s) n x) =
    isotropyRationalLGroupEquiv β (isotropyCoefficientObj β s) n
      (rationalProjectiveRingLMap
        (restrictCrossedUnitalCoefficientHom α β f hf (MulAction.stabilizer G s)).toRingHom
        (map_star (restrictCrossedUnitalCoefficientHom α β f hf (MulAction.stabilizer G s))) n x) := by
  let E := isotropyRationalLGroupEquiv α (isotropyCoefficientObj α s) n
  let F := isotropyRationalLGroupEquiv β (isotropyCoefficientObj β s) n
  let p := restrictCrossedUnitalCoefficientHom α β f hf (MulAction.stabilizer G s)
  let u := rationalProjectiveRingLMap p.toRingHom (map_star p) n
  let v := rationalTransportCoefficientLMap (S:=S) α β f hf n
  have h : v.comp E.toLinearMap = F.toLinearMap.comp u := by
    apply TensorProduct.ext'
    intro q y
    exact congrArg (fun z => q ⊗ₜ[ℤ] z)
      (DFunLike.congr_fun (transportCoefficient_isotropyLMap_commutes α β f hf s n) y)
  exact DFunLike.congr_fun h x

end Novikov

namespace Novikov

open ProjectiveLFunctor InducedTransportProjective LTheory

variable {G A B S : Type} [Group G] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [MulAction G S] [MulAction.IsPretransitive G S]
    (α : IsometricAction ℂ G A) (β : IsometricAction ℂ G B) [α.PreservesStar] [β.PreservesStar]
    (f : A →⋆ₙₐ[ℂ] B) (hf : ∀ g a, f (α g a) = β g (f a))

theorem isotropyReducedProjectiveEquiv_val (s : S) (n : ℤ)
    (x : ReducedProjectiveRationalL (CrossedProduct (α.restrict (MulAction.stabilizer G s).subtype)) n) :
    (isotropyReducedProjectiveEquiv α s n x).val =
      isotropyRationalLGroupEquiv (cstarUnitizationAction α) (isotropyUnitizationObj α s) n
        (projectiveIntoUnitalL
          (crossedCStarUnitizationInclusion (α.restrict (MulAction.stabilizer G s).subtype)) n x) := by
  let γ := α.restrict (MulAction.stabilizer G s).subtype
  let p := crossedCStarUnitizationAugmentation γ
  let j := crossedCStarUnitizationInclusion γ
  let i := nonUnitalKernelInclusion p.toNonUnitalStarAlgHom
  let k := (crossedCStarUnitizationKernelEquiv γ).toNonUnitalStarAlgHom
  have h : i.comp k = j := by
    apply NonUnitalStarAlgHom.ext
    intro a
    change (crossedCStarUnitizationKernelHom γ a).val = j a
    rfl
  unfold isotropyReducedProjectiveEquiv
  let E := isotropyRationalLGroupEquiv (cstarUnitizationAction α) (isotropyUnitizationObj α s) n
  let U := reducedProjectiveRationalUnitalEquiv (CrossedProduct (cstarUnitizationAction γ)) n
  change isotropyRationalLGroupEquiv (cstarUnitizationAction α) (isotropyUnitizationObj α s) n
      (U (reducedProjectiveRationalLMap i n (reducedProjectiveRationalLMap k n x))) =
      E (U (reducedProjectiveRationalLMap j n x))
  exact congrArg (fun y => E (U y)) (map_comp_apply_eq k i j h n x)

abbrev isotropyNonUnitalCoefficientMap (s : S) :
    CrossedProduct (α.restrict (MulAction.stabilizer G s).subtype) →⋆ₙₐ[ℂ]
      CrossedProduct (β.restrict (MulAction.stabilizer G s).subtype) :=
  mapStarCoefficients f (NonUnitalStarAlgHom.norm_apply_le f) (fun g => hf g)

theorem isotropyReducedProjectiveEquiv_coefficient (s : S) (n : ℤ)
    (x : ReducedProjectiveRationalL (CrossedProduct (α.restrict (MulAction.stabilizer G s).subtype)) n) :
    reducedTransportCoefficientLMap (S:=S) α β f hf n (isotropyReducedProjectiveEquiv α s n x) =
    isotropyReducedProjectiveEquiv β s n
      (reducedProjectiveRationalLMap (isotropyNonUnitalCoefficientMap α β f hf s) n x) := by
  apply Subtype.ext
  let H := MulAction.stabilizer G s
  let αH := α.restrict H.subtype
  let βH := β.restrict H.subtype
  let j := crossedCStarUnitizationInclusion αH
  let j' := crossedCStarUnitizationInclusion βH
  let g := restrictCrossedUnitalCoefficientHom (cstarUnitizationAction α) (cstarUnitizationAction β)
    (Unitization.starMap f) (unitizationCoefficientMap_equivariant α β f hf) H
  let fH := isotropyNonUnitalCoefficientMap α β f hf s
  have h : g.toNonUnitalStarAlgHom.comp j = j'.comp fH := by
    apply NonUnitalStarAlgHom.ext
    intro a
    apply CrossedProduct.ext
    intro t
    change Unitization.starMap f (Unitization.inr (a t)) = Unitization.inr (f (a t))
    exact Unitization.starMap_inr f (a t)
  change rationalTransportCoefficientLMap (S:=S) (cstarUnitizationAction α) (cstarUnitizationAction β)
      (Unitization.starMap f) (unitizationCoefficientMap_equivariant α β f hf) n
      (isotropyReducedProjectiveEquiv α s n x).val =
    (isotropyReducedProjectiveEquiv β s n (reducedProjectiveRationalLMap fH n x)).val
  rw [isotropyReducedProjectiveEquiv_val, isotropyReducedProjectiveEquiv_val]
  exact (transportCoefficient_isotropyRational_natural (cstarUnitizationAction α) (cstarUnitizationAction β)
    (Unitization.starMap f) (unitizationCoefficientMap_equivariant α β f hf) s n
    (projectiveIntoUnitalL j n x)).trans
    (congrArg (isotropyRationalLGroupEquiv (cstarUnitizationAction β) (isotropyUnitizationObj β s) n)
      (projectiveIntoUnitalL_natural_unital j j' fH g h n x))

end Novikov
