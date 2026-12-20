module

public import Novikov.AssemblyConeNatural
public import Novikov.TransportImaginary
public import Novikov.ReducedOrbitIsotropy

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Bost Bost.CrossedProduct
open Novikov.LTheory Novikov.Banach Novikov.ProjectiveLFunctor
open scoped Classical TensorProduct ComplexOrder CStarAlgebra

namespace Novikov

theorem ringHurewiczEquiv_neg (R : Type) [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R] (k : ℤ)
    (x : rationalProjectiveRingL R (-k)) :
    ringHurewiczEquiv R (-k) x=
      canonicalStableRationalHurewicz (singleObjAdjointData R) (complexRingUniqueHalf R)
        (complexRingProjectiveImaginary R) k x := by
  have h : ∀ (j : ℤ) (e : -j= -k), stableRingRationalHurewiczAt (complexRingUniqueHalf R)
      (complexRingProjectiveImaginary R) (-k) j e x=
      stableRingRationalHurewiczAt (complexRingUniqueHalf R)
        (complexRingProjectiveImaginary R) (-k) k rfl x := by
    intro j e
    obtain rfl : j=k := by omega
    rfl
  exact h (-(-k)) (neg_neg (-k))

section Unital

theorem stableRingChainMap_congr {R T : Type} [Ring R] [StarRing R] [Ring T] [StarRing T]
    {f g : R →+* T} (e : f=g) (hf : ∀ x, f (star x)=star (f x)) (hg : ∀ x, g (star x)=star (g x)) :
    stableRingChainMap f hf=stableRingChainMap g hg := by
  subst e
  rfl

theorem reducedProjectiveRationalLMap_mapEquiv {X K Y : Type}
    [NonUnitalRing X] [StarRing X] [Module ℂ X] [IsScalarTower ℂ X X] [SMulCommClass ℂ X X] [StarModule ℂ X]
    [NonUnitalRing K] [StarRing K] [Module ℂ K] [IsScalarTower ℂ K K] [SMulCommClass ℂ K K] [StarModule ℂ K]
    [NonUnitalRing Y] [StarRing Y] [Module ℂ Y] [IsScalarTower ℂ Y Y] [SMulCommClass ℂ Y Y] [StarModule ℂ Y]
    (E : X ≃⋆ₐ[ℂ] K) (i : K →⋆ₙₐ[ℂ] Y) (j : X →⋆ₙₐ[ℂ] Y) (h : ∀ x, i (E x)=j x) (n : ℤ)
    (y : ReducedProjectiveRationalL X n) :
    reducedProjectiveRationalLMap i n (InducedTransportProjective.mapEquiv E n y)=
      reducedProjectiveRationalLMap j n y :=
  InducedTransportProjective.map_comp_apply_eq E.toNonUnitalStarAlgHom i j (NonUnitalStarAlgHom.ext h) n y

theorem starLift_algebraMap_add_inr {X D : Type} [NonUnitalRing X] [StarRing X] [Module ℂ X]
    [IsScalarTower ℂ X X] [SMulCommClass ℂ X X] [StarModule ℂ X] [Ring D] [StarRing D] [Algebra ℂ D]
    [StarModule ℂ D] (g : X →⋆ₙₐ[ℂ] D) (c : ℂ) (x : X) :
    Unitization.starLift g (algebraMap ℂ (Unitization ℂ X) c+Unitization.inr x)=algebraMap ℂ D c+g x := by
  refine (map_add _ _ _).trans (congrArg₂ (·+·) (AlgHomClass.commutes _ c) ?_)
  change algebraMap ℂ D 0+g x=g x
  rw [map_zero,zero_add]

variable {G S A B : Type} [Group G] [MulAction G S] [CStarAlgebra A] [CStarAlgebra B]
    (α : IsometricAction ℂ G A) (β : IsometricAction ℂ G B) [α.PreservesStar] [β.PreservesStar]

def transportHurewicz (k : ℤ) :
    (ℚ ⊗[ℤ] TransportProjectiveL (S:=S) α (-k)) →ₗ[ℚ] (transportProjectiveChains (S:=S) α).homology (-k) :=
  canonicalStableRationalHurewicz (transportAdjointData α)
    (AdditiveAdjoint.karoubiComplexUniqueHalf (C:=Mat_ (TransportCategory.Obj α S)))
    (transportProjectiveImaginary α) k

theorem transportHurewicz_bijective (k : ℤ) : Function.Bijective (transportHurewicz (S:=S) α k) :=
  ⟨stableHurewicz_injective _ _ _ _,stableHurewicz_surjective _ _ _ _⟩

theorem transportHurewicz_coefficient (f : A →⋆ₐ[ℂ] B) (hf : ∀ g a, f (α g a)=β g (f a)) (k : ℤ)
    (x : ℚ ⊗[ℤ] TransportProjectiveL (S:=S) α (-k)) :
    homologyMap (transportCoefficientSpectrumMap (S:=S) strictProjectiveAdTransport α β f hf) (-k)
      (transportHurewicz α k x)=
    transportHurewicz β k (rationalTransportCoefficientLMap (S:=S) α β f hf (-k) x) :=
  canonicalStableRationalHurewicz_natural (transportCoefficientFunctor (S:=S) α β f hf)
    (transportAdjointData α) (transportAdjointData β) (transportCoefficientFunctor_adjoint α β f hf) _
    (projectiveStableMapOfValidity_spec _ _ _ (transportCoefficientFunctor_adjoint α β f hf)
      (strictProjectiveAdTransport _ _ _ (transportCoefficientFunctor_adjoint α β f hf)))
    _ _ _ _ k x

variable (s : S)

def isotropySpectrumMap :
    stableRingChains (CrossedProduct (α.restrict (MulAction.stabilizer G s).subtype)) ⟶
      transportProjectiveChains (S:=S) α :=
  let F := TransportCategory.isotropyFunctor (⟨s⟩ : TransportCategory.Obj α S)
  letI : F.Additive := ⟨by
    intro X Y f g
    exact congrArg End.asHom
      (map_add (TransportCategory.isotropyEndEquiv (⟨s⟩ : TransportCategory.Obj α S)) f g)⟩
  projectiveStableMap strictProjectiveAdTransport F (singleObjAdjointData _) (transportAdjointData α)
    (fun f => isotropyFunctor_adjoint α ⟨s⟩ f)

theorem isotropySpectrumMap_hurewicz [MulAction.IsPretransitive G S] (k : ℤ)
    (x : rationalProjectiveRingL (CrossedProduct (α.restrict (MulAction.stabilizer G s).subtype)) (-k)) :
    homologyMap (isotropySpectrumMap α s) (-k) (ringHurewiczEquiv _ (-k) x)=
      transportHurewicz α k (isotropyRationalLGroupEquiv α ⟨s⟩ (-k) x) := by
  let F := TransportCategory.isotropyFunctor (⟨s⟩ : TransportCategory.Obj α S)
  let : F.Additive := ⟨by
    intro X Y f g
    exact congrArg End.asHom
      (map_add (TransportCategory.isotropyEndEquiv (⟨s⟩ : TransportCategory.Obj α S)) f g)⟩
  rw [ringHurewiczEquiv_neg]
  exact canonicalStableRationalHurewicz_natural F
    (singleObjAdjointData _) (transportAdjointData α) (fun f => isotropyFunctor_adjoint α ⟨s⟩ f) _
    (projectiveStableMapOfValidity_spec _ _ _ (fun f => isotropyFunctor_adjoint α ⟨s⟩ f)
      (strictProjectiveAdTransport _ _ _ (fun f => isotropyFunctor_adjoint α ⟨s⟩ f)))
    _ _ _ _ k x

def crossedCoefficientRingHom {H : Type} [Group H] (α : IsometricAction ℂ H A) (β : IsometricAction ℂ H B)
    [α.PreservesStar] [β.PreservesStar] (f : A →⋆ₐ[ℂ] B) (hf : ∀ g a, f (α g a)=β g (f a)) :
    CrossedProduct α →+* CrossedProduct β where
  toFun := unitalCrossedCoefficientMap α β f hf
  map_one' := unitalCrossedCoefficientMap_one _ _ _ _
  map_mul' := map_mul _
  map_zero' := map_zero _
  map_add' := map_add _

theorem isotropySpectrumMap_coefficient (f : A →⋆ₐ[ℂ] B) (hf : ∀ g a, f (α g a)=β g (f a))
    (r : CrossedProduct (α.restrict (MulAction.stabilizer G s).subtype) →+*
      CrossedProduct (β.restrict (MulAction.stabilizer G s).subtype))
    (hr : ∀ x, r (star x)=star (r x)) (h : ∀ a k, r a k=f (a k)) :
    isotropySpectrumMap α s ≫ transportCoefficientSpectrumMap (S:=S) strictProjectiveAdTransport α β f hf=
      stableRingChainMap r hr ≫ isotropySpectrumMap β s := by
  let F := TransportCategory.isotropyFunctor (⟨s⟩ : TransportCategory.Obj α S)
  let K := TransportCategory.isotropyFunctor (⟨s⟩ : TransportCategory.Obj β S)
  let T := transportCoefficientFunctor (S:=S) α β f hf
  let : F.Additive := ⟨by
    intro X Y f g
    exact congrArg End.asHom
      (map_add (TransportCategory.isotropyEndEquiv (⟨s⟩ : TransportCategory.Obj α S)) f g)⟩
  let : K.Additive := ⟨by
    intro X Y f g
    exact congrArg End.asHom
      (map_add (TransportCategory.isotropyEndEquiv (⟨s⟩ : TransportCategory.Obj β S)) f g)⟩
  let : T.Additive := transportCoefficientFunctor_additive (S:=S) α β f hf
  have he : F ⋙ T=ringFunctor r ⋙ K := by
    fapply CategoryTheory.Functor.ext
    · intro x
      rfl
    · intro X Y a
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      apply Subtype.ext
      change unitalCrossedCoefficientMap α β f hf
          (subgroupInclusion α (MulAction.stabilizer G s) a)=
        subgroupInclusion β (MulAction.stabilizer G s) (r a)
      apply CrossedProduct.ext
      intro g
      change f (mapDomain (MulAction.stabilizer G s).subtype Subtype.val_injective a g)=
        mapDomain (MulAction.stabilizer G s).subtype Subtype.val_injective (r a) g
      by_cases hg : g ∈ (MulAction.stabilizer G s).subtype.range
      · obtain ⟨k,rfl⟩ := hg
        rw [mapDomain_apply (α:=α) _ Subtype.val_injective,
          mapDomain_apply (α:=β) _ Subtype.val_injective,h]
      · rw [mapDomain_apply_of_notMem (α:=α) _ Subtype.val_injective _ hg,
          mapDomain_apply_of_notMem (α:=β) _ Subtype.val_injective _ hg,map_zero]
  exact (projectiveStableMap_comp strictProjectiveAdTransport F (singleObjAdjointData _) (transportAdjointData α)
      (fun f => isotropyFunctor_adjoint α ⟨s⟩ f) T (transportAdjointData β)
      (transportCoefficientFunctor_adjoint α β f hf)).symm.trans
    ((projectiveStableMap_congr _ he _ _ _ (compAdjointCompatible (singleObjAdjointData _) (ringFunctor r) K
        (singleObjAdjointData _) (transportAdjointData β) (fun x => hr x)
        (fun f => isotropyFunctor_adjoint β ⟨s⟩ f))).trans
      (projectiveStableMap_comp strictProjectiveAdTransport (ringFunctor r) (singleObjAdjointData _)
        (singleObjAdjointData _) (fun x => hr x) K (transportAdjointData β)
        (fun f => isotropyFunctor_adjoint β ⟨s⟩ f)))

end Unital

section Reduced

variable {G S R : Type} [Group G] [MulAction G S] [MulAction.IsPretransitive G S] [NonUnitalCStarAlgebra R]
    (γ : IsometricAction ℂ G R) [γ.PreservesStar] (s : S)

abbrev isotropyUnitizationRingHom :
    Unitization ℂ (CrossedProduct (γ.restrict (MulAction.stabilizer G s).subtype)) →⋆ₐ[ℂ]
      CrossedProduct (cstarUnitizationAction (γ.restrict (MulAction.stabilizer G s).subtype)) :=
  Unitization.starLift (crossedCStarUnitizationInclusion (γ.restrict (MulAction.stabilizer G s).subtype))

def isotropyUnitizedSpectrumMap :
    stableRingChains (Unitization ℂ (CrossedProduct (γ.restrict (MulAction.stabilizer G s).subtype))) ⟶
      transportProjectiveChains (S:=S) (cstarUnitizationAction γ) :=
  stableRingChainMap (isotropyUnitizationRingHom γ s).toRingHom
      (map_star (isotropyUnitizationRingHom γ s)) ≫
    isotropySpectrumMap (cstarUnitizationAction γ) s

abbrev transportAugmentationChainMap :
    transportProjectiveChains (S:=S) (cstarUnitizationAction γ) ⟶
      transportProjectiveChains (S:=S) (AlgebraicTransport.trivialAction (G:=G)) :=
  transportCoefficientSpectrumMap (S:=S) strictProjectiveAdTransport (cstarUnitizationAction γ)
    (AlgebraicTransport.trivialAction (G:=G)) transportUnitizationAugmentation
    (transportUnitizationAugmentation_equivariant γ)

omit [MulAction.IsPretransitive G S] in
theorem isotropyUnitizedSpectrumMap_augmentation :
    ∃ t, isotropyUnitizedSpectrumMap γ s ≫ transportAugmentationChainMap (S:=S) γ=
      stableAugmentation (CrossedProduct (γ.restrict (MulAction.stabilizer G s).subtype)) ≫ t := by
  let β := γ.restrict (MulAction.stabilizer G s).subtype
  let H := MulAction.stabilizer G s
  let T := CrossedProduct ((AlgebraicTransport.trivialAction (G:=G)).restrict H.subtype)
  let u : ℂ →+* T := algebraMap ℂ T
  have hu (z : ℂ) : u (star z)=star (u z) := algebraMap_star_comm z
  let a := crossedCStarUnitizationAugmentation β
  let r : CrossedProduct ((cstarUnitizationAction γ).restrict H.subtype) →+* T := a.toRingHom
  have hr (x) : r (star x)=star (r x) := map_star a x
  refine ⟨stableRingChainMap u hu ≫ isotropySpectrumMap (AlgebraicTransport.trivialAction (G:=G)) s,?_⟩
  have he : r.comp (isotropyUnitizationRingHom γ s).toRingHom=
      u.comp (Unitization.fstHom ℂ (CrossedProduct β)).toRingHom := by
    apply RingHom.ext
    intro z
    change a (algebraMap ℂ _ z.fst+crossedCStarUnitizationInclusion β z.snd)=algebraMap ℂ T z.fst
    have h₀ : a (crossedCStarUnitizationInclusion β z.snd)=0 :=
      (crossedCStarUnitizationInclusion_range β).le ⟨z.snd,rfl⟩
    rw [map_add,h₀,add_zero]
    exact a.toAlgHom.commutes z.fst
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun m => stableRingChainMap (isotropyUnitizationRingHom γ s).toRingHom
      (map_star (isotropyUnitizationRingHom γ s)) ≫ m)
    (isotropySpectrumMap_coefficient (cstarUnitizationAction γ)
      (AlgebraicTransport.trivialAction (G:=G)) s transportUnitizationAugmentation
      (transportUnitizationAugmentation_equivariant γ) r hr (fun _ _ => rfl))).trans ?_
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine congrArg (fun m => m ≫ isotropySpectrumMap (AlgebraicTransport.trivialAction (G:=G)) s) ?_
  exact (stableRingChainMap_comp _ _ _ _).trans
    ((stableRingChainMap_congr he _ _).trans (stableRingChainMap_comp _ _ _ _).symm)

def isotropyReducedSpectrumMap :
    stableReducedRingChains (CrossedProduct (γ.restrict (MulAction.stabilizer G s).subtype)) ⟶
      kernel (transportAugmentationChainMap (S:=S) γ) :=
  kernel.lift _ (kernel.ι (stableAugmentation _) ≫ isotropyUnitizedSpectrumMap γ s) (by
    obtain ⟨t,ht⟩ := isotropyUnitizedSpectrumMap_augmentation γ s
    rw [Category.assoc,ht,← Category.assoc,kernel.condition,zero_comp])

omit [MulAction.IsPretransitive G S] in
theorem isotropyReducedSpectrumMap_ι :
    isotropyReducedSpectrumMap γ s ≫ kernel.ι (transportAugmentationChainMap (S:=S) γ)=
      kernel.ι (stableAugmentation _) ≫ isotropyUnitizedSpectrumMap γ s :=
  kernel.lift_ι _ _ _

theorem isotropyReducedProjectiveEquiv_val_ring (n : ℤ)
    (y : ReducedProjectiveRationalL (CrossedProduct (γ.restrict (MulAction.stabilizer G s).subtype)) n) :
    (isotropyReducedProjectiveEquiv γ s n y).val=
      isotropyRationalLGroupEquiv (cstarUnitizationAction γ) ⟨s⟩ n
        (rationalProjectiveRingLMap (isotropyUnitizationRingHom γ s).toRingHom
          (map_star (isotropyUnitizationRingHom γ s)) n y.val) := by
  let β := γ.restrict (MulAction.stabilizer G s).subtype
  let D := CrossedProduct (cstarUnitizationAction (γ.restrict (MulAction.stabilizer G s).subtype))
  let ι := crossedCStarUnitizationInclusion β
  let ρ := isotropyUnitizationRingHom γ s
  have hu : reducedProjectiveRationalUnitalEquiv D n (reducedProjectiveRationalLMap ι n y)=
      rationalProjectiveRingLMap ρ.toRingHom (map_star ρ) n y.val := by
    let w := reducedProjectiveRationalLMap ι n y
    let a := reducedProjectiveRationalUnitalEquiv D n w
    let p := Unitization.starLift (NonUnitalStarAlgHom.id ℂ D)
    have hw : w.val=rationalRingLMap (unitizationInclusion (A:=D)) n a := by
      rw [← reducedProjectiveRationalUnitalEquiv_symm_val]
      exact congrArg Subtype.val ((reducedProjectiveRationalUnitalEquiv D n).symm_apply_apply w).symm
    have h₁ : rationalProjectiveRingLMap p.toRingHom (map_star p) n w.val=a := by
      have hc : (ringHomAsStar p.toRingHom (map_star p)).toNonUnitalRingHom.comp
          (unitizationInclusion (A:=D)).toNonUnitalRingHom=NonUnitalRingHom.id D := by
        apply NonUnitalRingHom.ext
        intro d
        change algebraMap ℂ D 0+d=d
        rw [map_zero,zero_add]
      have hc' : (ringHomAsStar p.toRingHom (map_star p)).comp (unitizationInclusion (A:=D))=
          NonUnitalStarRingHom.id D :=
        NonUnitalStarRingHom.ext fun d => DFunLike.congr_fun hc d
      rw [hw,← rationalRingLMap_of_unital]
      refine (DFunLike.congr_fun (rationalRingLMap_comp (unitizationInclusion (A:=D))
        (ringHomAsStar p.toRingHom (map_star p)) n) a).symm.trans ?_
      rw [hc',rationalRingLMap_id]
      rfl
    have hp : p.toRingHom.comp (Unitization.starMap ι).toRingHom=ρ.toRingHom := by
      apply RingHom.ext
      intro z
      change p (Unitization.starMap ι z)=ρ z
      change p (algebraMap ℂ (Unitization ℂ D) z.fst+Unitization.inr (R:=ℂ) (A:=D) (ι z.snd))=
        algebraMap ℂ D z.fst+(show D from ι z.snd)
      refine (map_add p _ _).trans (congrArg₂ (·+·) (p.toAlgHom.commutes z.fst) ?_)
      change algebraMap ℂ D 0+(show D from ι z.snd)=(show D from ι z.snd)
      rw [map_zero,zero_add]
    change a=_
    rw [← h₁]
    change rationalProjectiveRingLMap p.toRingHom (map_star p) n
      (rationalProjectiveRingLMap (Unitization.starMap ι).toRingHom
        (map_star (Unitization.starMap ι)) n y.val)=_
    refine (DFunLike.congr_fun (rationalProjectiveRingLMap_comp (Unitization.starMap ι).toRingHom
      p.toRingHom (map_star (Unitization.starMap ι)) (map_star p) n) y.val).symm.trans ?_
    exact DFunLike.congr_fun (rationalProjectiveRingLMap_congr hp
      (fun x => (congrArg p (map_star (Unitization.starMap ι) x)).trans (map_star p _))
      (map_star ρ) n) y.val
  rw [← hu]
  let E := crossedCStarUnitizationKernelEquiv β
  let f := crossedCStarUnitizationAugmentation β
  refine Eq.trans (b:=isotropyRationalLGroupEquiv (cstarUnitizationAction γ) ⟨s⟩ n
    (reducedProjectiveRationalUnitalEquiv D n (reducedProjectiveRationalLMap
      (NonUnitalStarSubalgebraClass.subtype (LTheory.kernelAlgebra f)) n
      (InducedTransportProjective.mapEquiv E n y)))) rfl ?_
  exact congrArg (fun z => isotropyRationalLGroupEquiv (cstarUnitizationAction γ) ⟨s⟩ n
      (reducedProjectiveRationalUnitalEquiv D n z))
    (reducedProjectiveRationalLMap_mapEquiv E (NonUnitalStarSubalgebraClass.subtype (LTheory.kernelAlgebra f))
      ι (fun _ => rfl) n y)

theorem isotropyReducedSpectrumMap_hurewicz (k : ℤ)
    (y : ReducedProjectiveRationalL (CrossedProduct (γ.restrict (MulAction.stabilizer G s).subtype)) (-k)) :
    homologyMap (kernel.ι (transportAugmentationChainMap (S:=S) γ)) (-k)
        (homologyMap (isotropyReducedSpectrumMap γ s) (-k) (coneHurewicz _ (-k) y))=
      transportHurewicz (cstarUnitizationAction γ) k (isotropyReducedProjectiveEquiv γ s (-k) y).val := by
  let β := γ.restrict (MulAction.stabilizer G s).subtype
  have hval := isotropyReducedProjectiveEquiv_val_ring γ s (-k) y
  have h₁ : homologyMap (kernel.ι (stableAugmentation (CrossedProduct β))) (-k) (coneHurewicz _ (-k) y)=
      ringHurewiczEquiv (Unitization ℂ (CrossedProduct β)) (-k) y.val :=
    stableReducedProjectiveLHurewicz_inclusion _ _ _ _ _ y
  have h₂ := congrArg (fun m => homologyMap m (-k)) (isotropyReducedSpectrumMap_ι (S:=S) γ s)
  simp only [homologyMap_comp] at h₂
  have h₃ := ConcreteCategory.congr_hom h₂ (coneHurewicz _ (-k) y)
  rw [ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,h₁] at h₃
  rw [h₃,hval]
  refine (ConcreteCategory.congr_hom (homologyMap_comp
    (stableRingChainMap (isotropyUnitizationRingHom γ s).toRingHom
      (map_star (isotropyUnitizationRingHom γ s)))
    (isotropySpectrumMap (cstarUnitizationAction γ) s) (-k)) _).trans ?_
  refine (ConcreteCategory.comp_apply _ _ _).trans ?_
  exact (congrArg (homologyMap (isotropySpectrumMap (cstarUnitizationAction γ) s) (-k))
    (ringHurewiczEquiv_natural _ (map_star (isotropyUnitizationRingHom γ s)) (-k) y.val)).trans
    (isotropySpectrumMap_hurewicz (cstarUnitizationAction γ) s k _)

omit [MulAction.IsPretransitive G S] in
theorem transportAugmentationChainMap_split :
    transportCoefficientSpectrumMap (S:=S) strictProjectiveAdTransport (AlgebraicTransport.trivialAction (G:=G))
        (cstarUnitizationAction γ) transportUnitizationScalar (transportUnitizationScalar_equivariant γ) ≫
      transportAugmentationChainMap (S:=S) γ=𝟙 _ := by
  let b := cstarUnitizationAction γ
  let a := AlgebraicTransport.trivialAction (G:=G)
  have h : (transportUnitizationAugmentation (A:=R)).comp (transportUnitizationScalar (A:=R))=
      StarAlgHom.id ℂ ℂ := by
    apply StarAlgHom.ext
    intro z
    rfl
  unfold transportAugmentationChainMap
  rw [transportCoefficientSpectrumMap_comp]
  exact (transportCoefficientSpectrumMap_congr (S:=S) _ a a _ _ h).trans
    (transportCoefficientSpectrumMap_id (S:=S) _ a)

theorem isotropyReducedSpectrumMap_bijective (n : ℤ) :
    Function.Bijective (homologyMap (isotropyReducedSpectrumMap (S:=S) γ s) n) := by
  obtain ⟨k,rfl⟩ : ∃ k : ℤ, n= -k := ⟨-n,by omega⟩
  let j := kernel.ι (transportAugmentationChainMap (S:=S) γ)
  have hj : Function.Injective (homologyMap j (-k)) := by
    intro a b h
    apply (splitKernelHomologyEquiv (transportAugmentationChainMap (S:=S) γ) _
      (transportAugmentationChainMap_split γ) (-k)).injective
    apply Subtype.ext
    rw [splitKernelHomologyEquiv_apply,splitKernelHomologyEquiv_apply]
    exact h
  have hn := isotropyReducedSpectrumMap_hurewicz (S:=S) γ s k
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y,rfl⟩ := (coneHurewicz _ (-k)).surjective x
    have h := hn y
    rw [hx,map_zero] at h
    have h₀ : (isotropyReducedProjectiveEquiv γ s (-k) y).val=0 :=
      (transportHurewicz_bijective _ k).injective (h.symm.trans (map_zero _).symm)
    have h₁ : isotropyReducedProjectiveEquiv γ s (-k) y=0 := Subtype.ext h₀
    rw [(isotropyReducedProjectiveEquiv γ s (-k)).map_eq_zero_iff.mp h₁,map_zero]
  · intro z
    obtain ⟨w,hw⟩ := (transportHurewicz_bijective (S:=S) (cstarUnitizationAction γ) k).surjective
      (homologyMap j (-k) z)
    have hz : homologyMap (transportAugmentationChainMap (S:=S) γ) (-k) (homologyMap j (-k) z)=0 := by
      rw [← ConcreteCategory.comp_apply,← homologyMap_comp,kernel.condition,homologyMap_zero]
      rfl
    have hw₀ : transportAugmentationLMap (S:=S) γ (-k) w=0 := by
      apply (transportHurewicz_bijective (S:=S) (AlgebraicTransport.trivialAction (G:=G)) k).injective
      rw [map_zero]
      rw [← hw,transportHurewicz_coefficient] at hz
      exact hz
    obtain ⟨y,hy⟩ := (isotropyReducedProjectiveEquiv γ s (-k)).surjective ⟨w,hw₀⟩
    refine ⟨coneHurewicz _ (-k) y,hj ?_⟩
    rw [hn,hy]
    exact hw

omit [MulAction.IsPretransitive G S] in
theorem isotropyReducedSpectrumMap_natural {R' : Type} [NonUnitalCStarAlgebra R']
    (γ' : IsometricAction ℂ G R') [γ'.PreservesStar] (f : R →⋆ₙₐ[ℂ] R') (hf : ∀ g x, f (γ g x)=γ' g (f x))
    (φ : CrossedProduct (γ.restrict (MulAction.stabilizer G s).subtype) →⋆ₙₐ[ℂ]
      CrossedProduct (γ'.restrict (MulAction.stabilizer G s).subtype))
    (hφ : ∀ a k, φ a k=f (a k))
    (m : kernel (transportAugmentationChainMap (S:=S) γ) ⟶ kernel (transportAugmentationChainMap (S:=S) γ'))
    (hm : m ≫ kernel.ι _=kernel.ι _ ≫ transportCoefficientSpectrumMap (S:=S) strictProjectiveAdTransport
      (cstarUnitizationAction γ) (cstarUnitizationAction γ') (Unitization.starMap f)
      (unitizationCoefficientMap_equivariant γ γ' f hf)) :
    stableReducedRingMap φ ≫ isotropyReducedSpectrumMap γ' s=isotropyReducedSpectrumMap γ s ≫ m := by
  let H := MulAction.stabilizer G s
  let r := crossedCoefficientRingHom ((cstarUnitizationAction γ).restrict H.subtype)
    ((cstarUnitizationAction γ').restrict H.subtype) (Unitization.starMap f)
    (fun g => unitizationCoefficientMap_equivariant γ γ' f hf g.val)
  have hr (x) : r (star x)=star (r x) := map_star (unitalCrossedCoefficientMap
    ((cstarUnitizationAction γ).restrict H.subtype) ((cstarUnitizationAction γ').restrict H.subtype)
    (Unitization.starMap f) (fun g => unitizationCoefficientMap_equivariant γ γ' f hf g.val)) x
  have he : r.comp (isotropyUnitizationRingHom γ s).toRingHom=
      (isotropyUnitizationRingHom γ' s).toRingHom.comp (Unitization.starMap φ).toRingHom := by
    apply RingHom.ext
    intro z
    let a : CrossedProduct (cstarUnitizationAction (γ.restrict H.subtype)) :=
      crossedCStarUnitizationInclusion (γ.restrict H.subtype) z.snd
    let b : CrossedProduct (cstarUnitizationAction (γ'.restrict H.subtype)) :=
      crossedCStarUnitizationInclusion (γ'.restrict H.subtype) (φ z.snd)
    have h₁ : r a=b := by
      apply CrossedProduct.ext
      intro k
      change Unitization.starMap f (Unitization.inr (z.snd k))=Unitization.inr (φ z.snd k)
      rw [hφ,Unitization.starMap_inr]
    have h₂ : r (algebraMap ℂ _ z.fst)=algebraMap ℂ _ z.fst := by
      rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
      change unitalCrossedCoefficientMap ((cstarUnitizationAction γ).restrict H.subtype)
        ((cstarUnitizationAction γ').restrict H.subtype) (Unitization.starMap f)
        (fun g => unitizationCoefficientMap_equivariant γ γ' f hf g.val) (z.fst • 1)=z.fst • 1
      exact (map_smul _ _ _).trans (congrArg (z.fst • ·) (unitalCrossedCoefficientMap_one _ _ _ _))
    have hz : z=algebraMap ℂ _ z.fst+Unitization.inr (R:=ℂ) z.snd :=
      (Unitization.inl_fst_add_inr_snd_eq z).symm
    have hρ : isotropyUnitizationRingHom γ s z=algebraMap ℂ _ z.fst+a := by
      conv_lhs => rw [hz]
      exact starLift_algebraMap_add_inr _ _ _
    have hφz : Unitization.starMap φ z=algebraMap ℂ _ z.fst+Unitization.inr (R:=ℂ) (φ z.snd) := by
      conv_lhs => rw [hz]
      rw [map_add,AlgHomClass.commutes,Unitization.starMap_inr]
    have hρ' : isotropyUnitizationRingHom γ' s (Unitization.starMap φ z)=algebraMap ℂ _ z.fst+b := by
      rw [hφz]
      exact starLift_algebraMap_add_inr _ _ _
    change r (isotropyUnitizationRingHom γ s z)=isotropyUnitizationRingHom γ' s (Unitization.starMap φ z)
    refine (congrArg r hρ).trans (Eq.trans ?_ hρ'.symm)
    exact (map_add r _ _).trans (congrArg₂ (·+·) h₂ h₁)
  have hu : isotropyUnitizedSpectrumMap γ s ≫ transportCoefficientSpectrumMap (S:=S)
      strictProjectiveAdTransport (cstarUnitizationAction γ) (cstarUnitizationAction γ') (Unitization.starMap f)
      (unitizationCoefficientMap_equivariant γ γ' f hf)=
      stableUnitizationMap φ ≫ isotropyUnitizedSpectrumMap γ' s := by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (fun m => stableRingChainMap (isotropyUnitizationRingHom γ s).toRingHom
        (map_star (isotropyUnitizationRingHom γ s)) ≫ m)
      (isotropySpectrumMap_coefficient (cstarUnitizationAction γ) (cstarUnitizationAction γ') s
        (Unitization.starMap f) (unitizationCoefficientMap_equivariant γ γ' f hf) r hr
        (fun _ _ => rfl))).trans ?_
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (fun m => m ≫ isotropySpectrumMap (cstarUnitizationAction γ') s) ?_
    exact (stableRingChainMap_comp _ _ _ _).trans
      ((stableRingChainMap_congr he _ _).trans (stableRingChainMap_comp _ _ _ _).symm)
  apply (cancel_mono (kernel.ι (transportAugmentationChainMap (S:=S) γ'))).mp
  rw [Category.assoc,Category.assoc,isotropyReducedSpectrumMap_ι,hm,← Category.assoc
    (isotropyReducedSpectrumMap γ s),isotropyReducedSpectrumMap_ι,Category.assoc,hu,← Category.assoc,
    ← Category.assoc]
  exact congrArg (fun m => m ≫ isotropyUnitizedSpectrumMap γ' s)
    (reducedStableChainMap_ι _ _ (stableUnitizationMap φ) (stableUnitizationMap_augmentation φ))

end Reduced

end Novikov
