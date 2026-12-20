module

public import Novikov.BanachStableFibre
public import Novikov.OrbitProjectiveSpectrum
public import NovikovDefinitions.NonUnitalKernel
public import Novikov.ReducedProjectiveLFunctoriality

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace Novikov.Banach

section Rings

variable {R S T : Type} [Ring R] [StarRing R] [Ring S] [StarRing S] [Ring T] [StarRing T]

abbrev stableRingChains (R : Type) [Ring R] [StarRing R] :=
  canonicalProjectiveStableChains (singleObjAdjointData R)

def stableRingChainMap (f : R →+* S) (h : ∀ x, f (star x)=star (f x)) :
    stableRingChains R ⟶ stableRingChains S :=
  projectiveStableMap strictProjectiveAdTransport (ringFunctor f)
    (singleObjAdjointData R) (singleObjAdjointData S) (fun x => h x)

theorem stableRingChainMap_comp (f : R →+* S) (g : S →+* T)
    (hf : ∀ x, f (star x)=star (f x)) (hg : ∀ x, g (star x)=star (g x)) :
    stableRingChainMap f hf ≫ stableRingChainMap g hg =
      stableRingChainMap (g.comp f) (fun x => by
        change g (f (star x))=star (g (f x))
        rw [hf,hg]) := by
  let dR := singleObjAdjointData R
  let dS := singleObjAdjointData S
  let dT := singleObjAdjointData T
  let F := ringFunctor f
  let G := ringFunctor g
  have h : F ⋙ G=ringFunctor (g.comp f) :=
    (SingleObj.mapHom_comp f.toMonoidHom g.toMonoidHom).symm
  exact (projectiveStableMap_comp strictProjectiveAdTransport F dR dS (fun x => hf x)
    G dT (fun x => hg x)).symm.trans
      (projectiveStableMap_congr strictProjectiveAdTransport h dR dT
        (compAdjointCompatible dR F G dS dT (fun x => hf x) (fun x => hg x))
        (fun x => by change g (f (star x))=star (g (f x)); rw [hf,hg]))

theorem stableRingChainMap_congr (f g : R →+* S)
    (hf : ∀ x, f (star x)=star (f x)) (hg : ∀ x, g (star x)=star (g x)) (h : f=g) :
    stableRingChainMap f hf=stableRingChainMap g hg := by
  subst g
  rfl

theorem stableRingChainMap_id :
    stableRingChainMap (RingHom.id R) (fun _ => rfl)=𝟙 (stableRingChains R) := by
  let d := singleObjAdjointData R
  exact projectiveStableMapOfValidity_id d
    (strictProjectiveAdTransport (𝟭 (SingleObj R)) d d (idAdjointCompatible d))

end Rings

section NonUnital

open LTheory

variable {A B C : Type}
  [NonUnitalRing A] [StarRing A] [Module ℂ A] [StarModule ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [NonUnitalRing B] [StarRing B] [Module ℂ B] [StarModule ℂ B]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [NonUnitalRing C] [StarRing C] [Module ℂ C] [StarModule ℂ C]
  [IsScalarTower ℂ C C] [SMulCommClass ℂ C C]

def stableAugmentation (A : Type) [NonUnitalRing A] [StarRing A] [Module ℂ A] [StarModule ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] :
    stableRingChains (Unitization ℂ A) ⟶ stableRingChains ℂ :=
  stableRingChainMap (Unitization.fstHom ℂ A).toRingHom (fun x => Unitization.fst_star x)

abbrev stableReducedRingChains (A : Type) [NonUnitalRing A] [StarRing A] [Module ℂ A] [StarModule ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] :=
  reducedStableChains (stableAugmentation A)

def stableUnitizationMap (f : A →⋆ₙₐ[ℂ] B) :
    stableRingChains (Unitization ℂ A) ⟶ stableRingChains (Unitization ℂ B) :=
  stableRingChainMap (Unitization.starMap f).toRingHom (map_star (Unitization.starMap f))

theorem stableUnitizationMap_augmentation (f : A →⋆ₙₐ[ℂ] B) :
    stableUnitizationMap f ≫ stableAugmentation B=stableAugmentation A := by
  let F := (Unitization.starMap f).toRingHom
  let G := (Unitization.fstHom ℂ B).toRingHom
  let H := (Unitization.fstHom ℂ A).toRingHom
  have h : G.comp F=H := by
    apply RingHom.ext
    intro x
    change (Unitization.starMap f x).fst=x.fst
    simp [Unitization.algebraMap_eq_inl]
  exact (stableRingChainMap_comp F G (map_star (Unitization.starMap f)) Unitization.fst_star).trans
    (stableRingChainMap_congr (G.comp F) H _ Unitization.fst_star h)

theorem stableUnitizationMap_comp (f : A →⋆ₙₐ[ℂ] B) (g : B →⋆ₙₐ[ℂ] C) :
    stableUnitizationMap f ≫ stableUnitizationMap g=stableUnitizationMap (g.comp f) := by
  unfold stableUnitizationMap
  rw [stableRingChainMap_comp]
  apply stableRingChainMap_congr
  apply RingHom.ext
  intro x
  exact (DFunLike.congr_fun (Unitization.starMap_comp (φ:=f) (ψ:=g)) x).symm

theorem stableUnitizationMap_id : stableUnitizationMap (NonUnitalStarAlgHom.id ℂ A)=
    𝟙 (stableRingChains (Unitization ℂ A)) := by
  unfold stableUnitizationMap
  rw [← stableRingChainMap_id]
  apply stableRingChainMap_congr
  apply RingHom.ext
  intro x
  exact DFunLike.congr_fun (Unitization.starMap_id (R:=ℂ) (B:=A)) x

def stableReducedRingMap (f : A →⋆ₙₐ[ℂ] B) :
    stableReducedRingChains A ⟶ stableReducedRingChains B :=
  reducedStableChainMap (stableAugmentation A) (stableAugmentation B)
    (stableUnitizationMap f) (stableUnitizationMap_augmentation f)

theorem stableReducedRingMap_id : stableReducedRingMap (NonUnitalStarAlgHom.id ℂ A)=
    𝟙 (stableReducedRingChains A) := by
  apply (cancel_mono (kernel.ι (stableAugmentation A))).mp
  unfold stableReducedRingMap
  rw [reducedStableChainMap_ι,Category.id_comp,stableUnitizationMap_id,Category.comp_id]

theorem stableReducedRingMap_comp (f : A →⋆ₙₐ[ℂ] B) (g : B →⋆ₙₐ[ℂ] C) :
    stableReducedRingMap f ≫ stableReducedRingMap g=stableReducedRingMap (g.comp f) := by
  apply (cancel_mono (kernel.ι (stableAugmentation C))).mp
  unfold stableReducedRingMap
  rw [Category.assoc,reducedStableChainMap_ι,← Category.assoc,reducedStableChainMap_ι,
    Category.assoc,stableUnitizationMap_comp,reducedStableChainMap_ι]

def stableScalarSection (B : Type) [NonUnitalRing B] [StarRing B] [Module ℂ B] [StarModule ℂ B]
    [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] :
    stableRingChains ℂ ⟶ stableRingChains (Unitization ℂ B) :=
  stableRingChainMap (Unitization.inlRingHom ℂ B) Unitization.inl_star

theorem stableScalarSection_augmentation :
    stableScalarSection B ≫ stableAugmentation B=𝟙 (stableRingChains ℂ) := by
  let F := Unitization.inlRingHom ℂ B
  let G := (Unitization.fstHom ℂ B).toRingHom
  have h : G.comp F=RingHom.id ℂ := RingHom.ext (fun _ => rfl)
  exact (stableRingChainMap_comp F G Unitization.inl_star Unitization.fst_star).trans
    ((stableRingChainMap_congr (G.comp F) (RingHom.id ℂ) _ (fun _ => rfl) h).trans stableRingChainMap_id)

def stableReducedHomologyEquiv (n : ℤ) :
    (stableReducedRingChains B).homology n ≃ₗ[ℚ]
      LinearMap.ker (HomologicalComplex.homologyMap (stableAugmentation B) n).hom :=
  splitKernelHomologyEquiv (stableAugmentation B) (stableScalarSection B)
    (stableScalarSection_augmentation (B:=B)) n

theorem stableUnitizationMap_zero :
    stableUnitizationMap (0 : A →⋆ₙₐ[ℂ] B)=stableAugmentation A ≫ stableScalarSection B := by
  let F := (Unitization.fstHom ℂ A).toRingHom
  let G := Unitization.inlRingHom ℂ B
  let Z := Unitization.starMap (0 : A →⋆ₙₐ[ℂ] B)
  have h : Z.toRingHom=G.comp F := by
    apply RingHom.ext
    intro x
    change Unitization.starMap (0 : A →⋆ₙₐ[ℂ] B) x=Unitization.inl x.fst
    apply Unitization.ext <;> simp [Unitization.algebraMap_eq_inl]
  exact (stableRingChainMap_congr Z.toRingHom (G.comp F) (map_star Z) _ h).trans
    (stableRingChainMap_comp F G Unitization.fst_star Unitization.inl_star).symm

theorem stableReducedRingMap_comp_zero (f : A →⋆ₙₐ[ℂ] B) (g : B →⋆ₙₐ[ℂ] C) (h : g.comp f=0) :
    stableReducedRingMap f ≫ stableReducedRingMap g=0 :=
  reducedStableChainMap_comp_zero (stableAugmentation A) (stableAugmentation B) (stableAugmentation C)
    (stableUnitizationMap f) (stableUnitizationMap g)
    (stableUnitizationMap_augmentation f) (stableUnitizationMap_augmentation g) (stableScalarSection C)
    (by rw [stableUnitizationMap_comp,h,stableUnitizationMap_zero])

theorem stableReducedKernel_comp_zero (f : A →⋆ₙₐ[ℂ] B) :
    stableReducedRingMap (nonUnitalKernelInclusion f) ≫ stableReducedRingMap f=0 := by
  apply stableReducedRingMap_comp_zero
  apply NonUnitalStarAlgHom.ext
  intro x
  exact x.property

def stableBanachExtensionCofiberMap (f : A →⋆ₙₐ[ℂ] B) :
    HomologicalComplex.homotopyCofiber (stableReducedRingMap (nonUnitalKernelInclusion f)) ⟶
      stableReducedRingChains B :=
  extensionChainCofiberMap (stableReducedRingMap (nonUnitalKernelInclusion f)) (stableReducedRingMap f)
    (stableReducedKernel_comp_zero f)

section Square

variable {D : Type} [NonUnitalRing D] [StarRing D] [Module ℂ D] [StarModule ℂ D]
  [IsScalarTower ℂ D D] [SMulCommClass ℂ D D]
  (f : A →⋆ₙₐ[ℂ] B) (g : C →⋆ₙₐ[ℂ] D)
  (u : nonUnitalKernel f →⋆ₙₐ[ℂ] nonUnitalKernel g) (v : A →⋆ₙₐ[ℂ] C) (w : B →⋆ₙₐ[ℂ] D)
  (h₁ : (nonUnitalKernelInclusion g).comp u=v.comp (nonUnitalKernelInclusion f))
  (h₂ : w.comp f=g.comp v)

def stableBanachExtensionCofiberSquareMap :
    HomologicalComplex.homotopyCofiber (stableReducedRingMap (nonUnitalKernelInclusion f)) ⟶
      HomologicalComplex.homotopyCofiber (stableReducedRingMap (nonUnitalKernelInclusion g)) :=
  extensionChainCofiberSquareMap
    (stableReducedRingMap (nonUnitalKernelInclusion f)) (stableReducedRingMap (nonUnitalKernelInclusion g))
    (stableReducedRingMap u) (stableReducedRingMap v)
    (by rw [stableReducedRingMap_comp,stableReducedRingMap_comp,h₁])

include h₂ in
theorem stableBanachExtensionCofiberMap_natural :
    stableBanachExtensionCofiberMap f ≫ stableReducedRingMap w =
      stableBanachExtensionCofiberSquareMap f g u v h₁ ≫ stableBanachExtensionCofiberMap g := by
  unfold stableBanachExtensionCofiberMap stableBanachExtensionCofiberSquareMap
  exact extensionChainCofiberMap_natural _ _ _ _ _ _ _ _ _ _
    (by rw [stableReducedRingMap_comp,stableReducedRingMap_comp,h₂])

end Square

end NonUnital

section Homology

variable (B : Type) [NonUnitalRing B] [StarRing B] [Module ℂ B] [StarModule ℂ B]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  (n : ℤ)
  (e : rationalProjectiveRingL (Unitization ℂ B) n ≃+ (stableRingChains (Unitization ℂ B)).homology n)
  (e₀ : rationalProjectiveRingL ℂ n ≃+ (stableRingChains ℂ).homology n)
  (he : ∀ x, HomologicalComplex.homologyMap (stableAugmentation B) n (e x)=
    e₀ (projectiveAugmentationMap B n x))

def stableAugmentationKernelComparison :
    ReducedProjectiveRationalL B n ≃+
      LinearMap.ker (HomologicalComplex.homologyMap (stableAugmentation B) n).hom where
  toFun x := ⟨e x.val,by
    change HomologicalComplex.homologyMap (stableAugmentation B) n (e x.val)=0
    have hx : projectiveAugmentationMap B n x.val=0 := x.property
    rw [he,hx,map_zero]⟩
  invFun x := ⟨e.symm x.val,by
    change projectiveAugmentationMap B n (e.symm x.val)=0
    apply e₀.injective
    rw [← he,e.apply_symm_apply,map_zero]
    exact x.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)
  map_add' x y := Subtype.ext (map_add e x.val y.val)

def stableReducedProjectiveLHurewicz :
    ReducedProjectiveRationalL B n ≃+ (stableReducedRingChains B).homology n :=
  (stableAugmentationKernelComparison B n e e₀ he).trans (stableReducedHomologyEquiv (B:=B) n).symm.toAddEquiv

theorem stableReducedProjectiveLHurewicz_inclusion (x : ReducedProjectiveRationalL B n) :
    HomologicalComplex.homologyMap (kernel.ι (stableAugmentation B)) n
      (stableReducedProjectiveLHurewicz B n e e₀ he x)=e x.val := by
  let a := stableAugmentationKernelComparison B n e e₀ he x
  let F := stableReducedHomologyEquiv (B:=B) n
  have ha := congrArg Subtype.val (F.apply_symm_apply a)
  change HomologicalComplex.homologyMap (kernel.ι (stableAugmentation B)) n (F.symm a)=e x.val
  rw [← splitKernelHomologyEquiv_apply (stableAugmentation B) (stableScalarSection B)
    (stableScalarSection_augmentation (B:=B)) n (F.symm a)]
  exact ha

variable {A : Type} [NonUnitalRing A] [StarRing A] [Module ℂ A] [StarModule ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  (eA : rationalProjectiveRingL (Unitization ℂ A) n ≃+ (stableRingChains (Unitization ℂ A)).homology n)
  (heA : ∀ x, HomologicalComplex.homologyMap (stableAugmentation A) n (eA x)=
    e₀ (projectiveAugmentationMap A n x))
  (f : A→⋆ₙₐ[ℂ] B)
  (hF : ∀ x, HomologicalComplex.homologyMap (stableUnitizationMap f) n (eA x)=
    e (rationalProjectiveRingLMap (Unitization.starMap f).toRingHom (map_star (Unitization.starMap f)) n x))

include hF in
theorem stableReducedProjectiveLHurewicz_natural (x : ReducedProjectiveRationalL A n) :
    HomologicalComplex.homologyMap (stableReducedRingMap f) n
        (stableReducedProjectiveLHurewicz A n eA e₀ heA x) =
      stableReducedProjectiveLHurewicz B n e e₀ he (reducedProjectiveRationalLMap f n x) := by
  let b := stableAugmentation B
  let a := stableAugmentation A
  let t := stableReducedRingMap f
  let u := stableUnitizationMap f
  let F := stableReducedHomologyEquiv (B:=B) n
  have hInj : Function.Injective (HomologicalComplex.homologyMap (kernel.ι b) n) := by
    intro y z hyz
    apply F.injective
    apply Subtype.ext
    exact hyz
  apply hInj
  have hsq : t ≫ kernel.ι b=kernel.ι a ≫ u :=
    reducedStableChainMap_ι a b u (stableUnitizationMap_augmentation f)
  have hp : HomologicalComplex.homologyMap t n ≫ HomologicalComplex.homologyMap (kernel.ι b) n =
      HomologicalComplex.homologyMap (kernel.ι a) n ≫ HomologicalComplex.homologyMap u n := by
    rw [← HomologicalComplex.homologyMap_comp,← HomologicalComplex.homologyMap_comp,hsq]
  calc
    _ = HomologicalComplex.homologyMap u n
        (HomologicalComplex.homologyMap (kernel.ι a) n (stableReducedProjectiveLHurewicz A n eA e₀ heA x)) :=
      ConcreteCategory.congr_hom hp _
    _ = HomologicalComplex.homologyMap u n (eA x.val) :=
      congrArg (HomologicalComplex.homologyMap u n) (stableReducedProjectiveLHurewicz_inclusion A n eA e₀ heA x)
    _ = e (reducedProjectiveRationalLMap f n x).val := hF x.val
    _ = _ := (stableReducedProjectiveLHurewicz_inclusion B n e e₀ he _).symm

end Homology

section ProjectiveL

open LTheory

instance rationalProjectiveRingLModuleRat (R : Type*) [Ring R] [StarRing R] (n : ℤ) :
    Module ℚ (rationalProjectiveRingL R n) :=
  inferInstanceAs (Module ℚ (ℚ ⊗[ℤ] RingProjectiveL R n))

variable {A B : Type}
  [NonUnitalRing A] [StarRing A] [Module ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [StarModule ℂ A]
  [NonUnitalRing B] [StarRing B] [Module ℂ B] [IsScalarTower ℂ B B]
  [SMulCommClass ℂ B B] [StarModule ℂ B]

instance reducedProjectiveRationalLModuleRat (n : ℤ) : Module ℚ (ReducedProjectiveRationalL A n) :=
  inferInstanceAs (Module ℚ (LinearMap.ker (projectiveAugmentationMap A n).toAddMonoidHom.toRatLinearMap))

def reducedProjectiveRationalModule (A : Type) [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A] (n : ℤ) :
    ModuleCat.{1} ℚ :=
  ModuleCat.of ℚ ↥(ReducedProjectiveRationalL A n)

def reducedProjectiveRationalLinearMap (f : A →⋆ₙₐ[ℂ] B) (n : ℤ) :
    reducedProjectiveRationalModule A n ⟶ reducedProjectiveRationalModule B n :=
  ModuleCat.ofHom (reducedProjectiveRationalLMap f n).toAddMonoidHom.toRatLinearMap

end ProjectiveL

end Novikov.Banach
