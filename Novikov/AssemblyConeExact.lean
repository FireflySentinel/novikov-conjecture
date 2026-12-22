module

public import Novikov.AssemblyOrbitKK
public import Novikov.AssemblyCone
public import Novikov.AssemblyTarget
public import Novikov.AssemblyTransportHurewicz
public import Novikov.AssemblyConeTransfer
public import Novikov.AssemblyConeCrossed
public import Novikov.AssemblyConeShift

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Bost Bost.KK Bost.MeyerNest
open scoped ComplexOrder CStarAlgebra

namespace Novikov.KK

variable {G : Type} [Group G] [Countable G] [TopologicalSpace G] [DiscreteTopology G]

omit [Countable G] [DiscreteTopology G] in
theorem orbitSpectrumPointwise_incl_proj (valid : StrictProjectiveAdTransport) (K : Orbit G)
    {A B : Obj.{0} ℂ G} (f : EquivHom A B) :
    (orbitSpectrumPointwiseChain valid K).map (KKCone.incl f) ≫
      (orbitSpectrumPointwiseChain valid K).map (KKCone.proj f)=0 :=
  congrArg (fun φ => φ.app K) (orbitReducedSpectrumFunctor_map_comp_zero valid (KKCone.incl f)
    (KKCone.proj f) (fun _ => rfl))

theorem orbitRestrictedProjective_coneExact (K : Orbit G) (n : ℤ) {A B : Obj.{0} ℂ G} (f : EquivHom A B) :
    Function.Exact ((orbitRestrictedProjectiveLift K n).map f.susp)
      ((orbitRestrictedProjectiveLift K n).map (KKCone.incl f)) ∧
    Function.Exact ((orbitRestrictedProjectiveLift K n).map (KKCone.incl f))
      ((orbitRestrictedProjectiveLift K n).map (KKCone.proj f)) ∧
    Function.Exact ((orbitRestrictedProjectiveLift K n).map (KKCone.proj f))
      ((orbitRestrictedProjectiveLift K n).map f) := by
  have h := projectiveLiftExactFamily (G:=K.subgroup) n
    (f.pullback K.subgroup.subtype continuous_subtype_val)
  rw [suspension_map_ofHom] at h
  change Function.Exact
      ((projectiveLift (G:=K.subgroup) n).map ((Bost.KK.res K.subgroup).map (ofHom f.susp)))
      ((projectiveLift (G:=K.subgroup) n).map ((Bost.KK.res K.subgroup).map (ofHom (KKCone.incl f)))) ∧
    Function.Exact
      ((projectiveLift (G:=K.subgroup) n).map ((Bost.KK.res K.subgroup).map (ofHom (KKCone.incl f))))
      ((projectiveLift (G:=K.subgroup) n).map ((Bost.KK.res K.subgroup).map (ofHom (KKCone.proj f)))) ∧
    Function.Exact
      ((projectiveLift (G:=K.subgroup) n).map ((Bost.KK.res K.subgroup).map (ofHom (KKCone.proj f))))
      ((projectiveLift (G:=K.subgroup) n).map ((Bost.KK.res K.subgroup).map (ofHom f)))
  rw [KKCone.res_ofHom,KKCone.res_ofHom,KKCone.res_ofHom,KKCone.res_ofHom]
  exact h

variable {valid : StrictProjectiveAdTransport} (e : OrbitSpectrumKKIdentification (G:=G) valid)

include e in
theorem orbitSpectrumPointwise_exact_of_lift (K : Orbit G) (n : ℤ) {X Y Z : StarObj.{0} ℂ G}
    (a : X ⟶ Y) (b : Y ⟶ Z)
    (h : Function.Exact ((orbitRestrictedProjectiveLift K n).map a)
      ((orbitRestrictedProjectiveLift K n).map b)) :
    Function.Exact (homologyMap ((orbitSpectrumPointwiseChain valid K).map a) n)
      (homologyMap ((orbitSpectrumPointwiseChain valid K).map b) n) := by
  let H := orbitSpectrumPointwiseHomology valid K n
  let L := orbitRestrictedProjectiveLift K n
  let u := (e K n).hom.app X
  let v := (e K n).hom.app Y
  let w := (e K n).hom.app Z
  have hu := ConcreteCategory.bijective_of_isIso u
  have hv := ConcreteCategory.bijective_of_isIso v
  have hw := ConcreteCategory.bijective_of_isIso w
  have ha (x : H.obj X) : v (H.map a x)=L.map a (u x) :=
    ConcreteCategory.congr_hom ((e K n).hom.naturality a) x
  have hb (x : H.obj Y) : w (H.map b x)=L.map b (v x) :=
    ConcreteCategory.congr_hom ((e K n).hom.naturality b) x
  intro y
  change H.map b y=0 ↔ y ∈ Set.range (H.map a)
  constructor
  · intro hy
    have hy' : L.map b (v y)=0 := (hb y).symm.trans ((congrArg (fun t => w t) hy).trans (map_zero _))
    obtain ⟨x,hx⟩ := (h (v y)).mp hy'
    obtain ⟨z,rfl⟩ := hu.surjective x
    exact ⟨z,hv.injective ((ha z).trans hx)⟩
  · rintro ⟨z,rfl⟩
    apply hw.injective
    change w (H.map b (H.map a z))=w 0
    rw [hb,ha,map_zero]
    exact (h _).mpr ⟨u z,rfl⟩

include e in
theorem orbitSpectrumPointwise_identityCone_acyclic (K : Orbit G) (B : Obj.{0} ℂ G) :
    ((orbitSpectrumPointwiseChain valid K).obj
      (KKCone.obj (EquivHom.id B) : StarObj.{0} ℂ G)).Acyclic := by
  have : IsIso (ofHom (EquivHom.id B)) := by rw [ofHom_id]; infer_instance
  exact orbitSpectrumPointwise_acyclic e K (KKCone.obj (EquivHom.id B))
    ((Bost.KK.res K.subgroup).map_isZero
      ((IsZero.iff_id_eq_zero _).mpr (KKCone.cone_id_zero (EquivHom.id B))))

include e in
theorem orbitSpectrumPointwise_coneQuasiIso (K : Orbit G)
    (h : ∀ B : Obj.{0} ℂ G, QuasiIso (Banach.extensionChainCofiberMap
      ((orbitSpectrumPointwiseChain valid K).map (KKCone.incl (EquivHom.id B)))
      ((orbitSpectrumPointwiseChain valid K).map (KKCone.proj (EquivHom.id B)))
      (orbitSpectrumPointwise_incl_proj valid K (EquivHom.id B))))
    {A B : Obj.{0} ℂ G} (f : EquivHom A B) :
    QuasiIso (Banach.extensionChainCofiberMap
      ((orbitSpectrumPointwiseChain valid K).map (KKCone.incl f))
      ((orbitSpectrumPointwiseChain valid K).map (KKCone.proj f))
      (orbitSpectrumPointwise_incl_proj valid K f)) := by
  let F := orbitSpectrumPointwiseChain valid K
  let δ (X : Obj.{0} ℂ G) (n : ℤ) := Banach.exactCofiberBoundary
    (F.map (KKCone.incl (EquivHom.id X))) (F.map (KKCone.proj (EquivHom.id X)))
    (orbitSpectrumPointwise_incl_proj valid K (EquivHom.id X)) (h X) n
  have hδb (X : Obj.{0} ℂ G) (n : ℤ) : Function.Bijective (δ X n) :=
    Banach.exactCofiberBoundary_bijective _ _ _ (h X) n
      (orbitSpectrumPointwise_identityCone_acyclic e K X)
  have hn (n : ℤ) (x : (F.obj (A : StarObj.{0} ℂ G)).homology n) :
      δ B n (homologyMap (F.map f) n x)=homologyMap (F.map f.susp) (n-1) (δ A n x) := by
    have hc : f.comp (EquivHom.id B)=(EquivHom.id A).comp f := EquivHom.ext fun _ => rfl
    let k := strictCoefficientConeMap (EquivHom.id A) (EquivHom.id B) f f hc
    have hi : F.map f.susp ≫ F.map (KKCone.incl (EquivHom.id B)) =
        F.map (KKCone.incl (EquivHom.id A)) ≫ F.map k :=
      (F.map_comp _ _).symm.trans ((congrArg F.map
        (strictCoefficientConeMap_incl _ _ _ _ hc).symm).trans (F.map_comp _ _))
    have hp : F.map (KKCone.proj (EquivHom.id A)) ≫ F.map f =
        F.map k ≫ F.map (KKCone.proj (EquivHom.id B)) :=
      (F.map_comp _ _).symm.trans ((congrArg F.map
        (strictCoefficientConeMap_proj _ _ _ _ hc).symm).trans (F.map_comp _ _))
    exact Banach.exactCofiberBoundary_natural _ _ _ _ _ _ (h A) (h B) _ _ _ hi hp n x
  have hc : f.comp (EquivHom.id B)=f.comp (EquivHom.id B) := rfl
  let k := strictCoefficientConeMap f (EquivHom.id B) f (EquivHom.id B) hc
  have hi : F.map (EquivHom.id B).susp ≫ F.map (KKCone.incl (EquivHom.id B)) =
      F.map (KKCone.incl f) ≫ F.map k :=
    (F.map_comp _ _).symm.trans ((congrArg F.map
      (strictCoefficientConeMap_incl _ _ _ _ hc).symm).trans (F.map_comp _ _))
  have hp : F.map (KKCone.proj f) ≫ F.map f = F.map k ≫ F.map (KKCone.proj (EquivHom.id B)) :=
    (F.map_comp _ _).symm.trans ((congrArg F.map
      (strictCoefficientConeMap_proj _ _ _ _ hc).symm).trans (F.map_comp _ _))
  have hu : F.map (EquivHom.id B).susp=𝟙 _ := by
    rw [show (EquivHom.id B).susp=EquivHom.id B.susp from EquivHom.ext fun _ => rfl]
    exact F.map_id _
  refine Banach.extensionChainCofiberMap_quasiIso _ _ _
    (fun n => (δ B n).comp (Banach.mapHomologyAdd (F.map f) n)) ?_ ?_ ?_ ?_
  · intro n
    exact orbitSpectrumPointwise_exact_of_lift e K n _ _
      (orbitRestrictedProjective_coneExact K n f).2.1
  · intro n x
    change δ B n (homologyMap (F.map f) n x)=0 ↔
      x ∈ Set.range (homologyMap (F.map (KKCone.proj f)) n)
    rw [← map_zero (δ B n),(hδb B n).injective.eq_iff]
    exact orbitSpectrumPointwise_exact_of_lift e K n _ _
      (orbitRestrictedProjective_coneExact K n f).2.2 x
  · intro n y
    refine (orbitSpectrumPointwise_exact_of_lift e K (n-1) _ _
      (orbitRestrictedProjective_coneExact K (n-1) f).1 y).trans ?_
    constructor
    · rintro ⟨z,rfl⟩
      obtain ⟨x,rfl⟩ := (hδb A n).surjective z
      exact ⟨x,hn n x⟩
    · rintro ⟨x,rfl⟩
      exact ⟨δ A n x,(hn n x).symm⟩
  · intro n x
    let s := Banach.extensionChainCofiberSquareMap (F.map (KKCone.incl f))
      (F.map (KKCone.incl (EquivHom.id B))) (F.map (EquivHom.id B).susp) (F.map k) hi
    have hsq : Banach.extensionChainCofiberMap (F.map (KKCone.incl f)) (F.map (KKCone.proj f))
          (orbitSpectrumPointwise_incl_proj valid K f) ≫ F.map f =
        s ≫ Banach.extensionChainCofiberMap (F.map (KKCone.incl (EquivHom.id B)))
          (F.map (KKCone.proj (EquivHom.id B)))
          (orbitSpectrumPointwise_incl_proj valid K (EquivHom.id B)) :=
      Banach.extensionChainCofiberMap_natural _ _ _ _ _ _ _ _ _ hi hp
    have hx := congrArg (fun t => homologyMap t n) hsq
    simp only [homologyMap_comp] at hx
    have hb : δ B n (homologyMap (Banach.extensionChainCofiberMap
          (F.map (KKCone.incl (EquivHom.id B))) (F.map (KKCone.proj (EquivHom.id B)))
          (orbitSpectrumPointwise_incl_proj valid K (EquivHom.id B))) n (homologyMap s n x)) =
        Banach.cofiberHomologyBoundary (F.map (KKCone.incl (EquivHom.id B))) n (homologyMap s n x) := by
      let q := Banach.exactCofiberHomologyIso (F.map (KKCone.incl (EquivHom.id B)))
        (F.map (KKCone.proj (EquivHom.id B)))
        (orbitSpectrumPointwise_incl_proj valid K (EquivHom.id B)) (h B) n
      change Banach.cofiberHomologyBoundary (F.map (KKCone.incl (EquivHom.id B))) n
        (q.inv (q.hom (homologyMap s n x)))=_
      rw [Iso.hom_inv_id_apply]
    refine (congrArg (δ B n) (ConcreteCategory.congr_hom hx x)).trans (hb.trans ?_)
    refine (Banach.cofiberHomologyBoundary_natural _ _ _ _ hi n x).trans ?_
    rw [hu,homologyMap_id]
    rfl

theorem forall_int_of_parity {P : ℤ → Prop} (h₀ : ∀ m : ℤ, P (2*m)) (h₁ : ∀ m : ℤ, P (2*m+1))
    (n : ℤ) : P n := by
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' n
  · exact h₀ m
  · exact h₁ m

include e in
theorem coefficientConeExact_of_identityCones (K : Orbit G)
    (h : ∀ B : Obj.{0} ℂ G, QuasiIso (Banach.extensionChainCofiberMap
      ((orbitSpectrumPointwiseChain valid K).map (KKCone.incl (EquivHom.id B)))
      ((orbitSpectrumPointwiseChain valid K).map (KKCone.proj (EquivHom.id B)))
      (orbitSpectrumPointwise_incl_proj valid K (EquivHom.id B)))) :
    CoefficientConeExact (orbitSpectrumPointwiseChain valid K) where
  zero f := orbitSpectrumPointwise_incl_proj valid K f
  cofiber f := orbitSpectrumPointwise_coneQuasiIso e K h f

theorem coefficientConeExact_of_oddCrossedCone (K : Orbit G)
    (hθ : ∀ (B : Obj.{0} ℂ G) (m : ℤ), Function.Bijective (homologyMap
      (Banach.stableBanachExtensionCofiberMap (Banach.coneEnd (Bost.CrossedProduct
        (B.alg.action.restrict (MulAction.stabilizer G ((1 : G) : G ⧸ K.subgroup)).subtype))))
      (2*m+1))) :
    CoefficientConeExact (orbitSpectrumPointwiseChain strictProjectiveAdTransport K) := by
  let s : G ⧸ K.subgroup := ((1 : G) : G ⧸ K.subgroup)
  let H := MulAction.stabilizer G s
  let F := orbitSpectrumPointwiseChain strictProjectiveAdTransport K
  let e := (assemblyTransportIdentification_of_hurewicz (G:=G) strictProjectiveAdTransport
    (@fun _ _ γ _ K j => transportStableRationalHurewiczAt_bijective (S:=G ⧸ K.subgroup) γ j (-j)
      (neg_neg j))).toOrbitKK
  refine coefficientConeExact_of_identityCones e K (fun B => ?_)
  let κ (X : Obj.{0} ℂ G) :
      Banach.stableReducedRingChains (Bost.CrossedProduct (X.alg.action.restrict H.subtype)) ⟶
        F.obj (X : StarObj.{0} ℂ G) :=
    isotropyReducedSpectrumMap X.alg.action s
  have hκ (X : Obj.{0} ℂ G) (n : ℤ) : Function.Bijective (homologyMap (κ X) n) :=
    isotropyReducedSpectrumMap_bijective X.alg.action s n
  have hn {X Y : Obj.{0} ℂ G} (f : EquivHom X Y) :
      Banach.stableReducedRingMap (Banach.crossedMap H f) ≫ κ Y=κ X ≫ F.map f :=
    isotropyReducedSpectrumMap_natural X.alg.action s Y.alg.action f.toHom f.equivariant
      (Banach.crossedMap H f) (fun _ _ => rfl) (F.map f)
      (reducedOrbitCoefficientChainMap_ι strictProjectiveAdTransport X.alg.action Y.alg.action
        f.toHom f.equivariant K)
  let C := KKCone.obj (EquivHom.id B)
  have hE (n : ℤ) : Subsingleton (ReducedProjectiveRationalL
      (Bost.CrossedProduct (C.alg.action.restrict H.subtype)) n) := by
    have ha := orbitSpectrumPointwise_identityCone_acyclic e K B n
    have hz : IsZero ((F.obj (C : StarObj.{0} ℂ G)).homology n) :=
      (exactAt_iff_isZero_homology _ _).mp ha
    have := ModuleCat.subsingleton_of_isZero hz
    have : Subsingleton ((Banach.stableReducedRingChains
        (Bost.CrossedProduct (C.alg.action.restrict H.subtype))).homology n) :=
      (hκ C n).injective.subsingleton
    exact (Banach.coneHurewicz _ n).toEquiv.subsingleton
  have h₁ : κ B.susp ≫ F.map (KKCone.incl (EquivHom.id B))=
      Banach.stableReducedRingMap (Banach.crossedMap H (KKCone.incl (EquivHom.id B))) ≫ κ C :=
    (hn _).symm
  have h₂ : Banach.stableReducedRingMap (Banach.crossedMap H (KKCone.proj (EquivHom.id B))) ≫ κ B=
      κ C ≫ F.map (KKCone.proj (EquivHom.id B)) := hn _
  constructor
  intro n
  apply (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have hs := Banach.cofiberSquareMap_bijective _ _ (κ B.susp) (κ C) h₁ (hκ B.susp) (hκ C) n
  have hθn : Function.Bijective (homologyMap (Banach.stableBanachExtensionCofiberMap
      (Banach.coneEnd (Bost.CrossedProduct (B.alg.action.restrict H.subtype)))) n) :=
    forall_int_of_parity (P := fun k => Function.Bijective (homologyMap
        (Banach.stableBanachExtensionCofiberMap
          (Banach.coneEnd (Bost.CrossedProduct (B.alg.action.restrict H.subtype)))) k))
      (fun m => Banach.identityCone_homologyMap_bijective_even _
        Banach.stableBanachExtensionCofiberMap_complex_ne_zero m)
      (fun m => hθ B m) n
  have hr := Banach.identityCone_crossed_cofiberMap_bijective H B hE n hθn
  have hm := Banach.extensionChainCofiberMap_natural _ _
    (Banach.stableReducedRingMap_comp_zero _ _ (Banach.crossedCone_proj_incl H B)) _ _
    (orbitSpectrumPointwise_incl_proj strictProjectiveAdTransport K (EquivHom.id B))
    (κ B.susp) (κ C) (κ B) h₁ h₂
  have h := congrArg (fun m => homologyMap m n) hm
  simp only [homologyMap_comp] at h
  refine (Function.Bijective.of_comp_iff _ hs).mp ?_
  have hc := (hκ B n).comp hr
  exact (congrArg (fun f => Function.Bijective (ConcreteCategory.hom f)) h).mp hc

end Novikov.KK
