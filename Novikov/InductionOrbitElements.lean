module

public import Novikov.OrbitRepresentative
public import Mathlib.CategoryTheory.Elements

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Classical

namespace Novikov

section OrbitLift

variable {G S : Type} [Group G] [MulAction G S]

variable {T : Type} [MulAction G T]

def orbitQuotientMap (f : S →[G] T) :
    TransportOrbit (G:=G) (S:=S) → TransportOrbit (G:=G) (S:=T) :=
  Quotient.map f (fun x y h => by
    obtain ⟨g,hg⟩ := h
    exact ⟨g,(map_smul f g y).symm.trans (congrArg f hg)⟩)

theorem orbitQuotientMap_mk (f : S →[G] T) (s : S) : orbitQuotientMap f ⟦s⟧=⟦f s⟧ := rfl

omit [MulAction G T] in
theorem orbitQuotientMap_id (q : TransportOrbit (G:=G) (S:=S)) :
    orbitQuotientMap (MulActionHom.id G) q=q :=
  Quotient.inductionOn q (fun _ => rfl)

theorem orbitQuotientMap_comp {U : Type} [MulAction G U] (f : S →[G] T) (g : T →[G] U)
    (q : TransportOrbit (G:=G) (S:=S)) :
    orbitQuotientMap (g.comp f) q=orbitQuotientMap g (orbitQuotientMap f q) :=
  Quotient.inductionOn q (fun _ => rfl)

section OrbitFactorization

def orbitFactorPoint (f : S →[G] T) (r : TransportOrbit (G:=G) (S:=T))
    (hf : ∀ x, f x∈MulAction.orbit G r.out) (x : S) : transportOrbitQuotient r :=
  MulAction.orbitEquivQuotientStabilizer G r.out ⟨f x,hf x⟩

theorem orbitFactorPoint_apply (f : S →[G] T) (r : TransportOrbit (G:=G) (S:=T))
    (hf : ∀ x, f x∈MulAction.orbit G r.out) (x : S) :
    transportOrbitInclusion r (orbitFactorPoint f r hf x)=f x :=
  congrArg Subtype.val ((MulAction.orbitEquivQuotientStabilizer G r.out).symm_apply_apply ⟨f x,hf x⟩)

def orbitFactor (f : S →[G] T) (r : TransportOrbit (G:=G) (S:=T))
    (hf : ∀ x, f x∈MulAction.orbit G r.out) : S →[G] transportOrbitQuotient r where
  toFun := orbitFactorPoint f r hf
  map_smul' g x := by
    apply transportOrbitInclusion_injective r
    rw [orbitFactorPoint_apply,map_smul f, map_smul (transportOrbitInclusion r), orbitFactorPoint_apply]
    rfl

theorem orbitFactor_apply (f : S →[G] T) (r : TransportOrbit (G:=G) (S:=T))
    (hf : ∀ x, f x∈MulAction.orbit G r.out) (x : S) :
    transportOrbitInclusion r (orbitFactor f r hf x)=f x :=
  orbitFactorPoint_apply f r hf x

def orbitInclusionLift (f : S →[G] T) (q : TransportOrbit (G:=G) (S:=S))
    (r : TransportOrbit (G:=G) (S:=T)) (h : orbitQuotientMap f q=r) :
    (transportOrbitQuotient q) →[G] (transportOrbitQuotient r) :=
  orbitFactor (f.comp (transportOrbitInclusion q)) r (fun x => by
    rw [←MulAction.orbitRel.Quotient.orbit_eq_orbit_out r Quotient.out_eq']
    apply MulAction.orbitRel.Quotient.mem_orbit.mpr
    change (⟦f (transportOrbitInclusion q x)⟧ : TransportOrbit (G:=G) (S:=T))=r
    rw [←orbitQuotientMap_mk f,orbitInclusion_image,h])

theorem orbitInclusionLift_commutes (f : S →[G] T) (q : TransportOrbit (G:=G) (S:=S))
    (r : TransportOrbit (G:=G) (S:=T)) (h : orbitQuotientMap f q=r) (x : transportOrbitQuotient q) :
    transportOrbitInclusion r (orbitInclusionLift f q r h x)=f (transportOrbitInclusion q x) :=
  orbitFactor_apply (f.comp (transportOrbitInclusion q)) r _ x

end OrbitFactorization

end OrbitLift

section InductionOrbitElements

variable {G : Type} [Group G] (H : Subgroup G)

abbrev FiniteOrbitCategory := (Orbit.FiniteOrbits G).FullSubcategory

abbrev inducedOrbitComponentFunctor : FiniteOrbitCategory (G:=G) ⥤ Type where
  obj T := TransportOrbit (G:=H) (S:=G ⧸ T.obj.subgroup)
  map f := TypeCat.ofHom (orbitQuotientMap (restrictTransportObjectMap H f.hom))
  map_id T := ConcreteCategory.hom_ext _ _ (orbitQuotientMap_id (G:=H) (S:=G ⧸ T.obj.subgroup))
  map_comp f g := ConcreteCategory.hom_ext _ _ (orbitQuotientMap_comp
    (restrictTransportObjectMap H f.hom) (restrictTransportObjectMap H g.hom))

abbrev InductionOrbitElements := (inducedOrbitComponentFunctor H).Elements

abbrev inductionOrbitRestriction : InductionOrbitElements H ⥤ Orbit H where
  obj X := ⟨MulAction.stabilizer H X.val.out⟩
  map {X Y} f := orbitInclusionLift (restrictTransportObjectMap H f.hom.hom) X.val Y.val f.map_val
  map_id X := by
    apply MulActionHom.ext
    intro x
    apply transportOrbitInclusion_injective X.val
    rw [orbitInclusionLift_commutes]
    rfl
  map_comp {X Y Z} f g := by
    apply MulActionHom.ext
    intro x
    apply transportOrbitInclusion_injective Z.val
    rw [orbitInclusionLift_commutes]
    change restrictTransportObjectMap H (f.hom ≫ g.hom).hom (transportOrbitInclusion X.val x)=
      transportOrbitInclusion Z.val
        (orbitInclusionLift (restrictTransportObjectMap H g.hom.hom) Y.val Z.val g.map_val
          (orbitInclusionLift (restrictTransportObjectMap H f.hom.hom) X.val Y.val f.map_val x))
    rw [orbitInclusionLift_commutes,orbitInclusionLift_commutes]
    rfl

variable [Finite H]

abbrev inductionOrbitElementsInclusion : Orbit H ⥤ InductionOrbitElements H where
  obj K := (inducedOrbitComponentFunctor H).elementsMk ((Orbit.induceFinite H).obj K)
    ⟦((1:G) : G ⧸ K.subgroup.map H.subtype)⟧
  map {K L} f := ⟨(Orbit.induceFinite H).map f,by
    let f' : (H ⧸ K.subgroup) →[H] (H ⧸ L.subgroup) := f
    change (⟦Orbit.inducedOrbitMap H f ((1:G) : G ⧸ K.subgroup.map H.subtype)⟧ :
      TransportOrbit (G:=H) (S:=G ⧸ L.subgroup.map H.subtype))=⟦((1:G) : G ⧸ L.subgroup.map H.subtype)⟧
    rw [←quotientInclusion_base H K.subgroup,Orbit.inducedOrbitMap_inclusion]
    have h : quotientInclusion H L.subgroup (f' ((1:H) : H ⧸ K.subgroup)) ∈
        MulAction.orbit H ((1:G) : G ⧸ L.subgroup.map H.subtype) := by
      obtain ⟨g,hg⟩ := QuotientGroup.mk_surjective (f' ((1:H) : H ⧸ K.subgroup))
      rw [←hg]
      exact ⟨g,rfl⟩
    exact Quotient.sound' h⟩
  map_id K := Functor.Elements.hom_ext ((Orbit.induceFinite H).map_id K)
  map_comp f g := Functor.Elements.hom_ext ((Orbit.induceFinite H).map_comp f g)

abbrev inductionOrbitElementMap {K : Orbit H} {X : InductionOrbitElements H}
    (f : (inductionOrbitElementsInclusion H).obj K ⟶ X) :
    (G ⧸ K.subgroup.map H.subtype) →[G] (G ⧸ X.obj.obj.subgroup) :=
  f.hom.hom

theorem inductionOrbitElementMap_base {K : Orbit H} {X : InductionOrbitElements H}
    (f : (inductionOrbitElementsInclusion H).obj K ⟶ X) :
    (⟦inductionOrbitElementMap H f ((1:G) : G ⧸ K.subgroup.map H.subtype)⟧ :
      TransportOrbit (G:=H) (S:=G ⧸ X.obj.obj.subgroup))=X.val := f.map_val

theorem inductionOrbitElementMap_mem {K : Orbit H} {X : InductionOrbitElements H}
    (f : (inductionOrbitElementsInclusion H).obj K ⟶ X) (x : H ⧸ K.subgroup) :
    inductionRestrictionMapsEquiv H K.subgroup (inductionOrbitElementMap H f) x ∈
      MulAction.orbit H X.val.out := by
  rw [←MulAction.orbitRel.Quotient.orbit_eq_orbit_out X.val Quotient.out_eq']
  apply MulAction.orbitRel.Quotient.mem_orbit.mpr
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  have hg : (g : H ⧸ K.subgroup)=g • ((1:H) : H ⧸ K.subgroup) := by
    rw [MulAction.Quotient.smul_coe,smul_eq_mul,mul_one]
  rw [hg,map_smul,inductionRestrictionMapsEquiv_base]
  exact (MulAction.orbitRel.Quotient.quotient_smul_eq (G:=H) (g:=g)).trans
    (inductionOrbitElementMap_base H f)

def inductionOrbitHomEquiv_forward (K : Orbit H) (X : InductionOrbitElements H)
    (f : (inductionOrbitElementsInclusion H).obj K ⟶ X) :
    (H ⧸ K.subgroup) →[H] transportOrbitQuotient X.val :=
  orbitFactor (inductionRestrictionMapsEquiv H K.subgroup (inductionOrbitElementMap H f)) X.val
    (inductionOrbitElementMap_mem H f)

def inductionOrbitHomEquiv_inverse (K : Orbit H) (X : InductionOrbitElements H)
    (g : (H ⧸ K.subgroup) →[H] transportOrbitQuotient X.val) :
    (inductionOrbitElementsInclusion H).obj K ⟶ X := by
  let f := (inductionRestrictionMapsEquiv H K.subgroup).symm ((transportOrbitInclusion X.val).comp g)
  refine ⟨ObjectProperty.homMk f,?_⟩
  change (⟦f ((1:G) : G ⧸ K.subgroup.map H.subtype)⟧ :
    TransportOrbit (G:=H) (S:=G ⧸ X.obj.obj.subgroup))=X.val
  rw [←inductionRestrictionMapsEquiv_base H K.subgroup f]
  change (⟦inductionRestrictionMapsEquiv H K.subgroup
    ((inductionRestrictionMapsEquiv H K.subgroup).symm ((transportOrbitInclusion X.val).comp g))
      ((1:H) : H ⧸ K.subgroup)⟧ : TransportOrbit (G:=H) (S:=G ⧸ X.obj.obj.subgroup))=_
  rw [Equiv.apply_symm_apply]
  exact orbitInclusion_image X.val (g ((1:H) : H ⧸ K.subgroup))

theorem inductionOrbitHomEquiv_inverse_apply (K : Orbit H) (X : InductionOrbitElements H)
    (g : (H ⧸ K.subgroup) →[H] transportOrbitQuotient X.val) :
    inductionRestrictionMapsEquiv H K.subgroup (inductionOrbitElementMap H (K:=K) (X:=X)
      (inductionOrbitHomEquiv_inverse H K X g))=(transportOrbitInclusion X.val).comp g :=
  (inductionRestrictionMapsEquiv H K.subgroup).apply_symm_apply ((transportOrbitInclusion X.val).comp g)

theorem inductionOrbitHomEquiv_forward_apply (K : Orbit H) (X : InductionOrbitElements H)
    (f : (inductionOrbitElementsInclusion H).obj K ⟶ X) (x : H ⧸ K.subgroup) :
    transportOrbitInclusion X.val (inductionOrbitHomEquiv_forward H K X f x)=
      inductionRestrictionMapsEquiv H K.subgroup (inductionOrbitElementMap H f) x :=
  orbitFactor_apply _ X.val _ x

theorem inductionOrbitElementMap_injective (K : Orbit H) (X : InductionOrbitElements H) :
    Function.Injective (inductionOrbitElementMap H (K:=K) (X:=X)) :=
  fun _ _ h => Functor.Elements.hom_ext (ObjectProperty.hom_ext _ h)

def inductionOrbitHomEquiv (K : Orbit H) (X : InductionOrbitElements H) :
    ((inductionOrbitElementsInclusion H).obj K ⟶ X) ≃ (K ⟶ (inductionOrbitRestriction H).obj X) where
  toFun := inductionOrbitHomEquiv_forward H K X
  invFun := inductionOrbitHomEquiv_inverse H K X
  left_inv f := by
    apply inductionOrbitElementMap_injective H K X
    apply (inductionRestrictionMapsEquiv H K.subgroup).injective
    rw [inductionOrbitHomEquiv_inverse_apply]
    apply MulActionHom.ext
    exact inductionOrbitHomEquiv_forward_apply H K X f
  right_inv f := by
    apply MulActionHom.ext
    intro x
    apply transportOrbitInclusion_injective X.val
    rw [inductionOrbitHomEquiv_forward_apply,inductionOrbitHomEquiv_inverse_apply]
    rfl

def inductionOrbitAdjunction :
    inductionOrbitElementsInclusion H ⊣ inductionOrbitRestriction H :=
  Adjunction.mkOfHomEquiv
    { homEquiv := inductionOrbitHomEquiv H
      homEquiv_naturality_left_symm := by
        intro K L X f g
        apply inductionOrbitElementMap_injective H K X
        apply (inductionRestrictionMapsEquiv H K.subgroup).injective
        let f' : (H ⧸ K.subgroup) →[H] (H ⧸ L.subgroup) := f
        let g' : (H ⧸ L.subgroup) →[H] transportOrbitQuotient X.val := g
        let u := inductionOrbitElementMap H (K:=L) (X:=X) (inductionOrbitHomEquiv_inverse H L X g')
        have hu := inductionOrbitHomEquiv_inverse_apply H L X g'
        have hc := congrArg (fun w : (H ⧸ L.subgroup) →[H] (G ⧸ X.obj.obj.subgroup) => w.comp f') hu
        exact (inductionOrbitHomEquiv_inverse_apply H K X (g'.comp f')).trans
          (hc.symm.trans (Orbit.inductionRestrictionMapsEquiv_natural H (K:=K) (L:=L) f' u).symm)
      homEquiv_naturality_right := by
        intro K X Y f g
        apply MulActionHom.ext
        intro x
        apply transportOrbitInclusion_injective Y.val
        change transportOrbitInclusion Y.val (inductionOrbitHomEquiv_forward H K Y (f≫g) x)=
          transportOrbitInclusion Y.val (orbitInclusionLift
            (restrictTransportObjectMap H g.hom.hom) X.val Y.val g.map_val (inductionOrbitHomEquiv_forward H K X f x))
        rw [inductionOrbitHomEquiv_forward_apply]
        rw [orbitInclusionLift_commutes,inductionOrbitHomEquiv_forward_apply]
        simp only [inductionRestrictionMapsEquiv_apply]
        rfl }

end InductionOrbitElements

end Novikov
