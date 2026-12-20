module

public import NovikovDefinitions.Orbit

public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Algebra.Group.Subgroup.Actions

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace Novikov

universe u v

variable {G : Type u} [Group G] {S : Type v} [MulAction G S]

def mapFromFixedPoint (K : Subgroup G) (x : S) (hx : ∀ g ∈ K, g • x = x) :
    (G ⧸ K) →[G] S where
  toFun q := Quotient.liftOn' q (fun g => g • x) fun g h he => by
    have hh := hx (g⁻¹ * h) ((QuotientGroup.eq (s := K)).mp (Quotient.sound' he))
    calc
      g • x = g • ((g⁻¹ * h) • x) := congrArg (g • ·) hh.symm
      _ = h • x := by rw [← mul_smul, mul_inv_cancel_left]
  map_smul' g q := Quotient.inductionOn' q fun k => mul_smul g k x

@[simp] theorem mapFromFixedPoint_apply (K : Subgroup G) (x : S)
    (hx : ∀ g ∈ K, g • x = x) (g : G) :
    mapFromFixedPoint K x hx (g : G ⧸ K) = g • x := rfl

def orbitMapsFixedPointEquiv (K : Subgroup G) :
    ((G ⧸ K) →[G] S) ≃ {x : S // ∀ g ∈ K, g • x = x} where
  toFun f := ⟨f ((1 : G) : G ⧸ K), by
    intro g hg
    have h : g • ((1 : G) : G ⧸ K) = ((1 : G) : G ⧸ K) := by
      change g ∈ MulAction.stabilizer G ((1 : G) : G ⧸ K)
      rwa [MulAction.stabilizer_quotient]
    exact (map_smul f g _).symm.trans (congrArg f h)⟩
  invFun x := mapFromFixedPoint K x.val x.property
  left_inv f := by
    apply MulActionHom.ext
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [mapFromFixedPoint_apply]
    have h : (g : G ⧸ K) = g • ((1 : G) : G ⧸ K) := by
      rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
    exact (congrArg f h |>.trans (map_smul f g _)).symm
  right_inv x := Subtype.ext (one_smul G x.val)

def inductionRestrictionMapsEquiv (H : Subgroup G) (K : Subgroup H) :
    ((G ⧸ K.map H.subtype) →[G] S) ≃ ((H ⧸ K) →[H] S) :=
  (orbitMapsFixedPointEquiv (K.map H.subtype)).trans
    ((Equiv.subtypeEquivRight (fun x : S => by
      constructor
      · intro h k hk
        exact h (k : G) ⟨k, hk, rfl⟩
      · intro h g hg
        obtain ⟨k, hk, rfl⟩ := hg
        exact h k hk)).trans (orbitMapsFixedPointEquiv (G := H) K).symm)

theorem inductionRestrictionMapsEquiv_base (H : Subgroup G) (K : Subgroup H)
    (f : (G ⧸ K.map H.subtype) →[G] S) :
    inductionRestrictionMapsEquiv H K f ((1 : H) : H ⧸ K) =
      f ((1 : G) : G ⧸ K.map H.subtype) := one_smul H _

theorem orbitMap_base_ext (K : Subgroup G) (f g : (G ⧸ K) →[G] S)
    (h : f ((1 : G) : G ⧸ K) = g ((1 : G) : G ⧸ K)) : f = g :=
  (orbitMapsFixedPointEquiv K).injective (Subtype.ext h)

def quotientInclusion (H : Subgroup G) (K : Subgroup H) :
    (H ⧸ K) →[H] (G ⧸ K.map H.subtype) :=
  mapFromFixedPoint K ((1 : G) : G ⧸ K.map H.subtype) (by
    intro h hh
    change (h : G) ∈ MulAction.stabilizer G ((1 : G) : G ⧸ K.map H.subtype)
    rw [MulAction.stabilizer_quotient]
    exact ⟨h, hh, rfl⟩)

@[simp] theorem quotientInclusion_base (H : Subgroup G) (K : Subgroup H) :
    quotientInclusion H K ((1 : H) : H ⧸ K) = ((1 : G) : G ⧸ K.map H.subtype) :=
  one_smul H _

theorem inductionRestrictionMapsEquiv_apply (H : Subgroup G) (K : Subgroup H)
    (f : (G ⧸ K.map H.subtype) →[G] S) (x : H ⧸ K) :
    inductionRestrictionMapsEquiv H K f x = f (quotientInclusion H K x) := by
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
  have he : (h : H ⧸ K) = h • ((1 : H) : H ⧸ K) := by
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
  rw [he, map_smul, inductionRestrictionMapsEquiv_base, map_smul, quotientInclusion_base]
  exact (map_smul f (h : G) _).symm

namespace Orbit

abbrev inducedOrbitObj (H : Subgroup G) (K : Orbit H) : Orbit G :=
  ⟨K.subgroup.map H.subtype⟩

def inducedOrbitMap (H : Subgroup G) {K L : Orbit H}
    (f : (H ⧸ K.subgroup) →[H] (H ⧸ L.subgroup)) :
    (G ⧸ K.subgroup.map H.subtype) →[G] (G ⧸ L.subgroup.map H.subtype) :=
  (inductionRestrictionMapsEquiv H K.subgroup).symm
    ((quotientInclusion H L.subgroup).comp f)

theorem inducedOrbitMap_inclusion (H : Subgroup G) {K L : Orbit H}
    (f : (H ⧸ K.subgroup) →[H] (H ⧸ L.subgroup))
    (x : H ⧸ K.subgroup) :
    inducedOrbitMap H f (quotientInclusion H K.subgroup x) =
      quotientInclusion H L.subgroup (f x) := by
  rw [← inductionRestrictionMapsEquiv_apply]
  exact congrArg (fun k : (H ⧸ K.subgroup) →[H] (G ⧸ L.subgroup.map H.subtype) => k x)
    ((inductionRestrictionMapsEquiv H K.subgroup).apply_symm_apply _)

theorem inductionRestrictionMapsEquiv_natural (H : Subgroup G) {K L : Orbit H}
    (f : (H ⧸ K.subgroup) →[H] (H ⧸ L.subgroup))
    (g : (G ⧸ L.subgroup.map H.subtype) →[G] S) :
    inductionRestrictionMapsEquiv H K.subgroup (g.comp (inducedOrbitMap H (K := K) (L := L) f)) =
      (inductionRestrictionMapsEquiv H L.subgroup g).comp f := by
  apply MulActionHom.ext
  intro x
  rw [inductionRestrictionMapsEquiv_apply, MulActionHom.comp_apply, inducedOrbitMap_inclusion]
  exact (inductionRestrictionMapsEquiv_apply H L.subgroup g (f x)).symm

abbrev induce (H : Subgroup G) : Orbit H ⥤ Orbit G where
  obj := inducedOrbitObj H
  map {K L} f := inducedOrbitMap H (K := K) (L := L) f
  map_id K := by
    apply orbitMap_base_ext
    change inducedOrbitMap H (K := K) (L := K) (MulActionHom.id H) ((1 : G) : G ⧸ K.subgroup.map H.subtype) = ((1 : G) : G ⧸ K.subgroup.map H.subtype)
    rw [← quotientInclusion_base H K.subgroup, inducedOrbitMap_inclusion]
    rfl
  map_comp {K L M} f g := by
    apply orbitMap_base_ext
    let f' : (H ⧸ K.subgroup) →[H] (H ⧸ L.subgroup) := f
    let g' : (H ⧸ L.subgroup) →[H] (H ⧸ M.subgroup) := g
    change inducedOrbitMap H (K := K) (L := M) (g'.comp f') ((1 : G) : G ⧸ K.subgroup.map H.subtype) =
      inducedOrbitMap H (K := L) (L := M) g' (inducedOrbitMap H (K := K) (L := L) f'
        ((1 : G) : G ⧸ K.subgroup.map H.subtype))
    rw [← quotientInclusion_base H K.subgroup]
    rw [inducedOrbitMap_inclusion, inducedOrbitMap_inclusion, inducedOrbitMap_inclusion]
    rfl

abbrev induceFinite (H : Subgroup G) [Finite H] : Orbit H ⥤ (FiniteOrbits G).FullSubcategory :=
  ObjectProperty.lift _ (induce H) (fun K => by
    change Finite (K.subgroup.map H.subtype)
    have : Finite K.subgroup := Finite.of_injective (fun k : K.subgroup => (k : H)) Subtype.val_injective
    exact Finite.of_surjective
      (fun k : K.subgroup => (⟨(k.val : G), ⟨k.val, k.property, rfl⟩⟩ : K.subgroup.map H.subtype))
      (by rintro ⟨g, h, hh, rfl⟩; exact ⟨⟨h, hh⟩, rfl⟩))

end Orbit

structure OrbitOver (G : Type u) [Group G] (S : Type v) [MulAction G S] where
  stabilizer : Subgroup G
  map : (G ⧸ stabilizer) →[G] S

namespace OrbitOver

def Hom (a b : OrbitOver G S) :=
  {f : (G ⧸ a.stabilizer) →[G] (G ⧸ b.stabilizer) // ∀ x, b.map (f x) = a.map x}

@[reducible] instance : Category (OrbitOver G S) where
  Hom a b := Hom a b
  id _ := ⟨MulActionHom.id G, fun _ => rfl⟩
  comp f g := ⟨g.val.comp f.val, fun x => (g.property (f.val x)).trans (f.property x)⟩
  id_comp _ := Subtype.ext (MulActionHom.ext fun _ => rfl)
  comp_id _ := Subtype.ext (MulActionHom.ext fun _ => rfl)
  assoc _ _ _ := Subtype.ext (MulActionHom.ext fun _ => rfl)

def basepoint (a : OrbitOver G S) : S :=
  a.map ((1 : G) : G ⧸ a.stabilizer)

theorem image_eq_orbit (a : OrbitOver G S) :
    Set.range a.map = MulAction.orbit G a.basepoint := by
  ext s
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    refine ⟨g, ?_⟩
    have h : (g : G ⧸ a.stabilizer) = g • ((1 : G) : G ⧸ a.stabilizer) := by
      rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
    rw [h, map_smul]
    rfl
  · rintro ⟨g, rfl⟩
    exact ⟨g • ((1 : G) : G ⧸ a.stabilizer), map_smul _ _ _⟩

theorem hom_surjective {a b : OrbitOver G S} (f : a ⟶ b) : Function.Surjective f.val := by
  intro y
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (f.val ((1 : G) : G ⧸ a.stabilizer)) y
  exact ⟨g • ((1 : G) : G ⧸ a.stabilizer), (map_smul _ _ _).trans hg⟩

theorem same_image {a b : OrbitOver G S} (f : a ⟶ b) :
    Set.range a.map = Set.range b.map := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨f.val x, f.property x⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := hom_surjective f x
    exact ⟨z, (f.property z).symm⟩

def Fiber (s : S) : ObjectProperty (OrbitOver G S) :=
  fun a => Set.range a.map = MulAction.orbit G s

abbrev orbitInclusion (s : S) : OrbitOver G S where
  stabilizer := MulAction.stabilizer G s
  map := ⟨MulAction.ofQuotientStabilizer G s, MulAction.ofQuotientStabilizer_smul G s⟩

def orbitTerminal (s : S) : (Fiber (G := G) s).FullSubcategory :=
  ⟨orbitInclusion s, by
    change Set.range (orbitInclusion s).map = MulAction.orbit G s
    rw [image_eq_orbit]
    have h : (orbitInclusion (G := G) s).basepoint = s := by
      change (1 : G) • s = s
      exact one_smul G s
    rw [h]⟩

def liftToOrbit {s : S} (a : (Fiber (G := G) s).FullSubcategory) :
    a.obj ⟶ orbitInclusion s := by
  let e := MulAction.orbitEquivQuotientStabilizer G s
  let f (x : G ⧸ a.obj.stabilizer) : MulAction.orbit G s :=
    ⟨a.obj.map x, by
      have hx : a.obj.map x ∈ Set.range a.obj.map := ⟨x, rfl⟩
      exact a.property ▸ hx⟩
  have h (x : G ⧸ a.obj.stabilizer) :
      MulAction.ofQuotientStabilizer G s (e (f x)) = a.obj.map x :=
    congrArg Subtype.val (e.symm_apply_apply (f x))
  refine ⟨⟨fun x => e (f x), ?_⟩, h⟩
  intro g x
  apply MulAction.injective_ofQuotientStabilizer G s
  change MulAction.ofQuotientStabilizer G s (e (f (g • x))) =
    MulAction.ofQuotientStabilizer G s (g • e (f x))
  rw [MulAction.ofQuotientStabilizer_smul, h, h, map_smul]

def orbitTerminalIsTerminal (s : S) :
    IsTerminal (orbitTerminal (G := G) s) :=
  IsTerminal.ofUniqueHom (fun a => ObjectProperty.homMk (liftToOrbit a)) (by
    intro a f
    apply ObjectProperty.hom_ext
    apply Subtype.ext
    apply MulActionHom.ext
    intro x
    apply MulAction.injective_ofQuotientStabilizer G s
    exact f.hom.property x |>.trans ((liftToOrbit a).property x).symm)

def imageOrbit (a : OrbitOver G S) : MulAction.orbitRel.Quotient G S := ⟦a.basepoint⟧

theorem imageOrbit_set (a : OrbitOver G S) :
    a.imageOrbit.orbit = Set.range a.map :=
  (image_eq_orbit a).symm

theorem imageOrbit_eq {a b : OrbitOver G S} (f : a ⟶ b) :
    a.imageOrbit = b.imageOrbit := by
  apply MulAction.orbitRel.Quotient.orbit_injective
  rw [imageOrbit_set, imageOrbit_set, same_image f]

abbrev orbitComponents (q : MulAction.orbitRel.Quotient G S) : Type (max u v) :=
  (Fiber (G := G) q.out).FullSubcategory

instance (q : MulAction.orbitRel.Quotient G S) : Category (orbitComponents q) :=
  inferInstanceAs (Category ((Fiber (G := G) q.out).FullSubcategory))

def forgetComponents :
    (Σ q : MulAction.orbitRel.Quotient G S, orbitComponents q) ⥤ OrbitOver G S :=
  CategoryTheory.Sigma.desc (fun q => (Fiber q.out).ι)

theorem component_imageOrbit {q : MulAction.orbitRel.Quotient G S} (a : orbitComponents q) :
    a.obj.imageOrbit = q := by
  apply MulAction.orbitRel.Quotient.orbit_injective
  rw [imageOrbit_set, a.property, MulAction.orbitRel.Quotient.orbit_eq_orbit_out q Quotient.out_eq']

instance : (forgetComponents (G := G) (S := S)).Full where
  map_surjective {a b} f := by
    obtain ⟨i, x⟩ := a
    obtain ⟨j, y⟩ := b
    have h : x.obj.imageOrbit = y.obj.imageOrbit := imageOrbit_eq f
    have hij : i = j := (component_imageOrbit x).symm.trans (h.trans (component_imageOrbit y))
    subst j
    exact ⟨CategoryTheory.Sigma.SigmaHom.mk (ObjectProperty.homMk f), rfl⟩

instance : (forgetComponents (G := G) (S := S)).Faithful where
  map_injective {a b} f g h := by
    cases f with | mk f =>
      cases g with | mk g =>
        congr
        apply ObjectProperty.hom_ext
        exact h

instance : (forgetComponents (G := G) (S := S)).EssSurj where
  mem_essImage a := by
    let q := a.imageOrbit
    have h : Set.range a.map = MulAction.orbit G q.out := by
      rw [← imageOrbit_set]
      exact MulAction.orbitRel.Quotient.orbit_eq_orbit_out q Quotient.out_eq'
    exact ⟨⟨q, ⟨a, h⟩⟩, ⟨Iso.refl a⟩⟩

instance : (forgetComponents (G := G) (S := S)).IsEquivalence where

def orbitComponentEquivalence :
    (Σ q : MulAction.orbitRel.Quotient G S, orbitComponents q) ≌ OrbitOver G S :=
  (forgetComponents (G := G) (S := S)).asEquivalence

theorem terminalHomUnique {a : OrbitOver G S} {s : S} (f g : a ⟶ orbitInclusion s) : f = g := by
  apply Subtype.ext
  apply MulActionHom.ext
  intro x
  apply MulAction.injective_ofQuotientStabilizer G s
  exact (f.property x).trans (g.property x).symm

def orbitProjection : OrbitOver G S ⥤ Discrete (MulAction.orbitRel.Quotient G S) where
  obj a := ⟨a.imageOrbit⟩
  map f := ⟨imageOrbit_eq f⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

def orbitTerminalSection : Discrete (MulAction.orbitRel.Quotient G S) ⥤ OrbitOver G S :=
  Discrete.functor (fun q => orbitInclusion q.out)

theorem terminalSection_imageOrbit (q : MulAction.orbitRel.Quotient G S) :
    (orbitInclusion (G := G) q.out).imageOrbit = q :=
  component_imageOrbit (orbitTerminal q.out)

def orbitProjectionHomEquiv (a : OrbitOver G S) (q : Discrete (MulAction.orbitRel.Quotient G S)) :
    ((orbitProjection (G := G) (S := S)).obj a ⟶ q) ≃
      (a ⟶ (orbitTerminalSection (G := G) (S := S)).obj q) where
  toFun f := liftToOrbit (s := q.as.out) ⟨a, by
    change Set.range a.map = MulAction.orbit G q.as.out
    rw [← imageOrbit_set]
    have h : a.imageOrbit = q.as := f.eq
    rw [h]
    exact MulAction.orbitRel.Quotient.orbit_eq_orbit_out q.as Quotient.out_eq'⟩
  invFun f := ⟨(imageOrbit_eq f).trans (terminalSection_imageOrbit q.as)⟩
  left_inv _ := Subsingleton.elim _ _
  right_inv f := terminalHomUnique _ f

def orbitProjectionAdjunction :
    orbitProjection (G := G) (S := S) ⊣ orbitTerminalSection (G := G) (S := S) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := orbitProjectionHomEquiv
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => terminalHomUnique _ _ }

instance orbitTerminalSectionFinal :
    (orbitTerminalSection (G := G) (S := S)).Final :=
  Functor.final_of_adjunction orbitProjectionAdjunction

section Induction

variable (H : Subgroup G) [Finite H]
variable (T : (Orbit.FiniteOrbits G).FullSubcategory)

abbrev InductionComma := CostructuredArrow (Orbit.induceFinite H) T

abbrev commaRestrictionObj (a : InductionComma H T) :
    OrbitOver H (G ⧸ T.obj.subgroup) where
  stabilizer := a.left.subgroup
  map := inductionRestrictionMapsEquiv H a.left.subgroup a.hom.hom

abbrev commaRestriction (H : Subgroup G) [Finite H]
    (T : (Orbit.FiniteOrbits G).FullSubcategory) :
    InductionComma H T ⥤ OrbitOver H (G ⧸ T.obj.subgroup) where
  obj := commaRestrictionObj H T
  map {a b} f := ⟨f.left, by
    intro x
    have he := congrArg (fun p => p.hom) (CostructuredArrow.w f)
    change b.hom.hom.comp (Orbit.inducedOrbitMap H (K := a.left) (L := b.left) f.left) = a.hom.hom at he
    have hh := (Orbit.inductionRestrictionMapsEquiv_natural H (K := a.left) (L := b.left)
      f.left b.hom.hom).symm.trans (congrArg (inductionRestrictionMapsEquiv H a.left.subgroup) he)
    exact congrArg (fun k : (H ⧸ a.left.subgroup) →[H] (G ⧸ T.obj.subgroup) => k x) hh⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

instance commaRestriction_faithful : (commaRestriction H T).Faithful where
  map_injective h := by
    apply CostructuredArrow.hom_ext
    exact congrArg Subtype.val h

instance commaRestriction_full : (commaRestriction H T).Full where
  map_surjective {a b} f := by
    have he : (inductionRestrictionMapsEquiv H b.left.subgroup b.hom.hom).comp f.val =
        inductionRestrictionMapsEquiv H a.left.subgroup a.hom.hom :=
      MulActionHom.ext f.property
    have hh := (inductionRestrictionMapsEquiv H a.left.subgroup).injective
      ((Orbit.inductionRestrictionMapsEquiv_natural H (K := a.left) (L := b.left) f.val b.hom.hom).trans he)
    let g : a ⟶ b := CostructuredArrow.homMk f.val (ObjectProperty.hom_ext _ hh)
    exact ⟨g, Subtype.ext rfl⟩

instance commaRestriction_essSurj : (commaRestriction H T).EssSurj where
  mem_essImage a := by
    obtain ⟨L, f⟩ := a
    let K : Orbit H := ⟨L⟩
    let g : (Orbit.induceFinite H).obj K ⟶ T :=
      ObjectProperty.homMk ((inductionRestrictionMapsEquiv H L).symm f)
    let b : InductionComma H T := CostructuredArrow.mk g
    have h : (commaRestriction H T).obj b = OrbitOver.mk L f := by
      change OrbitOver.mk L ((inductionRestrictionMapsEquiv H L)
        ((inductionRestrictionMapsEquiv H L).symm f)) = OrbitOver.mk L f
      rw [Equiv.apply_symm_apply]
    exact ⟨b, ⟨eqToIso h⟩⟩

instance commaRestriction_equivalence : (commaRestriction H T).IsEquivalence where

def inductionCommaEquivalence :
    InductionComma H T ≌ OrbitOver H (G ⧸ T.obj.subgroup) :=
  (commaRestriction H T).asEquivalence

def orbitOverProjection : OrbitOver H (G ⧸ T.obj.subgroup) ⥤ Orbit H where
  obj a := ⟨a.stabilizer⟩
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

universe w z
variable {C : Type w} [Category.{z} C] [HasColimitsOfSize.{u,u} C]

def inductionKanObjColimit (F : Orbit H ⥤ C) :
    ((Orbit.induceFinite H).leftKanExtension F).obj T ≅
      colimit (orbitTerminalSection (G := H) (S := G ⧸ T.obj.subgroup) ⋙
        orbitOverProjection H T ⋙ F) := by
  haveI : (commaRestriction H T).Final := inferInstance
  exact (Orbit.induceFinite H).leftKanExtensionObjIsoColimit F T ≪≫
    Functor.Final.colimitIso (commaRestriction H T) (orbitOverProjection H T ⋙ F) ≪≫
      (Functor.Final.colimitIso (orbitTerminalSection (G := H) (S := G ⧸ T.obj.subgroup))
        (orbitOverProjection H T ⋙ F)).symm

def inductionKanColimit (F : Orbit H ⥤ C) :
    colimit ((Orbit.induceFinite H).leftKanExtension F) ≅ F.obj (Orbit.terminal H) :=
  ((Orbit.induceFinite H).leftKanExtension F).colimitIsoOfIsLeftKanExtension
    ((Orbit.induceFinite H).leftKanExtensionUnit F) ≪≫
      IsColimit.coconePointUniqueUpToIso (colimit.isColimit F)
        (colimitOfDiagramTerminal Orbit.terminalIsTerminal F)

end Induction

end OrbitOver

end Novikov
