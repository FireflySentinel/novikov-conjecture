module

public import Novikov.RelativeAssembly
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Novikov.AlgebraicOrbitIsotropy
public import Novikov.RelativeAssemblyConstant

@[expose] public section

noncomputable section

open CategoryTheory Opposite AlgebraicTopology HomologicalComplex
open scoped Classical Simplicial TensorProduct DirectSum

namespace Novikov

universe u

section FixedOrbitComparison

variable {G : Type u} [Group G] (g : G)

abbrev elementCentralizer := Subgroup.centralizer ({g} : Set G)

abbrev fixedCoset (H : Subgroup G) := {x : G ⧸ H // g • x = x}

instance fixedCoset_mulAction (H : Subgroup G) : MulAction (elementCentralizer g) (fixedCoset g H) where
  smul h x := ⟨(h:G) • x.val,by
    have hc := Subgroup.mem_centralizer_iff.mp h.property g (Set.mem_singleton g)
    rw [←mul_smul,hc,mul_smul,x.property]⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul h k x := Subtype.ext (mul_smul (h:G) (k:G) x.val)

variable (P : ObjectProperty (Orbit G))

@[reducible] def fixedOrbitPoints : P.FullSubcategory ⥤ Type u where
  obj K := fixedCoset g K.obj.subgroup
  map {K L} f := TypeCat.ofHom fun x =>
    let φ : (G ⧸ K.obj.subgroup) →[G] (G ⧸ L.obj.subgroup) := f.hom
    ⟨φ x.val,by rw [←map_smul,x.property]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance fixedOrbitPoints_mulAction (K : P.FullSubcategory) :
    MulAction (elementCentralizer g) ((fixedOrbitPoints g P).obj K) :=
  inferInstanceAs (MulAction (elementCentralizer g) (fixedCoset g K.obj.subgroup))

instance fixedOrbitPoints_equivariant :
    EquivariantPointFunctor (G:=elementCentralizer g) (fixedOrbitPoints g P) where
  map_smul {c d} f h x := Subtype.ext
    (map_smul (show (G ⧸ c.obj.subgroup) →[G] (G ⧸ d.obj.subgroup) from f.hom) (h:G) x.val)

theorem fixedCoset_zpowers_smul {H : Subgroup G} (x : fixedCoset g H)
    (h : G) (hh : h ∈ Subgroup.zpowers g) : h • x.val = x.val :=
  (Subgroup.zpowers_le.mpr x.property : Subgroup.zpowers g ≤ MulAction.stabilizer G x.val) hh

theorem fixedCoset_base : g • ((1:G) : G ⧸ Subgroup.zpowers g) = ((1:G) : G ⧸ Subgroup.zpowers g) := by
  change g ∈ MulAction.stabilizer G ((1:G) : G ⧸ Subgroup.zpowers g)
  rw [MulAction.stabilizer_quotient]
  exact Subgroup.mem_zpowers g

abbrev PointedFixedOrbit := (fixedOrbitPoints g P).Elements

def pointedCyclicOrbit (hP : P ⟨Subgroup.zpowers g⟩) : PointedFixedOrbit g P :=
  (fixedOrbitPoints g P).elementsMk ⟨⟨Subgroup.zpowers g⟩,hP⟩
    ⟨((1:G) : G ⧸ Subgroup.zpowers g),fixedCoset_base g⟩

def pointedCyclicOrbitTo (hP : P ⟨Subgroup.zpowers g⟩) (x : PointedFixedOrbit g P) :
    pointedCyclicOrbit g P hP ⟶ x where
  hom := ObjectProperty.homMk (mapFromFixedPoint (Subgroup.zpowers g) x.val.val
    (fixedCoset_zpowers_smul g x.val))
  map_val := Subtype.ext (one_smul G x.val.val)

def pointedCyclicOrbitIsInitial (hP : P ⟨Subgroup.zpowers g⟩) :
    Limits.IsInitial (pointedCyclicOrbit g P hP) :=
  Limits.IsInitial.ofUniqueHom (pointedCyclicOrbitTo g P hP) fun x f => by
    apply Functor.Elements.hom_ext
    apply ObjectProperty.hom_ext
    apply orbitMap_base_ext
    exact congrArg Subtype.val (f.map_val.trans (pointedCyclicOrbitTo g P hP x).map_val.symm)

theorem fixedOrbitPoints_finiteStabilizer
    (hf : ∀ K, P K → Finite K.subgroup)
    (K : P.FullSubcategory) (x : (fixedOrbitPoints g P).obj K) :
    Finite (MulAction.stabilizer (elementCentralizer g) x) := by
  let : Finite K.obj.subgroup := hf K.obj K.property
  let := finiteOrbitStabilizer G K.obj.subgroup x.val
  let f : MulAction.stabilizer (elementCentralizer g) x → MulAction.stabilizer G x.val :=
    fun h => ⟨h.val.val, congrArg Subtype.val h.property⟩
  exact Finite.of_injective f (fun a b h => Subtype.ext (Subtype.ext
    (congrArg (fun z : MulAction.stabilizer G x.val => z.val) h)))

theorem finiteCyclic_zpowers (hg : IsOfFinOrder g) :
    Orbit.FiniteCyclicOrbits G ⟨Subgroup.zpowers g⟩ :=
  ⟨hg.finite_zpowers,inferInstance⟩

variable {P} {Q : ObjectProperty (Orbit G)}

def fixedOrbitPointsInclusion (h : P ≤ Q) :
    fixedOrbitPoints g P ⟶ ObjectProperty.ιOfLE h ⋙ fixedOrbitPoints g Q where
  app _ := 𝟙 _
  naturality _ _ _ := rfl

theorem fixedOrbitPointsInclusion_equivariant (h : P ≤ Q) (c : P.FullSubcategory)
    (a : elementCentralizer g) (x : (fixedOrbitPoints g P).obj c) :
    (fixedOrbitPointsInclusion g h).app c (a • x) = a • (show (fixedOrbitPoints g Q).obj ((ObjectProperty.ιOfLE h).obj c) from
      (fixedOrbitPointsInclusion g h).app c x) := rfl

theorem fixedOrbitClassBarMap_quasiIso (hg : IsOfFinOrder g) :
    QuasiIso (orbitClassBarMap (G:=elementCentralizer g)
      (fixedOrbitPoints g (Orbit.FiniteCyclicOrbits G)) (fixedOrbitPoints g (Orbit.FiniteOrbits G))
      (ObjectProperty.ιOfLE (Orbit.finiteCyclic_le_finite G))
      (fixedOrbitPointsInclusion g (Orbit.finiteCyclic_le_finite G))
      (fixedOrbitPointsInclusion_equivariant g (Orbit.finiteCyclic_le_finite G))) :=
  orbitClassBarMap_quasiIso _ _ _ _ _
    (fixedOrbitPoints_finiteStabilizer g _ fun _ h => h.1)
    (fixedOrbitPoints_finiteStabilizer g _ fun _ h => h)
    _ (pointedCyclicOrbitIsInitial g _ (finiteCyclic_zpowers g hg))
    _ (pointedCyclicOrbitIsInitial g _ (Orbit.finiteCyclic_le_finite G _ (finiteCyclic_zpowers g hg)))

end FixedOrbitComparison

section FixedConjugacyFiber

variable {G : Type u} [Group G] (g : G) (H : Subgroup G)

def fixedCosetRepresentative (x : fixedCoset g H) : G := x.val.out

theorem fixedCosetRepresentative_spec (x : fixedCoset g H) :
    ((fixedCosetRepresentative g H x : G) : G ⧸ H) = x.val := Quotient.out_eq _

theorem fixedConjugate_mem (a : G) (ha : g • (a : G ⧸ H) = (a : G ⧸ H)) :
    a⁻¹ * g * a ∈ H := by
  rw [MulAction.Quotient.smul_coe,smul_eq_mul] at ha
  have h := (QuotientGroup.eq (s:=H)).mp ha.symm
  simpa only [mul_assoc] using h

def fixedConjugateAt (a : G) (ha : g • (a : G ⧸ H) = (a : G ⧸ H)) : H :=
  ⟨a⁻¹*g*a,fixedConjugate_mem g H a ha⟩

def fixedConjugate (x : fixedCoset g H) : H :=
  fixedConjugateAt g H (fixedCosetRepresentative g H x) (by
    rw [fixedCosetRepresentative_spec]
    exact x.property)

theorem fixedConjugateAt_conj (a b : G) (ha : g • (a : G ⧸ H) = (a : G ⧸ H))
    (hb : g • (b : G ⧸ H) = (b : G ⧸ H)) (h : (a : G ⧸ H) = (b : G ⧸ H)) :
    ConjClasses.mk (fixedConjugateAt g H a ha) = ConjClasses.mk (fixedConjugateAt g H b hb) := by
  have hk : b⁻¹*a ∈ H := (QuotientGroup.eq (s:=H)).mp h.symm
  rw [ConjClasses.mk_eq_mk_iff_isConj,isConj_iff]
  refine ⟨⟨b⁻¹*a,hk⟩,?_⟩
  apply Subtype.ext
  change (b⁻¹*a)*(a⁻¹*g*a)*(b⁻¹*a)⁻¹ = b⁻¹*g*b
  group

theorem fixedConjugate_spec (x : fixedCoset g H) (a : G)
    (ha : (a : G ⧸ H) = x.val) :
    ConjClasses.mk (fixedConjugate g H x) =
      ConjClasses.mk (fixedConjugateAt g H a (by rw [ha]; exact x.property)) :=
  fixedConjugateAt_conj g H _ _ _ _ ((fixedCosetRepresentative_spec g H x).trans ha.symm)

theorem fixedConjugate_map (x : fixedCoset g H) :
    ConjClasses.map H.subtype (ConjClasses.mk (fixedConjugate g H x)) = ConjClasses.mk g := by
  change ConjClasses.mk ((fixedConjugate g H x : H) : G) = ConjClasses.mk g
  rw [ConjClasses.mk_eq_mk_iff_isConj,isConj_iff]
  refine ⟨fixedCosetRepresentative g H x,?_⟩
  change fixedCosetRepresentative g H x *
    ((fixedCosetRepresentative g H x)⁻¹*g*fixedCosetRepresentative g H x) *
      (fixedCosetRepresentative g H x)⁻¹ = g
  group

theorem fixedConjugate_smul (a : elementCentralizer g) (x : fixedCoset g H) :
    ConjClasses.mk (fixedConjugate g H (a • x)) = ConjClasses.mk (fixedConjugate g H x) := by
  let b := fixedCosetRepresentative g H x
  have hb : ((b:G) : G ⧸ H) = x.val := fixedCosetRepresentative_spec g H x
  have hab : (((a:G)*b : G) : G ⧸ H) = (a • x).val := by
    change ((((a:G)*b : G) : G ⧸ H)) = (a:G) • x.val
    rw [← hb,MulAction.Quotient.smul_coe,smul_eq_mul]
  rw [fixedConjugate_spec g H (a • x) ((a:G)*b) hab,
    fixedConjugate_spec g H x b hb]
  congr 1
  apply Subtype.ext
  have hc := Subgroup.mem_centralizer_singleton_iff.mp a.property
  change ((a:G)*b)⁻¹*g*((a:G)*b) = b⁻¹*g*b
  calc
    _ = b⁻¹*((a:G)⁻¹*(g*(a:G)))*b := by group
    _ = b⁻¹*g*b := by rw [←hc]; group

abbrev ConjugacyFiber := {c : ConjClasses H // ConjClasses.map H.subtype c = ConjClasses.mk g}

def fixedCosetConjugacyFiber :
    actionOrbit (G:=elementCentralizer g) (X:=fixedCoset g H) → ConjugacyFiber g H :=
  Quotient.lift (fun x => ⟨ConjClasses.mk (fixedConjugate g H x),fixedConjugate_map g H x⟩) fun x y h => by
    obtain ⟨a,rfl⟩ := h
    exact Subtype.ext (fixedConjugate_smul g H a y)

theorem fixedCosetConjugacyFiber_surjective :
    Function.Surjective (fixedCosetConjugacyFiber g H) := by
  intro c
  obtain ⟨h,hc⟩ := Quotient.exists_rep c.val
  have hh : ConjClasses.map H.subtype (ConjClasses.mk h) = ConjClasses.mk g :=
    (congrArg (ConjClasses.map H.subtype) hc).trans c.property
  change ConjClasses.mk (h:G) = ConjClasses.mk g at hh
  rw [ConjClasses.mk_eq_mk_iff_isConj,isConj_iff] at hh
  obtain ⟨a,ha⟩ := hh
  have he : a⁻¹*g*a = h.val := by rw [←ha]; group
  have hfix : g • (a : G ⧸ H) = (a : G ⧸ H) := by
    rw [MulAction.Quotient.smul_coe,smul_eq_mul,eq_comm,QuotientGroup.eq]
    rw [←mul_assoc,he]
    exact h.property
  let x : fixedCoset g H := ⟨(a : G ⧸ H),hfix⟩
  refine ⟨⟦x⟧,Subtype.ext ?_⟩
  change ConjClasses.mk (fixedConjugate g H x) = c.val
  rw [fixedConjugate_spec g H x a rfl,←hc]
  exact congrArg ConjClasses.mk (Subtype.ext he)

theorem fixedCosetConjugacyFiber_injective :
    Function.Injective (fixedCosetConjugacyFiber g H) := by
  intro x y h
  revert h
  refine Quotient.inductionOn₂ x y ?_
  intro x y h
  change (⟨ConjClasses.mk (fixedConjugate g H x),_⟩ : ConjugacyFiber g H) =
    ⟨ConjClasses.mk (fixedConjugate g H y),_⟩ at h
  have hc := congrArg Subtype.val h
  rw [ConjClasses.mk_eq_mk_iff_isConj,isConj_iff] at hc
  obtain ⟨k,hk⟩ := hc
  let a := fixedCosetRepresentative g H x
  let b := fixedCosetRepresentative g H y
  have hk' : k.val * (a⁻¹*g*a) * k.val⁻¹ = b⁻¹*g*b := congrArg Subtype.val hk
  let c := a*k.val⁻¹*b⁻¹
  have hc' : c*g = g*c := by
    calc
      _ = a*k.val⁻¹*(b⁻¹*g*b)*b⁻¹ := by unfold c; group
      _ = a*k.val⁻¹*(k.val*(a⁻¹*g*a)*k.val⁻¹)*b⁻¹ := by rw [hk']
      _ = _ := by unfold c; group
  refine Quotient.sound ⟨⟨c,Subgroup.mem_centralizer_singleton_iff.mpr hc'⟩,Subtype.ext ?_⟩
  change c • y.val = x.val
  rw [←fixedCosetRepresentative_spec g H x,←fixedCosetRepresentative_spec g H y,
    MulAction.Quotient.smul_coe,smul_eq_mul]
  apply (QuotientGroup.eq (s:=H)).mpr
  have he : (c*b)⁻¹*a = k.val := by unfold c; group
  rw [he]
  exact k.property

def fixedCosetConjugacyFiberEquiv :
    actionOrbit (G:=elementCentralizer g) (X:=fixedCoset g H) ≃ ConjugacyFiber g H :=
  Equiv.ofBijective _ ⟨fixedCosetConjugacyFiber_injective g H,fixedCosetConjugacyFiber_surjective g H⟩

end FixedConjugacyFiber

section ConjugacyOrbitNaturality

variable {G : Type u} [Group G] {H K : Subgroup G} (f : (G ⧸ H) →[G] (G ⧸ K))

def fixedCosetMap (g : G) (x : fixedCoset g H) : fixedCoset g K :=
  ⟨f x.val,by rw [←map_smul,x.property]⟩

theorem fixedCosetMap_representative (g : G) (x : fixedCoset g H)
    (b : G) (hb : (b : G ⧸ H) = x.val) :
    ((b * algebraicOrbitMapLabel f : G) : G ⧸ K) = (fixedCosetMap f g x).val := by
  change ((b * algebraicOrbitMapLabel f : G) : G ⧸ K) = f x.val
  rw [←hb,←mul_one b,←smul_eq_mul b (1:G)]
  change ((b * 1 * algebraicOrbitMapLabel f : G) : G ⧸ K) = f (b • ((1:G) : G ⧸ H))
  rw [map_smul,←algebraicOrbitMapLabel_coset,MulAction.Quotient.smul_coe,smul_eq_mul,mul_one]

theorem fixedConjugate_natural (g : G) (x : fixedCoset g H) :
    ConjClasses.mk (fixedConjugate g K (fixedCosetMap f g x)) =
      ConjClasses.map (algebraicOrbitMapSubgroupHom f) (ConjClasses.mk (fixedConjugate g H x)) := by
  let b := fixedCosetRepresentative g H x
  have hb : ((b:G) : G ⧸ H) = x.val := fixedCosetRepresentative_spec g H x
  have hab := fixedCosetMap_representative f g x b hb
  rw [fixedConjugate_spec g K _ _ hab,fixedConjugate_spec g H x b hb]
  change ConjClasses.mk (fixedConjugateAt g K (b*algebraicOrbitMapLabel f) _) =
    ConjClasses.mk (algebraicOrbitMapSubgroupHom f (fixedConjugateAt g H b _))
  congr 1
  apply Subtype.ext
  change (b*algebraicOrbitMapLabel f)⁻¹*g*(b*algebraicOrbitMapLabel f) =
    (algebraicOrbitMapLabel f)⁻¹*(b⁻¹*g*b)*algebraicOrbitMapLabel f
  group

theorem algebraicOrbitMapConjClass_global (c : ConjClasses H) :
    ConjClasses.map K.subtype (ConjClasses.map (algebraicOrbitMapSubgroupHom f) c) =
      ConjClasses.map H.subtype c := by
  refine Quotient.inductionOn c ?_
  intro h
  change ConjClasses.mk ((algebraicOrbitMapLabel f)⁻¹*h.val*algebraicOrbitMapLabel f) =
    ConjClasses.mk h.val
  rw [ConjClasses.mk_eq_mk_iff_isConj,isConj_iff]
  refine ⟨algebraicOrbitMapLabel f,?_⟩
  group

end ConjugacyOrbitNaturality

section FiniteConjugacyClasses

variable (G : Type u) [Group G]

abbrev FiniteConjClass := {c : ConjClasses G // IsOfFinOrder c.out}

variable {G}

def finiteConjRepresentative (c : FiniteConjClass G) : G := c.val.out

theorem finiteConjRepresentative_class (c : FiniteConjClass G) :
    ConjClasses.mk (finiteConjRepresentative c) = c.val := Quotient.out_eq _

variable (H : Subgroup G)

theorem subgroupConjClass_finite [Finite H] (c : ConjClasses H) :
    IsOfFinOrder (ConjClasses.map H.subtype c).out := by
  refine Quotient.inductionOn c ?_
  intro h
  have hfin : IsOfFinOrder (h:G) := by
    obtain ⟨n,hn,hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite h)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,congrArg Subtype.val hpow⟩
  apply IsConj.isOfFinOrder _ hfin
  rw [←ConjClasses.mk_eq_mk_iff_isConj]
  exact (Quotient.out_eq (ConjClasses.map H.subtype (ConjClasses.mk h))).symm

abbrev FiniteConjugacyOrbit :=
  Σ c : FiniteConjClass G,
    actionOrbit (G:=elementCentralizer (finiteConjRepresentative c))
      (X:=fixedCoset (finiteConjRepresentative c) H)

def finiteConjugacyOrbitClass : FiniteConjugacyOrbit H → ConjClasses H :=
  fun z => (fixedCosetConjugacyFiberEquiv (finiteConjRepresentative z.1) H z.2).val

theorem finiteConjugacyOrbitClass_global (z : FiniteConjugacyOrbit H) :
    ConjClasses.map H.subtype (finiteConjugacyOrbitClass H z) = z.1.val :=
  (fixedCosetConjugacyFiberEquiv (finiteConjRepresentative z.1) H z.2).property.trans
    (finiteConjRepresentative_class z.1)

theorem finiteConjugacyOrbitClass_injective : Function.Injective (finiteConjugacyOrbitClass H) := by
  intro x y h
  have he : x.1 = y.1 := Subtype.ext ((finiteConjugacyOrbitClass_global H x).symm.trans
    ((congrArg (ConjClasses.map H.subtype) h).trans (finiteConjugacyOrbitClass_global H y)))
  obtain ⟨c,x⟩ := x
  obtain ⟨d,y⟩ := y
  change c=d at he
  subst d
  congr 1
  exact (fixedCosetConjugacyFiberEquiv (finiteConjRepresentative c) H).injective (Subtype.ext h)

theorem finiteConjugacyOrbitClass_surjective [Finite H] :
    Function.Surjective (finiteConjugacyOrbitClass H) := by
  intro c
  let d : FiniteConjClass G := ⟨ConjClasses.map H.subtype c,subgroupConjClass_finite H c⟩
  let e : ConjugacyFiber (finiteConjRepresentative d) H :=
    ⟨c,(finiteConjRepresentative_class d).symm⟩
  exact ⟨⟨d,(fixedCosetConjugacyFiberEquiv (finiteConjRepresentative d) H).symm e⟩,
    congrArg Subtype.val ((fixedCosetConjugacyFiberEquiv (finiteConjRepresentative d) H).apply_symm_apply e)⟩

def finiteConjugacyOrbitEquiv [Finite H] : FiniteConjugacyOrbit H ≃ ConjClasses H :=
  Equiv.ofBijective _ ⟨finiteConjugacyOrbitClass_injective H,finiteConjugacyOrbitClass_surjective H⟩

end FiniteConjugacyClasses

end Novikov
