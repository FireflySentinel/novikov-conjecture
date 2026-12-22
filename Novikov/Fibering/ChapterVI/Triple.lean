module

public import Novikov.Fibering.Splitting

@[expose] public section

noncomputable section

open Set Function Topology OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.LefschetzDuality

namespace Novikov.Fibering

universe u

section Pair

variable {X : Type u} [TopologicalSpace X] (U V : Set X)

def pairSub : Subcomplex (supportedComplex ℤ V).complex where
  chains n := (supportedIn ℤ U n).comap ((supportedComplex ℤ V).inclusion.f n)
  d_mem _ _ h := (supportedComplex ℤ U).d_mem h

abbrev pairComplex := (pairSub U V).quotientComplex

def tripleIncl : ChainMap (pairComplex U V) (Relative.complex ℤ U) :=
  Subcomplex.quotientMap (A := pairSub U V) (F := supportedComplex ℤ U)
    (f := (supportedComplex ℤ V).inclusion) (fun _ => le_rfl)

variable {U V}

def tripleProj (h : U ⊆ V) : ChainMap (Relative.complex ℤ U) (Relative.complex ℤ V) :=
  Relative.inducedMap ℤ U V (ContinuousMap.id X) h

theorem tripleProj_mk (h : U ⊆ V) (n : ℕ) (x : Chains ℤ X n) :
    (tripleProj h).f n (Submodule.Quotient.mk x) = Submodule.Quotient.mk x :=
  congrArg Submodule.Quotient.mk (push_id ℤ n x)

theorem tripleShortExact (h : U ⊆ V) : ShortExact (tripleIncl U V) (tripleProj h) := by
  refine ⟨fun n => ?_, fun n => ?_, fun n => ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    have hx : x.1 ∈ supportedIn ℤ U n := (Submodule.Quotient.mk_eq_zero _).1 hz
    exact (Submodule.Quotient.mk_eq_zero _).2 hx
  · intro z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact ⟨Submodule.Quotient.mk x, tripleProj_mk h n x⟩
  · intro z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    constructor
    · intro hz
      have hx : x ∈ supportedIn ℤ V n :=
        (Submodule.Quotient.mk_eq_zero _).1 ((tripleProj_mk h n x).symm.trans hz)
      exact ⟨Submodule.Quotient.mk ⟨x, hx⟩, rfl⟩
    · rintro ⟨y, hy⟩
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      refine hy ▸ (tripleProj_mk h n _).trans ((Submodule.Quotient.mk_eq_zero _).2 ?_)
      exact y.2

end Pair

section Map

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {U V : Set X} {U' V' : Set Y} {U'' V'' : Set Z}

def supportedMap (p : C(X, Y)) (h : MapsTo p V V') :
    ChainMap (supportedComplex ℤ V).complex (supportedComplex ℤ V').complex where
  f n := (push ℤ p n).restrict (fun _ hx => push_supportedIn ℤ p h n hx)
  comm n x := Subtype.ext ((OAI.Topology.SingularHomology.inducedMap ℤ p).comm n x.1)

def pairMap (p : C(X, Y)) (hU : MapsTo p U U') (hV : MapsTo p V V') :
    ChainMap (pairComplex U V) (pairComplex U' V') :=
  Subcomplex.quotientMap (A := pairSub U V) (F := pairSub U' V') (f := supportedMap p hV)
    (fun n _ hx => push_supportedIn ℤ p hU n hx)

theorem tripleIncl_natural (p : C(X, Y)) (hU : MapsTo p U U') (hV : MapsTo p V V') :
    (tripleIncl U' V').comp (pairMap p hU hV) =
      (Relative.inducedMap ℤ U U' p hU).comp (tripleIncl U V) := by
  apply ChainMap.ext
  funext n
  exact Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)

theorem tripleProj_natural (h : U ⊆ V) (h' : U' ⊆ V') (p : C(X, Y)) (hU : MapsTo p U U')
    (hV : MapsTo p V V') :
    (tripleProj h').comp (Relative.inducedMap ℤ U U' p hU) =
      (Relative.inducedMap ℤ V V' p hV).comp (tripleProj h) := by
  apply ChainMap.ext
  funext n
  refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
  exact (tripleProj_mk h' n (push ℤ p n x)).trans
    (congrArg ((Relative.inducedMap ℤ V V' p hV).f n) (tripleProj_mk h n x)).symm

theorem pairMap_comp (p : C(X, Y)) (q : C(Y, Z)) (r : C(X, Z)) (e : r = q.comp p)
    (hpU : MapsTo p U U') (hpV : MapsTo p V V') (hqU : MapsTo q U' U'')
    (hqV : MapsTo q V' V'') (hU : MapsTo r U U'') (hV : MapsTo r V V'') :
    pairMap r hU hV = (pairMap q hqU hqV).comp (pairMap p hpU hpV) := by
  subst e
  apply ChainMap.ext
  funext n
  refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
  exact congrArg Submodule.Quotient.mk (Subtype.ext (push_comp ℤ p q n x.1).symm)

theorem pairMap_id (p : C(X, X)) (h : p = ContinuousMap.id X) (hU : MapsTo p U U)
    (hV : MapsTo p V V) : pairMap p hU hV = ChainMap.id (pairComplex U V) := by
  subst h
  apply ChainMap.ext
  funext n
  refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
  exact congrArg Submodule.Quotient.mk (Subtype.ext (push_id ℤ n x.1))

theorem relativeMap_comp (p : C(X, Y)) (q : C(Y, Z)) (r : C(X, Z)) (e : r = q.comp p)
    (hp : MapsTo p U U') (hq : MapsTo q U' U'') (h : MapsTo r U U'') :
    Relative.inducedMap ℤ U U'' r h =
      (Relative.inducedMap ℤ U' U'' q hq).comp (Relative.inducedMap ℤ U U' p hp) := by
  subst e
  apply ChainMap.ext
  funext n
  refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
  exact congrArg Submodule.Quotient.mk (push_comp ℤ p q n x).symm

end Map

section Nested

variable {X : Type u} [TopologicalSpace X] {U V W : Set X}

theorem subsingleton_pair_self (U : Set X) (n : ℕ) :
    Subsingleton ((pairComplex U U).Homology n) := by
  have h : Subsingleton ((pairComplex U U).M n) := by
    refine subsingleton_of_forall_eq 0 fun z => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact (Submodule.Quotient.mk_eq_zero _).2 x.2
  refine subsingleton_of_forall_eq 0 fun z => ?_
  obtain ⟨c, hc, rfl⟩ := (pairComplex U U).exists_representative n z
  refine ((pairComplex U U).cycleClass_eq_zero_iff hc).2 ?_
  rw [Subsingleton.elim c 0]
  exact Submodule.zero_mem _

theorem nestedShortExact (h : U ⊆ V) (h' : V ⊆ W) :
    ShortExact (pairMap (U := U) (V := V) (U' := U) (V' := W) (ContinuousMap.id X)
        (mapsTo_id U) h')
      (pairMap (U := U) (V := W) (U' := V) (V' := W) (ContinuousMap.id X) h (mapsTo_id W)) := by
  have hid (n : ℕ) (x : Chains ℤ X n) : push ℤ (ContinuousMap.id X) n x = x := push_id ℤ n x
  have e₁ (n : ℕ) (x : (supportedComplex ℤ V).complex.M n) :
      (pairMap (U := U) (V := V) (U' := U) (V' := W) (ContinuousMap.id X) (mapsTo_id U) h').f n
        (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨x.1, supportedComplex_mono h' n x.2⟩ :=
    congrArg Submodule.Quotient.mk (Subtype.ext (hid n x.1))
  have e₂ (n : ℕ) (x : (supportedComplex ℤ W).complex.M n) :
      (pairMap (U := U) (V := W) (U' := V) (V' := W) (ContinuousMap.id X) h (mapsTo_id W)).f n
        (Submodule.Quotient.mk x) = Submodule.Quotient.mk x :=
    congrArg Submodule.Quotient.mk (Subtype.ext (hid n x.1))
  refine ⟨fun n => ?_, fun n => ?_, fun n => ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    have hx : x.1 ∈ supportedIn ℤ U n :=
      (Submodule.Quotient.mk_eq_zero ((pairSub U W).chains n)).1 ((e₁ n x).symm.trans hz)
    exact (Submodule.Quotient.mk_eq_zero _).2 hx
  · intro z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact ⟨Submodule.Quotient.mk x, e₂ n x⟩
  · intro z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    constructor
    · intro hz
      have hx : x.1 ∈ supportedIn ℤ V n :=
        (Submodule.Quotient.mk_eq_zero ((pairSub V W).chains n)).1 ((e₂ n x).symm.trans hz)
      exact ⟨Submodule.Quotient.mk ⟨x.1, hx⟩, e₁ n ⟨x.1, hx⟩⟩
    · rintro ⟨y, hy⟩
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [← hy, e₁]
      exact (e₂ n _).trans ((Submodule.Quotient.mk_eq_zero _).2 y.2)

end Nested

namespace CircleCover

variable {k : ℕ} {M : Novikov.SmoothCobordism.CompactManifold.{u} (manifoldModel (k + 1))}
  {f : C(M, Circle)} (C : CircleCover f)

def PH (U V : Set C.total) (_ : C.Invariant U) (_ : C.Invariant V) (n : ℕ) : Type u :=
  (pairComplex U V).Homology n

instance (U V : Set C.total) (hU : C.Invariant U) (hV : C.Invariant V) (n : ℕ) :
    AddCommGroup (C.PH U V hU hV n) :=
  inferInstanceAs (AddCommGroup ((pairComplex U V).Homology n))

def pairEnd (U V : Set C.total) (hU : C.Invariant U) (hV : C.Invariant V) (n : ℕ) :
    C.G →* Module.End ℤ ((pairComplex U V).Homology n) where
  toFun g := (pairMap (translate C.group (g : C.group)) (hU.mapsTo g) (hV.mapsTo g)).homologyMap n
  map_one' := by
    rw [pairMap_id _ (ContinuousMap.ext fun x => one_smul C.group x), ChainMap.homologyMap_id]
    rfl
  map_mul' g h := by
    rw [pairMap_comp (translate C.group (h : C.group)) (translate C.group (g : C.group))
      (translate C.group ((g * h : C.G) : C.group))
      (ContinuousMap.ext fun x => mul_smul (g : C.group) (h : C.group) x)
      (hU.mapsTo h) (hV.mapsTo h) (hU.mapsTo g) (hV.mapsTo g), ChainMap.homologyMap_comp]
    rfl

def pairAlgebraAction (U V : Set C.total) (hU : C.Invariant U) (hV : C.Invariant V) (n : ℕ) :
    C.Ring →ₐ[ℤ] Module.End ℤ ((pairComplex U V).Homology n) :=
  MonoidAlgebra.lift ℤ (Module.End ℤ ((pairComplex U V).Homology n)) C.G (C.pairEnd U V hU hV n)

instance (U V : Set C.total) (hU : C.Invariant U) (hV : C.Invariant V) (n : ℕ) :
    Module C.Ring (C.PH U V hU hV n) :=
  show Module C.Ring ((pairComplex U V).Homology n) from
    Module.compHom _ (C.pairAlgebraAction U V hU hV n).toRingHom

theorem twist_single (γ : C.group) (g : C.G) (n : ℤ) :
    C.twist γ (MonoidAlgebra.single g n) = MonoidAlgebra.single (C.conj γ g) n := by
  change MonoidAlgebra.mapDomain (C.conj γ).toMonoidHom (MonoidAlgebra.single g n) = _
  rw [MonoidAlgebra.mapDomain_single]
  rfl

theorem lift_twist {P Q : Type*} [AddCommGroup P] [AddCommGroup Q] (ρ : C.G →* Module.End ℤ P)
    (σ : C.G →* Module.End ℤ Q) (φ : P →ₗ[ℤ] Q) (γ : C.group)
    (h : ∀ g x, φ (ρ g x) = σ (C.conj γ g) (φ x)) (a : C.Ring) (x : P) :
    φ (MonoidAlgebra.lift ℤ (Module.End ℤ P) C.G ρ a x) =
      MonoidAlgebra.lift ℤ (Module.End ℤ Q) C.G σ (C.twist γ a) (φ x) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero (C.twist γ), map_zero, LinearMap.zero_apply,
      LinearMap.zero_apply, map_zero]
  | add a b ha hb =>
    rw [map_add, map_add (C.twist γ), map_add, LinearMap.add_apply, LinearMap.add_apply,
      map_add, ha, hb]
  | single g n =>
    rw [twist_single, MonoidAlgebra.lift_single, MonoidAlgebra.lift_single,
      LinearMap.smul_apply, LinearMap.smul_apply, map_zsmul, h]

theorem lift_comm {P Q : Type*} [AddCommGroup P] [AddCommGroup Q] (ρ : C.G →* Module.End ℤ P)
    (σ : C.G →* Module.End ℤ Q) (φ : P →ₗ[ℤ] Q) (h : ∀ g x, φ (ρ g x) = σ g (φ x))
    (a : C.Ring) (x : P) :
    φ (MonoidAlgebra.lift ℤ (Module.End ℤ P) C.G ρ a x) =
      MonoidAlgebra.lift ℤ (Module.End ℤ Q) C.G σ a (φ x) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  | add a b ha hb =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hb]
  | single g n =>
    rw [MonoidAlgebra.lift_single, MonoidAlgebra.lift_single, LinearMap.smul_apply,
      LinearMap.smul_apply, map_zsmul, h]

variable {U V : Set C.total} (hU : C.Invariant U) (hV : C.Invariant V)

theorem tripleIncl_equivariant (n : ℕ) (g : C.G) (x : (pairComplex U V).Homology n) :
    (tripleIncl U V).homologyMap n (C.pairEnd U V hU hV n g x) =
      C.representation U hU n g ((tripleIncl U V).homologyMap n x) := by
  have h := congrArg (fun φ => φ.homologyMap n)
    (tripleIncl_natural (translate C.group (g : C.group)) (hU.mapsTo g) (hV.mapsTo g))
  simp only [ChainMap.homologyMap_comp] at h
  exact LinearMap.congr_fun h x

def inclH (n : ℕ) : C.PH U V hU hV n →ₗ[C.Ring] C.H U hU n where
  toFun := (tripleIncl U V).homologyMap n
  map_add' x y := map_add ((tripleIncl U V).homologyMap n) x y
  map_smul' a x := C.lift_comm (C.pairEnd U V hU hV n) (C.representation U hU n)
    ((tripleIncl U V).homologyMap n) (C.tripleIncl_equivariant hU hV n) a x

theorem tripleProj_equivariant (h : U ⊆ V) (n : ℕ) (g : C.G)
    (x : (Relative.complex ℤ U).Homology n) :
    (tripleProj h).homologyMap n (C.representation U hU n g x) =
      C.representation V hV n g ((tripleProj h).homologyMap n x) := by
  have e := congrArg (fun φ => φ.homologyMap n)
    (tripleProj_natural h h (translate C.group (g : C.group)) (hU.mapsTo g) (hV.mapsTo g))
  simp only [ChainMap.homologyMap_comp] at e
  exact LinearMap.congr_fun e x

def projH (h : U ⊆ V) (n : ℕ) : C.H U hU n →ₗ[C.Ring] C.H V hV n where
  toFun := (tripleProj h).homologyMap n
  map_add' x y := map_add ((tripleProj h).homologyMap n) x y
  map_smul' a x := C.lift_comm (C.representation U hU n) (C.representation V hV n)
    ((tripleProj h).homologyMap n) (C.tripleProj_equivariant hU hV h n) a x

theorem connecting_equivariant (h : U ⊆ V) (n : ℕ) (g : C.G)
    (x : (Relative.complex ℤ V).Homology (n + 1)) :
    (tripleShortExact h).connecting n (C.representation V hV (n + 1) g x) =
      C.pairEnd U V hU hV n g ((tripleShortExact h).connecting n x) := by
  have e := (tripleShortExact h).connecting_natural (tripleShortExact h)
    (a := pairMap (translate C.group (g : C.group)) (hU.mapsTo g) (hV.mapsTo g))
    (b := Relative.inducedMap ℤ U U (translate C.group (g : C.group)) (hU.mapsTo g))
    (c := Relative.inducedMap ℤ V V (translate C.group (g : C.group)) (hV.mapsTo g))
    (tripleIncl_natural _ _ _) (tripleProj_natural h h _ _ _) n
  exact LinearMap.congr_fun e x

def boundaryH (h : U ⊆ V) (n : ℕ) : C.H V hV (n + 1) →ₗ[C.Ring] C.PH U V hU hV n where
  toFun := (tripleShortExact h).connecting n
  map_add' x y := map_add ((tripleShortExact h).connecting n) x y
  map_smul' a x := C.lift_comm (C.representation V hV (n + 1)) (C.pairEnd U V hU hV n)
    ((tripleShortExact h).connecting n) (C.connecting_equivariant hU hV h n) a x

theorem exact_boundary_incl (h : U ⊆ V) (n : ℕ) :
    Exact (C.boundaryH hU hV h n) (C.inclH hU hV n) :=
  (tripleShortExact h).exact_left n

theorem exact_incl_proj (h : U ⊆ V) (n : ℕ) : Exact (C.inclH hU hV n) (C.projH hU hV h n) :=
  (tripleShortExact h).exact_middle n

theorem exact_proj_boundary (h : U ⊆ V) (n : ℕ) :
    Exact (C.projH hU hV h (n + 1)) (C.boundaryH hU hV h n) :=
  (tripleShortExact h).exact_right n

theorem subsingleton_H_of_triple (h : U ⊆ V) (n : ℕ) [Subsingleton (C.PH U V hU hV n)]
    [Subsingleton (C.H V hV n)] : Subsingleton (C.H U hU n) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, rfl⟩ := (C.exact_incl_proj hU hV h n x).1 (Subsingleton.elim _ _)
  rw [Subsingleton.elim y 0, map_zero]

variable {U' V' : Set C.total} (hU' : C.Invariant U') (hV' : C.Invariant V') (γ : C.group)
  (mU : MapsTo (translate C.group γ) U U') (mV : MapsTo (translate C.group γ) V V')

theorem translate_conj (g : C.G) :
    (translate (E := C.total) C.group γ).comp (translate C.group (g : C.group)) =
      (translate C.group (C.conj γ g : C.group)).comp (translate C.group γ) :=
  ContinuousMap.ext fun x => by
    change γ • (g : C.group) • x = (C.conj γ g : C.group) • γ • x
    rw [← mul_smul, ← mul_smul, C.coe_conj, inv_mul_cancel_right]

theorem pairShift_equivariant (n : ℕ) (g : C.G) (x : (pairComplex U V).Homology n) :
    (pairMap (translate C.group γ) mU mV).homologyMap n (C.pairEnd U V hU hV n g x) =
      C.pairEnd U' V' hU' hV' n (C.conj γ g)
        ((pairMap (translate C.group γ) mU mV).homologyMap n x) := by
  have mU' : MapsTo ((translate C.group γ).comp (translate C.group (g : C.group))) U U' :=
    fun y hy => mU (hU.mapsTo g hy)
  have mV' : MapsTo ((translate C.group γ).comp (translate C.group (g : C.group))) V V' :=
    fun y hy => mV (hV.mapsTo g hy)
  have h₁ := pairMap_comp _ _ _ rfl (hU.mapsTo g) (hV.mapsTo g) mU mV mU' mV'
  have h₂ := pairMap_comp _ _ _ (C.translate_conj γ g) mU mV (hU'.mapsTo (C.conj γ g))
    (hV'.mapsTo (C.conj γ g)) mU' mV'
  have h := congrArg (fun φ => φ.homologyMap n) (h₁.symm.trans h₂)
  simp only [ChainMap.homologyMap_comp] at h
  exact LinearMap.congr_fun h x

def pairShift (n : ℕ) : C.PH U V hU hV n →ₛₗ[C.twist γ] C.PH U' V' hU' hV' n where
  toFun := (pairMap (translate C.group γ) mU mV).homologyMap n
  map_add' x y := map_add ((pairMap (translate C.group γ) mU mV).homologyMap n) x y
  map_smul' a x := C.lift_twist (C.pairEnd U V hU hV n) (C.pairEnd U' V' hU' hV' n)
    ((pairMap (translate C.group γ) mU mV).homologyMap n) γ
    (C.pairShift_equivariant hU hV hU' hV' γ mU mV n) a x

include hU hU' in
theorem relShift_equivariant (n : ℕ) (g : C.G) (x : (Relative.complex ℤ U).Homology n) :
    (Relative.inducedMap ℤ U U' (translate C.group γ) mU).homologyMap n
        (C.representation U hU n g x) =
      C.representation U' hU' n (C.conj γ g)
        ((Relative.inducedMap ℤ U U' (translate C.group γ) mU).homologyMap n x) := by
  have mU' : MapsTo ((translate C.group γ).comp (translate C.group (g : C.group))) U U' :=
    fun y hy => mU (hU.mapsTo g hy)
  have h₁ := relativeMap_comp _ _ _ rfl (hU.mapsTo g) mU mU'
  have h₂ := relativeMap_comp _ _ _ (C.translate_conj γ g) mU (hU'.mapsTo (C.conj γ g)) mU'
  have h := congrArg (fun φ => φ.homologyMap n) (h₁.symm.trans h₂)
  simp only [ChainMap.homologyMap_comp] at h
  exact LinearMap.congr_fun h x

def relShift (n : ℕ) : C.H U hU n →ₛₗ[C.twist γ] C.H U' hU' n where
  toFun := (Relative.inducedMap ℤ U U' (translate C.group γ) mU).homologyMap n
  map_add' x y := map_add ((Relative.inducedMap ℤ U U' (translate C.group γ) mU).homologyMap n) x y
  map_smul' a x := C.lift_twist (C.representation U hU n) (C.representation U' hU' n)
    ((Relative.inducedMap ℤ U U' (translate C.group γ) mU).homologyMap n) γ
    (C.relShift_equivariant hU hU' γ mU n) a x

theorem inclH_pairShift (n : ℕ) (x : C.PH U V hU hV n) :
    C.inclH hU' hV' n (C.pairShift hU hV hU' hV' γ mU mV n x) =
      C.relShift hU hU' γ mU n (C.inclH hU hV n x) := by
  have h := congrArg (fun φ => φ.homologyMap n)
    (tripleIncl_natural (translate C.group γ) mU mV)
  simp only [ChainMap.homologyMap_comp] at h
  exact LinearMap.congr_fun h x

theorem boundaryH_relShift (h : U ⊆ V) (h' : U' ⊆ V') (n : ℕ) (x : C.H V hV (n + 1)) :
    C.boundaryH hU' hV' h' n (C.relShift hV hV' γ mV (n + 1) x) =
      C.pairShift hU hV hU' hV' γ mU mV n (C.boundaryH hU hV h n x) := by
  have e := (tripleShortExact h).connecting_natural (tripleShortExact h')
    (a := pairMap (translate C.group γ) mU mV)
    (b := Relative.inducedMap ℤ U U' (translate C.group γ) mU)
    (c := Relative.inducedMap ℤ V V' (translate C.group γ) mV)
    (tripleIncl_natural _ _ _) (tripleProj_natural h h' _ _ _) n
  exact LinearMap.congr_fun e x

theorem subsingleton_H_of_triple_zero (h : U ⊆ V) [Subsingleton (C.H U hU 0)] :
    Subsingleton (C.H V hV 0) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, rfl⟩ := (tripleShortExact h).surjective_zero x
  have hy : (y : C.H U hU 0) = 0 := Subsingleton.elim (α := C.H U hU 0) _ _
  exact (congrArg _ hy).trans (map_zero ((tripleProj h).homologyMap 0))

theorem subsingleton_H_of_triple_succ (h : U ⊆ V) (n : ℕ) [Subsingleton (C.H U hU (n + 1))]
    [Subsingleton (C.PH U V hU hV n)] : Subsingleton (C.H V hV (n + 1)) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, rfl⟩ := (C.exact_proj_boundary hU hV h n x).1 (Subsingleton.elim _ _)
  rw [Subsingleton.elim y 0, map_zero]

def pairInc (hUU : U ⊆ U') (hVV : V ⊆ V') (n : ℕ) :
    C.PH U V hU hV n →ₗ[C.Ring] C.PH U' V' hU' hV' n where
  toFun := (pairMap (ContinuousMap.id C.total) hUU hVV).homologyMap n
  map_add' x y := map_add ((pairMap (ContinuousMap.id C.total) hUU hVV).homologyMap n) x y
  map_smul' a x := C.lift_comm (C.pairEnd U V hU hV n) (C.pairEnd U' V' hU' hV' n)
    ((pairMap (ContinuousMap.id C.total) hUU hVV).homologyMap n) (fun g y => by
      have mU : MapsTo (translate C.group (g : C.group)) U U' := fun z hz => hUU (hU.mapsTo g hz)
      have mV : MapsTo (translate C.group (g : C.group)) V V' := fun z hz => hVV (hV.mapsTo g hz)
      have h₁ := pairMap_comp _ _ (translate C.group (g : C.group))
        (ContinuousMap.id_comp _).symm (hU.mapsTo g) (hV.mapsTo g) hUU hVV mU mV
      have h₂ := pairMap_comp _ _ (translate C.group (g : C.group))
        (ContinuousMap.comp_id _).symm hUU hVV (hU'.mapsTo g) (hV'.mapsTo g) mU mV
      have h := congrArg (fun φ => φ.homologyMap n) (h₁.symm.trans h₂)
      simp only [ChainMap.homologyMap_comp] at h
      exact LinearMap.congr_fun h y) a x

theorem pairInc_inclH (hUU : U ⊆ U') (hVV : V ⊆ V') (n : ℕ) (x : C.PH U V hU hV n) :
    C.inclH hU' hV' n (C.pairInc hU hV hU' hV' hUU hVV n x) =
      C.projH hU hU' hUU n (C.inclH hU hV n x) := by
  have h := congrArg (fun φ => φ.homologyMap n)
    (tripleIncl_natural (ContinuousMap.id C.total) hUU hVV)
  simp only [ChainMap.homologyMap_comp] at h
  exact LinearMap.congr_fun h x

end CircleCover

end Novikov.Fibering
