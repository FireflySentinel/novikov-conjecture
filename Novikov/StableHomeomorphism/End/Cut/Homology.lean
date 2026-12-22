module

public import Novikov.SerreClass.CubeSingular
public import Novikov.SerreClass.HomotopyTorsion
public import Novikov.SerreClass.PropSix
public import Novikov.SerreClass.Sphere.Finite
public import Novikov.Fibering.Whitehead.Theorem
public import Novikov.LefschetzDuality.Statements
public import Novikov.HomotopySphere.EvenSurgery.Kronecker
public import Novikov.CollaredFundamentalClass
public import Novikov.CollarSign
public import OAI.Topology.SingularHomology.Excision

@[expose] public section

noncomputable section

open Set Function Topology Metric CategoryTheory HomologicalComplex
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Simplicial

namespace Novikov.EndCollar

universe u v

def HomologyBijective {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) : Prop :=
  ∀ n, Bijective (Homology.map ℤ f n)

namespace HomologyBijective

variable {A B C : Type u} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]

theorem comp {g : C(B, C)} {f : C(A, B)} (hg : HomologyBijective g) (hf : HomologyBijective f) :
    HomologyBijective (g.comp f) := fun n => by
  rw [Homology.map_comp]
  exact (hg n).comp (hf n)

theorem of_comp_right {g : C(B, C)} {f : C(A, B)} (h : HomologyBijective (g.comp f))
    (hf : HomologyBijective f) : HomologyBijective g := fun n => by
  have e := h n
  rw [Homology.map_comp] at e
  exact (Bijective.of_comp_iff _ (hf n)).mp e

theorem of_comp_left {g : C(B, C)} {f : C(A, B)} (h : HomologyBijective (g.comp f))
    (hg : HomologyBijective g) : HomologyBijective f := fun n => by
  have e := h n
  rw [Homology.map_comp] at e
  exact (Bijective.of_comp_iff' (hg n) _).mp e

theorem congr {f g : C(A, B)} (hf : HomologyBijective f) (h : f.Homotopic g) :
    HomologyBijective g := fun n => by
  rw [← Homology.map_eq_of_homotopic ℤ h]
  exact hf n

theorem of_inverse (f : C(A, B)) (g : C(B, A)) (h1 : (g.comp f).Homotopic (ContinuousMap.id A))
    (h2 : (f.comp g).Homotopic (ContinuousMap.id B)) : HomologyBijective f :=
  Homology.quasiIso_of_homotopy_inverse ℤ f g h1 h2

theorem of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv A B) : HomologyBijective e.toFun :=
  of_inverse e.toFun e.invFun e.left_inv e.right_inv

theorem of_homeomorph (e : A ≃ₜ B) : HomologyBijective (e : C(A, B)) :=
  of_homotopyEquiv e.toHomotopyEquiv

end HomologyBijective

section Complex

open OAI.Topology.SingularHomology

variable {R : Type} [CommRing R]

theorem exists_primitive_of_acyclic (C : OAI.Topology.SingularHomology.Complex.{u} R)
    (proj : ∀ n, Module.Projective R (C.M n)) (h : ∀ i, Subsingleton (C.Homology i)) (j : ℕ)
    (φ : C.M (j + 1) →ₗ[R] R) (cyc : ∀ z ∈ C.cycles (j + 1), φ z = 0) :
    ∃ ψ : C.M j →ₗ[R] R, ∀ c, ψ (C.d j c) = φ c := by
  have h0 : Module.Projective R (C.Homology 0) := by
    have := h 0
    have : Module.Free R (C.Homology 0) := Module.Free.of_subsingleton R _
    exact Module.Projective.of_free
  obtain ⟨t, ht⟩ := Novikov.HomotopySphere.EvenSurgery.exists_retraction_boundaries C (j + 1) h0
    (fun i _ _ => h i) j (Nat.lt_succ_self j)
  have : Module.Projective R (C.boundaries j) :=
    Module.Projective.of_split (C.boundaries j).subtype t (LinearMap.ext ht)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (C.d j).rangeRestrict LinearMap.id
    (C.d j).surjective_rangeRestrict
  have hs' : ∀ y : C.boundaries j, C.d j (s y) = y := fun y =>
    congrArg Subtype.val (LinearMap.congr_fun hs y)
  refine ⟨(φ.comp s).comp t, fun c => ?_⟩
  have e : t (C.d j c) = (C.d j).rangeRestrict c := ht ((C.d j).rangeRestrict c)
  change φ (s (t (C.d j c))) = φ c
  rw [e, ← sub_eq_zero, ← map_sub]
  refine cyc _ ?_
  refine (C.mem_cycles_succ j _).2 ?_
  rw [map_sub, hs']
  exact sub_self _

theorem eq_zero_of_acyclic_zero (C : OAI.Topology.SingularHomology.Complex.{u} R)
    (h : Subsingleton (C.Homology 0)) (φ : C.M 0 →ₗ[R] R) (hφ : ∀ b, φ (C.d 0 b) = 0) :
    φ = 0 := by
  refine LinearMap.ext fun x => ?_
  have hz : x ∈ C.cycles 0 := C.mem_cycles_zero x
  obtain ⟨b, hb⟩ := (C.cycleClass_eq_zero_iff hz).mp (h.elim _ _)
  rw [← hb]
  exact hφ b

end Complex

section Relative

variable {X : Type u} [TopologicalSpace X] (A : Set X)

theorem homologyBijective_inclusion_of_relative
    (h : ∀ i, Subsingleton ((Relative.complex ℤ A).Homology i)) :
    HomologyBijective (Chains.inclusion A) := by
  intro n
  have s : Bijective ((Chains.supportedComplex ℤ A).inclusion.homologyMap n) := by
    constructor
    · have ex := (Chains.supportedComplex ℤ A).shortExact.exact_left n
      refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
      obtain ⟨y, rfl⟩ := (ex x).mp hx
      have := h (n + 1)
      rw [Subsingleton.elim y 0, map_zero]
    · intro x
      have := h n
      exact ((Chains.supportedComplex ℤ A).shortExact.exact_middle n x).mp (Subsingleton.elim _ _)
  have e : ⇑(Homology.map ℤ (Chains.inclusion A) n) =
      (Chains.supportedComplex ℤ A).inclusion.homologyMap n ∘ Relative.subspaceEquiv ℤ A n :=
    funext fun x => (Relative.inclusion_subspaceEquiv ℤ A n x).symm
  rw [e]
  exact s.comp (Relative.subspaceEquiv ℤ A n).bijective

theorem relative_subsingleton_of_homologyBijective
    (h : HomologyBijective (Chains.inclusion A)) (i : ℕ) :
    Subsingleton ((Relative.complex ℤ A).Homology i) := by
  have s : ∀ n, Bijective ((Chains.supportedComplex ℤ A).inclusion.homologyMap n) := by
    intro n
    have e : ⇑(Homology.map ℤ (Chains.inclusion A) n) =
        (Chains.supportedComplex ℤ A).inclusion.homologyMap n ∘ Relative.subspaceEquiv ℤ A n :=
      funext fun x => (Relative.inclusion_subspaceEquiv ℤ A n x).symm
    have := h n
    rw [e] at this
    exact (Bijective.of_comp_iff _ (Relative.subspaceEquiv ℤ A n).bijective).mp this
  have E := (Chains.supportedComplex ℤ A).shortExact
  have proj : ∀ n (y : (singularComplex ℤ X).Homology n),
      (Chains.supportedComplex ℤ A).projection.homologyMap n y = 0 := by
    intro n y
    obtain ⟨y', rfl⟩ := (s n).2 y
    exact (E.exact_middle n _).mpr ⟨y', rfl⟩
  refine subsingleton_of_forall_eq 0 fun x => ?_
  cases i with
  | zero =>
    obtain ⟨y, rfl⟩ := E.surjective_zero x
    exact proj 0 y
  | succ n =>
    have c : E.connecting n x = 0 := by
      refine (s n).1 ?_
      rw [map_zero]
      exact (E.exact_left n _).mpr ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := (E.exact_right n x).mp c
    exact proj (n + 1) y

theorem exists_relative_section {R : Type} [CommRing R] (n : ℕ) :
    ∃ sec : (Relative.complex R A).M n →ₗ[R] Chains R X n, ∀ x : Chains R X n,
      (Chains.supportedComplex R A).projection.f n x =
          (Chains.supportedComplex R A).projection.f n
            (sec ((Chains.supportedComplex R A).projection.f n x)) ∧
        x - sec ((Chains.supportedComplex R A).projection.f n x) ∈ supportedIn R A n := by
  classical
  let filt : Chains R X n →ₗ[R] Chains R X n :=
    Chains.linearExtend fun sg => if range sg ⊆ A then 0 else generator sg
  have filtgen : ∀ sg, filt (generator sg) = if range sg ⊆ A then 0 else generator sg :=
    fun sg => Chains.linearExtend_generator _ _
  have kill : supportedIn R A n ≤ LinearMap.ker filt := by
    refine supported_le fun sg hsg => ?_
    change filt (generator sg) = 0
    rw [filtgen]
    exact ite_eq_left (range_subset_iff.mpr hsg)
  have diff : ∀ x : Chains R X n, x - filt x ∈ supportedIn R A n := by
    intro x
    induction x using Chains.induction with
    | z => simp
    | add x y hx hy =>
      rw [map_add, add_sub_add_comm]
      exact Submodule.add_mem _ hx hy
    | unit sg r =>
      rw [map_smul, ← smul_sub]
      refine Submodule.smul_mem _ _ ?_
      rw [filtgen]
      split_ifs with t
      · rw [sub_zero]
        exact generator_mem_supported fun u => t (mem_range_self u)
      · rw [sub_self]
        exact Submodule.zero_mem _
  let sec : (Relative.complex R A).M n →ₗ[R] Chains R X n := by
    exact (supportedIn R A n).liftQ filt kill
  exact ⟨sec, fun x => ⟨(Chains.supportedComplex R A).projection_eq_iff.mpr (diff x), diff x⟩⟩

theorem exists_cochain_of_relative_acyclic {R : Type} [CommRing R]
    (h : ∀ i, Subsingleton ((Relative.complex R A).Homology i)) (j : ℕ)
    (φ : Chains R X (j + 1) →ₗ[R] R) (hA : ∀ c ∈ supportedIn R A (j + 1), φ c = 0)
    (hφ : ∀ c, φ (Chains.boundary R (j + 1) c) = 0) :
    ∃ ψ : Chains R X j →ₗ[R] R, (∀ c ∈ supportedIn R A j, ψ c = 0) ∧
      ∀ c, φ c = ψ (Chains.boundary R j c) := by
  let P := (Chains.supportedComplex R A).projection
  have Ps : ∀ n, Surjective (P.f n) := (Chains.supportedComplex R A).shortExact.surjective
  have proj : ∀ n, Module.Projective R ((Relative.complex R A).M n) := by
    intro n
    obtain ⟨sec, hsec⟩ := exists_relative_section (R := R) A n
    have : Module.Projective R (Chains R X n) :=
      inferInstanceAs (Module.Projective R (SingularSimplex X n →₀ R))
    refine Module.Projective.of_split (M := Chains R X n) sec (P.f n) (LinearMap.ext fun y => ?_)
    obtain ⟨x, rfl⟩ := Ps n y
    exact (hsec x).1.symm
  obtain ⟨sec, hsec⟩ := exists_relative_section (R := R) A (j + 1)
  have val : ∀ c, φ (sec (P.f (j + 1) c)) = φ c := by
    intro c
    exact (sub_eq_zero.mp ((map_sub φ _ _).symm.trans (hA _ (hsec c).2))).symm
  have cyc : ∀ z ∈ (Relative.complex R A).cycles (j + 1), (φ.comp sec) z = 0 := by
    intro z hz
    have hz0 : (Relative.complex R A).cycleClass z hz = 0 := (h (j + 1)).elim _ _
    obtain ⟨b, hb⟩ := ((Relative.complex R A).cycleClass_eq_zero_iff hz).mp hz0
    obtain ⟨b', rfl⟩ := Ps _ b
    have e : (Relative.complex R A).d (j + 1) (P.f (j + 1 + 1) b') =
        P.f (j + 1) (Chains.boundary R (j + 1) b') := (P.comm (j + 1) b').symm
    refine (congrArg (φ.comp sec) (hb.symm.trans e)).trans ?_
    exact (val _).trans (hφ b')
  obtain ⟨ψ', key⟩ := exists_primitive_of_acyclic (Relative.complex R A) proj h j (φ.comp sec) cyc
  refine ⟨ψ'.comp (P.f j), fun c hc => ?_, fun c => ?_⟩
  · have : P.f j c = 0 := (Chains.supportedComplex R A).projection_eq_zero_iff.mpr hc
    exact (congrArg ψ' this).trans (map_zero ψ')
  · have e : (Relative.complex R A).d j (P.f (j + 1) c) = P.f j (Chains.boundary R j c) :=
      (P.comm j c).symm
    exact (val c).symm.trans ((key (P.f (j + 1) c)).symm.trans (congrArg ψ' e))

theorem eq_zero_of_relative_acyclic {R : Type} [CommRing R]
    (h : ∀ i, Subsingleton ((Relative.complex R A).Homology i))
    (φ : Chains R X 0 →ₗ[R] R) (hA : ∀ c ∈ supportedIn R A 0, φ c = 0)
    (hφ : ∀ c, φ (Chains.boundary R 0 c) = 0) : φ = 0 := by
  let P := (Chains.supportedComplex R A).projection
  have Ps : ∀ n, Surjective (P.f n) := (Chains.supportedComplex R A).shortExact.surjective
  obtain ⟨sec, hsec⟩ := exists_relative_section (R := R) A 0
  have val : ∀ c, φ (sec (P.f 0 c)) = φ c := by
    intro c
    exact (sub_eq_zero.mp ((map_sub φ _ _).symm.trans (hA _ (hsec c).2))).symm
  have bd : ∀ b, (φ.comp sec) ((Relative.complex R A).d 0 b) = 0 := by
    intro b
    obtain ⟨b', rfl⟩ := Ps _ b
    have e : (Relative.complex R A).d 0 (P.f 1 b') = P.f 0 (Chains.boundary R 0 b') :=
      (P.comm 0 b').symm
    exact (congrArg (φ.comp sec) e).trans ((val _).trans (hφ b'))
  have z := eq_zero_of_acyclic_zero (Relative.complex R A) (h 0) (φ.comp sec) bd
  refine LinearMap.ext fun c => ?_
  exact (val c).symm.trans (LinearMap.congr_fun z (P.f 0 c))

end Relative

section Comparison

open Novikov.Serre Novikov.Fibering.Whitehead

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]

theorem isHomologyIso_of_homologyBijective (f : C(A, B)) (h : HomologyBijective f) :
    IsHomologyIso f := by
  intro n
  let K := (singularFunctor ℤ).obj (TopCat.of A)
  let L := (singularFunctor ℤ).obj (TopCat.of B)
  let φ : K ⟶ L := (singularFunctor ℤ).map (TopCat.ofHom f)
  have nat : ∀ (m : ℕ) (x : Chains ℤ A m),
      φ.f m (toSingular m x) = toSingular (X := B) m (push ℤ f m x) := by
    intro m x
    have e : (φ.f m).hom ∘ₗ toSingular (X := A) m = toSingular (X := B) m ∘ₗ push ℤ f m := by
      refine Chains.hom_ext fun sg => ?_
      have one : ∀ {Z : Type} [TopologicalSpace Z] (t : SingularSimplex Z m),
          toSingular (X := Z) m (generator t : Chains ℤ Z m) = chain (singularSimplexOf t) := by
        intro Z _ t
        exact (Finsupp.linearCombination_single ℤ _ _).trans
          ((int_smul_eq_zsmul _ 1 _).trans (one_zsmul _))
      rw [LinearMap.comp_apply, LinearMap.comp_apply, push_generator, one, one]
      refine (singularFunctor_map_ι (R := ℤ) (TopCat.ofHom f) (singularSimplexOf sg)
        (ULift.up 1)).trans ?_
      refine congrArg chain ?_
      apply ((TopCat.of B).toSSetObjEquiv (Opposite.op ⦋m⦌)).injective
      rfl
    exact LinearMap.congr_fun e x
  have dK : ∀ (m : ℕ) (x : Chains ℤ A (m + 1)),
      K.d (m + 1) m (toSingular (m + 1) x) = toSingular m (Chains.boundary ℤ m x) :=
    fun m x => toSingular_boundary m x
  have dL : ∀ (m : ℕ) (x : Chains ℤ B (m + 1)),
      L.d (m + 1) m (toSingular (m + 1) x) = toSingular m (Chains.boundary ℤ m x) :=
    fun m x => toSingular_boundary m x
  have back : ∀ (m : ℕ) (w : K.X m), toSingular m (ofSingular m w) = w :=
    fun m w => toSingular_ofSingular m w
  have backL : ∀ (m : ℕ) (w : L.X m), toSingular m (ofSingular m w) = w :=
    fun m w => toSingular_ofSingular m w
  have inj : ∀ (X : Type) [TopologicalSpace X] (m : ℕ),
      Injective (toSingular (X := X) (R := ℤ) m) := fun X _ m a b e => by
    have := congrArg (ofSingular m) e
    rwa [ofSingular_toSingular, ofSingular_toSingular] at this
  have πK : Surjective (K.homologyπ n) := (ModuleCat.epi_iff_surjective _).mp inferInstance
  have πL : Surjective (L.homologyπ n) := (ModuleCat.epi_iff_surjective _).mp inferInstance
  have natπ : ∀ Z : K.cycles n, homologyMap φ n (K.homologyπ n Z) =
      L.homologyπ n (cyclesMap φ n Z) := fun Z =>
    ConcreteCategory.congr_hom (homologyπ_naturality φ n) Z
  have inc : ∀ Z : K.cycles n, L.iCycles n (cyclesMap φ n Z) = φ.f n (K.iCycles n Z) := fun Z =>
    ConcreteCategory.congr_hom (cyclesMap_i φ n) Z
  have closedK : ∀ Z : K.cycles n, ofSingular n (K.iCycles n Z) ∈
      (singularComplex ℤ A).cycles n := by
    intro Z
    cases n with
    | zero => exact (singularComplex ℤ A).mem_cycles_zero _
    | succ q =>
      refine ((singularComplex ℤ A).mem_cycles_succ q _).2 (inj A q ?_)
      refine Eq.trans ?_ (map_zero _).symm
      exact (dK q _).symm.trans ((congrArg (K.d (q + 1) q) (back _ _)).trans
        (ConcreteCategory.congr_hom (K.iCycles_d (q + 1) q) Z))
  have closedL : ∀ W : L.cycles n, ofSingular n (L.iCycles n W) ∈
      (singularComplex ℤ B).cycles n := by
    intro W
    cases n with
    | zero => exact (singularComplex ℤ B).mem_cycles_zero _
    | succ q =>
      refine ((singularComplex ℤ B).mem_cycles_succ q _).2 (inj B q ?_)
      refine Eq.trans ?_ (map_zero _).symm
      exact (dL q _).symm.trans ((congrArg (L.d (q + 1) q) (backL _ _)).trans
        (ConcreteCategory.congr_hom (L.iCycles_d (q + 1) q) W))
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨?_, ?_⟩
  · refine (injective_iff_map_eq_zero (homologyMap φ n).hom).mpr fun a ha => ?_
    obtain ⟨Z, rfl⟩ := πK a
    have h0 : L.homologyπ n (cyclesMap φ n Z) = 0 := (natπ Z).symm.trans ha
    obtain ⟨w, hw⟩ := (Novikov.Serre.homologyπ_eq_zero_iff L n _).mp h0
    set z := ofSingular n (K.iCycles n Z) with hz
    have zc := closedK Z
    have zb : push ℤ f n z = Chains.boundary ℤ n (ofSingular (n + 1) w) := by
      refine inj B n ?_
      have e1 : toSingular n (push ℤ f n z) = L.iCycles n (cyclesMap φ n Z) :=
        (nat n z).symm.trans ((congrArg (φ.f n) (back n _)).trans (inc Z).symm)
      have e2 : toSingular n (Chains.boundary ℤ n (ofSingular (n + 1) w)) =
          L.d (n + 1) n w :=
        (dL n _).symm.trans (congrArg (L.d (n + 1) n) (backL _ _))
      exact e1.trans (hw.symm.trans e2.symm)
    have img : Homology.map ℤ f n ((singularComplex ℤ A).cycleClass z zc) = 0 :=
      ((inducedMap ℤ f).homologyMap_cycleClass zc).trans
        (((singularComplex ℤ B).cycleClass_eq_zero_iff _).mpr ⟨_, zb.symm⟩)
    have z0 : (singularComplex ℤ A).cycleClass z zc = 0 := (h n).1 (img.trans (map_zero _).symm)
    obtain ⟨c, hc⟩ := ((singularComplex ℤ A).cycleClass_eq_zero_iff zc).mp z0
    refine (Novikov.Serre.homologyπ_eq_zero_iff K n Z).mpr ⟨toSingular (n + 1) c, ?_⟩
    exact (dK n c).trans ((congrArg (toSingular n) (show Chains.boundary ℤ n c = z from hc)).trans
      (back n _))
  · intro a
    obtain ⟨W, rfl⟩ := πL a
    set w := ofSingular n (L.iCycles n W) with hw
    have wc := closedL W
    obtain ⟨x, hx⟩ := (h n).2 ((singularComplex ℤ B).cycleClass w wc)
    obtain ⟨z, zc, rfl⟩ := (singularComplex ℤ A).exists_representative n x
    obtain ⟨c, hc⟩ := ((singularComplex ℤ B).cycleClass_eq_iff _ _).mp
      (((inducedMap ℤ f).homologyMap_cycleClass zc).symm.trans hx)
    have dz : K.d n ((ComplexShape.down ℕ).next n) (toSingular n z) = 0 := by
      cases n with
      | zero =>
        rw [K.shape _ _ (by simp)]
        rfl
      | succ q =>
        rw [ChainComplex.next_nat_succ]
        have zz : Chains.boundary ℤ q z = 0 := ((singularComplex ℤ A).mem_cycles_succ q z).1 zc
        exact (dK q z).trans ((congrArg (toSingular q) zz).trans (map_zero _))
    let Z := K.cyclesMk (toSingular n z) _ rfl dz
    have iZ : K.iCycles n Z = toSingular n z := K.i_cyclesMk (toSingular n z) _ rfl dz
    refine ⟨K.homologyπ n Z, (natπ Z).trans ?_⟩
    have diff : L.homologyπ n (cyclesMap φ n Z - W) = 0 := by
      refine (Novikov.Serre.homologyπ_eq_zero_iff L n _).mpr ⟨toSingular (n + 1) c, ?_⟩
      have e1 : L.iCycles n (cyclesMap φ n Z - W) =
          toSingular n (push ℤ f n z) - toSingular n w :=
        (map_sub (L.iCycles n).hom _ _).trans (congrArg₂ (· - ·)
          ((inc Z).trans ((congrArg (φ.f n) iZ).trans (nat n z))) (backL n _).symm)
      have hc' : Chains.boundary ℤ n c = push ℤ f n z - w := hc
      exact (dL n c).trans ((congrArg (toSingular n) hc').trans
        ((map_sub (toSingular (R := ℤ) (X := B) n) _ _).trans e1.symm))
    rw [map_sub, sub_eq_zero] at diff
    exact diff

end Comparison

section Ball

theorem exists_ball_fundamentalChain (n : ℕ) :
    ∃ z : Chains ℤ (Novikov.BallSpace (n + 1)) (n + 2),
      LefschetzDuality.IsFundamentalChain (Novikov.ballBoundary (n + 1)) (n + 1) z := by
  let := Novikov.ballInteriorCharted (n + 1)
  have hA : IsClosed (Novikov.ballBoundary (n + 1)) :=
    isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const
  obtain ⟨D, -⟩ := (Novikov.ballCollar (n + 1)).exists_collaredFundamentalCycle hA (n + 1)
    (Novikov.ballInterior_positivelyOriented (n + 1))
  refine ⟨D.chain, ?_, fun x hx => ?_⟩
  · rw [D.edge_eq]
    exact push_inclusion_mem ℤ _ _
  · obtain ⟨e, he⟩ := D.localOrientation x hx
    exact ⟨(Chains.supportedComplex ℤ _).projection_mem_cycles.mpr
      (Novikov.ManifoldCollar.integralRelativeChainClass_cycle D.chain D.edge D.edge_eq _ hx), e, he⟩

end Ball

end Novikov.EndCollar
