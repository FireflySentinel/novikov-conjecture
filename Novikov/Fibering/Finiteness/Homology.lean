module

public import Novikov.Fibering.Finiteness.Model

@[expose] public section

noncomputable section

open Set Function Topology OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.LefschetzDuality Novikov.SmoothCobordism

namespace Novikov.Fibering.Finiteness

universe u

namespace Cx

variable {Λ : Type u} [Ring Λ]

abbrev Homology (C : Cx Λ) (n : ℕ) : Type u := C.cyc n ⧸ (LinearMap.range (C.d n)).comap (C.cyc n).subtype

theorem exists_retraction_cyc (C : Cx Λ) [∀ n, Module.Projective Λ (C.X n)] {r : ℕ}
    (hr : ∀ n < r, C.cyc n ≤ LinearMap.range (C.d n)) :
    ∀ n ≤ r, ∃ ρ : C.X n →ₗ[Λ] C.cyc n, ∀ z : C.cyc n, ρ z.1 = z := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨LinearMap.id.codRestrict _ fun _ => trivial, fun _ => rfl⟩
  | succ n ih =>
    intro hn
    obtain ⟨ρ, hρ⟩ := ih (by omega)
    have : Module.Projective Λ (C.cyc n) := Module.Projective.of_split (C.cyc n).subtype ρ
      (LinearMap.ext fun z => hρ z)
    let δ : C.X (n + 1) →ₗ[Λ] C.cyc n := (C.d n).codRestrict (C.cyc n) (C.d_mem_cyc n)
    have hδ : Surjective δ := fun z => by
      obtain ⟨x, hx⟩ := hr n (by omega) z.2
      exact ⟨x, Subtype.ext hx⟩
    obtain ⟨σ, hσ⟩ := Module.projective_lifting_property δ LinearMap.id hδ
    have hds (z : C.cyc n) : C.d n (σ z) = z.1 :=
      congrArg Subtype.val (LinearMap.congr_fun hσ z)
    have hm : ∀ x, (LinearMap.id - σ ∘ₗ δ : C.X (n + 1) →ₗ[Λ] C.X (n + 1)) x ∈ C.cyc (n + 1) := by
      intro x
      change C.d n (x - σ (δ x)) = 0
      rw [map_sub, hds]
      exact sub_self _
    refine ⟨(LinearMap.id - σ ∘ₗ δ).codRestrict (C.cyc (n + 1)) hm, fun z => ?_⟩
    · refine Subtype.ext ?_
      change z.1 - σ (δ z.1) = z.1
      have : δ z.1 = 0 := Subtype.ext z.2
      rw [this, map_zero, sub_zero]

theorem finite_homology_of_isDominated (C : Cx Λ) [∀ n, Module.Projective Λ (C.X n)]
    (h : IsDominated C) {r : ℕ} (hr : ∀ n < r, C.cyc n ≤ LinearMap.range (C.d n)) :
    Module.Finite Λ (C.Homology r) := by
  obtain ⟨F, -, hfin, -, i, p, H, H₀, H₁⟩ := h.exists_domination
  obtain ⟨ρ, hρ⟩ := C.exists_retraction_cyc hr r le_rfl
  have := hfin r
  refine Module.Finite.of_surjective (Submodule.mkQ _ ∘ₗ ρ ∘ₗ p.f r) fun q => ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  refine ⟨i.f r z.1, ?_⟩
  have key : ∃ w, z.1 = p.f r (i.f r z.1) + C.d r w := by
    cases r with
    | zero => exact ⟨_, H₀ z.1⟩
    | succ r =>
      refine ⟨H (r + 1) z.1, ?_⟩
      have e := H₁ r z.1
      rwa [show C.d r z.1 = 0 from z.2, map_zero, add_zero] at e
  obtain ⟨w, hw⟩ := key
  change Submodule.Quotient.mk (ρ (p.f r (i.f r z.1))) = Submodule.Quotient.mk z
  refine ((Submodule.Quotient.eq _).2 ?_).symm
  have hb : C.d r w ∈ C.cyc r := C.d_mem_cyc r w
  have e : ρ z.1 = ρ (p.f r (i.f r z.1)) + ⟨C.d r w, hb⟩ := by
    conv_lhs => rw [hw]
    rw [map_add, hρ ⟨C.d r w, hb⟩]
  rw [hρ] at e
  refine ⟨w, ?_⟩
  change C.d r w = z.1 - (ρ (p.f r (i.f r z.1))).1
  exact eq_sub_of_add_eq' (congrArg Subtype.val e).symm

theorem finite_homology_of_isNoetherianRing [IsNoetherianRing Λ] (C : Cx Λ) (h : IsDominated C)
    (r : ℕ) : Module.Finite Λ (C.Homology r) := by
  obtain ⟨F, -, hfin, -, i, p, H, H₀, H₁⟩ := h.exists_domination
  have := hfin r
  have : IsNoetherian Λ (F.X r) := isNoetherian_of_isNoetherianRing_of_finite Λ (F.X r)
  let g : F.cyc r →ₗ[Λ] C.cyc r := (p.f r).restrict fun _ hx => p.map_cyc hx
  refine Module.Finite.of_surjective (Submodule.mkQ _ ∘ₗ g) fun q => ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  refine ⟨⟨i.f r z.1, i.map_cyc z.2⟩, (Submodule.Quotient.eq _).2 ?_⟩
  have key : ∃ w, z.1 = p.f r (i.f r z.1) + C.d r w := by
    cases r with
    | zero => exact ⟨_, H₀ z.1⟩
    | succ r =>
      refine ⟨H (r + 1) z.1, ?_⟩
      have e := H₁ r z.1
      rwa [show C.d r z.1 = 0 from z.2, map_zero, add_zero] at e
  obtain ⟨w, hw⟩ := key
  refine ⟨-w, ?_⟩
  change C.d r (-w) = p.f r (i.f r z.1) - z.1
  conv_rhs => arg 2; rw [hw]
  rw [map_neg, sub_add_cancel_left]

end Cx

section Representation

universe v

variable (π : Type v) [Group π] (E : Type u) [TopologicalSpace E] [MulAction π E]
  [ContinuousConstSMul π E]

def coverHomologyRepresentation (n : ℕ) :
    π →* Module.End ℤ (OAI.Topology.SingularHomology.Homology ℤ E n) where
  toFun g := OAI.Topology.SingularHomology.Homology.map ℤ (translate π g) n
  map_one' := by
    have : (translate π (1 : π) : C(E, E)) = ContinuousMap.id E :=
      ContinuousMap.ext fun x => one_smul π x
    rw [this, OAI.Topology.SingularHomology.Homology.map_id]
    rfl
  map_mul' g h := by
    have : (translate π (g * h) : C(E, E)) = (translate π g).comp (translate π h) :=
      ContinuousMap.ext fun x => mul_smul g h x
    rw [this, OAI.Topology.SingularHomology.Homology.map_comp]
    rfl

instance (n : ℕ) : Module (MonoidAlgebra ℤ π) (OAI.Topology.SingularHomology.Homology ℤ E n) :=
  Module.compHom _ (MonoidAlgebra.lift ℤ
    (Module.End ℤ (OAI.Topology.SingularHomology.Homology ℤ E n)) π
      (coverHomologyRepresentation π E n)).toRingHom

end Representation

section Cover

variable {π : Type u} [Group π] {E : Type u} [TopologicalSpace E] [MulAction π E]
  [ContinuousConstSMul π E]

theorem finite_coverHomology_of_finite_coverCx (h : ∀ g : π, MapsTo (translate π g)
    (univ : Set E) univ) {r : ℕ}
    (hf : Module.Finite (MonoidAlgebra ℤ π) ((coverCx (univ : Set E) h).Homology r)) :
    Module.Finite (MonoidAlgebra ℤ π) (OAI.Topology.SingularHomology.Homology ℤ E r) := by
  set C := coverCx (univ : Set E) h
  have toC (n : ℕ) (c : Chains ℤ E n) : ∃ x : C.X n,
      ofCover n (show coverSub univ h n from x).1 = c :=
    ⟨(⟨toCover n c, mem_supportedIn_univ _⟩ : coverSub (π := π) univ h n), rfl⟩
  let v (n : ℕ) (x : C.X n) : Chains ℤ E n := ofCover n (show coverSub univ h n from x).1
  have vinj (n : ℕ) : Injective (v n) := fun x y e =>
    Subtype.ext ((ofCover n).injective e)
  have vcyc (n : ℕ) (x : C.X n) : x ∈ C.cyc n ↔ v n x ∈ (singularComplex ℤ E).cycles n := by
    cases n with
    | zero => exact ⟨fun _ => trivial, fun _ => trivial⟩
    | succ n =>
      refine ⟨fun hx => ?_, fun hx => vinj n ?_⟩
      · exact congrArg (v n) (show C.d n x = 0 from hx)
      · exact hx
  have hsm (n : ℕ) (a : MonoidAlgebra ℤ π) (x : C.X n) : v n (a • x) =
      MonoidAlgebra.lift ℤ (Module.End ℤ (Chains ℤ E n)) π (chainRepresentation π E n) a
        (v n x) := rfl
  let cl (z : C.cyc r) : OAI.Topology.SingularHomology.Homology ℤ E r :=
    (singularComplex ℤ E).cycleClass (v r z.1) ((vcyc r z.1).1 z.2)
  have cl_add (z w : C.cyc r) : cl (z + w) = cl z + cl w :=
    (singularComplex ℤ E).cycleClass_add ((vcyc r z.1).1 z.2) ((vcyc r w.1).1 w.2)
  have cl_single (g : π) (k : ℤ) (z : C.cyc r) :
      cl (MonoidAlgebra.single g k • z) = MonoidAlgebra.single g k • cl z := by
    have hg : v r (MonoidAlgebra.single g k • z.1) =
        k • push ℤ (translate π g) r (v r z.1) := ofCover_single_smul r g k _
    change _ = MonoidAlgebra.lift ℤ _ π (coverHomologyRepresentation π E r)
      (MonoidAlgebra.single g k) (cl z)
    rw [MonoidAlgebra.lift_single]
    change _ = k • OAI.Topology.SingularHomology.Homology.map ℤ (translate π g) r (cl z)
    have hc : push ℤ (translate π g) r (v r z.1) ∈ (singularComplex ℤ E).cycles r :=
      (inducedMap ℤ (translate π g)).maps_cycles ((vcyc r z.1).1 z.2)
    have e : OAI.Topology.SingularHomology.Homology.map ℤ (translate π g) r (cl z) =
        (singularComplex ℤ E).cycleClass _ hc :=
      (inducedMap ℤ (translate π g)).homologyMap_cycleClass _
    refine Eq.trans ?_ (congrArg (k • ·) e.symm)
    refine Eq.trans ?_ ((singularComplex ℤ E).cycleClass_smul k hc)
    exact ((singularComplex ℤ E).cycleClass_eq_iff _ _).2
      (by
        change v r (MonoidAlgebra.single g k • z.1) - k • _ ∈ _
        rw [hg, sub_self]
        exact Submodule.zero_mem _)
  have cl_smul (a : MonoidAlgebra ℤ π) (z : C.cyc r) : cl (a • z) = a • cl z := by
    induction a using MonoidAlgebra.induction_linear with
    | zero =>
      have h0 : cl (0 : C.cyc r) = 0 := by
        have := cl_add 0 0
        rw [add_zero] at this
        exact left_eq_add.1 this
      rw [zero_smul, zero_smul, h0]
    | add a b ha hb => rw [add_smul, cl_add, ha, hb, add_smul]
    | single g k => exact cl_single g k z
  let L : C.cyc r →ₗ[MonoidAlgebra ℤ π] OAI.Topology.SingularHomology.Homology ℤ E r :=
    { toFun := cl, map_add' := cl_add, map_smul' := cl_smul }
  have hL : (LinearMap.range (C.d r)).comap (C.cyc r).subtype ≤ LinearMap.ker L := by
    rintro z ⟨w, hw⟩
    change cl z = 0
    refine ((singularComplex ℤ E).cycleClass_eq_zero_iff _).2 ⟨v (r + 1) w, ?_⟩
    exact congrArg (v r) (show C.d r w = z.1 from hw)
  refine Module.Finite.of_surjective (Submodule.liftQ _ L hL) fun q => ?_
  obtain ⟨c, hc, rfl⟩ := (singularComplex ℤ E).exists_representative r q
  obtain ⟨y, hy⟩ := toC r c
  have hyc : y ∈ C.cyc r := (vcyc r y).2 (by rw [show v r y = c from hy]; exact hc)
  refine ⟨Submodule.Quotient.mk ⟨y, hyc⟩, ?_⟩
  change (singularComplex ℤ E).cycleClass (v r y) _ = _
  exact ((singularComplex ℤ E).cycleClass_eq_iff _ _).2
    (by rw [show v r y = c from hy, sub_self]; exact Submodule.zero_mem _)

theorem finite_coverHomology_of_isBoxDominated {X : Type u} [TopologicalSpace X] {p : C(E, X)}
    (hp : IsQuotientCoveringMap p π) (hX : IsBoxDominated X) {r : ℕ}
    (hr : ∀ i < r, Subsingleton (OAI.Topology.SingularHomology.Homology ℤ E i)) :
    Module.Finite (MonoidAlgebra ℤ π) (OAI.Topology.SingularHomology.Homology ℤ E r) := by
  have h : ∀ g : π, MapsTo (translate π g) (univ : Set E) univ := fun _ _ _ => mem_univ _
  refine finite_coverHomology_of_finite_coverCx h ?_
  set C := coverCx (univ : Set E) h
  have : ∀ n, Module.Projective (MonoidAlgebra ℤ π) (C.X n) :=
    projective_coverCx_univ hp.isCancelSMul h
  refine Cx.finite_homology_of_isDominated C (isDominated_coverCx hp hX h) fun n hn x hx => ?_
  have h0 := ((singularComplex ℤ E).subsingleton_homology_iff n).1 (hr n hn)
  let v (n : ℕ) (x : C.X n) : Chains ℤ E n := ofCover n (show coverSub univ h n from x).1
  have vinj (n : ℕ) : Injective (v n) := fun x y e =>
    Subtype.ext ((ofCover n).injective e)
  have hc : v n x ∈ (singularComplex ℤ E).cycles n := by
    cases n with
    | zero => trivial
    | succ n => exact congrArg (v n) (show C.d n x = 0 from hx)
  obtain ⟨w, hw⟩ := h0 hc
  refine ⟨(⟨toCover (n + 1) w, mem_supportedIn_univ _⟩ : coverSub (π := π) univ h (n + 1)),
    vinj n ?_⟩
  exact hw

theorem finite_coverHomology_of_isNoetherianRing [IsNoetherianRing (MonoidAlgebra ℤ π)]
    {X : Type u} [TopologicalSpace X] {p : C(E, X)} (hp : IsQuotientCoveringMap p π)
    (hX : IsBoxDominated X) (r : ℕ) :
    Module.Finite (MonoidAlgebra ℤ π) (OAI.Topology.SingularHomology.Homology ℤ E r) := by
  have h : ∀ g : π, MapsTo (translate π g) (univ : Set E) univ := fun _ _ _ => mem_univ _
  exact finite_coverHomology_of_finite_coverCx h
    (Cx.finite_homology_of_isNoetherianRing _ (isDominated_coverCx hp hX h) r)

end Cover

theorem finite_coverHomology_closed {k : ℕ} (N : CompactManifold.{0} (closedModel k))
    {π E : Type} [Group π] [TopologicalSpace E] [MulAction π E] [ContinuousConstSMul π E]
    {p : C(E, N)} (hp : IsQuotientCoveringMap p π) {r : ℕ}
    (hr : ∀ i < r, Subsingleton (OAI.Topology.SingularHomology.Homology ℤ E i)) :
    Module.Finite (MonoidAlgebra ℤ π) (OAI.Topology.SingularHomology.Homology ℤ E r) :=
  finite_coverHomology_of_isBoxDominated hp
    (isBoxDominated_of_compactSpace (isEuclideanNeighborhoodRetract_of_compactManifold k N)) hr

theorem finite_coverHomology_boundary {k : ℕ} (N : CompactManifold.{0} (manifoldModel (k + 1)))
    {π E : Type} [Group π] [TopologicalSpace E] [MulAction π E] [ContinuousConstSMul π E]
    {p : C(E, N)} (hp : IsQuotientCoveringMap p π) {r : ℕ}
    (hr : ∀ i < r, Subsingleton (OAI.Topology.SingularHomology.Homology ℤ E i)) :
    Module.Finite (MonoidAlgebra ℤ π) (OAI.Topology.SingularHomology.Homology ℤ E r) :=
  finite_coverHomology_of_isBoxDominated hp
    (isBoxDominated_of_compactSpace (isEuclideanNeighborhoodRetract_compactManifold_halfSpace N))
    hr

theorem finite_coverHomology_noetherian {k : ℕ} (N : CompactManifold.{u} (manifoldModel (k + 1)))
    {π : Type} [Group π] [IsNoetherianRing (MonoidAlgebra ℤ π)] {E : Type u} [TopologicalSpace E]
    [MulAction π E] [ContinuousConstSMul π E] {p : C(E, N)} (hp : IsQuotientCoveringMap p π)
    (i : ℕ) :
    Module.Finite (MonoidAlgebra ℤ π) (OAI.Topology.SingularHomology.Homology ℤ E i) := by
  let e : ULift.{u} π ≃* π := MulEquiv.ulift
  have hp' : IsQuotientCoveringMap p (ULift.{u} π) :=
    { toIsQuotientMap := hp.toIsQuotientMap
      continuous_const_smul := continuous_const_smul
      apply_eq_iff_mem_orbit := fun {a b} => by
        rw [hp.apply_eq_iff_mem_orbit]
        exact ⟨fun ⟨g, hg⟩ => ⟨e.symm g, hg⟩, fun ⟨g, hg⟩ => ⟨e g, hg⟩⟩
      disjoint := fun x => by
        obtain ⟨U, hU, h⟩ := hp.disjoint x
        exact ⟨U, hU, fun g hg => e.injective ((h (e g) hg).trans (map_one e).symm)⟩ }
  let σ : MonoidAlgebra ℤ π ≃+* MonoidAlgebra ℤ (ULift.{u} π) :=
    (MonoidAlgebra.domCongr ℤ ℤ e.symm).toRingEquiv
  have : IsNoetherianRing (MonoidAlgebra ℤ (ULift.{u} π)) := isNoetherianRing_of_ringEquiv _ σ
  have := finite_coverHomology_of_isNoetherianRing hp' (isBoxDominated_of_compactSpace
    (isEuclideanNeighborhoodRetract_compactManifold_halfSpace N)) i
  have : RingHomSurjective (σ.symm : MonoidAlgebra ℤ (ULift.{u} π) →+* MonoidAlgebra ℤ π) :=
    ⟨σ.symm.surjective⟩
  have compat (a : MonoidAlgebra ℤ (ULift.{u} π))
      (x : OAI.Topology.SingularHomology.Homology ℤ E i) : a • x = σ.symm a • x := by
    induction a using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero, zero_smul, zero_smul]
    | add a b ha hb => rw [map_add, add_smul, add_smul, ha, hb]
    | single g c =>
      have hs : σ.symm (MonoidAlgebra.single g c) = MonoidAlgebra.single (e g) c :=
        σ.symm_apply_eq.2 (by
          change _ = MonoidAlgebra.domCongr ℤ ℤ e.symm (MonoidAlgebra.single (e g) c)
          rw [MonoidAlgebra.domCongr_single]
          rfl)
      rw [hs]
      change MonoidAlgebra.lift ℤ _ (ULift.{u} π) (coverHomologyRepresentation (ULift.{u} π) E i)
          (MonoidAlgebra.single g c) x =
        MonoidAlgebra.lift ℤ _ π (coverHomologyRepresentation π E i)
          (MonoidAlgebra.single (e g) c) x
      rw [MonoidAlgebra.lift_single, MonoidAlgebra.lift_single]
      rfl
  let f : OAI.Topology.SingularHomology.Homology ℤ E i →ₛₗ[(σ.symm :
      MonoidAlgebra ℤ (ULift.{u} π) →+* MonoidAlgebra ℤ π)]
      OAI.Topology.SingularHomology.Homology ℤ E i :=
    { toFun := id, map_add' := fun _ _ => rfl, map_smul' := compat }
  exact Module.Finite.of_surjective f surjective_id

end Novikov.Fibering.Finiteness
