module

public import Novikov.WallSurgery.Even.Kernel51
public import Novikov.LefschetzDuality.PairIso
public import Novikov.LefschetzDuality.RelativeDuality
public import Novikov.WallSurgery.Odd.LagrangianCellsModel

@[expose] public section

noncomputable section

open Set Function Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.WallSurgery.Odd

open Novikov.LefschetzDuality
open Novikov.WallSurgery.Even (EquivariantChains toEquivariant chainBoundary chainPush ChainSurjective
  ChainInjective coneModule coneBoundary chainCycles coneBoundary_boundary projective_chainCycles
  range_le_chainCycles chainCycles_le_range_of_degree projective_equivariantChains
  equivariantCochainMap underlyingCochain underlyingCochain_equivariant boundaryMap
  push_translate_comm)

universe u

section Primitive

variable {X : Type u} [TopologicalSpace X] {M : Type*} [AddCommGroup M]

theorem exists_singular_boundary_retraction [PathConnectedSpace X] (j : ℕ)
    (hH : ∀ i, 0 < i → i ≤ j → Subsingleton (Homology ℤ X i)) :
    ∃ ρ : Chains ℤ X j →ₗ[ℤ] Chains ℤ X j, (∀ x, ∃ a, ρ x = boundary ℤ j a) ∧
      ∀ a, ρ (boundary ℤ j a) = boundary ℤ j a := by
  induction j with
  | zero =>
    obtain ⟨p⟩ : Nonempty X := PathConnectedSpace.nonempty
    refine ⟨LinearMap.id - (LinearMap.toSpanSingleton ℤ _ (Endpoints.pointChain ℤ p)) ∘ₗ
      Chains.augment ℤ, fun x => ⟨Endpoints.pathLift ℤ p x, ?_⟩, fun a => ?_⟩
    · exact (Endpoints.boundary_pathLift ℤ p x).symm
    · change boundary ℤ 0 a - Chains.augment ℤ (boundary ℤ 0 a) • Endpoints.pointChain ℤ p =
        boundary ℤ 0 a
      rw [Chains.augment_boundary, zero_smul, sub_zero]
  | succ j ih =>
    obtain ⟨ρ, hρ, hρb⟩ := ih fun i h0 hi => hH i h0 (by omega)
    set B : Submodule ℤ (Chains ℤ X j) := LinearMap.range (boundary ℤ j) with hB
    have hρB : ∀ x, ρ x ∈ B := fun x => by
      obtain ⟨a, ha⟩ := hρ x
      exact ⟨a, ha.symm⟩
    have : Module.Free ℤ (Chains ℤ X j) := inferInstanceAs (Module.Free ℤ (SingularSimplex X j →₀ ℤ))
    have hproj : Module.Projective ℤ B := by
      refine Module.Projective.of_split B.subtype (ρ.codRestrict B hρB) ?_
      refine LinearMap.ext fun x => Subtype.ext ?_
      obtain ⟨a, ha⟩ := x.2
      change ρ x.1 = x.1
      rw [← ha, hρb]
    set d : Chains ℤ X (j + 1) →ₗ[ℤ] B := (boundary ℤ j).codRestrict B
      (fun x => LinearMap.mem_range_self _ x) with hd
    have hds : Surjective d := fun x => by
      obtain ⟨a, ha⟩ := x.2
      exact ⟨a, Subtype.ext ha⟩
    obtain ⟨s, hs⟩ := Module.projective_lifting_property d LinearMap.id hds
    have hds' : ∀ x : B, boundary ℤ j (s x) = x.1 := fun x =>
      congrArg Subtype.val (LinearMap.congr_fun hs x)
    set ρ' : Chains ℤ X (j + 1) →ₗ[ℤ] Chains ℤ X (j + 1) :=
      LinearMap.id - s ∘ₗ d with hρ'
    have hcyc : ∀ x, ∃ a, ρ' x = boundary ℤ (j + 1) a := by
      intro x
      have h0 : boundary ℤ j (ρ' x) = 0 := by
        change boundary ℤ j (x - s (d x)) = 0
        rw [map_sub, hds']
        exact sub_self _
      have := hH (j + 1) (by omega) le_rfl
      have hc : ρ' x ∈ (singularComplex ℤ X).cycles (j + 1) :=
        (OAI.Topology.SingularHomology.Complex.mem_cycles_succ _ _ _).2 h0
      obtain ⟨a, ha⟩ := ((singularComplex ℤ X).cycleClass_eq_zero_iff hc).1 (Subsingleton.elim _ _)
      exact ⟨a, ha.symm⟩
    refine ⟨ρ', hcyc, fun a => ?_⟩
    change boundary ℤ (j + 1) a - s (d (boundary ℤ (j + 1) a)) = boundary ℤ (j + 1) a
    have h0 : d (boundary ℤ (j + 1) a) = 0 := Subtype.ext ((singularComplex ℤ X).d_sq j a)
    rw [h0, map_zero, sub_zero]

theorem exists_comp_boundary_of_cycles [PathConnectedSpace X] (j : ℕ)
    (hH : ∀ i, 0 < i → i ≤ j → Subsingleton (Homology ℤ X i))
    (α : Chains ℤ X (j + 1) →ₗ[ℤ] M)
    (hα : ∀ c, boundary ℤ j c = 0 → α c = 0) :
    ∃ β : Chains ℤ X j →ₗ[ℤ] M, α = β ∘ₗ boundary ℤ j := by
  obtain ⟨ρ, hρ, hρb⟩ := exists_singular_boundary_retraction (X := X) j hH
  set B : Submodule ℤ (Chains ℤ X j) := LinearMap.range (boundary ℤ j) with hB
  set d : Chains ℤ X (j + 1) →ₗ[ℤ] B := (boundary ℤ j).codRestrict B
    (fun x => LinearMap.mem_range_self _ x) with hd
  have hds : Surjective d := fun x => by
    obtain ⟨a, ha⟩ := x.2
    exact ⟨a, Subtype.ext ha⟩
  have hker : LinearMap.ker d ≤ LinearMap.ker α := by
    intro c hc
    exact hα c (congrArg Subtype.val hc)
  set h : B →ₗ[ℤ] M := (LinearMap.ker d).liftQ α hker ∘ₗ
    (d.quotKerEquivOfSurjective hds).symm.toLinearMap with hh
  have hρB : ∀ x, ρ x ∈ B := fun x => by
    obtain ⟨a, ha⟩ := hρ x
    exact ⟨a, ha.symm⟩
  refine ⟨h ∘ₗ ρ.codRestrict B hρB, LinearMap.ext fun c => ?_⟩
  have e : ρ.codRestrict B hρB (boundary ℤ j c) = d c := Subtype.ext (hρb c)
  change α c = h (ρ.codRestrict B hρB (boundary ℤ j c))
  rw [e]
  change α c = (LinearMap.ker d).liftQ α hker ((d.quotKerEquivOfSurjective hds).symm (d c))
  have e2 : (d.quotKerEquivOfSurjective hds).symm (d c) = Submodule.Quotient.mk c := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  rw [e2]
  rfl

end Primitive

section Algebra

theorem exists_comp_of_vanishes_cycles {R : Type} [CommRing R] {C : ℕ → Type u}
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] (d : ∀ i, C (i + 1) →ₗ[R] C i)
    [∀ i, Module.Projective R (C i)] (hd : ∀ i, d i ∘ₗ d (i + 1) = 0) (i : ℕ)
    (hr : ∀ j < i + 1, chainCycles d j ≤ LinearMap.range (d j))
    (f : C (i + 1) →ₗ[R] R) (hf : ∀ x, d i x = 0 → f x = 0) :
    ∃ g : C i →ₗ[R] R, g ∘ₗ d i = f := by
  have hZ := projective_chainCycles d hd (r := i) (fun j hj => hr j (by omega))
  have := hZ i le_rfl
  set p : C (i + 1) →ₗ[R] chainCycles d i := (d i).codRestrict (chainCycles d i)
    fun x => range_le_chainCycles d hd i (LinearMap.mem_range_self _ x) with hp
  have hps : Surjective p := fun z => by
    obtain ⟨x, hx⟩ := hr i (by omega) z.2
    exact ⟨x, Subtype.ext hx⟩
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property p LinearMap.id hps
  have hpσ (z : chainCycles d i) : p (σ z) = z := LinearMap.congr_fun hσ z
  have hsplit : ∃ ρ : C i →ₗ[R] chainCycles d i, ∀ z : chainCycles d i, ρ z = z := by
    cases i with
    | zero => exact ⟨LinearMap.id.codRestrict _ fun _ => Submodule.mem_top, fun z => rfl⟩
    | succ j =>
      have := hZ j (by omega)
      set q : C (j + 1) →ₗ[R] chainCycles d j := (d j).codRestrict (chainCycles d j)
        fun x => range_le_chainCycles d hd j (LinearMap.mem_range_self _ x) with hq
      have hqs : Surjective q := fun z => by
        obtain ⟨x, hx⟩ := hr j (by omega) z.2
        exact ⟨x, Subtype.ext hx⟩
      obtain ⟨τ, hτ⟩ := Module.projective_lifting_property q LinearMap.id hqs
      have hqτ (z : chainCycles d j) : q (τ z) = z := LinearMap.congr_fun hτ z
      refine ⟨(LinearMap.id - τ ∘ₗ q).codRestrict _ fun x => ?_, fun z => Subtype.ext ?_⟩
      · change (z : C (j + 1)) - τ (q z) = z
        rw [show q z = 0 from Subtype.ext z.2, map_zero]
        exact sub_zero _
      · change d j (x - τ (q x)) = 0
        have h : q (x - τ (q x)) = 0 := by rw [map_sub, hqτ, sub_self]
        exact congrArg Subtype.val h
  obtain ⟨ρ, hρ⟩ := hsplit
  refine ⟨f ∘ₗ σ ∘ₗ ρ, LinearMap.ext fun x => ?_⟩
  change f (σ (ρ (d i x))) = f x
  have h1 : ρ (d i x) = p x := hρ (p x)
  rw [h1]
  have h2 : f (σ (p x) - x) = 0 := by
    refine hf _ ?_
    have h : p (σ (p x) - x) = 0 := by rw [map_sub, hpσ, sub_self]
    exact congrArg Subtype.val h
  rwa [map_sub, sub_eq_zero] at h2

end Algebra

section Restriction

variable {E E' : Type u} [TopologicalSpace E] [TopologicalSpace E'] (f : C(E, E')) {B : Set E}
  {B' : Set E'} (hfB : MapsTo f B B')

def restrictedMap : C(B, B') :=
  ⟨fun x => ⟨f x.1, hfB x.2⟩, Continuous.subtype_mk (f.continuous.comp continuous_subtype_val) _⟩

theorem chainSurjective_restricted (hq : (boundaryMap f hfB).QuasiIso) (n : ℕ)
    (y : Chains ℤ B' n) (hy : y ∈ (singularComplex ℤ B').cycles n) :
    ∃ x ∈ (singularComplex ℤ B).cycles n, ∃ b : Chains ℤ B' (n + 1),
      y = push ℤ (restrictedMap f hfB) n x + boundary ℤ n b := by
  have hy' : (subspaceMap ℤ B').f n y ∈ (supportedComplex ℤ B').complex.cycles n :=
    (subspaceMap ℤ B').maps_cycles hy
  obtain ⟨c, hc⟩ := (hq n).2 ((supportedComplex ℤ B').complex.cycleClass _ hy')
  obtain ⟨x, hx, rfl⟩ := (supportedComplex ℤ B).complex.exists_representative n c
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Chains ℤ B n, (subspaceMap ℤ B).f n x₀ = x :=
    (bijective_subspaceMap ℤ B n).2 x
  have hx₀c : x₀ ∈ (singularComplex ℤ B).cycles n := by
    refine mem_cycles_of_push (f := Chains.inclusion B) Subtype.val_injective ?_
    have h := (supportedComplex ℤ B).inclusion.maps_cycles hx
    rw [← hx₀] at h
    exact h
  have h := ((supportedComplex ℤ B').complex.cycleClass_eq_iff _ hy').1
    ((ChainMap.homologyMap_cycleClass (boundaryMap f hfB) hx).symm.trans hc)
  obtain ⟨w, hw⟩ := h
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : Chains ℤ B' (n + 1), (subspaceMap ℤ B').f (n + 1) w₀ = w :=
    (bijective_subspaceMap ℤ B' (n + 1)).2 w
  refine ⟨x₀, hx₀c, -w₀, ?_⟩
  have e : boundary ℤ n w₀ = push ℤ (restrictedMap f hfB) n x₀ - y := by
    refine push_injective (Chains.inclusion B') Subtype.val_injective n ?_
    have h1 := congrArg Subtype.val hw
    change boundary ℤ n w.1 = push ℤ f n x.1 - push ℤ (Chains.inclusion B') n y at h1
    rw [← hw₀, ← hx₀] at h1
    rw [push_boundary, map_sub, push_comp]
    refine h1.trans ?_
    change push ℤ f n (push ℤ (Chains.inclusion B) n x₀) - _ = _
    rw [push_comp]
    rfl
  rw [map_neg, e]
  abel

theorem chainInjective_restricted (hq : (boundaryMap f hfB).QuasiIso) (n : ℕ)
    (x : Chains ℤ B n) (hx : x ∈ (singularComplex ℤ B).cycles n) (b : Chains ℤ B' (n + 1))
    (h : push ℤ (restrictedMap f hfB) n x = boundary ℤ n b) :
    ∃ a : Chains ℤ B (n + 1), x = boundary ℤ n a := by
  have hx' : (subspaceMap ℤ B).f n x ∈ (supportedComplex ℤ B).complex.cycles n :=
    (subspaceMap ℤ B).maps_cycles hx
  have h0 : (boundaryMap f hfB).homologyMap n
      ((supportedComplex ℤ B).complex.cycleClass _ hx') = 0 := by
    refine (ChainMap.homologyMap_cycleClass (boundaryMap f hfB) hx').trans ?_
    refine ((supportedComplex ℤ B').complex.cycleClass_eq_zero_iff _).2
      ⟨(subspaceMap ℤ B').f (n + 1) b, Subtype.ext ?_⟩
    change boundary ℤ n (push ℤ (Chains.inclusion B') (n + 1) b) =
      push ℤ f n (push ℤ (Chains.inclusion B) n x)
    rw [← push_boundary, ← h, push_comp, push_comp]
    rfl
  obtain ⟨a, ha⟩ := ((supportedComplex ℤ B).complex.cycleClass_eq_zero_iff hx').1
    ((hq n).1 (h0.trans (map_zero _).symm))
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Chains ℤ B (n + 1), (subspaceMap ℤ B).f (n + 1) a₀ = a :=
    (bijective_subspaceMap ℤ B (n + 1)).2 a
  refine ⟨a₀, push_injective (Chains.inclusion B) Subtype.val_injective n ?_⟩
  have h1 := congrArg Subtype.val ha
  change boundary ℤ n a.1 = push ℤ (Chains.inclusion B) n x at h1
  rw [← ha₀] at h1
  rw [push_boundary]
  exact h1.symm

end Restriction

section Decomposition

variable {π : Type} [CommGroup π] {E E' M Y : Type u} [TopologicalSpace E] [MulAction π E]
  [ContinuousConstSMul π E] [TopologicalSpace E'] [MulAction π E'] [ContinuousConstSMul π E']
  [TopologicalSpace M] [TopologicalSpace Y] (f : C(E, E')) (hf : ∀ (g : π) x, f (g • x) = g • f x)

local notation "Λ" => MonoidAlgebra ℤ π

theorem projective_coneModule (hfree : ∀ (g : π) (x : E), g • x = x → g = 1)
    (hfree' : ∀ (g : π) (x : E'), g • x = x → g = 1) (i : ℕ) :
    Module.Projective Λ (coneModule π E E' i) := by
  cases i with
  | zero => exact projective_equivariantChains hfree' 0
  | succ i =>
    have := projective_equivariantChains (π := π) hfree i
    have := projective_equivariantChains (π := π) hfree' (i + 1)
    exact inferInstanceAs (Module.Projective Λ
      (EquivariantChains π E i × EquivariantChains π E' (i + 1)))

include hf in
theorem exists_pullback_decomposition {base : C(E, M)} (hbase : IsQuotientCoveringMap base π)
    {base' : C(E', Y)} (hbase' : IsQuotientCoveringMap base' π) {D : Set M} {D' : Set Y}
    (hfB : MapsTo f (base ⁻¹' D) (base' ⁻¹' D')) (hq : (boundaryMap f hfB).QuasiIso)
    (hfree : ∀ (g : π) (x : E), g • x = x → g = 1)
    (hfree' : ∀ (g : π) (x : E'), g • x = x → g = 1) (m : ℕ)
    (hs : ∀ n, ChainSurjective f n) (hi : ∀ n < m + 2, ChainInjective f n)
    {α : Chains ℤ E (m + 2) →ₗ[ℤ] Λ} (hα : IsEquivariantCochain α)
    (hαB : ∀ c ∈ supportedIn ℤ (base ⁻¹' D) (m + 2), α c = 0)
    (hαk : ∀ c ∈ (singularComplex ℤ E).cycles (m + 2), ∀ b : Chains ℤ E' (m + 2 + 1),
      push ℤ f (m + 2) c = boundary ℤ (m + 2) b → α c = 0) :
    ∃ γ : Chains ℤ E' (m + 2) →ₗ[ℤ] Λ, IsEquivariantCochain γ ∧ γ ∘ₗ boundary ℤ (m + 2) = 0 ∧
      (∀ c ∈ supportedIn ℤ (base' ⁻¹' D') (m + 2), γ c = 0) ∧
      ∃ β : Chains ℤ E (m + 1) →ₗ[ℤ] Λ, IsEquivariantCochain β ∧
        (∀ c ∈ supportedIn ℤ (base ⁻¹' D) (m + 1), β c = 0) ∧
        α = γ ∘ₗ push ℤ f (m + 2) + β ∘ₗ boundary ℤ (m + 1) := by
  set a := equivariantCochainMap α hα with ha
  have hP := projective_coneModule (E := E) (E' := E') hfree hfree'
  set d := coneBoundary (π := π) f hf with hd
  have hexact : ∀ i < m + 2 + 1, chainCycles d i ≤ LinearMap.range (d i) := fun i hlt =>
    chainCycles_le_range_of_degree f hf i hs fun n hn => hi n (by omega)
  obtain ⟨t, ht⟩ : ∃ t : coneModule π E E' (m + 2 + 1) →ₗ[Λ] Λ,
      ∀ (x : EquivariantChains π E (m + 2)) (y : EquivariantChains π E' (m + 2 + 1)),
        t (x, y) = a x :=
    ⟨(a ∘ₗ LinearMap.fst Λ (EquivariantChains π E (m + 2)) (EquivariantChains π E' (m + 2 + 1)) :
      EquivariantChains π E (m + 2) × EquivariantChains π E' (m + 2 + 1) →ₗ[Λ] Λ),
      fun _ _ => rfl⟩
  have htv : ∀ v, d (m + 2) v = 0 → t v = 0 := by
    rintro ⟨x, y⟩ h
    have h1 : -(chainBoundary (m + 1) x) = 0 := congrArg Prod.fst h
    have h2 : chainPush f hf (m + 2) x + chainBoundary (m + 2) y = 0 := congrArg Prod.snd h
    rw [ht]
    refine hαk x ((OAI.Topology.SingularHomology.Complex.mem_cycles_succ _ _ _).2
      (neg_eq_zero.1 h1)) (-((toEquivariant π E' (m + 2 + 1)).symm y)) ?_
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left h2
  obtain ⟨g, hg⟩ := exists_comp_of_vanishes_cycles d (coneBoundary_boundary f hf) (m + 2)
    hexact t htv
  change EquivariantChains π E (m + 1) × EquivariantChains π E' (m + 2) →ₗ[Λ] Λ at g
  set g₁ := g ∘ₗ LinearMap.inl Λ _ _ with hg₁
  set g₂ := g ∘ₗ LinearMap.inr Λ _ _ with hg₂
  have hsplit : ∀ x y, g (x, y) = g₁ x + g₂ y := fun x y => by
    change g (x, y) = g (x, 0) + g (0, y)
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have h : ∀ (x : EquivariantChains π E (m + 2)) (y : EquivariantChains π E' (m + 2 + 1)),
      g₁ (-(chainBoundary (m + 1) x)) +
        g₂ (chainPush f hf (m + 2) x + chainBoundary (m + 2) y) = a x := fun x y =>
    (hsplit _ _).symm.trans ((LinearMap.congr_fun hg (x, y)).trans (ht x y))
  set γ' := underlyingCochain g₂ with hγ'
  set β' := -underlyingCochain g₁ with hβ'
  have hγ'e : IsEquivariantCochain γ' := underlyingCochain_equivariant g₂
  have hβ'e : IsEquivariantCochain β' := fun p c => by
    rw [hβ', LinearMap.neg_apply, LinearMap.neg_apply, underlyingCochain_equivariant g₁, mul_neg]
  have hγ'c : γ' ∘ₗ boundary ℤ (m + 2) = 0 := by
    refine LinearMap.ext fun y => ?_
    have h0 := h 0 (toEquivariant π E' (m + 2 + 1) y)
    rw [map_zero, neg_zero, map_zero, zero_add, map_zero, zero_add, map_zero] at h0
    exact h0
  have hdec : α = γ' ∘ₗ push ℤ f (m + 2) + β' ∘ₗ boundary ℤ (m + 1) := by
    refine LinearMap.ext fun x => ?_
    have h0 := h (toEquivariant π E (m + 2) x) 0
    rw [map_zero, add_zero, map_neg] at h0
    change -(g₁ (chainBoundary (m + 1) (toEquivariant π E (m + 2) x))) +
      g₂ (chainPush f hf (m + 2) (toEquivariant π E (m + 2) x)) = α x at h0
    rw [add_comm] at h0
    exact h0.symm
  set B : Set E := base ⁻¹' D with hB
  set B' : Set E' := base' ⁻¹' D' with hB'
  let X : Type u := invariantPart hbase D
  let X' : Type u := invariantPart hbase' D'
  let fB : C(X, X') := restrictedMap f hfB
  have hfB' : ∀ (p : π) (x : X), fB (p • x) = p • fB x := fun p x => Subtype.ext (hf p x.1)
  have hfreeB : ∀ (p : π) (x : X), p • x = x → p = 1 := fun p x e =>
    hfree p x.1 (congrArg Subtype.val e)
  have hfreeB' : ∀ (p : π) (x : X'), p • x = x → p = 1 := fun p x e =>
    hfree' p x.1 (congrArg Subtype.val e)
  have hPB := projective_coneModule (E := X) (E' := X') hfreeB hfreeB'
  set dB := coneBoundary (π := π) fB hfB' with hdB
  have hexactB : ∀ i, chainCycles dB i ≤ LinearMap.range (dB i) := fun i =>
    chainCycles_le_range_of_degree fB hfB' i
      (fun n => chainSurjective_restricted f hfB hq n)
      fun n _ => chainInjective_restricted f hfB hq n
  set ιB : C(X, E) := inclTop hbase D with hιB
  set ιB' : C(X', E') := inclTop hbase' D' with hιB'
  have hιe : ∀ (p : π) (x : X), ιB (p • x) = p • ιB x := fun _ _ => rfl
  have hιe' : ∀ (p : π) (x : X'), ιB' (p • x) = p • ιB' x := fun _ _ => rfl
  have hsq : ∀ (n : ℕ) (c : Chains ℤ X n),
      push ℤ ιB' n (push ℤ fB n c) = push ℤ f n (push ℤ ιB n c) := fun n c => by
    rw [push_comp, push_comp]
    rfl
  set u := equivariantCochainMap (β'.comp (push ℤ ιB (m + 1)))
    (equivariant_comp_push ιB hιe hβ'e) with hu
  set u' := equivariantCochainMap (γ'.comp (push ℤ ιB' (m + 2)))
    (equivariant_comp_push ιB' hιe' hγ'e) with hu'
  obtain ⟨θ, hθ⟩ : ∃ θ : coneModule π X X' (m + 1 + 1) →ₗ[Λ] Λ,
      ∀ (x : EquivariantChains π X (m + 1)) (y : EquivariantChains π X' (m + 2)),
        θ (x, y) = -u x + u' y :=
    ⟨((-u).coprod u' :
      EquivariantChains π X (m + 1) × EquivariantChains π X' (m + 2) →ₗ[Λ] Λ), fun _ _ => rfl⟩
  have hθv : ∀ v, dB (m + 1) v = 0 → θ v = 0 := by
    intro v hv
    obtain ⟨⟨x, y⟩, rfl⟩ := hexactB (m + 2) hv
    change θ (-(chainBoundary (m + 1) x), chainPush fB hfB' (m + 2) x +
      chainBoundary (m + 2) y) = 0
    rw [hθ, map_neg, neg_neg]
    set x₀ : Chains ℤ X (m + 2) := (toEquivariant π X (m + 2)).symm x with hx₀
    set y₀ : Chains ℤ X' (m + 2 + 1) := (toEquivariant π X' (m + 2 + 1)).symm y with hy₀
    change β' (push ℤ ιB (m + 1) (boundary ℤ (m + 1) x₀)) +
      γ' (push ℤ ιB' (m + 2) (push ℤ fB (m + 2) x₀ + boundary ℤ (m + 2) y₀)) = 0
    rw [map_add, map_add, hsq, push_boundary, push_boundary]
    have h1 : γ' (boundary ℤ (m + 2) (push ℤ ιB' (m + 2 + 1) y₀)) = 0 :=
      LinearMap.congr_fun hγ'c _
    have h2 := hαB (push ℤ ιB (m + 2) x₀)
      (push_supportedIn ℤ ιB (A := univ) (fun z _ => z.2) _ (mem_supportedIn_univ _))
    rw [h1, add_zero, add_comm]
    exact (LinearMap.congr_fun hdec (push ℤ ιB (m + 2) x₀)).symm.trans h2
  obtain ⟨η, hη⟩ := exists_comp_of_vanishes_cycles dB (coneBoundary_boundary fB hfB') (m + 1)
    (fun i _ => hexactB i) θ hθv
  change EquivariantChains π X m × EquivariantChains π X' (m + 1) →ₗ[Λ] Λ at η
  set η₁ := η ∘ₗ LinearMap.inl Λ _ _ with hη₁
  set η₂ := η ∘ₗ LinearMap.inr Λ _ _ with hη₂
  have hsplit' : ∀ x y, η (x, y) = η₁ x + η₂ y := fun x y => by
    change η (x, y) = η (x, 0) + η (0, y)
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have h' : ∀ (x : EquivariantChains π X (m + 1)) (y : EquivariantChains π X' (m + 2)),
      η₁ (-(chainBoundary m x)) +
        η₂ (chainPush fB hfB' (m + 1) x + chainBoundary (m + 1) y) = -u x + u' y := fun x y =>
    (hsplit' _ _).symm.trans ((LinearMap.congr_fun hη (x, y)).trans (hθ x y))
  set μ := underlyingCochain η₁ with hμ
  set lam := underlyingCochain η₂ with hlam
  have hμe : IsEquivariantCochain μ := underlyingCochain_equivariant η₁
  have hlame : IsEquivariantCochain lam := underlyingCochain_equivariant η₂
  have hlam' : ∀ y : Chains ℤ X' (m + 2), γ' (push ℤ ιB' (m + 2) y) =
      lam (boundary ℤ (m + 1) y) := by
    intro y
    have h0 := h' 0 (toEquivariant π X' (m + 2) y)
    rw [map_zero, neg_zero, map_zero, zero_add, map_zero, zero_add, map_zero, neg_zero,
      zero_add] at h0
    exact h0.symm
  have hμ' : ∀ x : Chains ℤ X (m + 1), β' (push ℤ ιB (m + 1) x) =
      μ (boundary ℤ m x) - lam (push ℤ fB (m + 1) x) := by
    intro x
    have h0 := h' (toEquivariant π X (m + 1) x) 0
    rw [map_zero, add_zero, map_zero, add_zero, map_neg] at h0
    change -μ (boundary ℤ m x) + lam (push ℤ fB (m + 1) x) = -β' (push ℤ ιB (m + 1) x) at h0
    rw [← neg_inj, ← h0]
    abel
  set L := extendCochain hbase' D' lam with hL
  set N := extendCochain hbase D μ with hN
  have hLe : IsEquivariantCochain L := extendCochain_equivariant hbase' D' hlame
  have hNe : IsEquivariantCochain N := extendCochain_equivariant hbase D hμe
  have hLp : ∀ c, L (push ℤ ιB' (m + 1) c) = lam c := extendCochain_push hbase' D' lam
  have hNp : ∀ c, N (push ℤ ιB m c) = μ c := extendCochain_push hbase D μ
  refine ⟨γ' - L ∘ₗ boundary ℤ (m + 1), ?_, ?_, ?_,
    β' + L ∘ₗ push ℤ f (m + 1) - N ∘ₗ boundary ℤ m, ?_, ?_, ?_⟩
  · intro p c
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, ← push_boundary, hγ'e p, hLe p, mul_sub]
  · refine LinearMap.ext fun c => ?_
    change γ' (boundary ℤ (m + 2) c) - L (boundary ℤ (m + 1) (boundary ℤ (m + 2) c)) = 0
    have h1 : γ' (boundary ℤ (m + 2) c) = 0 := LinearMap.congr_fun hγ'c c
    have h2 : boundary ℤ (m + 1) (boundary ℤ (m + 2) c) = 0 :=
      (singularComplex ℤ E').d_sq (m + 1) c
    rw [h1, h2, map_zero, sub_zero]
  · intro c hc
    obtain ⟨c₀, rfl⟩ := exists_push_incl hbase' D' hc
    change γ' (push ℤ ιB' (m + 2) c₀) - L (boundary ℤ (m + 1) (push ℤ ιB' (m + 2) c₀)) = 0
    rw [← push_boundary, hLp, hlam', sub_self]
  · intro p c
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      push_translate_comm f hf, ← push_boundary, hβ'e p, hLe p, hNe p, mul_sub, mul_add]
  · intro c hc
    obtain ⟨c₀, rfl⟩ := exists_push_incl hbase D hc
    change β' (push ℤ ιB (m + 1) c₀) + L (push ℤ f (m + 1) (push ℤ ιB (m + 1) c₀)) -
      N (boundary ℤ m (push ℤ ιB (m + 1) c₀)) = 0
    rw [← hsq, ← push_boundary, hLp, hNp, hμ']
    abel
  · refine LinearMap.ext fun c => ?_
    change α c = γ' (push ℤ f (m + 2) c) - L (boundary ℤ (m + 1) (push ℤ f (m + 2) c)) +
      (β' (boundary ℤ (m + 1) c) + L (push ℤ f (m + 1) (boundary ℤ (m + 1) c)) -
        N (boundary ℤ m (boundary ℤ (m + 1) c)))
    have h1 : boundary ℤ m (boundary ℤ (m + 1) c) = 0 := (singularComplex ℤ E).d_sq m c
    have h2 := LinearMap.congr_fun hdec c
    rw [h1, map_zero, sub_zero, push_boundary]
    refine h2.trans ?_
    change γ' (push ℤ f (m + 2) c) + β' (boundary ℤ (m + 1) c) = _
    abel

end Decomposition

section Extension

variable {π : Type} [Group π] {E M : Type u} [TopologicalSpace E] [MulAction π E]
  [ContinuousConstSMul π E] [TopologicalSpace M]

local notation "Λ" => MonoidAlgebra ℤ π

theorem exists_small_of_pairIso {S K : Set E}
    (h : ∀ q, PairIso ℤ (S ∩ K) S K univ q) (q : ℕ) (x : Chains ℤ E q)
    (hx : ∀ m (e : q = m + 1), boundary ℤ m (e ▸ x) ∈ supportedIn ℤ S m ⊔ supportedIn ℤ K m) :
    ∃ y : Chains ℤ E (q + 1),
      x - boundary ℤ q y ∈ supportedIn ℤ S q ⊔ supportedIn ℤ K q := by
  obtain ⟨s, hs, hxs⟩ : ∃ s ∈ supportedIn ℤ S q, x - s ∈ relCycles ℤ K univ q := by
    cases q with
    | zero =>
      exact ⟨0, zero_mem _, by rw [sub_zero]; exact ⟨mem_supportedIn_univ _, trivial⟩⟩
    | succ m =>
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (hx m rfl)
      change a + b = boundary ℤ m x at hab
      have haZ : a ∈ relCycles ℤ (S ∩ K) S m := by
        refine ⟨ha, ?_⟩
        cases m with
        | zero => trivial
        | succ n =>
          change boundary ℤ n a ∈ supportedIn ℤ (S ∩ K) n
          refine mem_supportedIn_inter ((supportedComplex ℤ S).d_mem ha) ?_
          have e : boundary ℤ n a = -boundary ℤ n b := by
            refine eq_neg_of_add_eq_zero_left ?_
            rw [← map_add, hab]
            exact (singularComplex ℤ E).d_sq n x
          rw [e]
          exact neg_mem ((supportedComplex ℤ K).d_mem hb)
      have haK : RelBounds ℤ K univ m a := by
        refine ⟨x, mem_supportedIn_univ _, ?_⟩
        rw [← hab, sub_add_cancel_left]
        exact neg_mem hb
      obtain ⟨s, hs, hsa⟩ := (h m).inj a haZ haK
      refine ⟨s, hs, mem_supportedIn_univ _, ?_⟩
      change boundary ℤ m (x - s) ∈ supportedIn ℤ K m
      have e : boundary ℤ m (x - s) = (a - boundary ℤ m s) + b := by
        rw [map_sub, ← hab]
        abel
      rw [e]
      exact add_mem (supportedComplex_mono inter_subset_right _ hsa) hb
  obtain ⟨z, hz, y, -, hy⟩ := (h q).surj _ hxs
  refine ⟨y, Submodule.mem_sup.2 ⟨s + z, add_mem hs hz.1, x - s - z - boundary ℤ q y, hy, ?_⟩⟩
  abel

theorem exists_cocycle_extension {base : C(E, M)} (hbase : IsQuotientCoveringMap base π)
    {W K : Set M}
    (h : ∀ q, PairIso ℤ (base ⁻¹' (W ∩ K)) (base ⁻¹' W) (base ⁻¹' K) univ q) (k : ℕ)
    {α₀ : Chains ℤ (invariantPart hbase W) k →ₗ[ℤ] Λ} (hα : IsEquivariantCochain α₀)
    (hαc : α₀ ∘ₗ boundary ℤ k = 0)
    (hα0 : ∀ c, push ℤ (inclTop hbase W) k c ∈ supportedIn ℤ (base ⁻¹' K) k → α₀ c = 0) :
    ∃ α : Chains ℤ E k →ₗ[ℤ] Λ, IsEquivariantCochain α ∧ α ∘ₗ boundary ℤ k = 0 ∧
      (∀ c ∈ supportedIn ℤ (base ⁻¹' K) k, α c = 0) ∧
        α ∘ₗ push ℤ (inclTop hbase W) k = α₀ := by
  set α₁ := extendCochain hbase W α₀ with hα₁
  have hα₁e : IsEquivariantCochain α₁ := extendCochain_equivariant hbase W hα
  have hα₁p : ∀ c, α₁ (push ℤ (inclTop hbase W) k c) = α₀ c := extendCochain_push hbase W α₀
  have hα₁K : ∀ c ∈ supportedIn ℤ (base ⁻¹' K) k, α₁ c = 0 := by
    intro c hc
    have hle : supportedIn ℤ (base ⁻¹' K) k ≤ LinearMap.ker α₁ := by
      refine supported_le fun τ hτ => ?_
      rw [LinearMap.mem_ker]
      by_cases hW : ∀ t, base (τ t) ∈ W
      · obtain ⟨c₀, hc₀⟩ := exists_push_incl hbase W
          (generator_mem_supported (R := ℤ) hW)
        rw [← hc₀, hα₁p]
        refine hα0 _ ?_
        rw [hc₀]
        exact generator_mem_supported hτ
      · exact extendCochain_of_not hbase W α₀ hW
    exact hle hc
  let SD : SplitData ℤ π E :=
    { total := univ
      left := base ⁻¹' W
      right := base ⁻¹' K
      total_invariant := fun _ _ _ => mem_univ _
      left_invariant := preimage_invariant hbase _
      right_invariant := preimage_invariant hbase _
      free := free_of_covering hbase
      degree := 0
      fundamental := 0
      fundamental_mem := Submodule.zero_mem _ }
  have hSD : SD.IsSplit := by
    refine ⟨trivial, fun a _ => map_zero _, fun q x _ hr => ?_⟩
    obtain ⟨y, hy⟩ := exists_small_of_pairIso
      (by simpa only [preimage_inter] using h) q x fun m e => by
        subst e
        exact hr
    exact ⟨y, mem_supportedIn_univ _, Submodule.mem_sup_left hy⟩
  set θ := α₁ ∘ₗ boundary ℤ k with hθ
  have hθe : IsEquivariantCochain θ := fun g c => by
    simp only [hθ, LinearMap.comp_apply, ← push_boundary, hα₁e g]
  have hθs : ∀ c ∈ SD.small (k + 1), θ c = 0 := by
    have hle : SD.small (k + 1) ≤ LinearMap.ker θ := by
      refine sup_le (fun c hc => ?_) fun c hc => ?_
      · obtain ⟨c₀, rfl⟩ := exists_push_incl hbase W hc
        change α₁ (boundary ℤ k (push ℤ (inclTop hbase W) (k + 1) c₀)) = 0
        rw [← push_boundary, hα₁p]
        exact LinearMap.congr_fun hαc c₀
      · exact hα₁K _ ((supportedComplex ℤ (base ⁻¹' K)).d_mem hc)
    exact fun c hc => hle hc
  set χ := θ ∘ₗ SD.contraction k with hχ
  have hχθ : ∀ c, θ c = χ (boundary ℤ k c) := by
    intro c
    refine SplitData.vanishing_succ hSD hθe hθs (fun y _ => ?_)
      (fun e => absurd (show (0 : ℕ) = k + 1 from e) (by omega)) c (mem_supportedIn_univ c)
    change α₁ (boundary ℤ k (boundary ℤ (k + 1) y)) = 0
    rw [show boundary ℤ k (boundary ℤ (k + 1) y) = 0 from (singularComplex ℤ E).d_sq k y, map_zero]
  have hχs : ∀ c ∈ SD.small k, χ c = 0 := fun c hc => by
    change θ (SD.contraction k c) = 0
    rw [SD.contraction_small k hc, map_zero]
  refine ⟨α₁ - χ, fun g c => ?_, LinearMap.ext fun c => ?_, fun c hc => ?_,
    LinearMap.ext fun c => ?_⟩
  · have hχe : χ (push ℤ (translate π g) k c) = MonoidAlgebra.single g 1 * χ c := by
      change θ (SD.contraction k (push ℤ (translate π g) k c)) = _
      rw [SD.contraction_translate, hθe]
      rfl
    rw [LinearMap.sub_apply, LinearMap.sub_apply, hα₁e g, hχe, mul_sub]
  · change α₁ (boundary ℤ k c) - χ (boundary ℤ k c) = 0
    rw [← hχθ]
    exact sub_self _
  · rw [LinearMap.sub_apply, hα₁K c hc, hχs c (Submodule.mem_sup_right hc), sub_zero]
  · change α₁ (push ℤ (inclTop hbase W) k c) - χ (push ℤ (inclTop hbase W) k c) = α₀ c
    rw [hα₁p, hχs _ (Submodule.mem_sup_left
      (push_supportedIn ℤ (inclTop hbase W) (A := univ) (fun z _ => z.2) _
        (mem_supportedIn_univ _))), sub_zero]

end Extension

end Novikov.WallSurgery.Odd
