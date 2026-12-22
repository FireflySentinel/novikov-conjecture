module

public import Novikov.WallSurgery.Even.StablyFree

@[expose] public section

noncomputable section

open Set Function Topology LinearMap
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.WallSurgery.Odd

open Novikov.LefschetzDuality Novikov.WhiteheadGroup
open _root_.Novikov.WallSurgery.Even

universe u

variable {d k : ℕ} {E E' : Type u} [TopologicalSpace E] [TopologicalSpace E']
  [MulAction (Multiplicative (Fin d → ℤ)) E]
  [ContinuousConstSMul (Multiplicative (Fin d → ℤ)) E]
  [MulAction (Multiplicative (Fin d → ℤ)) E']
  [ContinuousConstSMul (Multiplicative (Fin d → ℤ)) E']
  {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "π" => Multiplicative (Fin d → ℤ)

local notation "R" => MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ))

local notation "Cch" => EquivariantChains (Multiplicative (Fin d → ℤ)) E

local notation "Cch'" => EquivariantChains (Multiplicative (Fin d → ℤ)) E'

local notation "K" => coneModule (Multiplicative (Fin d → ℤ)) E E'

def supportedChains (S : Set E) (hS : ∀ (g : π) x, x ∈ S → g • x ∈ S) (n : ℕ) :
    Submodule R (Cch n) where
  carrier := {c | (toEquivariant π E n).symm c ∈ supportedIn ℤ S n}
  add_mem' ha hb := Submodule.add_mem (supportedIn ℤ S n) ha hb
  zero_mem' := Submodule.zero_mem (supportedIn ℤ S n)
  smul_mem' a c hc := by
    induction a using MonoidAlgebra.induction_linear with
    | zero =>
      rw [zero_smul]
      exact Submodule.zero_mem (supportedIn ℤ S n)
    | add a b ha hb =>
      rw [add_smul]
      exact Submodule.add_mem (supportedIn ℤ S n) ha hb
    | single g r =>
      rw [single_smul_chains]
      exact Submodule.smul_mem (supportedIn ℤ S n) r
        (push_supportedIn ℤ (translate π g) (A := S) (fun x hx => hS g x hx) n hc)

structure SequenceData (f : C(E, E')) (hf : ∀ (g : π) x, f (g • x) = g • f x) (S : Set E)
    (hS : ∀ (g : π) x, x ∈ S → g • x ∈ S) (ι : Type) [Fintype ι] (k : ℕ) where
  core : ι → Cch k
  parallel : ι → Cch k
  meridian : ι → Cch k
  disc : ι → Cch (k + 1)
  collar : ι → Cch (k + 1)
  filling : ι → Cch' (k + 1)
  parallel_mem : ∀ i, parallel i ∈ supportedChains S hS k
  meridian_mem : ∀ i, meridian i ∈ supportedChains S hS k
  core_cycle : ∀ i, (toEquivariant π E k).symm (core i) ∈ (singularComplex ℤ E).cycles k
  boundary_disc : ∀ i, chainBoundary k (disc i) = meridian i
  boundary_collar : ∀ i, chainBoundary k (collar i) = parallel i - core i
  boundary_filling : ∀ i, chainBoundary k (filling i) = chainPush f hf k (core i)
  relative : ∀ z : Cch (k + 1), chainBoundary k z ∈ supportedChains S hS k →
    ∃ (a : ι → R) (w : Cch (k + 1 + 1)), z - (∑ i, a i • disc i) - chainBoundary (k + 1) w ∈
      supportedChains S hS (k + 1)
  unique : ∀ (a : ι → R) (w : Cch (k + 1 + 1)),
    (∑ i, a i • disc i) - chainBoundary (k + 1) w ∈ supportedChains S hS (k + 1) → a = 0
  injective_off : ∀ u ∈ supportedChains S hS (k + 1), chainBoundary k u = 0 →
    ∀ y : Cch' (k + 1 + 1), chainPush f hf (k + 1) u = chainBoundary (k + 1) y →
      ∃ w ∈ supportedChains S hS (k + 1 + 1), u = chainBoundary (k + 1) w
  surjective_off : ∀ y : Cch' (k + 1), chainBoundary k y = 0 →
    ∃ u ∈ supportedChains S hS (k + 1), chainBoundary k u = 0 ∧
      ∃ b : Cch' (k + 1 + 1), y = chainPush f hf (k + 1) u + chainBoundary (k + 1) b
  surjective : ∀ n, ChainSurjective f n
  injective : ∀ n, n ≠ k → n ≠ k + 1 → ChainInjective f n
  generated : ∀ v ∈ chainCycles (coneBoundary f hf) (k + 1),
    ∃ a : ι → R, v - ∑ i, a i • (show K (k + 1) from (core i, -filling i)) ∈
      LinearMap.range (coneBoundary f hf (k + 1))
  cocycle : ∀ i, k + 2 ≤ i → ∀ t : K (i + 1) →ₗ[R] R, t ∘ₗ coneBoundary f hf (i + 1) = 0 →
    ∃ g : K i →ₗ[R] R, g ∘ₗ coneBoundary f hf i = t
  cocycle_off : ∀ θ : K (k + 2) →ₗ[R] R, θ ∘ₗ coneBoundary f hf (k + 2) = 0 →
    ∃ η : K (k + 1) →ₗ[R] R, ∀ (s : Cch (k + 1)) (y : Cch' (k + 1 + 1)),
      s ∈ supportedChains S hS (k + 1) →
        θ (show K (k + 2) from (s, y)) = η (coneBoundary f hf (k + 1) (show K (k + 2) from (s, y)))

namespace SequenceData

variable {f : C(E, E')} {hf : ∀ (g : Multiplicative (Fin d → ℤ)) x, f (g • x) = g • f x}
  {S : Set E} {hS : ∀ (g : Multiplicative (Fin d → ℤ)) x, x ∈ S → g • x ∈ S}
  (D : SequenceData f hf S hS ι k)

def relations : Submodule R (ι ⊕ ι → R) where
  carrier := {x | ∃ s ∈ supportedChains S hS (k + 1),
    (∑ i, x (.inl i) • D.meridian i) + (∑ i, x (.inr i) • D.parallel i) = chainBoundary k s}
  add_mem' := by
    rintro x y ⟨s, hs, e⟩ ⟨t, ht, e'⟩
    refine ⟨s + t, add_mem hs ht, ?_⟩
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add, ← e, ← e']
    abel
  zero_mem' := ⟨0, zero_mem _, by
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, map_zero]⟩
  smul_mem' := by
    rintro a x ⟨s, hs, e⟩
    refine ⟨a • s, Submodule.smul_mem _ _ hs, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, ← smul_add, map_smul, e]

abbrev Extra (k n : ℕ) (ι : Type) := {_i : ι // n = k + 2} → R

abbrev BigModule (X X' : Type u) [TopologicalSpace X] [TopologicalSpace X']
    [MulAction (Multiplicative (Fin d → ℤ)) X] [ContinuousConstSMul (Multiplicative (Fin d → ℤ)) X]
    [MulAction (Multiplicative (Fin d → ℤ)) X'] [ContinuousConstSMul (Multiplicative (Fin d → ℤ)) X']
    (j : ℕ) (κ : Type) (n : ℕ) : Type u :=
  coneModule (Multiplicative (Fin d → ℤ)) X X' n × Extra (d := d) j n κ

def attach (n : ℕ) (i : {_i : ι // n + 1 = k + 2}) : K n :=
  (show k + 1 = n by have := i.2; omega) ▸ (show K (k + 1) from (D.core i.1, -D.filling i.1))

def differential (n : ℕ) :
    BigModule (d := d) E E' k ι (n + 1) →ₗ[R] BigModule (d := d) E E' k ι n :=
  LinearMap.inl R (K n) (Extra (d := d) k n ι) ∘ₗ
    (coneBoundary f hf n ∘ₗ LinearMap.fst R _ _ +
      (Fintype.linearCombination R (D.attach n)) ∘ₗ LinearMap.snd R _ _)

omit [DecidableEq ι] in
theorem differential_apply (n : ℕ) (v : K (n + 1)) (e : Extra (d := d) k (n + 1) ι) :
    D.differential n (v, e) = (coneBoundary f hf n v + ∑ i, e i • D.attach n i, 0) := rfl

omit [DecidableEq ι] in
theorem attach_cycle (n : ℕ) (i : {_i : ι // n + 1 + 1 = k + 2}) :
    coneBoundary f hf n (D.attach (n + 1) i) = 0 := by
  obtain ⟨i, h⟩ := i
  obtain rfl : n = k := by omega
  change coneBoundary f hf n ((D.core i, -D.filling i) : K (n + 1)) = 0
  have hc : ∀ (m : ℕ) (c : Cch m) (y : Cch' (m + 1)),
      (toEquivariant π E m).symm c ∈ (singularComplex ℤ E).cycles m →
        chainPush f hf m c + chainBoundary m y = 0 →
          coneBoundary f hf m ((c, y) : K (m + 1)) = 0 := by
    intro m c y hcy h2
    cases m with
    | zero => exact h2
    | succ m =>
      refine Prod.ext ?_ h2
      change -(chainBoundary m c) = 0
      exact neg_eq_zero.2 hcy
  refine hc n _ _ (D.core_cycle i) ?_
  rw [map_neg, D.boundary_filling, add_neg_cancel]

omit [DecidableEq ι] in
theorem differential_differential (n : ℕ) :
    D.differential n ∘ₗ D.differential (n + 1) = 0 := by
  refine LinearMap.ext fun ⟨v, e⟩ => ?_
  rw [LinearMap.comp_apply, differential_apply, differential_apply, LinearMap.zero_apply]
  refine Prod.ext ?_ rfl
  change coneBoundary f hf n (coneBoundary f hf (n + 1) v + ∑ i, e i • D.attach (n + 1) i) +
    ∑ i, (0 : R) • D.attach n i = 0
  have h := LinearMap.congr_fun (coneBoundary_boundary f hf n) v
  rw [LinearMap.comp_apply, LinearMap.zero_apply] at h
  rw [map_add, map_sum, h, zero_add]
  simp only [map_smul, D.attach_cycle, smul_zero, Finset.sum_const_zero, zero_smul, add_zero]

omit [DecidableEq ι] in
theorem projective_module (hfree : ∀ (g : π) (x : E), g • x = x → g = 1)
    (hfree' : ∀ (g : π) (x : E'), g • x = x → g = 1) (n : ℕ) :
    Module.Projective R (K n × Extra (d := d) k n ι) := by
  have h1 := fun n => projective_equivariantChains (E := E) hfree n
  have h2 := fun n => projective_equivariantChains (E := E') hfree' n
  have : Module.Projective R (K n) := by
    cases n with
    | zero => exact h2 0
    | succ i =>
      have := h1 i
      have := h2 (i + 1)
      exact inferInstanceAs (Module.Projective R (Cch i × Cch' (i + 1)))
  infer_instance

omit [DecidableEq ι] in
theorem cone_cycle_of_cycle (n : ℕ) (hn : n ≠ k + 2) (v : K n) (e : Extra (d := d) k n ι)
    (h : (v, e) ∈ chainCycles D.differential n) : v ∈ chainCycles (coneBoundary f hf) n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    have h1 : D.differential n (v, e) = 0 := h
    rw [differential_apply] at h1
    have h2 : coneBoundary f hf n v + ∑ i, e i • D.attach n i = 0 := congrArg Prod.fst h1
    have : IsEmpty {_i : ι // n + 1 = k + 2} := ⟨fun i => hn i.2⟩
    rwa [Fintype.sum_empty, add_zero] at h2

omit [Fintype ι] [DecidableEq ι] in
theorem extra_eq_zero (n : ℕ) (hn : n ≠ k + 2) (e : Extra (d := d) k n ι) : e = 0 :=
  funext fun i => (hn i.2).elim

omit [DecidableEq ι] in
theorem exact_differential (i : ℕ) (hi : i ≠ k + 2) :
    chainCycles D.differential i ≤ LinearMap.range (D.differential i) := by
  rintro ⟨v, e⟩ h
  have he := extra_eq_zero (d := d) (k := k) (ι := ι) i hi e
  have hv := D.cone_cycle_of_cycle i hi v e h
  by_cases h1 : i = k + 1
  · subst h1
    obtain ⟨a, t, ht⟩ := D.generated v hv
    refine ⟨(t, fun j => a j.1), ?_⟩
    rw [differential_apply, he]
    refine Prod.ext ?_ rfl
    change coneBoundary f hf (k + 1) t + ∑ j : {_i : ι // k + 1 + 1 = k + 2},
      a j.1 • D.attach (k + 1) j = v
    have e1 : ∑ j : {_i : ι // k + 1 + 1 = k + 2}, a j.1 • D.attach (k + 1) j =
        ∑ j, a j • (show K (k + 1) from (D.core j, -D.filling j)) :=
      Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun _ => rfl) _ _ fun _ => rfl
    rw [e1, ht, sub_add_cancel]
  · obtain ⟨t, ht⟩ := chainCycles_le_range_of_degree f hf i D.surjective
      (fun n hn => D.injective n (by omega) (by omega)) hv
    refine ⟨(t, 0), ?_⟩
    rw [differential_apply, ht, he]
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]

omit [DecidableEq ι] in
theorem cocycle_differential (i : ℕ) (hi : k + 2 ≤ i)
    (t : (K (i + 1) × Extra (d := d) k (i + 1) ι) →ₗ[R] R)
    (ht : t ∘ₗ D.differential (i + 1) = 0) :
    ∃ g : (K i × Extra (d := d) k i ι) →ₗ[R] R, g ∘ₗ D.differential i = t := by
  have h1 : (t ∘ₗ LinearMap.inl R _ _) ∘ₗ coneBoundary f hf (i + 1) = 0 := by
    refine LinearMap.ext fun v => ?_
    have h := LinearMap.congr_fun ht (v, 0)
    rw [LinearMap.comp_apply, differential_apply] at h
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at h
    exact h
  obtain ⟨g, hg⟩ := D.cocycle i hi _ h1
  refine ⟨g ∘ₗ LinearMap.fst R _ _, LinearMap.ext fun ⟨v, e⟩ => ?_⟩
  have he : e = 0 := extra_eq_zero (d := d) (k := k) (ι := ι) (i + 1) (by omega) e
  subst he
  rw [LinearMap.comp_apply, differential_apply, LinearMap.comp_apply]
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, LinearMap.fst_apply]
  exact LinearMap.congr_fun hg v

omit [DecidableEq ι] in
theorem attach_sum (e : ι → R) :
    ∑ j : {_i : ι // k + 1 + 1 = k + 2}, e j.1 • D.attach (k + 1) j =
      ∑ j, e j • (show K (k + 1) from (D.core j, -D.filling j)) :=
  Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun _ => rfl) _ _ fun _ => rfl

omit [DecidableEq ι] in
theorem differential_top (x : Cch (k + 1)) (y : Cch' (k + 1 + 1))
    (e : Extra (d := d) k (k + 2) ι) :
    D.differential (k + 1) ((show K (k + 2) from (x, y)), e) = 0 ↔
      chainBoundary k x = ∑ i, e ⟨i, rfl⟩ • D.core i ∧
        chainPush f hf (k + 1) x + chainBoundary (k + 1) y =
          ∑ i, e ⟨i, rfl⟩ • D.filling i := by
  rw [differential_apply, Prod.ext_iff]
  have e1 : ∑ j : {_i : ι // k + 1 + 1 = k + 2}, e j • D.attach (k + 1) j =
      ∑ j, e ⟨j, rfl⟩ • (show K (k + 1) from (D.core j, -D.filling j)) :=
    D.attach_sum fun j => e ⟨j, rfl⟩
  simp only [Prod.fst_zero, Prod.snd_zero, and_true]
  rw [e1]
  have e2 : ∑ j, e ⟨j, rfl⟩ • (show K (k + 1) from (D.core j, -D.filling j)) =
      (show K (k + 1) from (∑ j, e ⟨j, rfl⟩ • D.core j, -∑ j, e ⟨j, rfl⟩ • D.filling j)) := by
    refine Prod.ext ?_ ?_
    · change (∑ j, e ⟨j, rfl⟩ • ((D.core j, -D.filling j) : Cch k × Cch' (k + 1))).1 = _
      rw [Prod.fst_sum]
      rfl
    · change (∑ j, e ⟨j, rfl⟩ • ((D.core j, -D.filling j) : Cch k × Cch' (k + 1))).2 = _
      rw [Prod.snd_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => smul_neg _ _
  rw [e2]
  have e3 : coneBoundary f hf (k + 1) (show K (k + 2) from (x, y)) =
      (show K (k + 1) from (-(chainBoundary k x), chainPush f hf (k + 1) x + chainBoundary (k + 1) y)) :=
    rfl
  rw [e3]
  change ((-(chainBoundary k x) + ∑ j, e ⟨j, rfl⟩ • D.core j,
      chainPush f hf (k + 1) x + chainBoundary (k + 1) y +
        -∑ j, e ⟨j, rfl⟩ • D.filling j) : Cch k × Cch' (k + 1)) = 0 ↔ _
  rw [Prod.mk_eq_zero, neg_add_eq_zero, add_neg_eq_zero]

theorem exists_coefficients
    (hfree : ∀ (g : π) (x : E), g • x = x → g = 1)
    (hfree' : ∀ (g : π) (x : E'), g • x = x → g = 1) :
    (∃ p q : ℕ, Nonempty ((D.relations × (Fin p → R)) ≃ₗ[R] (Fin q → R))) ∧
      ∀ g : D.relations →ₗ[R] R, ∃ α β : ι → R, ∀ x : D.relations,
        g x = (∑ i, α i * x.1 (.inl i)) + ∑ i, β i * x.1 (.inr i) := by
  have := projective_module (k := k) (ι := ι) hfree hfree'
  have hdd := D.differential_differential
  have hreg := regular_freeAbelian d
  have := hreg.noetherian
  set Z := chainCycles D.differential (k + 2) with hZ
  have hδ : ∀ a : ι → R, chainBoundary k (∑ i, a i • D.disc i) = ∑ i, a i • D.meridian i := by
    intro a
    simp only [map_sum, map_smul, D.boundary_disc]
  have hρ : ∀ a : ι → R, chainBoundary k (∑ i, a i • D.collar i) =
      (∑ i, a i • D.parallel i) - ∑ i, a i • D.core i := by
    intro a
    simp only [map_sum, map_smul, D.boundary_collar, smul_sub, Finset.sum_sub_distrib]
  have hh : ∀ a : ι → R, chainBoundary k (∑ i, a i • D.filling i) =
      chainPush f hf k (∑ i, a i • D.core i) := by
    intro a
    simp only [map_sum, map_smul, D.boundary_filling]
  have hpS : ∀ a : ι → R, (∑ i, a i • D.parallel i) ∈ supportedChains S hS k := fun a =>
    sum_mem fun i _ => Submodule.smul_mem _ _ (D.parallel_mem i)
  have hcond : ∀ z : Z, ∀ (e : ι → R), (∀ i, e i = z.1.2 ⟨i, rfl⟩) →
      chainBoundary k (show Cch (k + 1) × Cch' (k + 1 + 1) from z.1.1).1 = ∑ i, e i • D.core i ∧
        chainPush f hf (k + 1) (show Cch (k + 1) × Cch' (k + 1 + 1) from z.1.1).1 +
          chainBoundary (k + 1) (show Cch (k + 1) × Cch' (k + 1 + 1) from z.1.1).2 =
            ∑ i, e i • D.filling i := by
    intro z e he
    have h := (D.differential_top (show Cch (k + 1) × Cch' (k + 1 + 1) from z.1.1).1
      (show Cch (k + 1) × Cch' (k + 1 + 1) from z.1.1).2 z.1.2).1 z.2
    simpa only [he] using h
  let ev : Z →ₗ[R] (ι → R) :=
    { toFun := fun z i => z.1.2 ⟨i, rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let px : Z →ₗ[R] Cch (k + 1) :=
    (show K (k + 2) →ₗ[R] Cch (k + 1) from LinearMap.fst R (Cch (k + 1)) (Cch' (k + 1 + 1))) ∘ₗ
      LinearMap.fst R (K (k + 2)) (Extra (d := d) k (k + 2) ι) ∘ₗ Z.subtype
  let py : Z →ₗ[R] Cch' (k + 1 + 1) :=
    (show K (k + 2) →ₗ[R] Cch' (k + 1 + 1) from LinearMap.snd R (Cch (k + 1)) (Cch' (k + 1 + 1))) ∘ₗ
      LinearMap.fst R (K (k + 2)) (Extra (d := d) k (k + 2) ι) ∘ₗ Z.subtype
  have hcond' : ∀ z : Z, chainBoundary k (px z) = ∑ i, ev z i • D.core i ∧
      chainPush f hf (k + 1) (px z) + chainBoundary (k + 1) (py z) =
        ∑ i, ev z i • D.filling i := fun z => hcond z (ev z) fun _ => rfl
  let G : Submodule R (Z × (ι → R)) :=
    { carrier := {p | ∃ w : Cch (k + 1 + 1),
        px p.1 + (∑ i, ev p.1 i • D.collar i) - (∑ i, p.2 i • D.disc i) -
          chainBoundary (k + 1) w ∈ supportedChains S hS (k + 1)}
      add_mem' := by
        rintro a b ⟨w, hw⟩ ⟨w', hw'⟩
        refine ⟨w + w', ?_⟩
        have h := add_mem hw hw'
        convert h using 1
        simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply, add_smul,
          Finset.sum_add_distrib]
        abel
      zero_mem' := ⟨0, by
        simp only [Prod.fst_zero, Prod.snd_zero, map_zero, Pi.zero_apply, zero_smul,
          Finset.sum_const_zero, add_zero, sub_zero, zero_mem]⟩
      smul_mem' := by
        rintro c a ⟨w, hw⟩
        refine ⟨c • w, ?_⟩
        have h := Submodule.smul_mem _ c hw
        convert h using 1
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
          ← Finset.smul_sum, smul_add, smul_sub] }
  let pr : G →ₗ[R] Z := LinearMap.fst R Z (ι → R) ∘ₗ G.subtype
  have hpr : Bijective pr := by
    constructor
    · rintro ⟨⟨z, a⟩, w, hw⟩ ⟨⟨z', a'⟩, w', hw'⟩ (h : z = z')
      subst h
      have h1 := sub_mem hw' hw
      have h2 : (∑ i, (a - a') i • D.disc i) - chainBoundary (k + 1) (w' - w) ∈
          supportedChains S hS (k + 1) := by
        convert h1 using 1
        simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, map_sub]
        abel
      have h3 := D.unique _ _ h2
      rw [sub_eq_zero] at h3
      subst h3
      rfl
    · intro z
      have h1 : chainBoundary k (px z + ∑ i, ev z i • D.collar i) ∈ supportedChains S hS k := by
        rw [map_add, (hcond' z).1, hρ, add_sub_cancel]
        exact hpS _
      obtain ⟨a, w, hw⟩ := D.relative _ h1
      exact ⟨⟨(z, a), w, hw⟩, rfl⟩
  let pe := LinearEquiv.ofBijective pr hpr
  let A : Z →ₗ[R] (ι → R) := LinearMap.snd R Z (ι → R) ∘ₗ G.subtype ∘ₗ pe.symm.toLinearMap
  have hA : ∀ z, ∃ w : Cch (k + 1 + 1), px z + (∑ i, ev z i • D.collar i) -
      (∑ i, A z i • D.disc i) - chainBoundary (k + 1) w ∈ supportedChains S hS (k + 1) := by
    intro z
    have h := (pe.symm z).2
    have e : (pe.symm z).1.1 = z := pe.apply_symm_apply z
    change ∃ w, _ at h
    rw [e] at h
    exact h
  have hAu : ∀ (z : Z) (a : ι → R) (w : Cch (k + 1 + 1)),
      px z + (∑ i, ev z i • D.collar i) - (∑ i, a i • D.disc i) - chainBoundary (k + 1) w ∈
        supportedChains S hS (k + 1) → A z = a := by
    intro z a w hw
    have h : (⟨(z, a), w, hw⟩ : G) = pe.symm z := by
      rw [eq_comm, pe.symm_apply_eq]
      rfl
    change (pe.symm z).1.2 = a
    rw [← h]
  have hrel : ∀ z : Z, (Sum.elim (A z) (-ev z)) ∈ D.relations := by
    intro z
    obtain ⟨w, hw⟩ := hA z
    refine ⟨-(px z + (∑ i, ev z i • D.collar i) - (∑ i, A z i • D.disc i) -
      chainBoundary (k + 1) w), neg_mem hw, ?_⟩
    have hbb : chainBoundary k (chainBoundary (k + 1) w) = 0 := chainBoundary_boundary _ _
    rw [map_neg, map_sub, map_sub, map_add, hbb, (hcond' z).1, hρ, hδ]
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
    abel
  let Θ : Z →ₗ[R] D.relations :=
    { toFun := fun z => ⟨Sum.elim (A z) (-ev z), hrel z⟩
      map_add' := fun a b => by
        refine Subtype.ext (funext fun t => ?_)
        rcases t with i | i
        · change A (a + b) i = A a i + A b i
          rw [map_add, Pi.add_apply]
        · change -(ev (a + b) i) = -(ev a i) + -(ev b i)
          rw [map_add, Pi.add_apply, neg_add]
      map_smul' := fun c a => by
        refine Subtype.ext (funext fun t => ?_)
        rcases t with i | i
        · change A (c • a) i = c * A a i
          rw [map_smul, Pi.smul_apply, smul_eq_mul]
        · change -(ev (c • a) i) = c * -(ev a i)
          rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_neg] }
  have hlift : ∀ x : D.relations, ∃ (z : Z) (s : Cch (k + 1)), s ∈ supportedChains S hS (k + 1) ∧
      Θ z = x ∧ chainBoundary k s =
        (∑ i, x.1 (.inl i) • D.meridian i) + (∑ i, x.1 (.inr i) • D.parallel i) ∧
      px z = (∑ i, x.1 (.inl i) • D.disc i) + (∑ i, x.1 (.inr i) • D.collar i) - s ∧
      ∀ i, ev z i = -x.1 (.inr i) := by
    intro x
    obtain ⟨s₀, hs₀, hx⟩ := x.2
    set a : ι → R := fun i => x.1 (.inl i) with ha
    set b : ι → R := fun i => x.1 (.inr i) with hb
    have hneg : ∀ (c : ι → Cch (k + 1)), (∑ i, (-b i) • c i) = -∑ i, b i • c i := fun c => by
      simp only [neg_smul, Finset.sum_neg_distrib]
    set x₀ : Cch (k + 1) := (∑ i, a i • D.disc i) + (∑ i, b i • D.collar i) - s₀ with hx₀
    have hx₀b : chainBoundary k x₀ = -∑ i, b i • D.core i := by
      rw [hx₀, map_sub, map_add, hδ, hρ, ← hx]
      change (∑ i, a i • D.meridian i) + ((∑ i, b i • D.parallel i) - ∑ i, b i • D.core i) -
        ((∑ i, a i • D.meridian i) + ∑ i, b i • D.parallel i) = _
      abel
    set w₀ : Cch' (k + 1) := chainPush f hf (k + 1) x₀ + ∑ i, b i • D.filling i with hw₀
    have hw₀c : chainBoundary k w₀ = 0 := by
      rw [hw₀, map_add, ← chainPush_boundary, hx₀b, hh, map_neg, neg_add_cancel]
    obtain ⟨u, hu, huc, β, hβ⟩ := D.surjective_off w₀ hw₀c
    set x₁ := x₀ - u with hx₁
    have hsum : (∑ i, (-b i) • D.core i) = -∑ i, b i • D.core i := by
      simp only [neg_smul, Finset.sum_neg_distrib]
    have h1 : D.differential (k + 1) ((show K (k + 2) from (x₁, -β)), fun j => -b j.1) = 0 := by
      refine (D.differential_top _ _ _).2 ⟨?_, ?_⟩
      · rw [hx₁, map_sub, huc, sub_zero, hx₀b, hsum]
      · have hfs : (∑ i, (-b i) • D.filling i) = -∑ i, b i • D.filling i := by
          simp only [neg_smul, Finset.sum_neg_distrib]
        rw [hfs, hx₁, map_sub, map_neg]
        have e : chainBoundary (k + 1) β = w₀ - chainPush f hf (k + 1) u := by
          rw [hβ, add_sub_cancel_left]
        rw [e, hw₀]
        abel
    let z : Z := ⟨((show K (k + 2) from (x₁, -β)), fun j => -b j.1), h1⟩
    have hpx : px z = x₁ := rfl
    have hev : ∀ i, ev z i = -b i := fun _ => rfl
    have hAz : A z = a := by
      refine hAu z a 0 ?_
      have e : px z + (∑ i, ev z i • D.collar i) - (∑ i, a i • D.disc i) -
          chainBoundary (k + 1) 0 = -(s₀ + u) := by
        have e1 : (∑ i, ev z i • D.collar i) = -∑ i, b i • D.collar i := by
          simp only [hev, neg_smul, Finset.sum_neg_distrib]
        rw [e1, hpx, hx₁, hx₀, map_zero]
        abel
      rw [e]
      exact neg_mem (add_mem hs₀ hu)
    refine ⟨z, s₀ + u, add_mem hs₀ hu, ?_, ?_, ?_, hev⟩
    · refine Subtype.ext (funext fun t => ?_)
      rcases t with i | i
      · exact congrFun hAz i
      · change -(ev z i) = x.1 (.inr i)
        rw [hev, neg_neg]
    · rw [map_add, huc, add_zero]
      exact hx.symm
    · rw [hpx, hx₁, hx₀, sub_sub]
  have hbdry : ∀ z : Z, z.1 ∈ LinearMap.range (D.differential (k + 2)) → Θ z = 0 := by
    rintro z ⟨⟨v, e⟩, he⟩
    have he0 : e = 0 := extra_eq_zero (d := d) (k := k) (ι := ι) (k + 2 + 1) (by omega) e
    subst he0
    rw [differential_apply] at he
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at he
    have h1 : ev z = 0 := funext fun i => by
      change z.1.2 ⟨i, rfl⟩ = 0
      rw [← he]
      rfl
    have h2 : px z = -(chainBoundary (k + 1) (show Cch (k + 2) × Cch' (k + 3) from v).1) := by
      change (show Cch (k + 1) × Cch' (k + 1 + 1) from z.1.1).1 = _
      rw [← he]
      rfl
    have h3 : A z = 0 := by
      refine hAu z 0 (-(show Cch (k + 2) × Cch' (k + 3) from v).1) ?_
      rw [h1, h2, map_neg]
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, sub_zero,
        sub_neg_eq_add, neg_add_cancel, zero_mem]
    refine Subtype.ext (funext fun t => ?_)
    rcases t with i | i
    · exact congrFun h3 i
    · change -(ev z i) = 0
      rw [h1, Pi.zero_apply, neg_zero]
  have hker : ∀ z : Z, Θ z = 0 → z.1 ∈ LinearMap.range (D.differential (k + 2)) := by
    intro z hz
    have h1 : A z = 0 := funext fun i => congrFun (congrArg Subtype.val hz) (.inl i)
    have h2 : ev z = 0 := funext fun i => by
      have h : -(ev z i) = 0 := congrFun (congrArg Subtype.val hz) (.inr i)
      exact neg_eq_zero.1 h
    obtain ⟨w, hw⟩ := hA z
    rw [h1, h2] at hw
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, sub_zero] at hw
    set s := px z - chainBoundary (k + 1) w with hs
    have hx0 : chainBoundary k (px z) = 0 := by
      rw [(hcond' z).1, h2]
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
    have hfx : chainPush f hf (k + 1) (px z) + chainBoundary (k + 1) (py z) = 0 := by
      rw [(hcond' z).2, h2]
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
    have hsc : chainBoundary k s = 0 := by
      rw [hs, map_sub, hx0, chainBoundary_boundary, sub_zero]
    have hfs : chainPush f hf (k + 1) s =
        chainBoundary (k + 1) (-(py z) - chainPush f hf (k + 1 + 1) w) := by
      rw [hs, map_sub, chainPush_boundary, map_sub, map_neg, ← eq_neg_of_add_eq_zero_left hfx]
    obtain ⟨w₂, -, hw₂⟩ := D.injective_off s hw hsc _ hfs
    have hxw : px z = chainBoundary (k + 1) (w + w₂) := by
      rw [map_add, ← hw₂, hs, add_sub_cancel]
    obtain ⟨t, ht⟩ := exists_coneBoundary_eq f hf (k + 1) (D.surjective (k + 1 + 1)) (px z) (py z)
      (w + w₂) hxw hfx
    refine ⟨(t, 0), ?_⟩
    rw [differential_apply]
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    refine Prod.ext ?_ (funext fun j => ?_)
    · exact ht
    · exact (congrFun h2 j.1).symm
  have hΘs : Surjective Θ := fun x => by
    obtain ⟨z, -, -, h, -⟩ := hlift x
    exact ⟨z, h⟩
  have hkerΘ : LinearMap.ker Θ = (LinearMap.range (D.differential (k + 2))).comap Z.subtype :=
    Submodule.ext fun z => ⟨hker z, hbdry z⟩
  let Φ : chainHomology D.differential (k + 2) ≃ₗ[R] D.relations :=
    (Submodule.quotEquivOfEq _ _ hkerΘ.symm).trans (Θ.quotKerEquivOfSurjective hΘs)
  have hfin : Module.Finite R (chainHomology D.differential (k + 2)) :=
    Module.Finite.equiv Φ.symm
  have hproj : Module.Projective R (chainHomology D.differential (k + 2)) :=
    projective_homology_of_dual_exact D.differential hreg.globalDimension hdd
      (D.exact_differential) fun i hik t ht => D.cocycle_differential i hik t ht
  have hprojL : Module.Projective R D.relations := Module.Projective.of_equiv Φ
  refine ⟨?_, fun g => ?_⟩
  · have hsf : Module.IsStablyFree R D.relations :=
      isStablyFree_of_projective_of_finite hreg.stablyFree _
    obtain ⟨F, _, _, _, _, _⟩ := Module.IsStablyFree.exist_free_prod R D.relations
    obtain ⟨p, ⟨bF⟩⟩ : ∃ p, Nonempty (F ≃ₗ[R] (Fin p → R)) :=
      ⟨_, ⟨(Module.finBasis R F).equivFun⟩⟩
    obtain ⟨q, ⟨bT⟩⟩ : ∃ q, Nonempty ((D.relations × F) ≃ₗ[R] (Fin q → R)) :=
      ⟨_, ⟨(Module.finBasis R (D.relations × F)).equivFun⟩⟩
    exact ⟨p, q, ⟨(LinearEquiv.prodCongr (LinearEquiv.refl _ _) bF.symm).trans bT⟩⟩
  · have hZp := projective_chainCycles D.differential hdd (r := k + 2)
      fun i hi => D.exact_differential i (by omega)
    have := hZp (k + 1) (by omega)
    set p : (K (k + 2) × Extra (d := d) k (k + 2) ι) →ₗ[R]
        chainCycles D.differential (k + 1) :=
      (D.differential (k + 1)).codRestrict _ fun x =>
        range_le_chainCycles D.differential hdd (k + 1) (LinearMap.mem_range_self _ x) with hp
    have hps : Surjective p := fun z => by
      obtain ⟨x, hx⟩ := D.exact_differential (k + 1) (by omega) z.2
      exact ⟨x, Subtype.ext hx⟩
    obtain ⟨σ, hσ⟩ := Module.projective_lifting_property p LinearMap.id hps
    have hpσ : ∀ z, p (σ z) = z := fun z => LinearMap.congr_fun hσ z
    let ρ : (K (k + 2) × Extra (d := d) k (k + 2) ι) →ₗ[R] Z :=
      (LinearMap.id - σ ∘ₗ p).codRestrict Z fun x => by
        have h : p (x - σ (p x)) = 0 := by rw [map_sub, hpσ, sub_self]
        exact congrArg Subtype.val h
    have hρZ : ∀ z : Z, ρ z.1 = z := fun z => by
      refine Subtype.ext ?_
      have h : p z.1 = 0 := Subtype.ext z.2
      change z.1 - σ (p z.1) = z.1
      rw [h, map_zero, sub_zero]
    set θ := g ∘ₗ Θ ∘ₗ ρ with hθ
    have hθd : θ ∘ₗ D.differential (k + 2) = 0 := by
      refine LinearMap.ext fun x => ?_
      have hm : D.differential (k + 2) x ∈ Z :=
        range_le_chainCycles D.differential hdd (k + 2) (LinearMap.mem_range_self _ x)
      have h1 : ρ (D.differential (k + 2) x) = ⟨_, hm⟩ := hρZ ⟨_, hm⟩
      have h2 : Θ ⟨_, hm⟩ = 0 := hbdry ⟨_, hm⟩ (LinearMap.mem_range_self _ x)
      change g (Θ (ρ (D.differential (k + 2) x))) = 0
      rw [h1, h2, map_zero]
    have hθ1 : (θ ∘ₗ LinearMap.inl R _ _) ∘ₗ coneBoundary f hf (k + 2) = 0 := by
      refine LinearMap.ext fun v => ?_
      have h := LinearMap.congr_fun hθd (v, 0)
      rw [LinearMap.comp_apply, differential_apply] at h
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at h
      exact h
    obtain ⟨η, hη⟩ := D.cocycle_off _ hθ1
    let a : (ι ⊕ ι → R) →ₗ[R] (ι → R) := LinearMap.funLeft R R Sum.inl
    let b : (ι ⊕ ι → R) →ₗ[R] (ι → R) := LinearMap.funLeft R R Sum.inr
    let X : (ι ⊕ ι → R) →ₗ[R] Cch (k + 1) :=
      Fintype.linearCombination R D.disc ∘ₗ a + Fintype.linearCombination R D.collar ∘ₗ b
    let M : (ι ⊕ ι → R) →ₗ[R] Cch k :=
      Fintype.linearCombination R D.meridian ∘ₗ a + Fintype.linearCombination R D.parallel ∘ₗ b
    let H : (ι ⊕ ι → R) →ₗ[R] Cch' (k + 1) :=
      -(chainPush f hf (k + 1) ∘ₗ X) - Fintype.linearCombination R D.filling ∘ₗ b
    let ev0 : (ι ⊕ ι → R) →ₗ[R] Extra (d := d) k (k + 2) ι :=
      -(LinearMap.funLeft R R fun j : {_i : ι // k + 2 = k + 2} => Sum.inr j.1)
    let inX : Cch (k + 1) →ₗ[R] K (k + 2) := LinearMap.inl R (Cch (k + 1)) (Cch' (k + 1 + 1))
    let inM : (Cch k × Cch' (k + 1)) →ₗ[R] K (k + 1) := LinearMap.id
    let T : (ι ⊕ ι → R) →ₗ[R] R :=
      θ ∘ₗ LinearMap.inl R _ _ ∘ₗ inX ∘ₗ X + θ ∘ₗ LinearMap.inr R _ _ ∘ₗ ev0 +
        η ∘ₗ inM ∘ₗ M.prod H
    have hT : ∀ x : D.relations, g x = T x.1 := by
      intro x
      obtain ⟨z, s, hs, hz, hsb, hpx, hev⟩ := hlift x
      have h1 : g x = θ z.1 := by
        change g x = g (Θ (ρ z.1))
        rw [hρZ, hz]
      set y := py z with hy
      have h2 : z.1 = ((show K (k + 2) from (X x.1 - s, y)), ev0 x.1) := by
        refine Prod.ext ?_ (funext fun j => ?_)
        · change (show Cch (k + 1) × Cch' (k + 1 + 1) from z.1.1) = (X x.1 - s, y)
          refine Prod.ext ?_ rfl
          change px z = X x.1 - s
          rw [hpx]
          rfl
        · exact (hev j.1).trans rfl
      have h3 : ((show K (k + 2) from (X x.1 - s, y)), ev0 x.1) =
          ((inX (X x.1), 0) : K (k + 2) × Extra (d := d) k (k + 2) ι) +
            (0, ev0 x.1) + ((show K (k + 2) from (-s, y)), 0) := by
        refine Prod.ext ?_ ?_
        · have e : ((X x.1 - s, y) : Cch (k + 1) × Cch' (k + 1 + 1)) =
              (X x.1, 0) + 0 + (-s, y) := by
            rw [add_zero, Prod.mk_add_mk, zero_add, sub_eq_add_neg]
          exact e
        · change ev0 x.1 = 0 + ev0 x.1 + 0
          rw [zero_add, add_zero]
      have h4 := hη (-s) y (neg_mem hs)
      have h5 : coneBoundary f hf (k + 1) (show K (k + 2) from (-s, y)) =
          inM (M x.1, H x.1) := by
        change ((-(chainBoundary k (-s)), chainPush f hf (k + 1) (-s) +
          chainBoundary (k + 1) y) : Cch k × Cch' (k + 1)) = (M x.1, H x.1)
        have hzc := (hcond' z).2
        have e1 : (∑ i, ev z i • D.filling i) = -∑ i, x.1 (.inr i) • D.filling i := by
          simp only [hev, neg_smul, Finset.sum_neg_distrib]
        have e2 : px z = X x.1 - s := by
          rw [hpx]
          rfl
        refine Prod.ext ?_ ?_
        · change -(chainBoundary k (-s)) = M x.1
          rw [map_neg, neg_neg, hsb]
          rfl
        · change chainPush f hf (k + 1) (-s) + chainBoundary (k + 1) y =
            -(chainPush f hf (k + 1) (X x.1)) - ∑ i, x.1 (.inr i) • D.filling i
          rw [e1, e2, map_sub, ← hy] at hzc
          rw [map_neg, eq_sub_of_add_eq' hzc]
          abel
      rw [h1, h2, h3, map_add, map_add]
      change θ (inX (X x.1), 0) + θ (0, ev0 x.1) + θ ((show K (k + 2) from (-s, y)), 0) =
        θ (inX (X x.1), 0) + θ (0, ev0 x.1) + η (inM (M x.1, H x.1))
      rw [← h5]
      exact congrArg _ h4
    refine ⟨fun i => T (Pi.single (.inl i) 1), fun i => T (Pi.single (.inr i) 1), fun x => ?_⟩
    have hsum : ∀ v : ι ⊕ ι → R, T v = ∑ t, v t * T (Pi.single t 1) := by
      intro v
      conv_lhs => rw [← Finset.univ_sum_single v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have e : Pi.single t (v t) = v t • (Pi.single t (1 : R) : ι ⊕ ι → R) := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [e, map_smul, smul_eq_mul]
    rw [hT, hsum, Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => mul_comm _ _)
      (Finset.sum_congr rfl fun i _ => mul_comm _ _)

end SequenceData

end Novikov.WallSurgery.Odd
