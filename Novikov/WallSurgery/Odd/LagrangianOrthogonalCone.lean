module

public import Novikov.WallSurgery.Odd.LagrangianCellsSheets
public import Novikov.WallSurgery.Odd.LagrangianExteriorCochains

@[expose] public section

noncomputable section

open Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover EquivariantChains toEquivariant chainBoundary
  chainPush coneModule coneBoundary chainCycles)
open Novikov.SmoothCobordism (HandleSphere)

universe u

section ConeMap

variable {π : Type} [CommGroup π] {E1 F1 E2 F2 : Type u} [TopologicalSpace E1] [MulAction π E1]
  [ContinuousConstSMul π E1] [TopologicalSpace F1] [MulAction π F1] [ContinuousConstSMul π F1]
  [TopologicalSpace E2] [MulAction π E2] [ContinuousConstSMul π E2] [TopologicalSpace F2]
  [MulAction π F2] [ContinuousConstSMul π F2] (g1 : C(E1, F1))
  (hg1 : ∀ (g : π) x, g1 (g • x) = g • g1 x) (g2 : C(E2, F2))
  (hg2 : ∀ (g : π) x, g2 (g • x) = g • g2 x) (α : C(E1, E2))
  (hα : ∀ (g : π) x, α (g • x) = g • α x) (β : C(F1, F2))
  (hβ : ∀ (g : π) x, β (g • x) = g • β x)

local notation "R" => MonoidAlgebra ℤ π

def coneMap : ∀ n, coneModule π E1 F1 n →ₗ[R] coneModule π E2 F2 n
  | 0 => chainPush β hβ 0
  | n + 1 => (chainPush α hα n).prodMap (chainPush β hβ (n + 1))

theorem chainPush_square (hc : β.comp g1 = g2.comp α) (n : ℕ) (x : EquivariantChains π E1 n) :
    chainPush β hβ n (chainPush g1 hg1 n x) = chainPush g2 hg2 n (chainPush α hα n x) := by
  change push ℤ β n (push ℤ g1 n (show Chains ℤ E1 n from x)) =
    push ℤ g2 n (push ℤ α n (show Chains ℤ E1 n from x))
  rw [push_comp, push_comp, hc]

theorem coneMap_coneBoundary (hc : β.comp g1 = g2.comp α) (n : ℕ)
    (v : coneModule π E1 F1 (n + 1)) :
    coneMap α hα β hβ n (coneBoundary g1 hg1 n v) =
      coneBoundary g2 hg2 n (coneMap α hα β hβ (n + 1) v) := by
  cases n with
  | zero =>
    obtain ⟨x, y⟩ := v
    change chainPush β hβ 0 (chainPush g1 hg1 0 x + chainBoundary 0 y) =
      chainPush g2 hg2 0 (chainPush α hα 0 x) + chainBoundary 0 (chainPush β hβ 1 y)
    rw [map_add, chainPush_square g1 hg1 g2 hg2 α hα β hβ hc,
      Novikov.WallSurgery.Even.chainPush_boundary]
  | succ n =>
    obtain ⟨x, y⟩ := v
    refine Prod.ext ?_ ?_
    · change chainPush α hα n (-(chainBoundary n x)) = -(chainBoundary n (chainPush α hα (n + 1) x))
      rw [map_neg, Novikov.WallSurgery.Even.chainPush_boundary]
    · change chainPush β hβ (n + 1) (chainPush g1 hg1 (n + 1) x + chainBoundary (n + 1) y) =
        chainPush g2 hg2 (n + 1) (chainPush α hα (n + 1) x) +
          chainBoundary (n + 1) (chainPush β hβ (n + 1 + 1) y)
      rw [map_add, chainPush_square g1 hg1 g2 hg2 α hα β hβ hc,
        Novikov.WallSurgery.Even.chainPush_boundary]

end ConeMap

section ConeParts

variable {π : Type} [CommGroup π] {E F : Type u} [TopologicalSpace E] [MulAction π E]
  [ContinuousConstSMul π E] [TopologicalSpace F] [MulAction π F] [ContinuousConstSMul π F]

local notation "R" => MonoidAlgebra ℤ π

def coneInl (n : ℕ) : EquivariantChains π E n →ₗ[R] coneModule π E F (n + 1) :=
  LinearMap.inl R (EquivariantChains π E n) (EquivariantChains π F (n + 1))

def coneInr (n : ℕ) : EquivariantChains π F (n + 1) →ₗ[R] coneModule π E F (n + 1) :=
  LinearMap.inr R (EquivariantChains π E n) (EquivariantChains π F (n + 1))

def coneFst (n : ℕ) : coneModule π E F (n + 1) →ₗ[R] EquivariantChains π E n :=
  LinearMap.fst R (EquivariantChains π E n) (EquivariantChains π F (n + 1))

def coneSnd (n : ℕ) : coneModule π E F (n + 1) →ₗ[R] EquivariantChains π F (n + 1) :=
  LinearMap.snd R (EquivariantChains π E n) (EquivariantChains π F (n + 1))

theorem coneInl_coneFst_add (n : ℕ) (v : coneModule π E F (n + 1)) :
    coneInl n (coneFst n v) + coneInr n (coneSnd n v) = v := by
  change ((_, 0) : EquivariantChains π E n × EquivariantChains π F (n + 1)) + (0, _) = _
  refine Prod.ext ?_ ?_
  · exact add_zero _
  · exact zero_add _

theorem coneFst_coneInl_add (n : ℕ) (x : EquivariantChains π E n)
    (y : EquivariantChains π F (n + 1)) : coneFst n (coneInl n x + coneInr n y) = x := by
  rw [map_add]
  exact add_zero x

theorem coneSnd_coneInl_add (n : ℕ) (x : EquivariantChains π E n)
    (y : EquivariantChains π F (n + 1)) : coneSnd n (coneInl n x + coneInr n y) = y := by
  rw [map_add]
  exact zero_add y

variable (g : C(E, F)) (hg : ∀ (a : π) x, g (a • x) = a • g x)

theorem coneBoundary_coneInr (n : ℕ) (y : EquivariantChains π F (n + 1 + 1)) :
    coneBoundary g hg (n + 1) (coneInr (n + 1) y) = coneInr n (chainBoundary (n + 1) y) := by
  change ((-(chainBoundary n (0 : EquivariantChains π E (n + 1))),
      chainPush g hg (n + 1) 0 + chainBoundary (n + 1) y) :
        EquivariantChains π E n × EquivariantChains π F (n + 1)) =
    (0, chainBoundary (n + 1) y)
  rw [map_zero, map_zero, neg_zero, zero_add]

theorem coneBoundary_coneInl (n : ℕ) (x : EquivariantChains π E (n + 1)) :
    coneBoundary g hg (n + 1) (coneInl (n + 1) x) =
      coneInr n (chainPush g hg (n + 1) x) - coneInl n (chainBoundary n x) := by
  change ((-(chainBoundary n x), chainPush g hg (n + 1) x + chainBoundary (n + 1) 0) :
        EquivariantChains π E n × EquivariantChains π F (n + 1)) =
    (0, chainPush g hg (n + 1) x) - (chainBoundary n x, 0)
  refine Prod.ext ?_ ?_
  · exact (zero_sub _).symm
  · change _ + chainBoundary (n + 1) 0 = _ - 0
    rw [map_zero, add_zero, sub_zero]

theorem exists_cone_cycle_functional (n : ℕ) {V : Type} [AddCommGroup V] [Module R V]
    (M : V →ₗ[R] EquivariantChains π E (n + 1)) (N : V →ₗ[R] EquivariantChains π F (n + 1 + 1))
    (hMN : ∀ v, chainPush g hg (n + 1) (M v) = chainBoundary (n + 1) (N v))
    (hM : ∀ v, chainBoundary n (M v) = 0) (h : V →ₗ[R] R)
    (hsurj : ∀ (u : EquivariantChains π E (n + 1)) (y : EquivariantChains π F (n + 1 + 1)),
      chainBoundary n u = 0 → chainPush g hg (n + 1) u + chainBoundary (n + 1) y = 0 →
      ∃ (v : V) (s : EquivariantChains π E (n + 1 + 1))
        (w : EquivariantChains π F (n + 1 + 1 + 1)),
        u = M v - chainBoundary (n + 1) s ∧
          y = -(N v) + chainPush g hg (n + 1 + 1) s + chainBoundary (n + 1 + 1) w)
    (hker : ∀ (v : V) (s : EquivariantChains π E (n + 1 + 1)),
      M v = chainBoundary (n + 1) s → h v = 0) :
    ∃ h' : chainCycles (coneBoundary g hg) (n + 1 + 1) →ₗ[R] R,
      (∀ x hx, h' ⟨coneBoundary g hg (n + 1 + 1) x, hx⟩ = 0) ∧
      ∀ v, ∃ hz : coneInl (n + 1) (M v) - coneInr (n + 1) (N v) ∈
          chainCycles (coneBoundary g hg) (n + 1 + 1),
        h' ⟨coneInl (n + 1) (M v) - coneInr (n + 1) (N v), hz⟩ = h v := by
  have hcycle : ∀ v, coneInl (n + 1) (M v) - coneInr (n + 1) (N v) ∈
      chainCycles (coneBoundary g hg) (n + 1 + 1) := fun v => by
    refine LinearMap.mem_ker.2 ?_
    rw [map_sub, coneBoundary_coneInl g hg n, coneBoundary_coneInr g hg n, hM, map_zero,
      sub_zero, hMN, sub_self]
  let Φ₀ : (V × coneModule π E F (n + 1 + 1 + 1)) →ₗ[R] coneModule π E F (n + 1 + 1) :=
    (coneInl (n + 1) ∘ₗ M - coneInr (n + 1) ∘ₗ N).coprod (coneBoundary g hg (n + 1 + 1))
  have hΦ₀ : ∀ v x, Φ₀ (v, x) =
      (coneInl (n + 1) (M v) - coneInr (n + 1) (N v)) + coneBoundary g hg (n + 1 + 1) x :=
    fun v x => rfl
  have hΦc : ∀ p, Φ₀ p ∈ chainCycles (coneBoundary g hg) (n + 1 + 1) := fun p =>
    add_mem (hcycle p.1) (Novikov.WallSurgery.Even.range_le_chainCycles _
      (Novikov.WallSurgery.Even.coneBoundary_boundary g hg) (n + 1 + 1)
      (LinearMap.mem_range_self _ p.2))
  let Φ := Φ₀.codRestrict (chainCycles (coneBoundary g hg) (n + 1 + 1)) hΦc
  have hΦval : ∀ (v : V) (s : EquivariantChains π E (n + 1 + 1))
      (w : EquivariantChains π F (n + 1 + 1 + 1)),
      Φ₀ (v, coneInl (n + 1 + 1) s + coneInr (n + 1 + 1) w) =
        coneInl (n + 1) (M v - chainBoundary (n + 1) s) +
          coneInr (n + 1) (-(N v) + chainPush g hg (n + 1 + 1) s +
            chainBoundary (n + 1 + 1) w) := fun v s w => by
    rw [hΦ₀, map_add (coneBoundary g hg (n + 1 + 1)), coneBoundary_coneInl g hg (n + 1),
      coneBoundary_coneInr g hg (n + 1), map_sub (coneInl (n + 1)), map_add (coneInr (n + 1)),
      map_add (coneInr (n + 1)), map_neg (coneInr (n + 1))]
    abel
  have hΦ : Surjective Φ := by
    rintro ⟨x, hx⟩
    have hx0 : coneBoundary g hg (n + 1) x = 0 := LinearMap.mem_ker.1 hx
    obtain ⟨u, y, rfl⟩ : ∃ u y, x = coneInl (n + 1) u + coneInr (n + 1) y :=
      ⟨_, _, (coneInl_coneFst_add (n + 1) x).symm⟩
    have hx' : coneInl n (-(chainBoundary n u)) +
        coneInr n (chainPush g hg (n + 1) u + chainBoundary (n + 1) y) = 0 := by
      refine Eq.trans ?_ hx0
      rw [map_add (coneBoundary g hg (n + 1)), coneBoundary_coneInl g hg n,
        coneBoundary_coneInr g hg n, map_neg (coneInl n), map_add (coneInr n)]
      abel
    have h1 := congrArg (coneFst n) hx'
    have h2 := congrArg (coneSnd n) hx'
    rw [coneFst_coneInl_add, map_zero, neg_eq_zero] at h1
    rw [coneSnd_coneInl_add, map_zero] at h2
    obtain ⟨v, s, w, hu, hy⟩ := hsurj u y h1 h2
    refine ⟨(v, coneInl (n + 1 + 1) s + coneInr (n + 1 + 1) w), Subtype.ext ?_⟩
    change Φ₀ (v, coneInl (n + 1 + 1) s + coneInr (n + 1 + 1) w) =
      coneInl (n + 1) u + coneInr (n + 1) y
    rw [hΦval, ← hu, ← hy]
  have hK : LinearMap.ker Φ ≤ LinearMap.ker (h ∘ₗ LinearMap.fst R _ _) := by
    rintro ⟨v, x⟩ hvx
    have h0 : Φ₀ (v, x) = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 hvx)
    obtain ⟨s, w, rfl⟩ : ∃ s w, x = coneInl (n + 1 + 1) s + coneInr (n + 1 + 1) w :=
      ⟨_, _, (coneInl_coneFst_add (n + 1 + 1) x).symm⟩
    have h1 := congrArg (coneFst (n + 1)) ((hΦval v s w).symm.trans h0)
    rw [coneFst_coneInl_add, map_zero, sub_eq_zero] at h1
    exact LinearMap.mem_ker.2 (hker v s h1)
  let eΦ := Φ.quotKerEquivOfSurjective hΦ
  let h' : chainCycles (coneBoundary g hg) (n + 1 + 1) →ₗ[R] R :=
    (LinearMap.ker Φ).liftQ _ hK ∘ₗ eΦ.symm.toLinearMap
  have hh' : ∀ p, h' (Φ p) = h p.1 := fun p => by
    have e : eΦ (Submodule.Quotient.mk p) = Φ p := rfl
    change (LinearMap.ker Φ).liftQ _ hK (eΦ.symm (Φ p)) = h p.1
    rw [← e, eΦ.symm_apply_apply]
    rfl
  refine ⟨h', fun x hx => ?_, fun v => ⟨hcycle v, ?_⟩⟩
  · have e : (⟨coneBoundary g hg (n + 1 + 1) x, hx⟩ :
        chainCycles (coneBoundary g hg) (n + 1 + 1)) = Φ (0, x) := Subtype.ext (by
      change coneBoundary g hg (n + 1 + 1) x = Φ₀ (0, x)
      simp only [hΦ₀, map_zero, sub_zero, zero_add])
    exact (congrArg h' e).trans ((hh' _).trans (map_zero h))
  · have e : (⟨coneInl (n + 1) (M v) - coneInr (n + 1) (N v), hcycle v⟩ :
        chainCycles (coneBoundary g hg) (n + 1 + 1)) = Φ (v, 0) := Subtype.ext (by
      change coneInl (n + 1) (M v) - coneInr (n + 1) (N v) = Φ₀ (v, 0)
      rw [hΦ₀, map_zero, add_zero])
    exact (congrArg h' e).trans (hh' _)

end ConeParts

section ConeMapParts

variable {π : Type} [CommGroup π] {E1 F1 E2 F2 : Type u} [TopologicalSpace E1] [MulAction π E1]
  [ContinuousConstSMul π E1] [TopologicalSpace F1] [MulAction π F1] [ContinuousConstSMul π F1]
  [TopologicalSpace E2] [MulAction π E2] [ContinuousConstSMul π E2] [TopologicalSpace F2]
  [MulAction π F2] [ContinuousConstSMul π F2] (α : C(E1, E2))
  (hα : ∀ (g : π) x, α (g • x) = g • α x) (β : C(F1, F2))
  (hβ : ∀ (g : π) x, β (g • x) = g • β x)

theorem coneMap_coneInl (n : ℕ) (x : EquivariantChains π E1 n) :
    coneMap α hα β hβ (n + 1) (coneInl n x) = coneInl n (chainPush α hα n x) := by
  change ((chainPush α hα n x, chainPush β hβ (n + 1) 0) :
      EquivariantChains π E2 n × EquivariantChains π F2 (n + 1)) = (chainPush α hα n x, 0)
  rw [map_zero]

theorem coneMap_coneInr (n : ℕ) (y : EquivariantChains π F1 (n + 1)) :
    coneMap α hα β hβ (n + 1) (coneInr n y) = coneInr n (chainPush β hβ (n + 1) y) := by
  change ((chainPush α hα n 0, chainPush β hβ (n + 1) y) :
      EquivariantChains π E2 n × EquivariantChains π F2 (n + 1)) = (0, chainPush β hβ (n + 1) y)
  rw [map_zero]

end ConeMapParts

theorem exists_relative_extension {R : Type} [CommRing R] {C B : ℕ → Type u}
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] [∀ i, AddCommGroup (B i)]
    [∀ i, Module R (B i)] [∀ i, Module.Projective R (C i)] [∀ i, Module.Projective R (B i)]
    (dC : ∀ i, C (i + 1) →ₗ[R] C i) (dB : ∀ i, B (i + 1) →ₗ[R] B i)
    (hdC : ∀ i, dC i ∘ₗ dC (i + 1) = 0) (hdB : ∀ i, dB i ∘ₗ dB (i + 1) = 0)
    (φ : ∀ i, B i →ₗ[R] C i) (hφ : ∀ i x, φ i (dB i x) = dC i (φ (i + 1) x)) (k : ℕ)
    (hC : ∀ j < k + 1, chainCycles dC j ≤ LinearMap.range (dC j))
    (hB : ∀ j < k + 1 + 1, chainCycles dB j ≤ LinearMap.range (dB j))
    (hext : ∀ e : B k →ₗ[R] R, ∃ E : C k →ₗ[R] R, ∀ x, E (φ k x) = e x)
    (h : chainCycles dC (k + 1) →ₗ[R] R)
    (hh : ∀ (x : C (k + 1 + 1)) (hx : dC (k + 1) x ∈ chainCycles dC (k + 1)),
      h ⟨dC (k + 1) x, hx⟩ = 0) :
    ∃ t : C (k + 1) →ₗ[R] R, (∀ x, t (dC (k + 1) x) = 0) ∧ (∀ x, t (φ (k + 1) x) = 0) ∧
      ∀ z : chainCycles dC (k + 1), t z = h z := by
  have hZ := Novikov.WallSurgery.Even.projective_chainCycles dC hdC (r := k + 1) hC
  have := hZ k (by omega)
  set p : C (k + 1) →ₗ[R] chainCycles dC k := (dC k).codRestrict (chainCycles dC k)
    fun x => Novikov.WallSurgery.Even.range_le_chainCycles dC hdC k (LinearMap.mem_range_self _ x)
    with hp
  have hps : Surjective p := fun z => by
    obtain ⟨x, hx⟩ := hC k (by omega) z.2
    exact ⟨x, Subtype.ext hx⟩
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property p LinearMap.id hps
  have hpσ (z : chainCycles dC k) : p (σ z) = z := LinearMap.congr_fun hσ z
  let ρ : C (k + 1) →ₗ[R] chainCycles dC (k + 1) :=
    (LinearMap.id - σ ∘ₗ p).codRestrict _ fun x => by
      have h1 : p (x - σ (p x)) = 0 := by rw [map_sub, hpσ, sub_self]
      exact congrArg Subtype.val h1
  have hρ (z : chainCycles dC (k + 1)) : ρ z.1 = z := Subtype.ext (by
    have h1 : p z.1 = 0 := Subtype.ext z.2
    change z.1 - σ (p z.1) = z.1
    rw [h1, map_zero, sub_zero])
  set t₀ := h ∘ₗ ρ with ht₀
  have h0d (x) : t₀ (dC (k + 1) x) = 0 := by
    have hx : dC (k + 1) x ∈ chainCycles dC (k + 1) :=
      Novikov.WallSurgery.Even.range_le_chainCycles dC hdC (k + 1) (LinearMap.mem_range_self _ x)
    change h (ρ (dC (k + 1) x)) = 0
    rw [show ρ (dC (k + 1) x) = ⟨_, hx⟩ from hρ ⟨_, hx⟩]
    exact hh x hx
  obtain ⟨e, he⟩ := exists_comp_of_vanishes_cycles dB hdB k (fun j hj => hB j (by omega))
      (t₀ ∘ₗ φ (k + 1)) fun x hx => by
    obtain ⟨y, hy⟩ := hB (k + 1) (by omega) (show x ∈ chainCycles dB (k + 1) from hx)
    change t₀ (φ (k + 1) x) = 0
    rw [← hy, hφ]
    exact h0d _
  obtain ⟨E, hE⟩ := hext e
  refine ⟨t₀ - E ∘ₗ dC k, fun x => ?_, fun x => ?_, fun z => ?_⟩
  · change t₀ (dC (k + 1) x) - E (dC k (dC (k + 1) x)) = 0
    rw [h0d, show dC k (dC (k + 1) x) = 0 from LinearMap.congr_fun (hdC k) x, map_zero, sub_zero]
  · change t₀ (φ (k + 1) x) - E (dC k (φ (k + 1) x)) = 0
    rw [← hφ, hE, show e (dB k x) = t₀ (φ (k + 1) x) from LinearMap.congr_fun he x, sub_self]
  · change t₀ (z : C (k + 1)) - E (dC k (z : C (k + 1))) = h z
    rw [show dC k (z : C (k + 1)) = 0 from z.2, map_zero, sub_zero]
    exact congrArg h (hρ z)
section Exterior

variable {d k : ℕ} {Y : Type u} [TopologicalSpace Y] [T2Space Y] {A : Set Y}
  {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y} {ι : Type} [Finite ι]

local notation "π" => Multiplicative (Fin d → ℤ)

variable (P : DegreeOneNormalMap.{u} (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U A ξ k z)
  (f : ι → FramedTube U P.map k)

omit [T2Space Y] in
theorem exteriorChains_relative_zero (hk : 2 ≤ k) (hf : P.IsTubeSystem f) (j : ℕ)
    (hj : j + 1 ≤ k) (x : EquivariantChains π (Cover U P.map) (j + 1))
    (hx : chainBoundary j x ∈ exteriorChains P f j) :
    ∃ v : EquivariantChains π (Cover U P.map) (j + 1 + 1),
      x - chainBoundary (j + 1) v ∈ exteriorChains P f (j + 1) := by
  classical
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  let t := tubeSheets P f
  have ht := isOpenEmbedding_tubeSheets hf
  have hA := tubeSheets_mem_coreOff hf
  obtain ⟨y, hy, w, u, hu, hz⟩ := exists_excision_representative t (isOpen_coreOff (P := P) (f := f))
    ht (range_tubeSheets_union_coreOff (P := P) (f := f)) (x := x)
    (supportedComplex_mono exteriorCover_subset_coreOff j hx)
  obtain ⟨w', u', hu', hy'⟩ := model_exists_exterior hk hA j (by omega) (by omega) y hy
  let u'' : Chains ℤ (Cover U P.map) (j + 1) := push ℤ t (j + 1) u' + u
  have hu'' : u'' ∈ supportedIn ℤ (coreOff P f) (j + 1) :=
    add_mem (push_supportedIn ℤ t (mapsTo_preimage t _) _ hu') hu
  have e : (show Chains ℤ (Cover U P.map) (j + 1) from x) =
      boundary ℤ (j + 1) (push ℤ t (j + 1 + 1) w' + w) + u'' := by
    refine hz.trans ?_
    rw [hy', map_add, map_add, push_boundary]
    simp only [u'']
    abel
  have hbu : boundary ℤ j u'' ∈ supportedIn ℤ (exteriorCover P f) j := by
    have e' : boundary ℤ j u'' = boundary ℤ j x := by
      have e'' := congrArg (boundary ℤ j) e
      rw [map_add, show boundary ℤ j (boundary ℤ (j + 1) (push ℤ t (j + 1 + 1) w' + w)) = 0 from
        (singularComplex ℤ _).d_sq j _, zero_add] at e''
      exact e''.symm
    rw [e']
    exact hx
  obtain ⟨e₀, he₀, w'', hw⟩ := exists_exterior_of_coreOff hf hu'' hbu
  refine ⟨push ℤ t (j + 1 + 1) w' + w + w'', ?_⟩
  have key : (show Chains ℤ (Cover U P.map) (j + 1) from x) -
      boundary ℤ (j + 1) (push ℤ t (j + 1 + 1) w' + w + w'') = e₀ := by
    rw [e, hw, map_add (boundary ℤ (j + 1)) (push ℤ t (j + 1 + 1) w' + w)]
    abel
  change _ ∈ supportedIn ℤ (exteriorCover P f) (j + 1)
  exact Eq.mpr (congrArg (· ∈ supportedIn ℤ (exteriorCover P f) (j + 1)) key) he₀

omit [T2Space Y] [Finite ι] in
theorem nonempty_exteriorCover (hf : P.IsTubeSystem f) (hP : IsConnectedMap k P.map) :
    Nonempty (exteriorCover P f) := by
  classical
  rcases isEmpty_or_nonempty ι with h | ⟨⟨i⟩⟩
  · obtain ⟨e₀⟩ : Nonempty U.space := inferInstance
    have he : IsEmpty (HandleSphere 0) := inferInstance
    let α : SphereDatum P.map 0 :=
      { sphere := ⟨fun z => (he.false z).elim, continuous_of_const fun z => (he.false z).elim⟩
        disc := ContinuousMap.const _ (U.proj e₀)
        disc_sphere := fun z => (he.false z).elim }
    obtain ⟨g, -⟩ := hP 0 (Nat.zero_le _) α
    obtain ⟨e, he'⟩ := U.isQuotientCoveringMap.surjective
      (P.map (g ⟨0, mem_closedBall_self zero_le_one⟩))
    refine ⟨⟨⟨(g ⟨0, mem_closedBall_self zero_le_one⟩, e), he'.symm⟩, fun hx => ?_⟩⟩
    obtain ⟨i, -⟩ := mem_iUnion.1 hx
    exact h.false i
  · let _ : TopologicalSpace ι := ⊥
    have : DiscreteTopology ι := ⟨rfl⟩
    refine ⟨⟨tubeSheets P f (((i, 1), basePoint k), (basePoint k).1), ?_⟩⟩
    refine (tubeSheets_mem_exteriorCover hf _).2 (le_of_eq ?_)
    exact (mem_sphere_zero_iff_norm.1 (basePoint k).2).symm

end Exterior

end Novikov.WallSurgery.Odd
