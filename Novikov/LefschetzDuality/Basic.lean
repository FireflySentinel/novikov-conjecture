module

public import OAI.Topology.SingularHomology.Excision
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.UnitInterval

@[expose] public section

noncomputable section

open Set Function Topology OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.Analysis

namespace Novikov.LefschetzDuality

universe u v w

def vertexMap {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1)) : C(Simplex a, Simplex b) :=
  ⟨FunctionSimplex.stdSimplex.map f, FunctionSimplex.stdSimplex.continuous_map _⟩

def frontFace (p r : ℕ) (h : p ≤ r) : C(Simplex p, Simplex r) :=
  vertexMap (Fin.castLE (by omega))

def backFace (q r : ℕ) (h : q ≤ r) : C(Simplex q, Simplex r) :=
  vertexMap fun i => ⟨r - q + i.val, by omega⟩

variable (R : Type v) [CommRing R] {X : Type u} [TopologicalSpace X]

abbrev Cochain (X : Type u) [TopologicalSpace X] (q : ℕ) := Module.Dual R (Chains R X q)

def coboundary (q : ℕ) : Cochain R X q →ₗ[R] Cochain R X (q + 1) := (boundary R q).dualMap

def capAt (p q r : ℕ) (h : p + q = r) (φ : Cochain R X q) : Chains R X r →ₗ[R] Chains R X p :=
  linearExtend fun σ =>
    φ (generator (σ.comp (backFace q r (by omega)))) •
      generator (σ.comp (frontFace p r (by omega)))

def intCast (n : ℕ) : Chains ℤ X n →+ Chains R X n :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom R)

def compactCochains (A : Set X) (q : ℕ) : Submodule R (Cochain R X q) where
  carrier := {φ | (∀ c ∈ supportedIn R A q, φ c = 0) ∧
    ∃ K : Set X, IsCompact K ∧ ∀ c ∈ supportedIn R Kᶜ q, φ c = 0}
  zero_mem' := ⟨fun _ _ => rfl, ∅, isCompact_empty, fun _ _ => rfl⟩
  add_mem' := by
    rintro φ ψ ⟨hφ, K, hK, hφK⟩ ⟨hψ, L, hL, hψL⟩
    refine ⟨fun c hc => by simp [hφ c hc, hψ c hc], K ∪ L, hK.union hL, fun c hc => ?_⟩
    have hK' : c ∈ supportedIn R Kᶜ q :=
      supportedComplex_mono (compl_subset_compl.mpr subset_union_left) q hc
    have hL' : c ∈ supportedIn R Lᶜ q :=
      supportedComplex_mono (compl_subset_compl.mpr subset_union_right) q hc
    simp [hφK c hK', hψL c hL']
  smul_mem' := by
    rintro a φ ⟨hφ, K, hK, hφK⟩
    exact ⟨fun c hc => by simp [hφ c hc], K, hK, fun c hc => by simp [hφK c hc]⟩

def compactCocycles (A : Set X) (q : ℕ) : Submodule R (Cochain R X q) :=
  compactCochains R A q ⊓ LinearMap.ker (coboundary R q)

def compactCoboundaries (A : Set X) : (q : ℕ) → Submodule R (Cochain R X q)
  | 0 => ⊥
  | q + 1 => (compactCochains R A q).map (coboundary R q)

set_option maxSynthPendingDepth 3 in
def CompactCohomology (A : Set X) (q : ℕ) : Type (max u v) :=
  compactCocycles R A q ⧸ (compactCoboundaries R A q).comap (compactCocycles R A q).subtype

set_option maxSynthPendingDepth 3 in
instance (A : Set X) (q : ℕ) : AddCommGroup (CompactCohomology R A q) :=
  inferInstanceAs (AddCommGroup
    (compactCocycles R A q ⧸ (compactCoboundaries R A q).comap (compactCocycles R A q).subtype))

set_option maxSynthPendingDepth 3 in
instance (A : Set X) (q : ℕ) : Module R (CompactCohomology R A q) :=
  inferInstanceAs (Module R
    (compactCocycles R A q ⧸ (compactCoboundaries R A q).comap (compactCocycles R A q).subtype))

set_option maxSynthPendingDepth 3 in
def compactClass {A : Set X} {q : ℕ} : compactCocycles R A q →ₗ[R] CompactCohomology R A q :=
  ((compactCoboundaries R A q).comap (compactCocycles R A q).subtype).mkQ

def IsLocalGenerator (n : ℕ) (x : X) (z : Chains ℤ X n) : Prop :=
  ∃ h : (supportedComplex ℤ ({x}ᶜ : Set X)).projection.f n z ∈
      (Relative.complex ℤ ({x}ᶜ : Set X)).cycles n,
    ∃ e : Relative.Homology ℤ ({x}ᶜ : Set X) n ≃ₗ[ℤ] ℤ,
      e ((Relative.complex ℤ ({x}ᶜ : Set X)).cycleClass _ h) = 1

structure FundamentalFamily (A : Set X) (n : ℕ) where
  chain (K : Set X) : IsCompact K → Chains ℤ X (n + 1)
  boundary_mem (K : Set X) (hK : IsCompact K) :
    boundary ℤ n (chain K hK) ∈ supportedIn ℤ A n ⊔ supportedIn ℤ Kᶜ n
  sub_mem (K L : Set X) (hK : IsCompact K) (hL : IsCompact L) : K ⊆ L →
    chain L hL - chain K hK ∈ LinearMap.range (boundary ℤ (n + 1)) ⊔
      supportedIn ℤ A (n + 1) ⊔ supportedIn ℤ Kᶜ (n + 1)
  isLocalGenerator (K : Set X) (hK : IsCompact K) (x : X) : x ∈ K → x ∉ A →
    IsLocalGenerator (n + 1) x (chain K hK)

structure IsFundamentalChain (A : Set X) (n : ℕ) (z : Chains ℤ X (n + 1)) : Prop where
  boundary_mem : boundary ℤ n z ∈ supportedIn ℤ A n
  isLocalGenerator (x : X) : x ∉ A → IsLocalGenerator (n + 1) x z

structure IsCollaredManifold (n : ℕ) (A : Set X) : Prop where
  collar : ∃ c : A × unitInterval → X, IsClosedEmbedding c ∧ (∀ a : A, c (a, 0) = a) ∧
    IsOpen (c '' {p | (p.2 : ℝ) < 1})
  interiorCharts : Nonempty (ChartedSpace (Fin (n + 1) → ℝ) (Aᶜ : Set X))
  boundaryCharts : Nonempty (ChartedSpace (Fin n → ℝ) A)

section Equivariant

variable (π : Type w) [Group π] {E : Type u} [TopologicalSpace E] [MulAction π E]
  [ContinuousConstSMul π E]

def translate (g : π) : C(E, E) := ⟨fun x => g • x, continuous_const_smul g⟩

def equivariantCochains (A : Set E) (q : ℕ) :
    Submodule R (Chains R E q →ₗ[R] MonoidAlgebra R π) where
  carrier := {ψ | (∀ (g : π) (c : Chains R E q),
      ψ (push R (translate π g) q c) = MonoidAlgebra.single g 1 * ψ c) ∧
    ∀ c ∈ supportedIn R A q, ψ c = 0}
  zero_mem' := ⟨fun _ _ => by simp, fun _ _ => rfl⟩
  add_mem' := by
    rintro φ ψ ⟨hφ, hφ'⟩ ⟨hψ, hψ'⟩
    exact ⟨fun g c => by simp [hφ g c, hψ g c, mul_add], fun c hc => by simp [hφ' c hc, hψ' c hc]⟩
  smul_mem' := by
    rintro a ψ ⟨hψ, hψ'⟩
    exact ⟨fun g c => by simp [hψ g c, mul_smul_comm], fun c hc => by simp [hψ' c hc]⟩

def equivariantCoboundary (q : ℕ) :
    (Chains R E q →ₗ[R] MonoidAlgebra R π) →ₗ[R]
      (Chains R E (q + 1) →ₗ[R] MonoidAlgebra R π) :=
  LinearMap.lcomp R (MonoidAlgebra R π) (boundary R q)

def equivariantCocycles (A : Set E) (q : ℕ) :
    Submodule R (Chains R E q →ₗ[R] MonoidAlgebra R π) :=
  equivariantCochains R π A q ⊓ LinearMap.ker (equivariantCoboundary R π q)

def equivariantCoboundaries (A : Set E) :
    (q : ℕ) → Submodule R (Chains R E q →ₗ[R] MonoidAlgebra R π)
  | 0 => ⊥
  | q + 1 => (equivariantCochains R π A q).map (equivariantCoboundary R π q)

set_option maxSynthPendingDepth 3 in
def EquivariantCohomology (A : Set E) (q : ℕ) : Type (max u v w) :=
  equivariantCocycles R π A q ⧸
    (equivariantCoboundaries R π A q).comap (equivariantCocycles R π A q).subtype

set_option maxSynthPendingDepth 3 in
instance (A : Set E) (q : ℕ) : AddCommGroup (EquivariantCohomology R π A q) :=
  inferInstanceAs (AddCommGroup (equivariantCocycles R π A q ⧸
    (equivariantCoboundaries R π A q).comap (equivariantCocycles R π A q).subtype))

set_option maxSynthPendingDepth 3 in
instance (A : Set E) (q : ℕ) : Module R (EquivariantCohomology R π A q) :=
  inferInstanceAs (Module R (equivariantCocycles R π A q ⧸
    (equivariantCoboundaries R π A q).comap (equivariantCocycles R π A q).subtype))

set_option maxSynthPendingDepth 3 in
def equivariantClass {A : Set E} {q : ℕ} :
    equivariantCocycles R π A q →ₗ[R] EquivariantCohomology R π A q :=
  ((equivariantCoboundaries R π A q).comap (equivariantCocycles R π A q).subtype).mkQ

def deckSum (n : ℕ) : MonoidAlgebra R π →ₗ[R] (Chains R E n →ₗ[R] Chains R E n) :=
  (Finsupp.linearCombination R fun g : π => push R (translate π g⁻¹) n).comp
    (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

def groupCapAt (p q r : ℕ) (h : p + q = r) (ψ : Chains R E q →ₗ[R] MonoidAlgebra R π) :
    Chains R E r →ₗ[R] Chains R E p :=
  linearExtend fun σ =>
    deckSum R π p (ψ (generator (σ.comp (backFace q r (by omega)))))
      (generator (σ.comp (frontFace p r (by omega))))

end Equivariant

end Novikov.LefschetzDuality
