module

public import Novikov.WallSurgery.Odd.LagrangianChain
public import Novikov.WallSurgery.Odd.LagrangianKernel
public import Novikov.WallSurgery.Odd.LagrangianComplement
public import Novikov.WallSurgery.Odd.LagrangianAlgebra
public import Novikov.WallSurgery.Odd.Relations
public import Novikov.WallSurgery.Even.Inputs
public import Novikov.LefschetzDuality.Split

@[expose] public section

noncomputable section

open Set Function Metric Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel EquivariantChains toEquivariant
  sphereClass)
open Novikov.SmoothCobordism (HandleSphere)

universe u

def sphereChain (k : ℕ) : Chains ℤ (HandleSphere (k + 1)) k :=
  Classical.epsilon fun c => ∃ h : c ∈ (singularComplex ℤ (HandleSphere (k + 1))).cycles k,
    (singularComplex ℤ (HandleSphere (k + 1))).cycleClass c h = sphereClass k

def discChain (k : ℕ) :
    Chains ℤ (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) (k + 1) :=
  Classical.epsilon fun τ => boundary ℤ k τ = push ℤ (meridian k) k (sphereChain k)

def collarChain (k : ℕ) :
    Chains ℤ (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) (k + 1) :=
  Classical.epsilon fun τ => boundary ℤ k τ =
    push ℤ (parallel k) k (sphereChain k) - push ℤ (coreSphere k) k (sphereChain k)

section Tubes

variable {d k : ℕ} {Y : Type u} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y} {ι : Type}

local notation "π" => Multiplicative (Fin d → ℤ)

local notation "R" => MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ))

variable (P : DegreeOneNormalMap.{u} (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U A ξ k z)
  (f : ι → FramedTube U P.map k)

def tubeInBase (i : ι) : C(HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)), P.manifold) :=
  (Cover.base U P.map).comp (f i)

def removedTubes : Set P.manifold := ⋃ i, tubeInBase P f i '' (univ ×ˢ ball 0 1)

def exteriorCover : Set (Cover U P.map) := {x | x.1.1 ∉ removedTubes P f}

theorem smul_mem_exteriorCover (g : π) (x : Cover U P.map) (hx : x ∈ exteriorCover P f) :
    g • x ∈ exteriorCover P f := hx

def boundaryCover : Set (Cover U P.map) :=
  Cover.base U P.map ⁻¹' (manifoldModel (2 * k + 1)).boundary P.manifold

omit f in
theorem smul_mem_boundaryCover (g : π) (x : Cover U P.map) (hx : x ∈ boundaryCover P) :
    g • x ∈ boundaryCover P := hx

omit f in
theorem coverMap_smul (g : π) (x : Cover U P.map) :
    Cover.map U P.map (g • x) = g • Cover.map U P.map x := rfl

def tubeChain {n : ℕ} (c : Chains ℤ (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) n)
    (i : ι) : EquivariantChains π (Cover U P.map) n :=
  toEquivariant π (Cover U P.map) n (push ℤ (f i) n c)

def coreChain (i : ι) : EquivariantChains π (Cover U P.map) k :=
  tubeChain P f (push ℤ (coreSphere k) k (sphereChain k)) i

def parallelChain (i : ι) : EquivariantChains π (Cover U P.map) k :=
  tubeChain P f (push ℤ (parallel k) k (sphereChain k)) i

def meridianChain (i : ι) : EquivariantChains π (Cover U P.map) k :=
  tubeChain P f (push ℤ (meridian k) k (sphereChain k)) i

def discTubeChain (i : ι) : EquivariantChains π (Cover U P.map) (k + 1) :=
  tubeChain P f (discChain k) i

def collarTubeChain (i : ι) : EquivariantChains π (Cover U P.map) (k + 1) :=
  tubeChain P f (collarChain k) i

def exteriorChains (n : ℕ) : Submodule R (EquivariantChains π (Cover U P.map) n) :=
  supportedChains (exteriorCover P f) (smul_mem_exteriorCover P f) n

variable [Fintype ι]

def tubeRelations : Submodule R (ι ⊕ ι → R) where
  carrier := {x | ∃ s ∈ exteriorChains P f k.succ,
    (∑ i, x (.inl i) • meridianChain P f i) + (∑ i, x (.inr i) • parallelChain P f i) =
      Novikov.WallSurgery.Even.chainBoundary k s}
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

def chainPairing (k : ℕ) (x y : ι ⊕ ι → R) : R :=
  (∑ i, bar (x (.inl i)) * y (.inr i)) + Wall.sign k • ∑ i, bar (x (.inr i)) * y (.inl i)

end Tubes

end Novikov.WallSurgery.Odd
