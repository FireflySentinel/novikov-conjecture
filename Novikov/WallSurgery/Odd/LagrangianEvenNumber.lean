module

public import Novikov.WallSurgery.Odd.LagrangianEvenConnected
public import Novikov.WallSurgery.Odd.LagrangianEvenNumberRelation
public import Novikov.WallSurgery.Odd.LagrangianEvenDefs

@[expose] public section

noncomputable section

open Set Function Metric Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel IsPoincarePair)
open Novikov.SmoothCobordism

universe u v

variable {d k : ℕ} {Y : Type v} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y} {ι : Type} [Fintype ι]
  [DecidableEq ι]

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

local notation "Λ" => OrientedGroupRing w

omit [DecidableEq ι] in
theorem isConnectedMap_handleTrace (hk : 2 ≤ k)
    (hX : IsPoincarePair w U (A : Set Y) (2 * k) z)
    (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) (hP : IsConnectedMap k P.map)
    (f : ι → FramedTube U P.map k)
    (hs : surgeryKernel w U P.map k =
      Submodule.span (OrientedGroupRing w)ᵐᵒᵖ (range (coreClass f)))
    (T : HandleTrace.{u} P.map ξ (baseTube f)) : IsConnectedMap (k + 1) T.map :=
  isConnectedMap_handleTrace_of_span hk hX P hP f hs T

omit [RelCWComplex.Finite (univ : Set Y)] [DecidableEq ι] in
theorem exists_kernelClass_of_mem_relations (hk : 2 ≤ k)
    (hX : IsPoincarePair w U (A : Set Y) (2 * k) z)
    (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z)
    (f : ι → FramedTube U P.map k) (hf : P.IsTubeSystem f)
    (T : HandleTrace.{u} P.map ξ (baseTube f))
    (x : ι ⊕ ι → Λ) (hx : x ∈ hf.relations) :
    ∃ y : Homology ℤ (Cover U T.map) (k + 1),
      (inducedMap ℤ (Cover.map U T.map)).homologyMap (k + 1) y = 0 ∧
        ∀ (μ : FundamentalFamily (coverBoundary U (2 * k + 1) T.map) (2 * k + 1))
          (ψ : compactCocycles ℤ (coverBoundary U (2 * k + 1) T.map) (k + 1))
          (c : (singularComplex ℤ (Cover U T.map)).cycles (k + 1)),
          (singularComplex ℤ (Cover U T.map)).cycleClass c.1 c.2 = y → IsDualClass μ ψ y →
            Even (ψ.1 c.1 - (OrientedGroupRing.toGroupRing
              (∑ i, star (x (.inl i)) * x (.inr i) : Λ)).coeff 1) :=
  kernelClass_of_mem_relations hk hX P f hf T x hx

end Novikov.WallSurgery.Odd
