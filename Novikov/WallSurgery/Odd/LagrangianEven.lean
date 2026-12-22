module

public import Novikov.WallSurgery.Odd.LagrangianEvenTrace
public import Novikov.WallSurgery.Odd.LagrangianEvenSphere
public import Novikov.WallSurgery.Odd.LagrangianEvenNumber

@[expose] public section

noncomputable section

open Set Function Metric Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel IsPoincarePair)

universe u v

variable {d k : ℕ} {Y : Type v} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y} {ι : Type} [Fintype ι]
  [DecidableEq ι]

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

local notation "Λ" => OrientedGroupRing w

omit [DecidableEq ι] in
theorem even_coeff_of_mem_relations (hk : 2 ≤ k) (hodd : Odd k)
    (hX : IsPoincarePair w U (A : Set Y) (2 * k) z)
    (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) (hP : IsConnectedMap k P.map)
    (f : ι → FramedTube U P.map k) (hf : P.IsTubeSystem f)
    (hs : surgeryKernel w U P.map k =
      Submodule.span (OrientedGroupRing w)ᵐᵒᵖ (range (coreClass f)))
    (x : ι ⊕ ι → Λ) (hx : x ∈ hf.relations) :
    Even ((OrientedGroupRing.toGroupRing
      (∑ i, star (x (.inl i)) * x (.inr i) : Λ)).coeff 1) := by
  obtain ⟨T⟩ := nonempty_handleTrace P f hf
  have hT := isConnectedMap_handleTrace hk hX P hP f hs T
  obtain ⟨y, hy, hnum⟩ := exists_kernelClass_of_mem_relations hk hX P f hf T x hx
  obtain ⟨μ, ψ, c, hc, hd, he⟩ := exists_even_dual hk hodd T hT y hy
  exact (Int.even_sub.1 (hnum μ ψ c hc hd)).1 he

end Novikov.WallSurgery.Odd
