module

public import Novikov.WallSurgery.Odd.LagrangianCells
public import Novikov.WallSurgery.Odd.LagrangianFormDuality
public import Novikov.WallSurgery.Odd.LagrangianOrthogonalFinal
public import Novikov.WallSurgery.Odd.LagrangianTotal

@[expose] public section

noncomputable section

open Set Function Metric Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel IsPoincarePair EquivariantChains
  toEquivariant sphereClass chainBoundary chainPush ChainSurjective
  ChainInjective coneModule coneBoundary chainCycles)

universe u

section

variable {d k : ℕ} {Y : Type u} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y} {ι : Type} [Fintype ι]
  [DecidableEq ι] 

variable (P : DegreeOneNormalMap.{u} (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U (A : Set Y) ξ k z)
  (f : ι → FramedTube U P.map k)

omit [RelCWComplex.Finite (univ : Set Y)] [DecidableEq ι] in
theorem chainPairing_eq_zero_of_mem_tubeRelations (hk : 2 ≤ k) (hf : P.IsTubeSystem f)
    (x : ι ⊕ ι → MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ))) (hx : x ∈ tubeRelations P f)
    (y : ι ⊕ ι → MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ))) (hy : y ∈ tubeRelations P f) :
    chainPairing k x y = 0 := by
  obtain ⟨c, -, -, h⟩ := exists_tubeCoefficient P f hk hf
  obtain ⟨α, hα, rfl⟩ := h x hx
  obtain ⟨t, ht, e⟩ := hy
  rw [chainPairing_tubeCoefficient, e, hα t ht, smul_zero]

omit [RelCWComplex.Finite (univ : Set Y)] in
theorem mem_tubeRelations_of_chainPairing_eq_zero (hk : 2 ≤ k)
    (hX : IsPoincarePair (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U (A : Set Y) (2 * k) z)
    (hP : IsConnectedMap k P.map) (hf : P.IsTubeSystem f)
    (D : SequenceData (Cover.map U P.map) (coverMap_smul P) (exteriorCover P f)
      (smul_mem_exteriorCover P f) ι k)
    (hcore : D.core = coreChain P f) (hmeridian : D.meridian = meridianChain P f)
    (hparallel : D.parallel = parallelChain P f) (hdisc : D.disc = discTubeChain P f)
    (hcollar : D.collar = collarTubeChain P f)
    (y : ι ⊕ ι → MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ)))
    (hy : ∀ x ∈ tubeRelations P f, chainPairing k x y = 0) : y ∈ tubeRelations P f :=
  orthogonal_mem_tubeRelations P f hk hX hP hf D hcore hmeridian hparallel hdisc hcollar y hy

end

end Novikov.WallSurgery.Odd
