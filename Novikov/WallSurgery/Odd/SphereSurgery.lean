module

public import Novikov.WallSurgery.Odd.Defs

@[expose] public section

noncomputable section

open Set Function Topology Matrix MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff Matrix

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel IsPoincarePair)
open Novikov.SmoothCobordism (CompactManifold closedModel RelativeCobordism SurgeryTube Surgery)

universe u v

section SphereSurgery

variable {d k : ℕ} {Y : Type v} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y}

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

def IsSphereSurgery (P Q : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) : Prop :=
  ∃ (T : SurgeryTube P.manifold (k + 1) k) (s : Surgery T Q.manifold)
    (B : CompactManifold.{u} (closedModel (2 * k)))
    (c : RelativeCobordism P.manifold Q.manifold B) (_ : SurgeryTrace T s c),
      Nonempty (NormalBordism P.toNormalMap Q.toNormalMap c)

def IsMiddleSurgery (P Q : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) : Prop :=
  IsConnectedMap k P.map ∧ IsConnectedMap k Q.map ∧ IsSphereSurgery P Q

end SphereSurgery

end Novikov.WallSurgery.Odd
