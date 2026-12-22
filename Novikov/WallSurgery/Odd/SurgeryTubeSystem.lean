module

public import Novikov.WallSurgery.Odd.Relations
public import Novikov.WallSurgery.Odd.GivenTube

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff Matrix

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel IsPoincarePair)
open Novikov.SmoothCobordism (CompactManifold closedModel RelativeCobordism SurgeryTube Surgery
  HandleSphere)

universe u v

section SurgeryTubeSystem

variable {d k : ℕ} {Y : Type v} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y}

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

theorem exists_tubeSystem_surgeryTube (hk : 2 ≤ k)
    (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) (hP : IsConnectedMap k P.map)
    (T : SurgeryTube P.manifold (k + 1) k) (β : SphereDatum P.map (k + 1))
    (hβ : ∀ a, β.sphere a = T.toFun (a, 0))
    (hT : InImmersionClass P.framing β T.toFun) [Module.Finite (OrientedGroupRing w)ᵐᵒᵖ
      (surgeryKernel w U P.map k)] :
    ∃ (r : ℕ) (f : Fin (r + 1) → FramedTube U P.map k) (_ : P.IsTubeSystem f),
      surgeryKernel w U P.map k =
          Submodule.span (OrientedGroupRing w)ᵐᵒᵖ (range (coreClass f)) ∧
        ∃ (c : ℝ) (_ : 0 < c) (R : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ]
            EuclideanSpace ℝ (Fin (k + 1))),
          ∀ p, (f 0 p).1.1 = T.toFun (p.1, R (Novikov.HomotopySphere.OddSurgery.Representation.fibreScale c p.2)) := by
  have := small_of_finite_cwComplex Y
  exact exists_tubeSystem_of_surgeryTube hk P hP T β hβ hT

end SurgeryTubeSystem

end Novikov.WallSurgery.Odd
