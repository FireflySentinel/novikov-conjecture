module

public import Novikov.WallSurgery.Odd.DualBelt
public import Novikov.WallSurgery.Odd.DualFramingDisc
public import Novikov.WallSurgery.Odd.DualBeltMain
public import Novikov.WallSurgery.Odd.Defs
public import Novikov.WallSurgery.Odd.Relations

@[expose] public section

noncomputable section

open Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover IsPoincarePair FramingExtendsIn)
open Novikov.SmoothCobordism (CompactManifold closedModel RelativeCobordism SurgeryTube Surgery
  HandleSphere openUnitBall)
open Novikov.HomotopySphere.OddSurgery.Representation (fibreScale)

universe u

section DualFraming

variable {d k : ℕ} {Y : Type u} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y}

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem exists_framingExtends_old
    {P Q : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z}
    {T : SurgeryTube P.manifold (k + 1) k} {s : Surgery T Q.manifold}
    {B : CompactManifold.{u} (closedModel (2 * k))}
    {c : RelativeCobordism P.manifold Q.manifold B} (τ : SurgeryTrace T s c)
    (G : NormalBordism P.toNormalMap Q.toNormalMap c) (g : FramedTube U P.map k)
    (hg : IsFramedTube P.framing P.degreeOne.orientation (oddCoordinates k) g)
    (hmem : ∀ p, (g p).1.1 ∈ T.complement) :
    ∃ β : SphereDatum Q.map (k + 1), (∀ x, β.sphere x = s.old ⟨(g (x, 0)).1.1, hmem (x, 0)⟩) ∧
      FramingExtendsIn Q.framing (fun p => s.old ⟨(g p).1.1, hmem p⟩) β.disc := by
  obtain ⟨β, hβ, hF⟩ := hg.framed
  exact exists_framingExtends_trace G τ (fun p => (g p).1.1)
    hg.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff
    (fun p => ((hg.isSmoothOpenEmbedding.isLocalDiffeomorph p).mfderivToContinuousLinearEquiv
      (show (∞ : WithTop ℕ∞) ≠ 0 by simp)).bijective) hmem β hβ hF

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem exists_framingExtends_belt (hk : 2 ≤ k)
    {P Q : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z}
    {T : SurgeryTube P.manifold (k + 1) k} {s : Surgery T Q.manifold}
    {B : CompactManifold.{u} (closedModel (2 * k))}
    {c : RelativeCobordism P.manifold Q.manifold B} (τ : SurgeryTrace T s c)
    (G : NormalBordism P.toNormalMap Q.toNormalMap c) {a : ℝ} (ha : 0 < a)
    (R : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1))) :
    ∃ β : SphereDatum Q.map (k + 1), (∀ x, β.sphere x = s.new (beltMap k ha R (x, 0))) ∧
      FramingExtendsIn Q.framing (fun p => s.new (beltMap k ha R p)) β.disc :=
  exists_framingExtends_belt_trace τ G ha R hk

end DualFraming

end Novikov.WallSurgery.Odd
