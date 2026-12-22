module

public import Novikov.WallSurgery.Odd.Lagrangians
public import Novikov.LefschetzDuality.Basic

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

abbrev handleDisc (k : ℕ) : Set (EuclideanSpace ℝ (Fin (k + 1))) :=
  closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1

structure HandleTrace {k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace (2 * k + 1)) M] {Y : Type v} [TopologicalSpace Y] (φ : C(M, Y)) (ξ : ProjectionBundle Y) {ι : Type}
    (g : ι → C(HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)), M)) where
  total : CompactManifold.{u} (cobordismModel (2 * k + 1))
  map : C(total, Y)
  stab : ℕ
  framing : StableFraming (cobordismModel (2 * k + 1)) (ξ.pullback map) stab
  collar : C(M × unitInterval, total)
  handle : ι → C(handleDisc k × handleDisc k, total)
  map_collar : ∀ x, map (collar (x, 0)) = φ x
  collar_injective : Injective collar
  handle_injective : ∀ i, Injective (handle i)
  handle_disjoint : Pairwise fun i j => Disjoint (range (handle i)) (range (handle j))
  handle_eq_collar : ∀ (i : ι) (p : handleDisc k × handleDisc k) (x : M) (t : unitInterval),
    handle i p = collar (x, t) ↔
      t = 1 ∧ ∃ s : HandleSphere (k + 1), s.1 = p.1.1 ∧ x = g i (s, p.2.1)
  covers : range collar ∪ ⋃ i, range (handle i) = univ
  boundary_eq : (cobordismModel (2 * k + 1)).boundary total =
    range (fun x => collar (x, 0)) ∪ collar '' ((manifoldModel (2 * k + 1)).boundary M ×ˢ univ) ∪
      collar '' {q | q.2 = 1 ∧ q.1 ∉ ⋃ i, g i '' (univ ×ˢ ball 0 1)} ∪
      ⋃ i, handle i '' {p | ‖p.2.1‖ = 1}

def baseTube {π : Type} [Group π] {M : Type u} [TopologicalSpace M] {Y : Type v}
    [TopologicalSpace Y] {U : UniversalCover π Y} {φ : C(M, Y)} {k : ℕ} {ι : Type}
    (f : ι → FramedTube U φ k) (i : ι) :
    C(HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)), M) :=
  (Cover.base U φ).comp (f i)

def coverBoundary {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y]
    (U : UniversalCover π Y) (n : ℕ) {W : Type u} [TopologicalSpace W]
    [ChartedSpace (ModelProd (ManifoldHalfSpace n) (EuclideanHalfSpace 1)) W]
    (φ : C(W, Y)) : Set (Cover U φ) :=
  Cover.base U φ ⁻¹' (cobordismModel n).boundary W

def IsDualClass {X : Type u} [TopologicalSpace X] {A : Set X} {k : ℕ}
    (μ : FundamentalFamily A (2 * k + 1)) (ψ : compactCocycles ℤ A (k + 1))
    (z : Homology ℤ X (k + 1)) : Prop :=
  ∀ (K : Set X) (hK : IsCompact K), (∀ c ∈ supportedIn ℤ Kᶜ (k + 1), ψ.1 c = 0) →
    ∃ hc : capAt ℤ (k + 1) (k + 1) (2 * k + 1 + 1) (by omega) ψ.1
        (intCast ℤ (2 * k + 1 + 1) (μ.chain K hK)) ∈ (singularComplex ℤ X).cycles (k + 1),
      (singularComplex ℤ X).cycleClass _ hc = z

end Novikov.WallSurgery.Odd
