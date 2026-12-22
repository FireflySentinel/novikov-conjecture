module

public import Novikov.WallSurgery.Tori.ObstructionBase

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)
open _root_.Novikov.Wall (OddLGroup)
open _root_.Novikov.WallSurgery.Normal (NormalMap)

def equatorBand (k : ℕ) : Opens (HandleSphere (k + 1)) :=
  ⟨{u | |(u : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)| < Real.sin (Real.pi / 8)},
    isOpen_lt ((PiLp.continuous_apply 2 _ (Fin.last k)).comp continuous_subtype_val).abs
      continuous_const⟩

def reflectedHemisphere {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ)
    (fun i => Real.sin (Real.pi / 2 * ‖v‖) / ‖v‖ * v i) (-Real.cos (Real.pi / 2 * ‖v‖)))

def lowerTarget (k n : ℕ) : Set (Target (k + 1) n) :=
  {z | ‖(z.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 ∧
    (z.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) ≤ 0}

def lowerFace {k n : ℕ} {O : Opens (HandleSphere (k + 1))} {ξ : Coefficient (k + 1) n O}
    (x : NormalRep ξ) : Set x.manifold :=
  {p | p ∈ (manifoldModel (k + 1 + n)).boundary x.manifold ∧ x.map p ∈ lowerTarget k n}

def IsLowerBoundary {k n : ℕ} {O : Opens (HandleSphere (k + 1))} (d : NormalData (k + 1) n O)
    (y : StructureRep k n) : Prop :=
  ∃ i : y.manifold → d.2.manifold,
    Manifold.IsSmoothEmbedding (manifoldModel (k + n)) (manifoldModel (k + 1 + n)) ∞ i ∧
      range i = lowerFace d.2 ∧
      ∀ q, ((d.2.map (i q)).1 : EuclideanSpace ℝ (Fin (k + 1))) =
          reflectedHemisphere ((y.map q).1 : EuclideanSpace ℝ (Fin k)) ∧
        (d.2.map (i q)).2 = (y.map q).2

def IsUpperBoundary {k n : ℕ} {O : Opens (HandleSphere (k + 1))} (d : NormalData (k + 1) n O)
    (y : StructureRep k n) : Prop :=
  ∃ i : y.manifold → d.2.manifold,
    Manifold.IsSmoothEmbedding (manifoldModel (k + n)) (manifoldModel (k + 1 + n)) ∞ i ∧
      range i = upperFace d.2 ∧
      ∀ q, ((d.2.map (i q)).1 : EuclideanSpace ℝ (Fin (k + 1))) =
          hemisphere ((y.map q).1 : EuclideanSpace ℝ (Fin k)) ∧
        (d.2.map (i q)).2 = (y.map q).2

structure Cobordism {k n : ℕ} (y y' : StructureRep k n) where
  data : NormalData (k + 1) n (equatorBand k)
  lower : IsLowerBoundary data y
  upper : IsUpperBoundary data y'

def Cobordism.normalMap {k n : ℕ} {y y' : StructureRep k n} (c : Cobordism y y') :
    NormalMap.{0} c.data.1.bundle (k + 1 + n) where
  manifold := c.data.2.manifold
  map := c.data.2.map
  stab := c.data.2.stab
  framing := c.data.2.framing

def Cobordism.HasObstruction {k n : ℕ} {y y' : StructureRep k n} (c : Cobordism y y')
    (θ : WallL (FreeAbelian n) (k + n + 1)) : Prop :=
  ∃ (j : ℕ) (h : k + 1 + n = 2 * j + 1) (h' : k + n + 1 = 2 * j + 1)
      (a : OddLGroup (1 : FreeAbelian n →* ℤˣ) j),
    (∃ P : Odd.DegreeOneNormalMap.{0} (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n)
        (targetBoundary (k + 1) n : Set (Target (k + 1) n)) c.data.1.bundle j
        (targetChain (k + 1) n (2 * j)),
      P.toNormalMap = h ▸ c.normalMap ∧ P.HasObstruction a) ∧ θ = oddWall (FreeAbelian n) h' a

end Novikov.WallSurgery.Tori
