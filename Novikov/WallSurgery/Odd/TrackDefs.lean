module

public import Novikov.WallSurgery.Odd.Lagrangians

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix MulOpposite
open scoped Manifold ContDiff Matrix

namespace Novikov.WallSurgery.Odd

open Novikov.Wall
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover)
open Novikov.SmoothCobordism (HandleSphere)

universe u v

section Matrices

variable {R : Type*} [CommRing R] {ι κ : Type*} [Fintype ι] [Fintype κ]

def mulVecRight (M : Matrix κ ι R) : (ι → R) →ₗ[Rᵐᵒᵖ] (κ → R) where
  toFun := M.mulVec
  map_add' := mulVec_add M
  map_smul' c x := mulVec_smul M c x

omit [Fintype κ] in
theorem mulVecRight_apply (M : Matrix κ ι R) (x : ι → R) : mulVecRight M x = M *ᵥ x := rfl

end Matrices

section Track

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {M : Type u} [TopologicalSpace M]
  {k : ℕ} [ChartedSpace (ManifoldHalfSpace (2 * k + 1)) M] {U : UniversalCover π Y} {φ : C(M, Y)}
  {ι : Type*}

abbrev TubeTrack (U : UniversalCover π Y) (φ : C(M, Y)) (k : ℕ) :=
  C(ℝ × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))), Cover U φ)

def timeSlice (K : TubeTrack U φ k) (t : ℝ) : FramedTube U φ k :=
  K.comp ((ContinuousMap.const _ t).prodMk (ContinuousMap.id _))

structure IsTubeTrack (K : ι → TubeTrack U φ k) : Prop where
  smooth : ∀ i, ContMDiff (𝓘(ℝ).prod (Normal.tubeModel (k + 1) k)) (manifoldModel (2 * k + 1)) ∞
    fun q => (K i q).1.1
  isLocalDiffeomorph : ∀ i t, IsLocalDiffeomorph (Normal.tubeModel (k + 1) k)
    (manifoldModel (2 * k + 1)) ∞ fun p => (K i (t, p)).1.1

def trackCore (K : ι → TubeTrack U φ k) (p : ι × HandleSphere (k + 1)) (t : ℝ) : M :=
  (K p.1 (t, (p.2, 0))).1.1

def trackDeriv (K : ι → TubeTrack U φ k) (p : ι × HandleSphere (k + 1)) (t : ℝ)
    (v : ℝ × EuclideanSpace ℝ (Fin k)) : Fin (2 * k + 1) → ℝ :=
  mfderiv (𝓘(ℝ).prod (Normal.tubeModel (k + 1) k)) (manifoldModel (2 * k + 1))
    (fun q => (K p.1 q).1.1) (t, (p.2, 0)) (v.1, (v.2, 0))

def IsTrackDoublePoint (K : ι → TubeTrack U φ k) (t : ℝ) (p q : ι × HandleSphere (k + 1)) :
    Prop :=
  p ≠ q ∧ trackCore K p t = trackCore K q t

def crossingTimes (K : ι → TubeTrack U φ k) : Set ℝ :=
  {t | t ∈ Icc (0 : ℝ) 1 ∧ ∃ p q, IsTrackDoublePoint K t p q}

structure IsGenericTrack (K : ι → TubeTrack U φ k) : Prop where
  finite_crossingTimes : (crossingTimes K).Finite
  unique : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p q p' q', IsTrackDoublePoint K t p q →
    IsTrackDoublePoint K t p' q' → p' = p ∧ q' = q ∨ p' = q ∧ q' = p
  transverse : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p q, IsTrackDoublePoint K t p q →
    Bijective fun v : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) =>
      trackDeriv K p t (v.1, v.2.1) - trackDeriv K q t (v.1, v.2.2)

def IsShrinking (K : ι → TubeTrack U φ k) (f : ι → FramedTube U φ k) (t : ℝ) : Prop :=
  ∀ i, ∃ s : EuclideanSpace ℝ (Fin (k + 1)) → ℝ, Continuous s ∧ (∀ b, 0 < s b) ∧
    ∀ a b, f i (a, b) = K i (t, (a, s b • b))

end Track

end Novikov.WallSurgery.Odd
