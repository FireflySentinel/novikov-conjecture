module

public import Novikov.WallSurgery.Normal.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Module
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Normal

universe u v w


variable {M : Type u} {X : Type v} [TopologicalSpace M] [TopologicalSpace X] {φ : C(M, X)} {q : ℕ}

def IsConnectedBelowMap (q : ℕ) (φ : C(M, X)) : Prop :=
  ∀ r < q, ∀ α : SphereDatum φ r, α.IsTrivial

def SphereDatum.push {Z : Type w} [TopologicalSpace Z] (α : SphereDatum φ q) (i : C(M, Z))
    (Φ : C(Z, X)) (h : Φ.comp i = φ) : SphereDatum Φ q where
  sphere := i.comp α.sphere
  disc := α.disc
  disc_sphere z :=
    (α.disc_sphere z).trans (DFunLike.congr_fun h (α.sphere z)).symm

def IsSphereGenerating (φ : C(M, X)) {q n : ℕ} (α : Fin n → SphereDatum φ q) : Prop :=
  ∀ (Z : Type u) [TopologicalSpace Z] (i : C(M, Z)) (Φ : C(Z, X)) (h : Φ.comp i = φ),
    IsConnectedBelowMap q i → (∀ j, ((α j).push i Φ h).IsTrivial) → IsConnectedMap q Φ

def IsKernelGenerating (φ : C(M, X)) {n : ℕ} (α : Fin n → SphereDatum φ 2) : Prop :=
  ∀ (Z : Type u) [TopologicalSpace Z] (i : C(M, Z)) (Φ : C(Z, X)) (h : Φ.comp i = φ),
    IsConnectedBelowMap 2 i → (∀ j, ((α j).push i Φ h).IsTrivial) →
      ∀ x : Z, Injective (FundamentalGroup.map Φ x)

end Novikov.WallSurgery.Normal
