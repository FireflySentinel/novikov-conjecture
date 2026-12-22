module

public import Novikov.WallSurgery.Odd.FingerCoordinates
public import Novikov.WallSurgery.Odd.FingerChart
public import Novikov.WallSurgery.Immersion.Tube

@[expose] public section

noncomputable section

open Set Function Metric Topology Module Filter
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover sphereClass)
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Odd

universe u v

section Model

variable {k : ℕ}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "S" => HandleSphere (k + 1)

local notation "V" => FingerSpace k

local notation "𝕀" => tubeModel (k + 1) k

variable (ℓ : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1)))

def chartTube (w : V) : S × F₁ := (capSphere' false w.2.2, ℓ (w.1, w.2.1 - 3))

def chartTubeInv (p : S × F₁) : V :=
  ((ℓ.symm p.2).1, (ℓ.symm p.2).2 + 3, (capCoord false p).1)

theorem capCoord_chartTube (w : V) : (capCoord false (chartTube ℓ w)).1 = w.2.2 := by
  have h : capCoord false (capPar (d := k) (m := k) false (w.2.2, ℓ (w.1, w.2.1 - 3))) =
      (w.2.2, ℓ (w.1, w.2.1 - 3)) := capCoord_capPar false _
  have e : chartTube ℓ w = capPar false (w.2.2, ℓ (w.1, w.2.1 - 3)) := rfl
  rw [e, h]

theorem chartTubeInv_chartTube (w : V) : chartTubeInv ℓ (chartTube ℓ w) = w := by
  have e : ℓ.symm (chartTube ℓ w).2 = (w.1, w.2.1 - 3) := ℓ.symm_apply_apply (w.1, w.2.1 - 3)
  unfold chartTubeInv
  rw [capCoord_chartTube, e]
  exact Prod.ext rfl (Prod.ext (sub_add_cancel w.2.1 3) rfl)

theorem injective_chartTube : Injective (chartTube ℓ) :=
  LeftInverse.injective (chartTubeInv_chartTube ℓ)

theorem contMDiff_chartTube : ContMDiff 𝓘(ℝ, V) 𝕀 ∞ (chartTube ℓ) := by
  have c1 : ContDiff ℝ ∞ fun w : V => w.2.2 := contDiff_snd.comp contDiff_snd
  have c2 : ContDiff ℝ ∞ fun w : V => ℓ (w.1, w.2.1 - 3) :=
    ℓ.contDiff.comp (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).sub contDiff_const))
  have h1 : ContMDiff 𝓘(ℝ, V) (𝓡 k) ∞ fun w : V =>
      (capSphere' (d := k) false w.2.2 : HandleSphere (k + 1)) :=
    (contMDiff_capSphere' (d := k) false).comp c1.contMDiff
  have h2 : ContMDiff 𝓘(ℝ, V) (𝓡 (k + 1)) ∞ fun w : V => ℓ (w.1, w.2.1 - 3) := c2.contMDiff
  exact h1.prodMk h2

theorem contMDiffAt_chartTubeInv {p : S × F₁} (hp : p ∈ capDomain (m := k) false) :
    ContMDiffAt 𝕀 𝓘(ℝ, V) ∞ (chartTubeInv ℓ) p := by
  have c2 : ContDiff ℝ ∞ fun y : F₁ => (ℓ.symm y).1 := contDiff_fst.comp ℓ.symm.contDiff
  have c3 : ContDiff ℝ ∞ fun y : F₁ => (ℓ.symm y).2 + 3 :=
    (contDiff_snd.comp ℓ.symm.contDiff).add contDiff_const
  have hs : ContMDiffAt 𝕀 (𝓡 (k + 1)) ∞ (fun p : S × F₁ => p.2) p :=
    contMDiffAt_snd (I := 𝓡 k) (J := 𝓡 (k + 1))
  have h4 : ContMDiffAt 𝕀 𝓘(ℝ, F₂) ∞ (fun p : S × F₁ => (ℓ.symm p.2).1) p :=
    c2.contMDiff.contMDiffAt.comp p hs
  have h5 : ContMDiffAt 𝕀 𝓘(ℝ, ℝ) ∞ (fun p : S × F₁ => (ℓ.symm p.2).2 + 3) p :=
    c3.contMDiff.contMDiffAt.comp p hs
  have h0 : ContMDiffAt 𝕀 𝓘(ℝ, F₂ × F₁) ∞ (capCoord (d := k) (m := k) false) p :=
    (contMDiffOn_capCoord false).contMDiffAt ((isOpen_capDomain false).mem_nhds hp)
  have c1 : ContDiff ℝ ∞ (Prod.fst : F₂ × F₁ → F₂) := contDiff_fst
  have h3 : ContMDiffAt 𝕀 𝓘(ℝ, F₂) ∞ (fun p : S × F₁ => (capCoord false p).1) p :=
    c1.contMDiff.contMDiffAt.comp p h0
  have h6 : ContMDiffAt 𝕀 𝓘(ℝ, ℝ × F₂) ∞
      (fun p : S × F₁ => ((ℓ.symm p.2).2 + 3, (capCoord false p).1)) p := h5.prodMk_space h3
  exact h4.prodMk_space h6

end Model

end Novikov.WallSurgery.Odd
