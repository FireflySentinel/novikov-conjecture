module

public import Novikov.WallSurgery.Odd.FingerParam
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

variable (m : EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin k))

def germParam (κ : ℝ) (p : S × F₁) : V :=
  ((capCoord true p).1, (m (capRadial κ 1 p.2)).1, (m (capRadial κ 1 p.2)).2)

def germParamInv (κ : ℝ) (w : V) : S × F₁ :=
  (capSphere' true w.1, ballStretch (κ⁻¹ • m.symm (w.2.1, w.2.2)))

theorem capRadial_one_eq (κ : ℝ) (v : F₁) : capRadial κ 1 v = κ • ballSquash v := by
  rw [capRadial, ballSquash, smul_smul, sub_self, zero_add, one_mul]

theorem germParamInv_germParam {κ : ℝ} (hκ : κ ≠ 0) {p : S × F₁}
    (hp : p ∈ capDomain (m := k) true) : germParamInv m κ (germParam m κ p) = p := by
  have h1 : capSphere' true (capCoord true p).1 = p.1 :=
    congrArg Prod.fst (capPar_capCoord (d := k) (m := k) hp)
  refine Prod.ext h1 ?_
  change ballStretch (κ⁻¹ • m.symm (m (capRadial κ 1 p.2))) = p.2
  rw [m.symm_apply_apply, capRadial_one_eq, inv_smul_smul₀ hκ, ballStretch_ballSquash]

theorem contMDiffAt_germParam (κ : ℝ) {p : S × F₁} (hp : p ∈ capDomain (m := k) true) :
    ContMDiffAt 𝕀 𝓘(ℝ, V) ∞ (germParam m κ) p := by
  have h2 : ContMDiffAt 𝕀 𝓘(ℝ, ℝ × F₂) ∞ (fun p : S × F₁ => m (capRadial κ 1 p.2)) p :=
    (m.contDiff.comp (contDiff_capRadial κ 1)).contMDiff.contMDiffAt.comp p
      (contMDiffAt_snd (I := 𝓡 k) (J := 𝓡 (k + 1)))
  have h3 : ContMDiffAt 𝕀 𝓘(ℝ, F₂) ∞ (fun p : S × F₁ => (capCoord true p).1) p :=
    contDiff_fst.contMDiff.contMDiffAt.comp p ((contMDiffOn_capCoord true).contMDiffAt
      ((isOpen_capDomain true).mem_nhds hp))
  exact h3.prodMk_space h2

theorem contMDiffAt_germParamInv (κ : ℝ) {w : V}
    (hw : ‖κ⁻¹ • m.symm (w.2.1, w.2.2)‖ < 1) :
    ContMDiffAt 𝓘(ℝ, V) 𝕀 ∞ (germParamInv m κ) w := by
  have h1 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, F₂) ∞ (fun w : V => w.1) w := contDiff_fst.contMDiff _
  have h2 : ContDiffAt ℝ ∞ (fun w : V => κ⁻¹ • m.symm (w.2.1, w.2.2)) w :=
    ((m.symm.contDiff.comp ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_snd.comp contDiff_snd))).const_smul κ⁻¹).contDiffAt
  have h3 : ContMDiffAt 𝓘(ℝ, V) (𝓡 (k + 1)) ∞
      (fun w : V => ballStretch (κ⁻¹ • m.symm (w.2.1, w.2.2))) w :=
    ((contDiffAt_ballStretch hw).comp w h2).contMDiffAt
  exact (((contMDiff_capSphere' true) _).comp w h1).prodMk h3

end Model

end Novikov.WallSurgery.Odd
