module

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

def chartShift (σ : ℝ) (x1 z1 : F₂) (v : V) : V :=
  (σ • ballSquash v.1 + (1 - fingerTime v.2.1 / 3) • x1, fingerTime v.2.1,
    σ • ballSquash v.2.2 + (fingerTime v.2.1 / 3) • z1)

def chartOmega (σ : ℝ) (x1 z1 : F₂) : Set V :=
  {w | -1 < w.2.1 ∧ w.2.1 < 5 ∧ ‖w.1 - (1 - w.2.1 / 3) • x1‖ < σ ∧
    ‖w.2.2 - (w.2.1 / 3) • z1‖ < σ}

def chartShiftInv (σ : ℝ) (x1 z1 : F₂) (w : V) : V :=
  (ballStretch (σ⁻¹ • (w.1 - (1 - w.2.1 / 3) • x1)), fingerTimeInv w.2.1,
    ballStretch (σ⁻¹ • (w.2.2 - (w.2.1 / 3) • z1)))

theorem contDiff_chartShift (σ : ℝ) (x1 z1 : F₂) : ContDiff ℝ ∞ (chartShift σ x1 z1) := by
  have ht : ContDiff ℝ ∞ fun v : V => fingerTime v.2.1 :=
    contDiff_fingerTime.comp (contDiff_fst.comp contDiff_snd)
  refine ContDiff.prodMk ?_ (ht.prodMk ?_)
  · exact ((contDiff_ballSquash.comp contDiff_fst).const_smul σ).add
      ((contDiff_const.sub (ht.div_const 3)).smul contDiff_const)
  · exact ((contDiff_ballSquash.comp (contDiff_snd.comp contDiff_snd)).const_smul σ).add
      ((ht.div_const 3).smul contDiff_const)

theorem isOpen_chartOmega (σ : ℝ) (x1 z1 : F₂) : IsOpen (chartOmega σ x1 z1) := by
  have ht : Continuous fun w : V => w.2.1 := continuous_fst.comp continuous_snd
  have h1 : Continuous fun w : V => ‖w.1 - (1 - w.2.1 / 3) • x1‖ :=
    (continuous_fst.sub ((continuous_const.sub (ht.div_const 3)).smul continuous_const)).norm
  have h2 : Continuous fun w : V => ‖w.2.2 - (w.2.1 / 3) • z1‖ :=
    ((continuous_snd.comp continuous_snd).sub ((ht.div_const 3).smul continuous_const)).norm
  have o1 : IsOpen {w : V | -1 < w.2.1} := isOpen_lt continuous_const ht
  have o2 : IsOpen {w : V | w.2.1 < 5} := isOpen_lt ht continuous_const
  have o3 : IsOpen {w : V | ‖w.1 - (1 - w.2.1 / 3) • x1‖ < σ} := isOpen_lt h1 continuous_const
  have o4 : IsOpen {w : V | ‖w.2.2 - (w.2.1 / 3) • z1‖ < σ} := isOpen_lt h2 continuous_const
  exact o1.inter (o2.inter (o3.inter o4))

theorem norm_inv_smul_lt_one {σ : ℝ} (hσ : 0 < σ) {v : F₂} (hv : ‖v‖ < σ) : ‖σ⁻¹ • v‖ < 1 := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hσ.le, inv_mul_lt_iff₀ hσ, mul_one]
  exact hv

theorem contDiffAt_chartShiftInv {σ : ℝ} (hσ : 0 < σ) {x1 z1 : F₂} {w : V}
    (hw : w ∈ chartOmega σ x1 z1) : ContDiffAt ℝ ∞ (chartShiftInv σ x1 z1) w := by
  have ht : ContDiff ℝ ∞ fun w : V => w.2.1 := contDiff_fst.comp contDiff_snd
  have h1 : ContDiff ℝ ∞ fun w : V => σ⁻¹ • (w.1 - (1 - w.2.1 / 3) • x1) :=
    (contDiff_fst.sub ((contDiff_const.sub (ht.div_const 3)).smul contDiff_const)).const_smul σ⁻¹
  have h2 : ContDiff ℝ ∞ fun w : V => σ⁻¹ • (w.2.2 - (w.2.1 / 3) • z1) :=
    ((contDiff_snd.comp contDiff_snd).sub ((ht.div_const 3).smul contDiff_const)).const_smul σ⁻¹
  have a1 : ContDiffAt ℝ ∞ (ballStretch : F₂ → F₂) (σ⁻¹ • (w.1 - (1 - w.2.1 / 3) • x1)) :=
    contDiffAt_ballStretch (norm_inv_smul_lt_one hσ hw.2.2.1)
  have a2 : ContDiffAt ℝ ∞ (ballStretch : F₂ → F₂) (σ⁻¹ • (w.2.2 - (w.2.1 / 3) • z1)) :=
    contDiffAt_ballStretch (norm_inv_smul_lt_one hσ hw.2.2.2)
  have b1 := a1.comp w (f := fun w : V => σ⁻¹ • (w.1 - (1 - w.2.1 / 3) • x1)) h1.contDiffAt
  have b2 := a2.comp w (f := fun w : V => σ⁻¹ • (w.2.2 - (w.2.1 / 3) • z1)) h2.contDiffAt
  have b3 := (contDiffAt_fingerTimeInv hw.1 hw.2.1).comp w (f := fun w : V => w.2.1) ht.contDiffAt
  exact b1.prodMk (b3.prodMk b2)

theorem chartShift_sub_fst (σ : ℝ) (x1 z1 : F₂) (v : V) :
    (chartShift σ x1 z1 v).1 - (1 - (chartShift σ x1 z1 v).2.1 / 3) • x1 = σ • ballSquash v.1 :=
  add_sub_cancel_right _ _

theorem chartShift_sub_snd (σ : ℝ) (x1 z1 : F₂) (v : V) :
    (chartShift σ x1 z1 v).2.2 - ((chartShift σ x1 z1 v).2.1 / 3) • z1 = σ • ballSquash v.2.2 :=
  add_sub_cancel_right _ _

theorem chartShiftInv_chartShift {σ : ℝ} (hσ : 0 < σ) (x1 z1 : F₂) (v : V) :
    chartShiftInv σ x1 z1 (chartShift σ x1 z1 v) = v := by
  unfold chartShiftInv
  rw [chartShift_sub_fst, chartShift_sub_snd, inv_smul_smul₀ hσ.ne', inv_smul_smul₀ hσ.ne',
    ballStretch_ballSquash, ballStretch_ballSquash]
  exact Prod.ext rfl (Prod.ext (fingerTimeInv_fingerTime _) rfl)

theorem chartShift_chartShiftInv {σ : ℝ} (hσ : 0 < σ) {x1 z1 : F₂} {w : V}
    (hw : w ∈ chartOmega σ x1 z1) : chartShift σ x1 z1 (chartShiftInv σ x1 z1 w) = w := by
  have ht : fingerTime (chartShiftInv σ x1 z1 w).2.1 = w.2.1 :=
    fingerTime_fingerTimeInv hw.1 hw.2.1
  have e1 : σ • ballSquash (chartShiftInv σ x1 z1 w).1 = w.1 - (1 - w.2.1 / 3) • x1 := by
    have h : (chartShiftInv σ x1 z1 w).1 = ballStretch (σ⁻¹ • (w.1 - (1 - w.2.1 / 3) • x1)) := rfl
    rw [h, ballSquash_ballStretch (norm_inv_smul_lt_one hσ hw.2.2.1), smul_inv_smul₀ hσ.ne']
  have e2 : σ • ballSquash (chartShiftInv σ x1 z1 w).2.2 = w.2.2 - (w.2.1 / 3) • z1 := by
    have h : (chartShiftInv σ x1 z1 w).2.2 = ballStretch (σ⁻¹ • (w.2.2 - (w.2.1 / 3) • z1)) := rfl
    rw [h, ballSquash_ballStretch (norm_inv_smul_lt_one hσ hw.2.2.2), smul_inv_smul₀ hσ.ne']
  have h : chartShift σ x1 z1 (chartShiftInv σ x1 z1 w) =
      (σ • ballSquash (chartShiftInv σ x1 z1 w).1 +
          (1 - fingerTime (chartShiftInv σ x1 z1 w).2.1 / 3) • x1,
        fingerTime (chartShiftInv σ x1 z1 w).2.1,
        σ • ballSquash (chartShiftInv σ x1 z1 w).2.2 +
          (fingerTime (chartShiftInv σ x1 z1 w).2.1 / 3) • z1) := rfl
  rw [h, ht, e1, e2, sub_add_cancel, sub_add_cancel]

def fingerShear (s : ℝ) (v : V) : V := (v.1, v.2.1 + s * fingerHeight v.1, v.2.2)

theorem fingerShear_fingerShear (s : ℝ) (v : V) : fingerShear (-s) (fingerShear s v) = v := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  change v.2.1 + s * fingerHeight v.1 + -s * fingerHeight v.1 = v.2.1
  ring

theorem contDiff_fingerShear (s : ℝ) : ContDiff ℝ ∞ (fingerShear (k := k) s) :=
  contDiff_fst.prodMk (((contDiff_fst.comp contDiff_snd).add
    (contDiff_const.mul (contDiff_fingerHeight.comp contDiff_fst))).prodMk
      (contDiff_snd.comp contDiff_snd))

theorem fingerShear_of_height_eq_zero (s : ℝ) {v : V} (h : fingerHeight v.1 = 0) :
    fingerShear s v = v := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  change v.2.1 + s * fingerHeight v.1 = v.2.1
  rw [h, mul_zero, add_zero]

end Model

end Novikov.WallSurgery.Odd
