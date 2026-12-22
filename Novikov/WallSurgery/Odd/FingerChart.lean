module

public import Novikov.WallSurgery.Odd.FingerModel
public import Novikov.WallSurgery.Odd.FingerSphere
public import Novikov.WallSurgery.Odd.FramedHomotopy
public import Novikov.WallSurgery.Immersion.TubeCharts
public import Novikov.WallSurgery.Odd.HalfChart
public import Novikov.WallSurgery.Immersion.Connectivity

@[expose] public section

noncomputable section

open Set Function Metric Topology Module
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Even (sphereClass)
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Odd

universe x

section Squash

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def ballSquash (v : E) : E := (√(1 + ‖v‖ ^ 2))⁻¹ • v

def ballStretch (v : E) : E := (√(1 - ‖v‖ ^ 2))⁻¹ • v

theorem norm_ballSquash (v : E) : ‖ballSquash v‖ = squash ‖v‖ := by
  rw [ballSquash, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
  rfl

theorem norm_ballSquash_lt_one (v : E) : ‖ballSquash v‖ < 1 := by
  rw [norm_ballSquash]
  exact (le_abs_self _).trans_lt (abs_squash_lt_one _)

theorem ballStretch_ballSquash (v : E) : ballStretch (ballSquash v) = v := by
  have h0 : (0 : ℝ) < 1 + ‖v‖ ^ 2 := by positivity
  have hs : 0 < √(1 + ‖v‖ ^ 2) := Real.sqrt_pos.2 h0
  have h1 : 1 - ‖ballSquash v‖ ^ 2 = (√(1 + ‖v‖ ^ 2))⁻¹ ^ 2 := by
    rw [norm_ballSquash, squash, div_pow, inv_pow, Real.sq_sqrt h0.le]
    field_simp
    ring
  rw [ballStretch, h1, Real.sqrt_sq (inv_nonneg.2 hs.le), inv_inv, ballSquash, smul_smul,
    mul_inv_cancel₀ hs.ne', one_smul]

theorem ballSquash_ballStretch {v : E} (hv : ‖v‖ < 1) : ballSquash (ballStretch v) = v := by
  have h0 : (0 : ℝ) < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  have hs : 0 < √(1 - ‖v‖ ^ 2) := Real.sqrt_pos.2 h0
  have h1 : 1 + ‖ballStretch v‖ ^ 2 = (√(1 - ‖v‖ ^ 2))⁻¹ ^ 2 := by
    rw [ballStretch, norm_smul, mul_pow, Real.norm_of_nonneg (inv_nonneg.2 hs.le), inv_pow,
      Real.sq_sqrt h0.le]
    have h2 : (1 : ℝ) - ‖v‖ ^ 2 ≠ 0 := h0.ne'
    field_simp
    ring
  rw [ballSquash, h1, Real.sqrt_sq (inv_nonneg.2 hs.le), inv_inv, ballStretch, smul_smul,
    mul_inv_cancel₀ hs.ne', one_smul]

theorem injective_ballSquash : Injective (ballSquash (E := E)) :=
  LeftInverse.injective ballStretch_ballSquash

theorem contDiff_ballSquash : ContDiff ℝ ∞ (ballSquash (E := E)) := by
  have h : ContDiff ℝ ∞ fun v : E => √(1 + ‖v‖ ^ 2) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun v => by positivity
  exact (h.inv fun v => by positivity).smul contDiff_id

theorem contDiffAt_ballStretch {v : E} (hv : ‖v‖ < 1) : ContDiffAt ℝ ∞ ballStretch v := by
  have h0 : (0 : ℝ) < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  have h : ContDiffAt ℝ ∞ (fun v : E => √(1 - ‖v‖ ^ 2)) v :=
    (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt h0.ne'
  exact (h.inv (Real.sqrt_pos.2 h0).ne').smul contDiffAt_id

theorem ballSquash_zero : ballSquash (0 : E) = 0 := smul_zero _

end Squash

theorem strictMono_squash : StrictMono squash :=
  strictMono_of_hasDerivAt_pos hasDerivAt_squash fun t => by
    have := one_add_sq_pos t
    positivity

def fingerShift : ℝ := unsquash (-(2 / 3))

def fingerSlope : ℝ := (unsquash (1 / 3) - unsquash (-(2 / 3))) / 3

theorem fingerSlope_pos : 0 < fingerSlope := by
  have h1 : squash (unsquash (-(2 / 3))) = -(2 / 3) := squash_unsquash (by norm_num [abs_of_neg])
  have h2 : squash (unsquash (1 / 3)) = 1 / 3 := squash_unsquash (by norm_num [abs_of_pos])
  have h : unsquash (-(2 / 3)) < unsquash (1 / 3) :=
    strictMono_squash.lt_iff_lt.1 (by rw [h1, h2]; norm_num)
  exact div_pos (sub_pos.2 h) (by norm_num)

def fingerTime (t : ℝ) : ℝ := 2 + 3 * squash (fingerSlope * t + fingerShift)

def fingerTimeInv (s : ℝ) : ℝ := (unsquash ((s - 2) / 3) - fingerShift) / fingerSlope

theorem fingerTime_zero : fingerTime 0 = 0 := by
  rw [fingerTime, mul_zero, zero_add, fingerShift,
    squash_unsquash (by norm_num [abs_of_neg])]
  ring

theorem fingerTime_three : fingerTime 3 = 3 := by
  have h : fingerSlope * 3 + fingerShift = unsquash (1 / 3) := by
    rw [fingerSlope, fingerShift]
    ring
  rw [fingerTime, h, squash_unsquash (by norm_num [abs_of_pos])]
  ring

theorem strictMono_fingerTime : StrictMono fingerTime := fun a b h => by
  have h1 := strictMono_squash (show fingerSlope * a + fingerShift < fingerSlope * b + fingerShift by
    have := mul_lt_mul_of_pos_left h fingerSlope_pos
    linarith)
  change 2 + 3 * _ < 2 + 3 * _
  linarith

theorem fingerTime_mem (t : ℝ) : -1 < fingerTime t ∧ fingerTime t < 5 := by
  have h := abs_lt.1 (abs_squash_lt_one (fingerSlope * t + fingerShift))
  unfold fingerTime
  constructor <;> linarith [h.1, h.2]

theorem fingerTimeInv_fingerTime (t : ℝ) : fingerTimeInv (fingerTime t) = t := by
  have h : (fingerTime t - 2) / 3 = squash (fingerSlope * t + fingerShift) := by
    rw [fingerTime]
    ring
  rw [fingerTimeInv, h, unsquash_squash, add_sub_cancel_right,
    mul_div_cancel_left₀ _ fingerSlope_pos.ne']

theorem fingerTime_fingerTimeInv {s : ℝ} (h1 : -1 < s) (h2 : s < 5) :
    fingerTime (fingerTimeInv s) = s := by
  have h : fingerSlope * fingerTimeInv s + fingerShift = unsquash ((s - 2) / 3) := by
    rw [fingerTimeInv, mul_div_cancel₀ _ fingerSlope_pos.ne', sub_add_cancel]
  rw [fingerTime, h, squash_unsquash (abs_lt.2 ⟨by linarith, by linarith⟩)]
  ring

theorem contDiff_fingerTime : ContDiff ℝ ∞ fingerTime :=
  contDiff_const.add (contDiff_const.mul
    (contDiff_squash.comp ((contDiff_const.mul contDiff_id).add contDiff_const)))

theorem contDiffAt_fingerTimeInv {s : ℝ} (h1 : -1 < s) (h2 : s < 5) :
    ContDiffAt ℝ ∞ fingerTimeInv s := by
  have h0 : (0 : ℝ) < 1 - ((s - 2) / 3) ^ 2 := by nlinarith
  have h : ContDiffAt ℝ ∞ unsquash ((s - 2) / 3) :=
    contDiffAt_id.div ((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt h0.ne')
      (Real.sqrt_pos.2 h0).ne'
  exact ((h.comp s ((contDiffAt_id.sub contDiffAt_const).div_const 3)).sub
    contDiffAt_const).div_const _

section Height

variable {k : ℕ}

def fingerHeight (x : EuclideanSpace ℝ (Fin k)) : ℝ := 4 * Real.smoothTransition (2 - 2 * ‖x‖ ^ 2)

theorem contDiff_fingerHeight : ContDiff ℝ ∞ (fingerHeight (k := k)) :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ))))

theorem fingerHeight_eq_zero {x : EuclideanSpace ℝ (Fin k)} (hx : 1 ≤ ‖x‖) :
    fingerHeight x = 0 := by
  have h : 2 - 2 * ‖x‖ ^ 2 ≤ 0 := by nlinarith
  rw [fingerHeight, Real.smoothTransition.zero_of_nonpos h, mul_zero]

theorem fingerHeight_eq_four {x : EuclideanSpace ℝ (Fin k)} (hx : ‖x‖ ^ 2 ≤ 1 / 2) :
    fingerHeight x = 4 := by
  rw [fingerHeight, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem isFingerHeight : IsFingerHeight (fingerHeight (k := k)) where
  continuous := contDiff_fingerHeight.continuous
  eq_zero _ := fingerHeight_eq_zero
  nonneg x := mul_nonneg (by norm_num) (Real.smoothTransition.nonneg _)
  le_four x := by
    have := Real.smoothTransition.le_one (2 - 2 * ‖x‖ ^ 2)
    unfold fingerHeight
    linarith
  zero_ne := by
    rw [fingerHeight_eq_four (by rw [norm_zero]; norm_num)]
    norm_num

end Height

section Degree

variable {k : ℕ}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "S" => HandleSphere (k + 1)

def sphereIso (L : F₁ ≃ₗᵢ[ℝ] F₁) : C(S, S) :=
  ⟨fun a => ⟨L a.1, mem_sphere_zero_iff_norm.2
    ((L.norm_map _).trans (mem_sphere_zero_iff_norm.1 a.2))⟩,
    (L.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem sphereImage_eq_of_ne_neg {Z : Type x} [TopologicalSpace Z] (g : C(S, Z)) (q r : C(S, S))
    (h : ∀ a, (q a).1 ≠ -(r a).1) :
    (sphereImage (g.comp q) : Homology ℤ Z k) = sphereImage (g.comp r) := by
  have hne : ∀ (s : unitInterval) (a : S), (1 - (s : ℝ)) • (q a).1 + (s : ℝ) • (r a).1 ≠ 0 := by
    intro s a he
    have hq := mem_sphere_zero_iff_norm.1 (q a).2
    have hr := mem_sphere_zero_iff_norm.1 (r a).2
    have h1 : (1 - (s : ℝ)) • (q a).1 = -((s : ℝ) • (r a).1) := eq_neg_of_add_eq_zero_left he
    have h2 := congrArg (fun v => ‖v‖) h1
    simp only [norm_neg, norm_smul, hq, hr, mul_one, Real.norm_of_nonneg s.2.1,
      Real.norm_of_nonneg (sub_nonneg.2 s.2.2)] at h2
    have h3 : (s : ℝ) = 1 / 2 := by linarith
    rw [h3, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← smul_neg] at h1
    exact h a (smul_right_injective F₁ (by norm_num : (1 / 2 : ℝ) ≠ 0) h1)
  have hH : Continuous fun p : unitInterval × S =>
      (1 - (p.1 : ℝ)) • (q p.2).1 + (p.1 : ℝ) • (r p.2).1 := by
    have hs : Continuous fun p : unitInterval × S => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub hs).smul
      (continuous_subtype_val.comp (q.continuous.comp continuous_snd))).add
      (hs.smul (continuous_subtype_val.comp (r.continuous.comp continuous_snd)))
  have hhom : (g.comp q).Homotopic (g.comp r) := by
    refine ⟨⟨⟨fun p => g (sphereRetract k
      ((1 - (p.1 : ℝ)) • (q p.2).1 + (p.1 : ℝ) • (r p.2).1)), ?_⟩, fun a => ?_, fun a => ?_⟩⟩
    · refine g.continuous.comp (continuous_iff_continuousAt.2 fun p => ?_)
      exact (contMDiffAt_sphereRetract (hne p.1 p.2)).continuousAt.comp
        (f := fun p : unitInterval × S =>
          (1 - (p.1 : ℝ)) • (q p.2).1 + (p.1 : ℝ) • (r p.2).1) hH.continuousAt
    · refine congrArg g ?_
      simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      exact sphereRetract_coe _
    · refine congrArg g ?_
      simp only [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
      exact sphereRetract_coe _
  exact DFunLike.congr_fun (OAI.Topology.SingularHomology.Homology.map_eq_of_homotopic ℤ hhom k) _

end Degree

end Novikov.WallSurgery.Odd
