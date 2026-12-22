module

public import Novikov.WallSurgery.Odd.LagrangianEvenTraceBasic
public import Novikov.WallSurgery.Normal.Trace

@[expose] public section

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.WallSurgery.Normal
open Novikov.SmoothCobordism
open WithLp

universe u v

section Disc

variable {n : ℕ}

def discShrink (b : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (1 + √(1 - ‖b‖ ^ 2))⁻¹ • b

def discGrow (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (2 / (1 + ‖z‖ ^ 2)) • z

theorem continuous_discShrink : Continuous (discShrink (n := n)) := by
  refine ((continuous_const.add ((continuous_const.sub (continuous_norm.pow 2)).sqrt)).inv₀
    fun b => ?_).smul continuous_id
  change 1 + √(1 - ‖b‖ ^ 2) ≠ 0
  positivity

theorem sq_norm_discShrink {b : EuclideanSpace ℝ (Fin n)} (hb : ‖b‖ ≤ 1) :
    ‖discShrink b‖ ^ 2 = (1 - √(1 - ‖b‖ ^ 2)) / (1 + √(1 - ‖b‖ ^ 2)) := by
  have h : 0 ≤ 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
  have hs := Real.sq_sqrt h
  have hpos : 0 < 1 + √(1 - ‖b‖ ^ 2) := by positivity
  rw [discShrink, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, mul_pow, inv_pow,
    show ‖b‖ ^ 2 = 1 - √(1 - ‖b‖ ^ 2) ^ 2 by rw [hs]; ring,
    show 1 - (1 - √(1 - ‖b‖ ^ 2) ^ 2) = √(1 - ‖b‖ ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  field_simp
  ring

theorem one_add_sq_norm_discShrink {b : EuclideanSpace ℝ (Fin n)} (hb : ‖b‖ ≤ 1) :
    1 + ‖discShrink b‖ ^ 2 = 2 / (1 + √(1 - ‖b‖ ^ 2)) := by
  have hpos : 0 < 1 + √(1 - ‖b‖ ^ 2) := by positivity
  rw [sq_norm_discShrink hb]
  field_simp
  ring

theorem norm_discShrink_le {b : EuclideanSpace ℝ (Fin n)} (hb : ‖b‖ ≤ 1) :
    ‖discShrink b‖ ≤ 1 := by
  have hpos : 0 < 1 + √(1 - ‖b‖ ^ 2) := by positivity
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [sq_norm_discShrink hb, one_pow, div_le_one hpos]
  linarith [Real.sqrt_nonneg (1 - ‖b‖ ^ 2)]

theorem norm_discShrink_eq_one {b : EuclideanSpace ℝ (Fin n)} (hb : ‖b‖ ≤ 1) :
    ‖discShrink b‖ = 1 ↔ ‖b‖ = 1 := by
  have h : 0 ≤ 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
  have hpos : 0 < 1 + √(1 - ‖b‖ ^ 2) := by positivity
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq_norm_discShrink hb, one_pow,
    div_eq_one_iff_eq hpos.ne']
  constructor
  · intro e
    have h0 : √(1 - ‖b‖ ^ 2) = 0 := by linarith
    rw [Real.sqrt_eq_zero h] at h0
    nlinarith [norm_nonneg b]
  · intro e
    rw [e]
    simp

theorem discGrow_discShrink {b : EuclideanSpace ℝ (Fin n)} (hb : ‖b‖ ≤ 1) :
    discGrow (discShrink b) = b := by
  have hpos : 0 < 1 + √(1 - ‖b‖ ^ 2) := by positivity
  rw [discGrow, one_add_sq_norm_discShrink hb, discShrink, smul_smul]
  refine (congrArg (· • b) ?_).trans (one_smul _ _)
  field_simp

theorem norm_discGrow (z : EuclideanSpace ℝ (Fin n)) :
    ‖discGrow z‖ = 2 * ‖z‖ / (1 + ‖z‖ ^ 2) := by
  have h : 0 < 1 + ‖z‖ ^ 2 := by positivity
  rw [discGrow, norm_smul, Real.norm_of_nonneg (by positivity)]
  ring

theorem norm_discGrow_le (z : EuclideanSpace ℝ (Fin n)) : ‖discGrow z‖ ≤ 1 := by
  have h : 0 < 1 + ‖z‖ ^ 2 := by positivity
  rw [norm_discGrow, div_le_one h]
  nlinarith [sq_nonneg (‖z‖ - 1)]

theorem discShrink_discGrow {z : EuclideanSpace ℝ (Fin n)} (hz : ‖z‖ ≤ 1) :
    discShrink (discGrow z) = z := by
  have h : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have h1 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have e : 1 - (2 * ‖z‖ / (1 + ‖z‖ ^ 2)) ^ 2 = ((1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2)) ^ 2 := by
    field_simp
    ring
  rw [discShrink, norm_discGrow, e, Real.sqrt_sq (div_nonneg h1 h.le), discGrow, smul_smul]
  refine (congrArg (· • z) ?_).trans (one_smul _ _)
  field_simp
  ring

end Disc

section Radial

def tent (r : ℝ) : ℝ := max 0 (2 / max r 1 - 1)

def radialFactor (μ r : ℝ) : ℝ := 1 - (1 - μ) * tent r / 2

def radialRadius (μ ρ : ℝ) : ℝ :=
  max ρ (min (2 * ρ / (1 + μ)) ((ρ + 1 - μ) / (3 / 2 - μ / 2)))

theorem continuous_tent : Continuous tent :=
  continuous_const.max ((continuous_const.div (continuous_id.max continuous_const)
    fun r => (lt_of_lt_of_le one_pos (le_max_right r 1)).ne').sub continuous_const)

theorem tent_of_le_one {r : ℝ} (h : r ≤ 1) : tent r = 1 := by
  rw [tent, max_eq_right h]
  norm_num

theorem tent_of_mem {r : ℝ} (h₁ : 1 ≤ r) (h₂ : r ≤ 2) : tent r = 2 / r - 1 := by
  rw [tent, max_eq_left h₁, max_eq_right]
  rw [sub_nonneg, le_div_iff₀ (by linarith)]
  linarith

theorem tent_of_two_le {r : ℝ} (h : 2 ≤ r) : tent r = 0 := by
  rw [tent, max_eq_left (show 1 ≤ r by linarith), max_eq_left]
  rw [sub_nonpos, div_le_one (by linarith)]
  exact h

theorem tent_le_one (r : ℝ) : tent r ≤ 1 := by
  have h : 1 ≤ max r 1 := le_max_right r 1
  refine max_le zero_le_one ?_
  have : 2 / max r 1 ≤ 2 := div_le_self zero_le_two h
  linarith

theorem half_le_radialFactor {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) (r : ℝ) :
    1 / 2 ≤ radialFactor μ r := by
  have h₁ : (1 - μ) * tent r ≤ 1 * 1 :=
    mul_le_mul (by linarith [hμ.1]) (tent_le_one r) (le_max_left _ _) zero_le_one
  rw [radialFactor]
  linarith

theorem radialFactor_pos {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) (r : ℝ) : 0 < radialFactor μ r :=
  lt_of_lt_of_le (by norm_num) (half_le_radialFactor hμ r)

theorem radialFactor_one (r : ℝ) : radialFactor 1 r = 1 := by
  simp [radialFactor]

theorem radialFactor_of_two_le (μ : ℝ) {r : ℝ} (h : 2 ≤ r) : radialFactor μ r = 1 := by
  simp [radialFactor, tent_of_two_le h]

theorem radialRadius_mul {μ r : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) (hr : 0 ≤ r) :
    radialRadius μ (r * radialFactor μ r) = r := by
  obtain ⟨hμ0, hμ1⟩ := hμ
  have ha : (0 : ℝ) < 1 + μ := by linarith
  have hb : (0 : ℝ) < 3 / 2 - μ / 2 := by linarith
  unfold radialRadius radialFactor
  rcases le_total r 1 with h | h
  · rw [tent_of_le_one h]
    have h₁ : 2 * (r * (1 - (1 - μ) * 1 / 2)) / (1 + μ) = r := by
      field_simp
      ring
    have h₂ : r ≤ (r * (1 - (1 - μ) * 1 / 2) + 1 - μ) / (3 / 2 - μ / 2) := by
      rw [le_div_iff₀ hb]
      nlinarith [mul_nonneg (sub_nonneg.2 hμ1) (sub_nonneg.2 h)]
    rw [h₁, min_eq_left h₂, max_eq_right]
    nlinarith [mul_nonneg (sub_nonneg.2 hμ1) hr]
  rcases le_total r 2 with h' | h'
  · rw [tent_of_mem h h']
    have e : r * (1 - (1 - μ) * (2 / r - 1) / 2) = r * (3 / 2 - μ / 2) - (1 - μ) := by
      have : r ≠ 0 := by linarith
      field_simp
      ring
    rw [e]
    have h₂ : (r * (3 / 2 - μ / 2) - (1 - μ) + 1 - μ) / (3 / 2 - μ / 2) = r := by
      rw [div_eq_iff hb.ne']
      ring
    have h₁ : r ≤ 2 * (r * (3 / 2 - μ / 2) - (1 - μ)) / (1 + μ) := by
      rw [le_div_iff₀ ha]
      nlinarith [mul_nonneg (sub_nonneg.2 hμ1) (sub_nonneg.2 h)]
    rw [h₂, min_eq_right h₁, max_eq_right]
    nlinarith [mul_nonneg (sub_nonneg.2 hμ1) (sub_nonneg.2 h')]
  · rw [tent_of_two_le h', mul_zero, zero_div, sub_zero, mul_one]
    refine max_eq_left (le_trans (min_le_right _ _) ?_)
    rw [div_le_iff₀ hb]
    nlinarith [mul_nonneg (sub_nonneg.2 hμ1) (sub_nonneg.2 h')]

theorem exists_mul_radialFactor {μ ρ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) (hρ : 0 ≤ ρ) :
    ∃ r, 0 ≤ r ∧ r * radialFactor μ r = ρ := by
  obtain ⟨hμ0, hμ1⟩ := hμ
  have ha : (0 : ℝ) < 1 + μ := by linarith
  have hb : (0 : ℝ) < 3 / 2 - μ / 2 := by linarith
  rcases le_total ρ ((1 + μ) / 2) with h | h
  · refine ⟨2 * ρ / (1 + μ), by positivity, ?_⟩
    have h₁ : 2 * ρ / (1 + μ) ≤ 1 := by
      rw [div_le_one ha]
      linarith
    rw [radialFactor, tent_of_le_one h₁]
    field_simp
    ring
  rcases le_total ρ 2 with h' | h'
  · set r := (ρ + 1 - μ) / (3 / 2 - μ / 2) with hr
    have e : r * (3 / 2 - μ / 2) = ρ + 1 - μ := div_mul_cancel₀ _ hb.ne'
    have h₁ : 1 ≤ r := by
      rw [hr, le_div_iff₀ hb]
      linarith
    have h₂ : r ≤ 2 := by
      rw [hr, div_le_iff₀ hb]
      linarith
    refine ⟨r, by linarith, ?_⟩
    have e' : r * radialFactor μ r = r * (3 / 2 - μ / 2) - (1 - μ) := by
      have : r ≠ 0 := by linarith
      rw [radialFactor, tent_of_mem h₁ h₂]
      field_simp
      ring
    rw [e', e]
    ring
  · exact ⟨ρ, hρ, by rw [radialFactor_of_two_le μ h', mul_one]⟩

theorem mul_radialFactor_radialRadius {μ ρ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) (hρ : 0 ≤ ρ) :
    radialRadius μ ρ * radialFactor μ (radialRadius μ ρ) = ρ := by
  obtain ⟨r, hr, e⟩ := exists_mul_radialFactor hμ hρ
  rw [← e, radialRadius_mul hμ hr]

end Radial

section Push

variable {n : ℕ}

def radialMap (μ : ℝ) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  radialFactor μ ‖y‖ • y

def radialInverse (μ : ℝ) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (radialFactor μ (radialRadius μ ‖y‖))⁻¹ • y

theorem norm_radialMap {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) (y : EuclideanSpace ℝ (Fin n)) :
    ‖radialMap μ y‖ = ‖y‖ * radialFactor μ ‖y‖ := by
  rw [radialMap, norm_smul, Real.norm_of_nonneg (radialFactor_pos hμ _).le, mul_comm]

theorem radialInverse_radialMap {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1)
    (y : EuclideanSpace ℝ (Fin n)) : radialInverse μ (radialMap μ y) = y := by
  rw [radialInverse, norm_radialMap hμ, radialRadius_mul hμ (norm_nonneg y), radialMap,
    inv_smul_smul₀ (radialFactor_pos hμ _).ne']

theorem radialMap_radialInverse {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1)
    (y : EuclideanSpace ℝ (Fin n)) : radialMap μ (radialInverse μ y) = y := by
  have e := mul_radialFactor_radialRadius hμ (norm_nonneg y)
  set r := radialRadius μ ‖y‖ with hr
  have hn : ‖radialInverse μ y‖ = r := by
    rw [radialInverse, ← hr, norm_smul, norm_inv,
      Real.norm_of_nonneg (radialFactor_pos hμ _).le, inv_mul_eq_iff_eq_mul₀
      (radialFactor_pos hμ _).ne', mul_comm]
    exact e.symm
  rw [radialMap, hn, radialInverse, ← hr, smul_inv_smul₀ (radialFactor_pos hμ _).ne']

def bowlHeight (ρ : ℝ) : ℝ := √(max 0 (1 / 4 - ρ ^ 2))

theorem continuous_bowlHeight : Continuous bowlHeight :=
  (continuous_const.max (continuous_const.sub (continuous_id.pow 2))).sqrt

theorem bowlHeight_nonneg (ρ : ℝ) : 0 ≤ bowlHeight ρ := Real.sqrt_nonneg _

theorem bowlHeight_le_half (ρ : ℝ) : bowlHeight ρ ≤ 1 / 2 := by
  rw [bowlHeight, Real.sqrt_le_left (by norm_num)]
  exact max_le (by norm_num) (by nlinarith [sq_nonneg ρ])

theorem bowlHeight_le_iff {ρ d : ℝ} (hd : 0 ≤ d) :
    bowlHeight ρ ≤ d ↔ 1 / 4 ≤ d ^ 2 + ρ ^ 2 := by
  rw [bowlHeight, Real.sqrt_le_left hd, max_le_iff]
  constructor
  · intro h
    linarith [h.2]
  · intro h
    exact ⟨sq_nonneg d, by linarith⟩

theorem bowlHeight_eq_zero {ρ : ℝ} (hρ : 0 ≤ ρ) : bowlHeight ρ = 0 ↔ 1 / 2 ≤ ρ := by
  rw [bowlHeight, Real.sqrt_eq_zero (le_max_left _ _), max_eq_left_iff, sub_nonpos]
  constructor
  · intro h
    exact le_of_sq_le_sq (by linarith) hρ
  · intro h
    nlinarith

def lift (h d : ℝ) : ℝ := d + h * max 0 (1 - d)

def lower (h e : ℝ) : ℝ := if 1 ≤ e then e else (e - h) / (1 - h)

theorem lower_lift {h d : ℝ} (hh : h ≤ 1 / 2) : lower h (lift h d) = d := by
  unfold lower lift
  rcases le_or_gt 1 d with hd | hd
  · rw [max_eq_left (by linarith), mul_zero, add_zero, ite_eq_left hd]
  · rw [max_eq_right (by linarith), ite_eq_right, div_eq_iff (by linarith [hh])]
    · ring
    · nlinarith [hh]

theorem lift_lower {h e : ℝ} (he : h ≤ e) : lift h (lower h e) = e := by
  unfold lower lift
  split_ifs with h1
  · rw [max_eq_left (by linarith), mul_zero, add_zero]
  · have hpos : 0 < 1 - h := by linarith
    have hd : (e - h) / (1 - h) ≤ 1 := by
      rw [div_le_one hpos]
      linarith
    rw [max_eq_right (by linarith)]
    field_simp
    ring

theorem lower_nonneg {h e : ℝ} (he : h ≤ e) : 0 ≤ lower h e := by
  unfold lower
  split_ifs with h1
  · linarith
  · exact div_nonneg (by linarith) (by linarith)

theorem le_lift {h d : ℝ} (hh : h ≤ 1 / 2) (hd : 0 ≤ d) : h ≤ lift h d := by
  unfold lift
  rcases le_total 1 d with h1 | h1
  · rw [max_eq_left (by linarith), mul_zero, add_zero]
    linarith
  · rw [max_eq_right (by linarith)]
    nlinarith [mul_nonneg hd (show 0 ≤ 1 - h by linarith)]

variable {k : ℕ}

def halfPack (d : ℝ) (hd : 0 ≤ d) (y : EuclideanSpace ℝ (Fin (k + 1))) :
    ManifoldHalfSpace (k + 2) :=
  ⟨Fin.cons d (ofLp y), fun i hi => by
    obtain rfl : i = 0 := Fin.ext hi
    simpa using hd⟩

def halfTail (v : ManifoldHalfSpace (k + 2)) : EuclideanSpace ℝ (Fin (k + 1)) :=
  toLp 2 (Fin.tail v.1)

theorem halfPack_eta (v : ManifoldHalfSpace (k + 2)) :
    halfPack (v.1 0) (v.2 0 rfl) (halfTail v) = v :=
  Subtype.ext (Fin.cons_self_tail v.1)

theorem continuous_halfTail : Continuous (halfTail (k := k)) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val)

theorem sq_radius_halfPack (d : ℝ) (hd : 0 ≤ d) (y : EuclideanSpace ℝ (Fin (k + 1))) :
    radius (halfPack d hd y) ^ 2 = d ^ 2 + ‖y‖ ^ 2 := by
  rw [radius_sq]
  rfl

def depthFactor (d : ℝ) : ℝ := min d 1

theorem depthFactor_mem {d : ℝ} (hd : 0 ≤ d) : depthFactor d ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min hd zero_le_one, min_le_right _ _⟩

def pushTail (v : ManifoldHalfSpace (k + 2)) : EuclideanSpace ℝ (Fin (k + 1)) :=
  radialMap (depthFactor (v.1 0)) (halfTail v)

def pushDepth (v : ManifoldHalfSpace (k + 2)) : ℝ := lift (bowlHeight ‖pushTail v‖) (v.1 0)

theorem bowlHeight_le_pushDepth (v : ManifoldHalfSpace (k + 2)) :
    bowlHeight ‖pushTail v‖ ≤ pushDepth v :=
  le_lift (bowlHeight_le_half _) (v.2 0 rfl)

def halfPush (v : ManifoldHalfSpace (k + 2)) : ManifoldHalfSpace (k + 2) :=
  halfPack (pushDepth v) ((bowlHeight_nonneg _).trans (bowlHeight_le_pushDepth v)) (pushTail v)

theorem continuous_pushTail : Continuous (pushTail (k := k)) := by
  have h0 : Continuous fun v : ManifoldHalfSpace (k + 2) => v.1 0 :=
    (continuous_apply 0).comp continuous_subtype_val
  refine (?_ : Continuous fun v : ManifoldHalfSpace (k + 2) =>
    radialFactor (depthFactor (v.1 0)) ‖halfTail v‖).smul continuous_halfTail
  exact continuous_const.sub (((continuous_const.sub (h0.min continuous_const)).mul
    (continuous_tent.comp continuous_halfTail.norm)).div_const 2)

theorem continuous_halfPush : Continuous (halfPush (k := k)) := by
  have h0 : Continuous fun v : ManifoldHalfSpace (k + 2) => v.1 0 :=
    (continuous_apply 0).comp continuous_subtype_val
  have hd : Continuous (pushDepth (k := k)) :=
    h0.add ((continuous_bowlHeight.comp continuous_pushTail.norm).mul
      (continuous_const.max (continuous_const.sub h0)))
  exact (Continuous.finCons hd ((PiLp.continuous_ofLp 2 _).comp continuous_pushTail)).subtype_mk _

theorem injective_halfPush : Injective (halfPush (k := k)) := fun v v' e => by
  have e1 : pushDepth v = pushDepth v' := congrArg (fun p : ManifoldHalfSpace (k + 2) => p.1 0) e
  have e2 : pushTail v = pushTail v' := congrArg halfTail e
  have e0 : v.1 0 = v'.1 0 := by
    have e1' : lift (bowlHeight ‖pushTail v‖) (v.1 0) =
        lift (bowlHeight ‖pushTail v‖) (v'.1 0) := by
      refine e1.trans ?_
      rw [pushDepth, e2]
    rw [← lower_lift (d := v.1 0) (bowlHeight_le_half ‖pushTail v‖),
      ← lower_lift (d := v'.1 0) (bowlHeight_le_half ‖pushTail v‖), e1']
  have et : halfTail v = halfTail v' := by
    rw [← radialInverse_radialMap (depthFactor_mem (v.2 0 rfl)) (halfTail v),
      ← radialInverse_radialMap (depthFactor_mem (v'.2 0 rfl)) (halfTail v'), ← e0]
    refine congrArg _ (e2.trans ?_)
    rw [pushTail, e0]
  have h1 := halfPack_eta v
  have h2 := halfPack_eta v'
  rw [← h1, ← h2]
  refine Subtype.ext ?_
  change Fin.cons (α := fun _ => ℝ) (v.1 0) (ofLp (halfTail v)) =
    Fin.cons (α := fun _ => ℝ) (v'.1 0) (ofLp (halfTail v'))
  rw [e0, et]

theorem half_le_radius_halfPush (v : ManifoldHalfSpace (k + 2)) :
    1 / 2 ≤ radius (halfPush v) := by
  refine le_of_sq_le_sq ?_ (radius_nonneg _)
  rw [halfPush, sq_radius_halfPack]
  have h := (bowlHeight_le_iff ((bowlHeight_nonneg _).trans (bowlHeight_le_pushDepth v))).1
    (bowlHeight_le_pushDepth v)
  linarith

theorem exists_halfPush_eq (v : ManifoldHalfSpace (k + 2)) (hv : 1 / 2 ≤ radius v) :
    ∃ u, halfPush u = v := by
  have hd0 : 0 ≤ v.1 0 := v.2 0 rfl
  have hh : bowlHeight ‖halfTail v‖ ≤ v.1 0 := by
    rw [bowlHeight_le_iff hd0]
    have e := sq_radius_halfPack (v.1 0) hd0 (halfTail v)
    rw [halfPack_eta] at e
    rw [← e]
    nlinarith
  set d := lower (bowlHeight ‖halfTail v‖) (v.1 0) with hd
  have hdn : 0 ≤ d := lower_nonneg hh
  set y := radialInverse (depthFactor d) (halfTail v) with hy
  refine ⟨halfPack d hdn y, ?_⟩
  have et : pushTail (halfPack d hdn y) = halfTail v :=
    radialMap_radialInverse (depthFactor_mem hdn) _
  have ed : pushDepth (halfPack d hdn y) = v.1 0 := by
    rw [pushDepth, et]
    exact lift_lower hh
  conv_rhs => rw [← halfPack_eta v]
  refine Subtype.ext ?_
  change Fin.cons (α := fun _ => ℝ) (pushDepth (halfPack d hdn y))
      (ofLp (pushTail (halfPack d hdn y))) =
    Fin.cons (α := fun _ => ℝ) (v.1 0) (ofLp (halfTail v))
  rw [et, ed]

theorem halfPush_eq_self (v : ManifoldHalfSpace (k + 2))
    (h : 1 ≤ v.1 0 ∨ 2 ≤ ‖halfTail v‖) : halfPush v = v := by
  have et : pushTail v = halfTail v := by
    rw [pushTail, radialMap]
    rcases h with h | h
    · rw [depthFactor, min_eq_right h, radialFactor_one, one_smul]
    · rw [radialFactor_of_two_le _ h, one_smul]
  have ed : pushDepth v = v.1 0 := by
    rw [pushDepth, et, lift]
    rcases h with h | h
    · rw [max_eq_left (by linarith), mul_zero, add_zero]
    · rw [(bowlHeight_eq_zero (norm_nonneg _)).2 (by linarith), zero_mul, add_zero]
  conv_rhs => rw [← halfPack_eta v]
  refine Subtype.ext ?_
  change Fin.cons (α := fun _ => ℝ) (pushDepth v) (ofLp (pushTail v)) =
    Fin.cons (v.1 0) (ofLp (halfTail v))
  rw [et, ed]

theorem halfPush_apply_zero_eq_zero (v : ManifoldHalfSpace (k + 2)) :
    (halfPush v).1 0 = 0 ↔ v.1 0 = 0 ∧ 1 ≤ ‖halfTail v‖ := by
  change pushDepth v = 0 ↔ _
  have hd0 : 0 ≤ v.1 0 := v.2 0 rfl
  have key : v.1 0 = 0 → pushDepth v = bowlHeight (‖halfTail v‖ *
      radialFactor 0 ‖halfTail v‖) := by
    intro h
    rw [pushDepth, pushTail, h, depthFactor, min_eq_left zero_le_one,
      norm_radialMap (by simp), lift]
    norm_num
  have crit : bowlHeight (‖halfTail v‖ * radialFactor 0 ‖halfTail v‖) = 0 ↔
      1 ≤ ‖halfTail v‖ := by
    have hpos : radialFactor 0 1 = 1 / 2 := by
      rw [radialFactor, tent_of_le_one le_rfl]
      norm_num
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    rw [bowlHeight_eq_zero (mul_nonneg (norm_nonneg _) (radialFactor_pos h0 _).le)]
    have e1 : radialRadius 0 (1 / 2) = 1 := by
      have := radialRadius_mul h0 zero_le_one
      rwa [hpos, one_mul] at this
    have er : radialRadius 0 (‖halfTail v‖ * radialFactor 0 ‖halfTail v‖) = ‖halfTail v‖ :=
      radialRadius_mul h0 (norm_nonneg _)
    have mono : Monotone (radialRadius 0) := by
      intro a b hab
      refine max_le_max hab (min_le_min ?_ ?_)
      · exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
      · exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
    constructor
    · intro h
      have := mono h
      rwa [e1, er] at this
    · intro h
      by_contra hc
      rw [not_le] at hc
      have := mono hc.le
      rw [e1, er] at this
      have h1 : ‖halfTail v‖ = 1 := le_antisymm this h
      rw [h1, hpos, one_mul] at hc
      exact lt_irrefl _ hc
  constructor
  · intro h
    have hb := bowlHeight_le_pushDepth v
    have hv : v.1 0 = 0 := by
      rw [← lower_lift (d := v.1 0) (bowlHeight_le_half ‖pushTail v‖)]
      have e : lift (bowlHeight ‖pushTail v‖) (v.1 0) = 0 := h
      have hz : bowlHeight ‖pushTail v‖ = 0 :=
        le_antisymm (hb.trans h.le) (bowlHeight_nonneg _)
      rw [e, hz, lower, ite_eq_right (by norm_num)]
      norm_num
    exact ⟨hv, crit.1 ((key hv) ▸ h)⟩
  · rintro ⟨hv, h⟩
    rw [key hv]
    exact crit.2 h

theorem handlePoint_discShrink (b : EuclideanSpace ℝ (Fin (k + 1))) (hb : ‖b‖ ≤ 1)
    (h₁ : (0 : ℝ) ≤ 1 / 2) (h₂ : ‖discShrink b‖ ≤ 1) :
    handlePoint (1 / 2) h₁ (discShrink b) h₂ = halfPush (halfPack 0 le_rfl b) := by
  set s := √(1 - ‖b‖ ^ 2) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hpos : 0 < 1 + s := by linarith
  have et : pushTail (halfPack 0 le_rfl b) = (1 / 2 : ℝ) • b := by
    change radialFactor (depthFactor 0) ‖b‖ • b = _
    rw [depthFactor, min_eq_left zero_le_one, radialFactor, tent_of_le_one hb]
    norm_num
  have ed : pushDepth (halfPack 0 le_rfl b) = s / 2 := by
    rw [pushDepth, et]
    change (0 : ℝ) + bowlHeight ‖(1 / 2 : ℝ) • b‖ * max 0 (1 - 0) = s / 2
    have h4 : 0 ≤ 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
    have h5 : 1 / 4 - (1 / 2 * ‖b‖) ^ 2 = (s / 2) ^ 2 := by
      rw [hs, div_pow, Real.sq_sqrt h4]
      ring
    rw [bowlHeight, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), h5,
      max_eq_right (sq_nonneg _), Real.sqrt_sq (by positivity), sub_zero,
      max_eq_right zero_le_one, mul_one, zero_add]
  have e1 := one_add_sq_norm_discShrink hb
  have e2 := sq_norm_discShrink hb
  rw [← hs] at e1 e2
  refine Subtype.ext ?_
  change Fin.cons (α := fun _ => ℝ) (1 / 2 * ((1 - ‖discShrink b‖ ^ 2) / (1 + ‖discShrink b‖ ^ 2)))
      (fun i => 1 / 2 * (2 * discShrink b i / (1 + ‖discShrink b‖ ^ 2))) =
    Fin.cons (α := fun _ => ℝ) (pushDepth (halfPack 0 le_rfl b))
      (ofLp (pushTail (halfPack 0 le_rfl b)))
  rw [ed, et, e1, e2]
  refine congrArg₂ Fin.cons ?_ (funext fun i => ?_)
  · field_simp
    ring
  · have hi : discShrink b i = (1 + s)⁻¹ * b i := rfl
    change 1 / 2 * (2 * discShrink b i / (2 / (1 + s))) = 1 / 2 * b i
    rw [hi]
    field_simp

theorem mem_boundary_halfSpace {m : ℕ} (v : ManifoldHalfSpace (m + 1)) :
    v ∈ (manifoldModel (m + 1)).boundary (ManifoldHalfSpace (m + 1)) ↔ v.1 0 = 0 := by
  have hr : range (manifoldModel (m + 1)) = (fun u : Fin (m + 1) → ℝ => u 0) ⁻¹' Ici 0 := by
    ext u
    constructor
    · rintro ⟨x, rfl⟩
      exact x.2 0 rfl
    · intro hu
      exact ⟨⟨u, fun i hi => by
        obtain rfl : i = 0 := Fin.ext hi
        exact hu⟩, rfl⟩
  change v.1 ∈ frontier (range (manifoldModel (m + 1))) ↔ _
  rw [hr, ← (isOpenMap_eval (0 : Fin (m + 1))).preimage_frontier_eq_frontier_preimage
    (continuous_apply 0), frontier_Ici]
  rfl

end Push

end Novikov.WallSurgery.Odd
