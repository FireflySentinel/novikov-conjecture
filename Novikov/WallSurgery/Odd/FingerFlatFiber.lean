module

public import Novikov.WallSurgery.Odd.FingerBijective
public import Novikov.WallSurgery.Odd.FingerFrame
public import Novikov.WallSurgery.Odd.FingerFlatParts

@[expose] public section

noncomputable section

open Set Function Metric Topology Module Filter
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover deckAction)
open scoped RealInnerProductSpace Classical

namespace Novikov.WallSurgery.Odd

universe u v

section Coordinates

variable {k : ℕ}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "S" => HandleSphere (k + 1)

theorem initCoords_lastCoord_ne (u : S) (hx : initCoords k u.1 = 0) (hy : lastCoord k u.1 = 0) :
    False := by
  have hu : ‖(u : F₁)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
  have h := coordinateInclusion_initCoords_add (k := k) u.1
  rw [hx, hy, map_zero, zero_smul, add_zero] at h
  rw [← h, norm_zero] at hu
  exact zero_ne_one hu

def flatShift (σ : ℝ) (x1 : F₂) (c : ℝ) (u : S) : F₂ :=
  σ • ballSquash (c • initCoords k u.1) + (1 - fingerTime (3 + c * lastCoord k u.1) / 3) • x1

def flatTime (c : ℝ) (u : S) : ℝ := fingerTime (3 + c * lastCoord k u.1) - 3

theorem continuous_fingerTime_last :
    Continuous fun p : ℝ × S => fingerTime (3 + p.1 * lastCoord k p.2.1) :=
  contDiff_fingerTime.continuous.comp (continuous_const.add (continuous_fst.mul
    ((lastCoord k).continuous.comp (continuous_subtype_val.comp continuous_snd))))

theorem continuous_ballSquash_init :
    Continuous fun p : ℝ × S => ballSquash (p.1 • initCoords k p.2.1) :=
  contDiff_ballSquash.continuous.comp (continuous_fst.smul
    ((initCoords k).continuous.comp (continuous_subtype_val.comp continuous_snd)))

theorem continuous_flatShift (σ : ℝ) (x1 : F₂) :
    Continuous fun p : ℝ × S => flatShift σ x1 p.1 p.2 :=
  (continuous_ballSquash_init.const_smul σ).add
    ((continuous_const.sub (continuous_fingerTime_last.div_const 3)).smul continuous_const)

theorem continuous_flatTime : Continuous fun p : ℝ × S => flatTime p.1 p.2 :=
  continuous_fingerTime_last.sub continuous_const

theorem flatShift_zero (σ : ℝ) (x1 : F₂) (u : S) : flatShift σ x1 0 u = 0 := by
  unfold flatShift
  rw [zero_smul, zero_mul, add_zero, fingerTime_three, div_self three_ne_zero, sub_self,
    zero_smul, add_zero, ballSquash, smul_zero, smul_zero]

theorem flatTime_zero (u : S) : flatTime 0 u = 0 := by
  unfold flatTime
  rw [zero_mul, add_zero, fingerTime_three, sub_self]

theorem lastCoord_eq_zero_of_flatTime {c : ℝ} (c0 : 0 < c) (u : S) (h : flatTime c u = 0) :
    lastCoord k u.1 = 0 := by
  have h1 : fingerTime (3 + c * lastCoord k u.1) = fingerTime 3 := by
    rw [fingerTime_three]
    exact sub_eq_zero.1 h
  have h2 := strictMono_fingerTime.injective h1
  have h3 : c * lastCoord k u.1 = 0 := by linarith
  exact (mul_eq_zero.1 h3).resolve_left c0.ne'

theorem exists_squash_coefficient {σ c : ℝ} (hσ : 0 < σ) (c0 : 0 < c) (u : S) :
    ∃ b : ℝ, 0 < b ∧ σ • ballSquash (c • initCoords k u.1) = b • initCoords k u.1 := by
  refine ⟨σ * (√(1 + ‖c • initCoords k u.1‖ ^ 2))⁻¹ * c,
    mul_pos (mul_pos hσ (inv_pos.2 (Real.sqrt_pos.2 (by positivity)))) c0, ?_⟩
  rw [ballSquash, smul_smul, smul_smul]

theorem flatSquash_ne {σ c : ℝ} (hσ : 0 < σ) (c0 : 0 < c) (u : S)
    (h1 : σ • ballSquash (c • initCoords k u.1) = 0) (h2 : flatTime c u = 0) : False := by
  obtain ⟨b, hb, e⟩ := exists_squash_coefficient (k := k) hσ c0 u
  rw [e] at h1
  exact initCoords_lastCoord_ne u ((smul_eq_zero.1 h1).resolve_left hb.ne')
    (lastCoord_eq_zero_of_flatTime c0 u h2)

theorem flatTime_sign {c : ℝ} (c0 : 0 < c) (u : S) :
    (0 < lastCoord k u.1 → 0 < flatTime c u) ∧ (lastCoord k u.1 < 0 → flatTime c u < 0) := by
  constructor
  · intro h
    have := strictMono_fingerTime (show (3 : ℝ) < 3 + c * lastCoord k u.1 by
      linarith [mul_pos c0 h])
    rw [fingerTime_three] at this
    exact sub_pos.2 this
  · intro h
    have := strictMono_fingerTime (show 3 + c * lastCoord k u.1 < (3 : ℝ) by
      linarith [mul_neg_of_pos_of_neg c0 h])
    rw [fingerTime_three] at this
    exact sub_neg.2 this

theorem scaledSection_mem (u : S) {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 4) (w : F₂) :
    (c • initCoords k u.1, 3 + c * lastCoord k u.1, w) ∈ flatRegion k := by
  have hu : ‖(u : F₁)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
  have h1 : ‖c • initCoords k u.1‖ ≤ 1 / 4 := by
    rw [norm_smul, Real.norm_of_nonneg hc.le]
    exact (mul_le_mul hc' ((norm_initCoords_le u.1).trans hu.le) (norm_nonneg _)
      (by norm_num)).trans (by norm_num)
  have h2 := abs_le.1 ((lastCoord_le_norm u.1).trans hu.le)
  have h4 : fingerHeight (c • initCoords k u.1) = 4 :=
    fingerHeight_eq_four (by nlinarith [norm_nonneg (c • initCoords k u.1)])
  refine ⟨?_, fun ⟨hx, ht⟩ => ?_⟩
  · change 3 + c * lastCoord k u.1 < fingerHeight (c • initCoords k u.1)
    rw [h4]
    nlinarith [h2.2]
  · have hx' : initCoords k u.1 = 0 := (smul_eq_zero.1 hx).resolve_left hc.ne'
    have ht' : c * lastCoord k u.1 = 0 := by
      change 3 + c * lastCoord k u.1 = 3 at ht
      linarith
    exact initCoords_lastCoord_ne u hx' ((mul_eq_zero.1 ht').resolve_left hc.ne')

theorem flatSection_homotopic_far {c : ℝ} (c0 : 0 < c) (c4 : c ≤ 1 / 4) (w : F₂)
    (far : C(S, flatRegion k))
    (hfar : ∀ u, (far u).1 = (c • initCoords k u.1, 3 + c * lastCoord k u.1, (20 : ℝ) • w)) :
    (flatSection (k := k)).Homotopic far := by
  let cs (s : unitInterval) : ℝ := (1 - (s : ℝ)) * (1 / 4) + s * c
  have cs0 (s : unitInterval) : 0 < cs s := by
    rcases eq_or_lt_of_le s.2.1 with h | h
    · change 0 < (1 - (s : ℝ)) * (1 / 4) + s * c
      rw [← h]
      norm_num
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 s.2.2) (by norm_num))
        (mul_pos h c0)
  have cs4 (s : unitInterval) : cs s ≤ 1 / 4 := by
    change (1 - (s : ℝ)) * (1 / 4) + s * c ≤ 1 / 4
    nlinarith [s.2.1, s.2.2]
  have ccs : Continuous fun p : unitInterval × S => cs p.1 :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      continuous_const).add ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
  have cx : Continuous fun p : unitInterval × S => initCoords k p.2.1 :=
    (initCoords k).continuous.comp (continuous_subtype_val.comp continuous_snd)
  have cy : Continuous fun p : unitInterval × S => lastCoord k p.2.1 :=
    (lastCoord k).continuous.comp (continuous_subtype_val.comp continuous_snd)
  have cz : Continuous fun p : unitInterval × S => ((p.1 : ℝ) * 20) • w :=
    ((continuous_subtype_val.comp continuous_fst).mul continuous_const).smul continuous_const
  refine ⟨{ toFun := fun p => ⟨(cs p.1 • initCoords k p.2.1,
              3 + cs p.1 * lastCoord k p.2.1, ((p.1 : ℝ) * 20) • w),
              scaledSection_mem p.2 (cs0 p.1) (cs4 p.1) _⟩
            continuous_toFun := Continuous.subtype_mk ((ccs.smul cx).prodMk
              ((continuous_const.add (ccs.mul cy)).prodMk cz)) _
            map_zero_left := fun u => ?_
            map_one_left := fun u => ?_ }⟩
  · have h : cs 0 = 4⁻¹ := by
      change (1 - ((0 : unitInterval) : ℝ)) * (1 / 4) + ((0 : unitInterval) : ℝ) * c = 4⁻¹
      rw [Set.Icc.coe_zero]
      ring
    refine Subtype.ext ?_
    change (cs 0 • initCoords k u.1, 3 + cs 0 * lastCoord k u.1,
      (((0 : unitInterval) : ℝ) * 20) • w) =
      ((4 : ℝ)⁻¹ • initCoords k u.1, 3 + (4 : ℝ)⁻¹ * lastCoord k u.1, (0 : F₂))
    rw [h, Set.Icc.coe_zero, zero_mul, zero_smul]
  · have h : cs 1 = c := by
      change (1 - ((1 : unitInterval) : ℝ)) * (1 / 4) + ((1 : unitInterval) : ℝ) * c = c
      rw [Set.Icc.coe_one]
      ring
    refine Subtype.ext ?_
    change (cs 1 • initCoords k u.1, 3 + cs 1 * lastCoord k u.1,
      (((1 : unitInterval) : ℝ) * 20) • w) = (far u).1
    rw [h, Set.Icc.coe_one, one_mul, hfar]

theorem norm_farPoint_le {σ : ℝ} (hσ : 0 < σ) {z1 : F₂} (hz : ‖z1‖ + σ < 1 / 4) (v : F₂)
    (t : ℝ) : ‖σ • ballSquash v + (fingerTime t / 3) • z1‖ ≤ 1 := by
  have h1 : ‖σ • ballSquash v‖ ≤ σ := by
    rw [norm_smul, Real.norm_of_nonneg hσ.le]
    exact mul_le_of_le_one_right hσ.le (norm_ballSquash_lt_one _).le
  have h2 : ‖(fingerTime t / 3) • z1‖ ≤ 5 / 3 * ‖z1‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right (abs_le.2 ?_) (norm_nonneg _)
    have := fingerTime_mem t
    constructor <;> linarith [this.1, this.2]
  exact (norm_add_le _ _).trans (by linarith [norm_nonneg z1])

theorem apply_ne_zero_of_coordinates (ℓ : (F₂ × ℝ) ≃L[ℝ] F₁) (p : F₂ × ℝ)
    (h : p.1 = 0 → p.2 = 0 → False) : ℓ p ≠ 0 := fun h0 => by
  rw [map_eq_zero_iff ℓ ℓ.injective] at h0
  exact h (congrArg Prod.fst h0) (congrArg Prod.snd h0)

end Coordinates

section Setting

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover π Y} {ξ : ProjectionBundle Y} {k : ℕ}
  {z : OAI.Topology.SingularHomology.Chains ℤ U.space (2 * k + 1)} {ι : Type*}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "S" => HandleSphere (k + 1)

variable {P : DegreeOneNormalMap.{u} (1 : π →* ℤˣ) U A ξ k z} {f H : ι → FramedTube U P.map k}
  {i j : ι} {a : π} {ℓ : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1))}
  {m : EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin k)} {r σ κ : ℝ}
  {x1 z1 : EuclideanSpace ℝ (Fin k)} {e' : EuclideanSpace ℝ (Fin k)}

def fiberClass (H : ι → FramedTube U P.map k) (i : ι) (a : π)
    (hH : P.IsTubeSystem H) (q : C(S, S × F₁)) (hq : ∀ u, (q u).2 ≠ 0) :
    Homology ℤ (Cover U (offMap P.map (coreUnion H))) k :=
  sphereImage (coverAvoid (coreUnion H)
    ⟨fun u => a⁻¹ • H i (q u), (continuous_const_smul a⁻¹).comp
      ((H i).continuous.comp q.continuous)⟩
    fun u => hH.notMem_coreUnion i (q u).1 (hq u))

theorem fiberClass_homotopy (hH : P.IsTubeSystem H) (q0 q1 : C(S, S × F₁))
    (h0 : ∀ u, (q0 u).2 ≠ 0) (h1 : ∀ u, (q1 u).2 ≠ 0) (p : C(unitInterval × S, S × F₁))
    (e0 : ∀ u, p (0, u) = q0 u) (e1 : ∀ u, p (1, u) = q1 u) (hp : ∀ z, (p z).2 ≠ 0) :
    fiberClass H i a hH q0 h0 = fiberClass H i a hH q1 h1 :=
  sphereImage_coverAvoid_homotopy (coreUnion H) _ _ _ _ (fun z => a⁻¹ • H i (p z))
    ((continuous_const_smul a⁻¹).comp ((H i).continuous.comp p.continuous))
    (fun u => congrArg (fun y => a⁻¹ • H i y) (e0 u))
    (fun u => congrArg (fun y => a⁻¹ • H i y) (e1 u)) fun z =>
    hH.notMem_coreUnion i (p z).1 (hp z)

end Setting

end Novikov.WallSurgery.Odd
