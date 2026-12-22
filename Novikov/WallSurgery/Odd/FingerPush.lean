module

public import Novikov.WallSurgery.Odd.FingerShrink
public import Novikov.WallSurgery.Odd.FingerCross

@[expose] public section

noncomputable section

open Set Function Metric Topology Module Filter
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover)
open scoped RealInnerProductSpace ContDiff

namespace Novikov.WallSurgery.Odd

universe u v

section Numbers

variable {k : ℕ}

local notation "F₂" => EuclideanSpace ℝ (Fin k)

theorem squash_one_pos : 0 < squash 1 := div_pos one_pos (Real.sqrt_pos.2 (by norm_num))

theorem squash_le_of_sq {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c) (h : t ^ 2 ≤ c ^ 2 * (1 + t ^ 2)) :
    squash t ≤ c := by
  have h1 : (0 : ℝ) < 1 + t ^ 2 := by positivity
  change t / √(1 + t ^ 2) ≤ c
  rw [div_le_iff₀ (Real.sqrt_pos.2 h1)]
  refine (sq_le_sq₀ ht (mul_nonneg hc (Real.sqrt_nonneg _))).1 ?_
  rw [mul_pow, Real.sq_sqrt h1.le]
  exact h

theorem squash_eleven_le : squash 11 ≤ 999 / 1000 :=
  squash_le_of_sq (by norm_num) (by norm_num) (by norm_num)

theorem squash_two_le : squash 2 ≤ 999 / 1000 :=
  (strictMono_squash.monotone (by norm_num : (2 : ℝ) ≤ 11)).trans squash_eleven_le

theorem squash_one_add_le : squash 1 + 1 / 1000 ≤ squash 2 := by
  have h1 : squash 1 ≤ 71 / 100 :=
    squash_le_of_sq (by norm_num) (by norm_num) (by norm_num)
  have h2 : (89 / 100 : ℝ) ≤ squash 2 := by
    have h : (0 : ℝ) < √(1 + 2 ^ 2) := Real.sqrt_pos.2 (by norm_num)
    change (89 / 100 : ℝ) ≤ 2 / √(1 + 2 ^ 2)
    rw [le_div_iff₀ h]
    have h3 : √(1 + 2 ^ 2) ≤ (224 / 100 : ℝ) := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    linarith
  linarith

theorem squash_one_half : squash 1 / 2 < squash (1 / 2) := by
  have h1 : squash 1 / 2 = (1 / 2) / √(1 + 1 ^ 2) := by
    change 1 / √(1 + 1 ^ 2) / 2 = _
    ring
  rw [h1]
  exact div_lt_div_of_pos_left (by norm_num) (Real.sqrt_pos.2 (by norm_num))
    (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))

theorem norm_ballStretch_lt {y : F₂} {t : ℝ} (hy : ‖y‖ < 1) (h : ‖y‖ < squash t) :
    ‖ballStretch y‖ < t := by
  have h1 : squash ‖ballStretch y‖ = ‖y‖ := by
    rw [← norm_ballSquash, ballSquash_ballStretch hy]
  exact strictMono_squash.lt_iff_lt.1 (h1.symm ▸ h)

theorem le_norm_ballStretch {y : F₂} {t : ℝ} (hy : ‖y‖ < 1) (h : squash t ≤ ‖y‖) :
    t ≤ ‖ballStretch y‖ := by
  have h1 : squash ‖ballStretch y‖ = ‖y‖ := by
    rw [← norm_ballSquash, ballSquash_ballStretch hy]
  exact strictMono_squash.le_iff_le.1 (h1.symm ▸ h)

def bumpTen (y : F₂) : ℝ := Real.smoothTransition (11 - ‖y‖)

theorem continuous_bumpTen : Continuous (bumpTen (k := k)) :=
  Real.smoothTransition.continuous.comp (continuous_const.sub continuous_norm)

theorem bumpTen_one {y : F₂} (h : ‖y‖ ≤ 10) : bumpTen y = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem bumpTen_zero {y : F₂} (h : 11 ≤ ‖y‖) : bumpTen y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem bumpTen_nonneg (y : F₂) : 0 ≤ bumpTen y := Real.smoothTransition.nonneg _

theorem capSphere_false_ne_capSphere_true {x y : F₂} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    capSphere' (d := k) false x ≠ capSphere' true y := by
  intro h
  have key : ∀ z : F₂, ‖z‖ < 1 → (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2) < 0 := by
    intro z hz
    refine div_neg_of_neg_of_pos ?_ (by positivity)
    nlinarith [norm_nonneg z]
  have h1 := congrArg (fun s : HandleSphere (k + 1) =>
    lastCoord k (s : EuclideanSpace ℝ (Fin (k + 1)))) h
  change lastCoord k (capSign k false (stereo k 1 x)) =
    lastCoord k (capSign k true (stereo k 1 y)) at h1
  rw [lastCoord_capSign_true] at h1
  change lastCoord k (stereo k 1 x) = -lastCoord k (stereo k 1 y) at h1
  rw [lastCoord_stereo, lastCoord_stereo] at h1
  simp only [one_pow, one_mul] at h1
  have h2 := key x hx
  have h3 := key y hy
  linarith

end Numbers

section Setting

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover π Y} {ξ : ProjectionBundle Y} {k : ℕ}
  {z : OAI.Topology.SingularHomology.Chains ℤ U.space (2 * k + 1)} {ι : Type*}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "S" => HandleSphere (k + 1)

local notation "V" => FingerSpace k

variable {P : DegreeOneNormalMap.{u} (1 : π →* ℤˣ) U A ξ k z} {f H : ι → FramedTube U P.map k}
  {i j : ι} {a : π} {ℓ : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1))}
  {m : EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin k)} {r σ κ : ℝ}
  {x1 z1 : EuclideanSpace ℝ (Fin k)} {ε : ℤˣ} {e' : EuclideanSpace ℝ (Fin k)}

def fingerLam (κ : ℝ) : ℝ := κ * squash 1

def fiberPoint (k : ℕ) (κ : ℝ) : EuclideanSpace ℝ (Fin (k + 1)) := capRadial κ 1 (basePoint k).1

theorem fiberPoint_eq (κ : ℝ) : fiberPoint k κ = fingerLam κ • (basePoint k).1 := by
  have h : ‖((basePoint k).1 : F₁)‖ = 1 := mem_sphere_zero_iff_norm.1 (basePoint k).2
  unfold fiberPoint
  rw [capRadial_one_eq, ballSquash, smul_smul, h]
  congr 1
  unfold fingerLam
  change κ * (√(1 + 1 ^ 2))⁻¹ = κ * (1 / √(1 + 1 ^ 2))
  rw [one_div]

def fingerX (σ lam : ℝ) (x1 : EuclideanSpace ℝ (Fin k)) (s : HandleSphere (k + 1)) :
    EuclideanSpace ℝ (Fin k) :=
  ballStretch (σ⁻¹ • ((capCoord (d := k) (m := k) true (s, 0)).1 - (1 + lam / 3) • x1))

def fingerZ (σ : ℝ) (z1 : EuclideanSpace ℝ (Fin k)) (s : HandleSphere (k + 1)) :
    EuclideanSpace ℝ (Fin k) :=
  ballStretch (σ⁻¹ • ((capCoord (d := k) (m := k) false (s, 0)).1 - z1))

def sheetX (f : ι → FramedTube U P.map k) (i : ι) (a : π)
    (ℓ : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1))) (σ : ℝ)
    (x1 z1 : EuclideanSpace ℝ (Fin k)) (v : FingerSpace k) : Cover U P.map :=
  a⁻¹ • f i (chartTube ℓ (chartShift σ x1 z1 v))

def sheetZ (f : ι → FramedTube U P.map k) (i : ι)
    (ℓ : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1))) (σ : ℝ)
    (x1 z1 : EuclideanSpace ℝ (Fin k)) (v : FingerSpace k) : Cover U P.map :=
  f i (chartTube ℓ (chartShift σ x1 z1 v))

theorem continuous_sheetZ :
    Continuous (sheetZ f i ℓ σ x1 z1) :=
  (f i).continuous.comp ((contMDiff_chartTube ℓ).continuous.comp
    (contDiff_chartShift σ x1 z1).continuous)

theorem continuous_sheetX : Continuous (sheetX f i a ℓ σ x1 z1) :=
  (continuous_const_smul a⁻¹).comp continuous_sheetZ

theorem sheetX_base (v : V) : (sheetX f i a ℓ σ x1 z1 v).1.1 = chartBase (f i) ℓ σ x1 z1 v := rfl

theorem sheetZ_base (v : V) : (sheetZ f i ℓ σ x1 z1 v).1.1 = chartBase (f i) ℓ σ x1 z1 v := rfl

theorem isOpenEmbedding_chartShift (hσ : 0 < σ) (x1 z1 : F₂) :
    IsOpenEmbedding (chartShift σ x1 z1) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (contDiff_chartShift σ x1 z1).continuous
    (LeftInverse.injective (chartShiftInv_chartShift hσ x1 z1)) fun O hO => ?_
  have h : chartShift σ x1 z1 '' O = chartOmega σ x1 z1 ∩ chartShiftInv σ x1 z1 ⁻¹' O := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨chartShift_mem_chartOmega hσ v, by rwa [mem_preimage, chartShiftInv_chartShift hσ]⟩
    · rintro ⟨hw, hv⟩
      exact ⟨_, hv, chartShift_chartShiftInv hσ hw⟩
  rw [h]
  have hc : ContinuousOn (chartShiftInv σ x1 z1) (chartOmega σ x1 z1) := fun w hw =>
    (contDiffAt_chartShiftInv hσ hw).continuousAt.continuousWithinAt
  exact hc.isOpen_inter_preimage (isOpen_chartOmega σ x1 z1) hO

theorem isOpenEmbedding_chartBase (hf : P.IsTubeSystem f) (hσ : 0 < σ) :
    IsOpenEmbedding (chartBase (f i) ℓ σ x1 z1) :=
  (isOpenEmbedding_baseChart hf i).comp (isOpenEmbedding_chartShift hσ x1 z1)

structure IsFingerData (f H : ι → FramedTube U P.map k) (i j : ι) (a : π)
    (ℓ : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
    (m : EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin k)) (r : ℝ)
    (x1 z1 : EuclideanSpace ℝ (Fin k)) (σ κ : ℝ) (e' : EuclideanSpace ℝ (Fin k)) : Prop where
  source : P.IsTubeSystem f
  straight : P.IsTubeSystem H
  germ : IsStraightened f H i j a ℓ m r
  offset : IsFingerOffset f H i j ℓ r x1 z1 σ
  param : IsFingerParameters f H i j ℓ m r x1 z1 σ κ
  unit : ‖e'‖ = 1
  base : ℓ (e', 0) = (basePoint k).1
  mbase : m (basePoint k).1 = (-1, 0)

variable (D : IsFingerData f H i j a ℓ m r x1 z1 σ κ e')

include D

theorem fingerLam_pos : 0 < fingerLam κ := mul_pos D.param.κpos squash_one_pos

theorem fingerLam_le : fingerLam κ ≤ κ :=
  mul_le_of_le_one_right D.param.κpos.le (squash_lt_one' 1).le

theorem fingerLam_lt : fingerLam κ < σ / 2 := (fingerLam_le D).trans_lt D.param.κσ

theorem norm_fiberPoint : ‖fiberPoint k κ‖ = fingerLam κ := by
  rw [fiberPoint_eq, norm_smul, Real.norm_of_nonneg (fingerLam_pos D).le,
    mem_sphere_zero_iff_norm.1 (basePoint k).2, mul_one]

theorem fiberPoint_ne_zero : fiberPoint k κ ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [norm_fiberPoint D]; exact (fingerLam_pos D).ne')

theorem m_fiberPoint : m (fiberPoint k κ) = (-fingerLam κ, 0) := by
  rw [fiberPoint_eq, map_smul, D.mbase, Prod.smul_mk, smul_zero, smul_eq_mul, mul_neg_one]

theorem fingerShift_norm : ‖(fingerLam κ / 3) • x1‖ ≤ σ / 1000 := by
  have h1 := fingerLam_pos D
  have h2 := fingerLam_lt D
  have h3 := D.offset.x1s
  have h4 := D.offset.σpos
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have h5 := mul_le_mul (show fingerLam κ / 3 ≤ σ by linarith) h3 (norm_nonneg _) h4.le
  linarith

theorem dist_offset (X : F₂) :
    ‖X - (1 + fingerLam κ / 3) • x1‖ ≤ ‖X - x1‖ + σ / 1000 ∧
      ‖X - x1‖ ≤ ‖X - (1 + fingerLam κ / 3) • x1‖ + σ / 1000 := by
  have h := fingerShift_norm D
  have e : X - (1 + fingerLam κ / 3) • x1 = (X - x1) - (fingerLam κ / 3) • x1 := by module
  constructor
  · rw [e]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl h)
  · have e' : X - x1 = (X - (1 + fingerLam κ / 3) • x1) + (fingerLam κ / 3) • x1 := by module
    conv_lhs => rw [e']
    exact (norm_add_le _ _).trans (add_le_add le_rfl h)

theorem germ_x1_subset {c : ℝ} (hc : c ≤ 999 / 1000) :
    germBall (k := k) true x1 (σ * c) ⊆
      germBall (k := k) true ((1 + fingerLam κ / 3) • x1) σ := by
  rintro s ⟨hd, hn⟩
  refine ⟨hd, (dist_offset D _).1.trans_lt ?_⟩
  have h := mul_le_mul_of_nonneg_left hc D.offset.σpos.le
  linarith [D.offset.σpos]

theorem fingerX_spec {s : S}
    (hs : s ∈ germBall (k := k) true ((1 + fingerLam κ / 3) • x1) σ) :
    capSphere' true (capCoord (d := k) (m := k) true (s, 0)).1 = s ∧
      σ • ballSquash (fingerX σ (fingerLam κ) x1 s) =
        (capCoord (d := k) (m := k) true (s, 0)).1 - (1 + fingerLam κ / 3) • x1 := by
  have hσ := D.offset.σpos
  refine ⟨capSphere_capCoord hs.1, ?_⟩
  rw [fingerX, ballSquash_ballStretch (norm_inv_smul_lt_one hσ hs.2), smul_inv_smul₀ hσ.ne']

theorem fingerZ_spec {s : S} (hs : s ∈ germBall (k := k) false z1 σ) :
    capSphere' false (capCoord (d := k) (m := k) false (s, 0)).1 = s ∧
      σ • ballSquash (fingerZ σ z1 s) = (capCoord (d := k) (m := k) false (s, 0)).1 - z1 := by
  have hσ := D.offset.σpos
  refine ⟨capSphere_capCoord hs.1, ?_⟩
  rw [fingerZ, ballSquash_ballStretch (norm_inv_smul_lt_one hσ hs.2), smul_inv_smul₀ hσ.ne']

theorem germ_disjoint {s : S}
    (h1 : s ∈ germBall (k := k) true ((1 + fingerLam κ / 3) • x1) σ) :
    s ∉ germBall (k := k) false z1 σ := by
  intro h2
  have hX := (fingerX_spec D h1).1
  have hZ := (fingerZ_spec D h2).1
  have h3 := (dist_offset D (capCoord (d := k) (m := k) true (s, 0)).1).2
  refine capSphere_false_ne_capSphere_true (x := (capCoord (d := k) (m := k) false (s, 0)).1)
    (y := (capCoord (d := k) (m := k) true (s, 0)).1) ?_ ?_ (hZ.trans hX.symm)
  · have h4 := norm_le_norm_sub_add (capCoord (d := k) (m := k) false (s, 0)).1 z1
    linarith [h2.2, D.offset.z1lt, D.offset.σpos, norm_nonneg z1]
  · have h4 := norm_le_norm_sub_add (capCoord (d := k) (m := k) true (s, 0)).1 x1
    linarith [h1.2, D.offset.x1lt, D.offset.σpos, norm_nonneg x1]

def timeZero (κ : ℝ) : ℝ := fingerTimeInv (-fingerLam κ)

def heightZ (σ κ : ℝ) (z1 : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  ballStretch ((fingerLam κ / (3 * σ)) • z1)

def widthX (σ κ : ℝ) (e' : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  ballStretch ((fingerLam κ / σ) • e')

theorem fingerTime_timeZero : fingerTime (timeZero κ) = -fingerLam κ := by
  have h1 := fingerLam_pos D
  have h2 := fingerLam_lt D
  have h3 : σ < 1 / 4 := D.param.σlt
  exact fingerTime_fingerTimeInv (by linarith) (by linarith)

theorem timeZero_neg : timeZero κ < 0 := by
  refine strictMono_fingerTime.lt_iff_lt.1 ?_
  rw [fingerTime_timeZero D, fingerTime_zero, neg_lt_zero]
  exact fingerLam_pos D

theorem norm_heightZ_arg : ‖(fingerLam κ / (3 * σ)) • z1‖ < 1 := by
  have h1 := fingerLam_pos D
  have h2 := fingerLam_lt D
  have hσ := D.offset.σpos
  have h3 : ‖z1‖ < 1 := by linarith [D.offset.z1lt]
  have h4 : fingerLam κ / (3 * σ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (norm_nonneg _) h4).trans_lt h3

theorem norm_widthX_arg : ‖(fingerLam κ / σ) • e'‖ < squash 1 / 2 := by
  have hσ := D.offset.σpos
  have h1 := fingerLam_pos D
  rw [norm_smul, Real.norm_of_nonneg (by positivity), D.unit, mul_one, div_lt_iff₀ hσ]
  have h := mul_lt_mul_of_pos_right D.param.κσ squash_one_pos
  unfold fingerLam
  linarith

theorem widthX_spec : σ • ballSquash (widthX σ κ e') = fingerLam κ • e' ∧
    fingerHeight (widthX σ κ e') = 4 ∧ ∃ c : ℝ, 0 < c ∧ widthX σ κ e' = c • e' := by
  have hσ := D.offset.σpos
  have h1 := norm_widthX_arg D
  have h2 : ‖(fingerLam κ / σ) • e'‖ < 1 := by linarith [squash_lt_one' 1]
  refine ⟨?_, ?_, ?_⟩
  · rw [widthX, ballSquash_ballStretch h2, smul_smul, mul_div_cancel₀ _ hσ.ne']
  · refine fingerHeight_eq_four ?_
    have h3 : ‖widthX σ κ e'‖ < 1 / 2 :=
      norm_ballStretch_lt h2 (h1.trans squash_one_half)
    nlinarith [norm_nonneg (widthX σ κ e')]
  · refine ⟨(√(1 - ‖(fingerLam κ / σ) • e'‖ ^ 2))⁻¹ * (fingerLam κ / σ),
      mul_pos (inv_pos.2 (Real.sqrt_pos.2 ?_)) (div_pos (fingerLam_pos D) hσ), ?_⟩
    · nlinarith [norm_nonneg ((fingerLam κ / σ) • e')]
    · rw [widthX, ballStretch, smul_smul]

theorem sheetX_germ {s : S} (hs : s ∈ germBall (k := k) true ((1 + fingerLam κ / 3) • x1) σ) :
    H j (s, fiberPoint k κ) =
      sheetX f i a ℓ σ x1 z1 (fingerX σ (fingerLam κ) x1 s, timeZero κ, heightZ σ κ z1) := by
  obtain ⟨hX, hQ⟩ := fingerX_spec D hs
  set X := (capCoord (d := k) (m := k) true (s, (0 : F₁))).1 with hXd
  have hσ := D.offset.σpos
  have hl1 := fingerLam_pos D
  have hXr : ‖X‖ < r := by
    have h1 := norm_le_norm_sub_add X ((1 + fingerLam κ / 3) • x1)
    have h2 : ‖(1 + fingerLam κ / 3) • x1‖ ≤ 2 * ‖x1‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      linarith [fingerLam_lt D, D.param.σlt]
    linarith [hs.2, D.offset.x1r2]
  have hvr : ‖fiberPoint k κ‖ < r := by
    rw [norm_fiberPoint D]
    exact (fingerLam_le D).trans_lt D.param.κr
  have h1 := D.germ.germ X (fiberPoint k κ) hXr hvr
  rw [hX, m_fiberPoint D] at h1
  rw [h1]
  have h2 : chartShift σ x1 z1 (fingerX σ (fingerLam κ) x1 s, timeZero κ, heightZ σ κ z1) =
      (X, -fingerLam κ, 0) := by
    have h3 : σ • ballSquash (heightZ σ κ z1) = (fingerLam κ / 3) • z1 := by
      rw [heightZ, ballSquash_ballStretch (norm_heightZ_arg D), smul_smul]
      congr 1
      field_simp
    unfold chartShift
    rw [fingerTime_timeZero D]
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · change σ • ballSquash (fingerX σ (fingerLam κ) x1 s) + (1 - -fingerLam κ / 3) • x1 = X
      rw [hQ, neg_div, sub_neg_eq_add, sub_add_cancel]
    · change σ • ballSquash (heightZ σ κ z1) + (-fingerLam κ / 3) • z1 = 0
      rw [h3, neg_div, neg_smul, add_neg_cancel]
  unfold sheetX
  rw [h2]
  rfl

theorem sheetZ_germ {s : S} (hs : s ∈ germBall (k := k) false z1 σ) :
    H i (s, fiberPoint k κ) =
      sheetZ f i ℓ σ x1 z1 (widthX σ κ e', 3, fingerZ σ z1 s) := by
  obtain ⟨hZ, hQ⟩ := fingerZ_spec D hs
  set Z := (capCoord (d := k) (m := k) false (s, (0 : F₁))).1 with hZd
  have hZ1 : ‖Z‖ ≤ 1 := by
    have h1 := norm_le_norm_sub_add Z z1
    linarith [hs.2, D.offset.z1lt, D.offset.σpos]
  have hvr : ‖fiberPoint k κ‖ < r := by
    rw [norm_fiberPoint D]
    exact (fingerLam_le D).trans_lt D.param.κr
  have h1 := D.germ.near Z (fiberPoint k κ) hZ1 hvr
  rw [hZ] at h1
  rw [h1]
  have h2 : chartShift σ x1 z1 (widthX σ κ e', 3, fingerZ σ z1 s) =
      (fingerLam κ • e', 3, Z) := by
    unfold chartShift
    rw [fingerTime_three, div_self three_ne_zero, sub_self, zero_smul, add_zero, one_smul,
      (widthX_spec D).1, hQ, sub_add_cancel]
  have h3 : chartTube ℓ (fingerLam κ • e', (3 : ℝ), Z) = (s, fiberPoint k κ) := by
    refine Prod.ext hZ ?_
    change ℓ (fingerLam κ • e', (3 : ℝ) - 3) = fiberPoint k κ
    have h4 : ((fingerLam κ • e', (3 : ℝ) - 3) : F₂ × ℝ) = fingerLam κ • (e', (0 : ℝ)) := by
      rw [sub_self, Prod.smul_mk, smul_zero]
    rw [h4, map_smul, D.base, fiberPoint_eq]
  unfold sheetZ
  rw [h2, h3]

theorem finger_germ {G : FramedTube U P.map k}
    (hGi : ∀ p, p.1 ∈ germBall (k := k) true x1 (σ * squash 2) →
      G p = a⁻¹ • f i (fingerMap ℓ m σ κ x1 z1 1 p))
    (hGo : ∀ p, p.1 ∉ germBall (k := k) true x1 (σ * squash 2) → G p = H j (capShrink κ 1 p))
    {s : S} (hs : s ∈ germBall (k := k) true ((1 + fingerLam κ / 3) • x1) σ) :
    G (s, (basePoint k).1) = sheetX f i a ℓ σ x1 z1 (fingerX σ (fingerLam κ) x1 s,
      timeZero κ + fingerHeight (fingerX σ (fingerLam κ) x1 s), heightZ σ κ z1) := by
  by_cases hg : s ∈ germBall (k := k) true x1 (σ * squash 2)
  · rw [hGi (s, (basePoint k).1) hg]
    have h1 : chartShiftInv σ x1 z1 (germParam m κ (s, (basePoint k).1)) =
        (fingerX σ (fingerLam κ) x1 s, timeZero κ, heightZ σ κ z1) := by
      have h2 : germParam m κ (s, (basePoint k).1) =
          ((capCoord (d := k) (m := k) true (s, 0)).1, -fingerLam κ, 0) := by
        change ((capCoord (d := k) (m := k) true (s, (0 : F₁))).1,
          (m (fiberPoint k κ)).1, (m (fiberPoint k κ)).2) = _
        rw [m_fiberPoint D]
      rw [h2]
      unfold chartShiftInv
      have h3 : σ⁻¹ • ((0 : F₂) - (-fingerLam κ / 3) • z1) = (fingerLam κ / (3 * σ)) • z1 := by
        rw [zero_sub, neg_div, neg_smul, neg_neg, smul_smul]
        congr 1
        field_simp
      have h4 : (1 - -fingerLam κ / 3) • x1 = (1 + fingerLam κ / 3) • x1 := by
        rw [neg_div, sub_neg_eq_add]
      change (ballStretch (σ⁻¹ • ((capCoord (d := k) (m := k) true (s, 0)).1 -
        (1 - -fingerLam κ / 3) • x1)), fingerTimeInv (-fingerLam κ),
        ballStretch (σ⁻¹ • ((0 : F₂) - (-fingerLam κ / 3) • z1))) = _
      rw [h3, h4]
      rfl
    unfold fingerMap sheetX
    rw [h1]
    have h5 : fingerShear 1 (fingerX σ (fingerLam κ) x1 s, timeZero κ, heightZ σ κ z1) =
        (fingerX σ (fingerLam κ) x1 s,
          timeZero κ + fingerHeight (fingerX σ (fingerLam κ) x1 s), heightZ σ κ z1) := by
      unfold fingerShear
      rw [one_mul]
    rw [h5]
  · rw [hGo (s, (basePoint k).1) hg]
    change H j (s, fiberPoint k κ) = _
    have hn : σ * squash 2 ≤ ‖(capCoord (d := k) (m := k) true (s, 0)).1 - x1‖ :=
      not_lt.1 fun h => hg ⟨hs.1, h⟩
    have hx : 1 ≤ ‖fingerX σ (fingerLam κ) x1 s‖ := by
      have hσ := D.offset.σpos
      refine le_norm_ballStretch (norm_inv_smul_lt_one hσ hs.2) ?_
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hσ.le, le_inv_mul_iff₀ hσ]
      have h1 := (dist_offset D (capCoord (d := k) (m := k) true (s, 0)).1).2
      have h2 := mul_le_mul_of_nonneg_left squash_one_add_le hσ.le
      linarith
    rw [fingerHeight_eq_zero hx, add_zero]
    exact sheetX_germ D hs

end Setting

end Novikov.WallSurgery.Odd
