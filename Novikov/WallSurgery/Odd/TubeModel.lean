module

public import Novikov.WallSurgery.Odd.TubeHomology
public import Novikov.WallSurgery.Normal.Pieces
public import Novikov.StableHomeomorphism.End.Cut.Disc
public import Novikov.HomotopySphere.OddSurgery.Linking.Sphere

@[expose] public section

noncomputable section

open Set Function Metric Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Odd

open Novikov.Wall
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel deckAction sphereClass
  sphereSign sphereSplit Orientation op_single_smul_coverHomology)
open Novikov.SmoothCobordism (HandleSphere)

universe u v

section Stretch

def fibreSpeed (t : ℝ) : ℝ :=
  1 - Real.smoothTransition (t - 1) + Real.smoothTransition (t - 1) / (1 + t ^ 2)

def fibreRadius (t : ℝ) : ℝ := ∫ x in (0 : ℝ)..t, fibreSpeed x

def fibreScale (t : ℝ) : ℝ := if t ≤ 1 / 2 then 1 else fibreRadius t / t

theorem contDiff_fibreSpeed : ContDiff ℝ ∞ fibreSpeed := by
  have h : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition (t - 1) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  exact (contDiff_const.sub h).add
    (h.div (contDiff_const.add (contDiff_id.pow 2)) fun t =>
      (show (0 : ℝ) < 1 + t ^ 2 by positivity).ne')

theorem fibreSpeed_pos (t : ℝ) : 0 < fibreSpeed t := by
  have h₀ := Real.smoothTransition.nonneg (t - 1)
  have h₁ := Real.smoothTransition.le_one (t - 1)
  have h₂ : (0 : ℝ) < 1 / (1 + t ^ 2) := by positivity
  unfold fibreSpeed
  rcases h₁.lt_or_eq with h | h
  · have : 0 ≤ Real.smoothTransition (t - 1) / (1 + t ^ 2) := div_nonneg h₀ (by positivity)
    linarith
  · rw [h, sub_self, zero_add]
    exact h₂

theorem fibreSpeed_le_one (t : ℝ) : fibreSpeed t ≤ 1 := by
  have h₀ := Real.smoothTransition.nonneg (t - 1)
  have h : Real.smoothTransition (t - 1) / (1 + t ^ 2) ≤ Real.smoothTransition (t - 1) :=
    div_le_self h₀ (le_add_of_nonneg_right (sq_nonneg t))
  unfold fibreSpeed
  linarith

theorem hasDerivAt_fibreRadius (t : ℝ) : HasDerivAt fibreRadius (fibreSpeed t) t :=
  (contDiff_fibreSpeed.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt

theorem contDiff_fibreRadius : ContDiff ℝ ∞ fibreRadius := by
  refine contDiff_infty_iff_deriv.2 ⟨fun t => (hasDerivAt_fibreRadius t).differentiableAt, ?_⟩
  have h : deriv fibreRadius = fibreSpeed := funext fun t => (hasDerivAt_fibreRadius t).deriv
  rw [h]
  exact contDiff_fibreSpeed

theorem strictMono_fibreRadius : StrictMono fibreRadius :=
  strictMono_of_hasDerivAt_pos hasDerivAt_fibreRadius fibreSpeed_pos

theorem fibreRadius_of_le {t : ℝ} (ht : t ≤ 1) : fibreRadius t = t := by
  have h : EqOn fibreSpeed (fun _ => 1) (uIcc 0 t) := by
    intro x hx
    have hx1 : x ≤ 1 := hx.2.trans (sup_le zero_le_one ht)
    unfold fibreSpeed
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hx1), sub_zero, zero_div, add_zero]
  unfold fibreRadius
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_one]

theorem fibreRadius_le (t : ℝ) : fibreRadius t ≤ 4 := by
  have h2 : fibreRadius 2 ≤ 2 := by
    have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_two
      (contDiff_fibreSpeed.continuous.intervalIntegrable 0 2)
      (intervalIntegrable_const (c := (1 : ℝ))) fun x _ => fibreSpeed_le_one x
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h
    exact h
  rcases le_total t 2 with ht | ht
  · exact (strictMono_fibreRadius.monotone ht).trans (h2.trans (by norm_num))
  have hsplit : fibreRadius t = fibreRadius 2 + ∫ x in (2 : ℝ)..t, fibreSpeed x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (contDiff_fibreSpeed.continuous.intervalIntegrable 0 2)
      (contDiff_fibreSpeed.continuous.intervalIntegrable 2 t)).symm
  have h : EqOn fibreSpeed (fun x => 1 / (1 + x ^ 2)) (uIcc 2 t) := by
    intro x hx
    rw [uIcc_of_le ht] at hx
    unfold fibreSpeed
    rw [Real.smoothTransition.one_of_one_le (by linarith [hx.1]), sub_self, zero_add]
  rw [hsplit, intervalIntegral.integral_congr h, integral_one_div_one_add_sq]
  have h₁ := Real.arctan_lt_pi_div_two t
  have h₂ : 0 ≤ Real.arctan 2 := Real.arctan_nonneg.2 zero_le_two
  have h₃ := Real.pi_le_four
  linarith

theorem fibreScale_of_le {t : ℝ} (ht : t ≤ 1) : fibreScale t = 1 := by
  unfold fibreScale
  split_ifs with h
  · rfl
  · rw [fibreRadius_of_le ht, div_self (by linarith : t ≠ 0)]

theorem contDiff_fibreScale : ContDiff ℝ ∞ fibreScale := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  rcases lt_or_ge t 1 with ht | ht
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact fibreScale_of_le (le_of_lt hs)
  · have h : ContDiffAt ℝ ∞ (fun s => fibreRadius s / s) t :=
      contDiff_fibreRadius.contDiffAt.div contDiffAt_id (by linarith : t ≠ 0)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show (1 / 2 : ℝ) < t by linarith)] with s hs
    exact ite_eq_right (not_le.2 hs)

theorem fibreScale_pos (t : ℝ) : 0 < fibreScale t := by
  unfold fibreScale
  split_ifs with h
  · exact one_pos
  · have ht : 0 < t := lt_trans (by norm_num) (not_le.1 h)
    refine div_pos ?_ ht
    have h0 := strictMono_fibreRadius ht
    rwa [fibreRadius_of_le zero_le_one] at h0

theorem fibreScale_mul_self (t : ℝ) : fibreScale t * t = fibreRadius t := by
  unfold fibreScale
  split_ifs with h
  · rw [one_mul, fibreRadius_of_le (h.trans (by norm_num))]
  · exact div_mul_cancel₀ _ (by linarith [not_le.1 h] : t ≠ 0)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def fibreStretch (v : F) : F := √(fibreScale (‖v‖ ^ 2)) • v

omit [FiniteDimensional ℝ F] in
theorem fibreStretch_of_norm_le {v : F} (hv : ‖v‖ ≤ 1) : fibreStretch v = v := by
  have h : ‖v‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg v) hv
  rw [fibreStretch, fibreScale_of_le h, Real.sqrt_one, one_smul]

omit [FiniteDimensional ℝ F] in
theorem norm_sq_fibreStretch (v : F) : ‖fibreStretch v‖ ^ 2 = fibreRadius (‖v‖ ^ 2) := by
  rw [fibreStretch, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (fibreScale_pos _).le, fibreScale_mul_self]

omit [FiniteDimensional ℝ F] in
theorem norm_fibreStretch_le (v : F) : ‖fibreStretch v‖ ≤ 2 := by
  have h := (norm_sq_fibreStretch v).trans_le (fibreRadius_le _)
  nlinarith [norm_nonneg (fibreStretch v)]

omit [FiniteDimensional ℝ F] in
theorem contDiff_fibreStretch : ContDiff ℝ ∞ (fibreStretch (F := F)) :=
  ((contDiff_fibreScale.comp (contDiff_norm_sq ℝ)).sqrt fun _ =>
    (fibreScale_pos _).ne').smul contDiff_id

omit [FiniteDimensional ℝ F] in
theorem injective_fibreStretch : Injective (fibreStretch (F := F)) := by
  intro v w h
  have hr : ‖v‖ ^ 2 = ‖w‖ ^ 2 := by
    refine strictMono_fibreRadius.injective ?_
    rw [← norm_sq_fibreStretch, ← norm_sq_fibreStretch, h]
  unfold fibreStretch at h
  rw [hr] at h
  exact smul_right_injective F (Real.sqrt_pos.2 (fibreScale_pos _)).ne' h

omit [FiniteDimensional ℝ F] in
theorem injective_fderiv_fibreStretch (v : F) : Injective (fderiv ℝ (fibreStretch (F := F)) v) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have hd := ((contDiff_fibreStretch (F := F)).differentiable (by simp) v).hasFDerivAt
  have h₁ := hd.norm_sq
  have h₂ := (hasDerivAt_fibreRadius (‖v‖ ^ 2)).comp_hasFDerivAt v
    (hasStrictFDerivAt_norm_sq v).hasFDerivAt
  have e : (fun x : F => ‖fibreStretch x‖ ^ 2) = fibreRadius ∘ fun x => ‖x‖ ^ 2 :=
    funext norm_sq_fibreStretch
  rw [e] at h₁
  have h := DFunLike.congr_fun (h₁.unique h₂) w
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul,
    Pi.smul_apply, innerSL_apply_apply, hw, inner_zero_right, smul_zero] at h
  have hvw : ⟪v, w⟫ = 0 := by
    rcases smul_eq_zero.1 h.symm with h' | h'
    · exact absurd h' (fibreSpeed_pos _).ne'
    · rw [two_smul] at h'
      linarith
  have hs : HasDerivAt (fun t => √(fibreScale t)) (deriv (fun t => √(fibreScale t)) (‖v‖ ^ 2))
      (‖v‖ ^ 2) :=
    (((contDiff_fibreScale.sqrt fun t => (fibreScale_pos t).ne').differentiable
      (by simp)) _).hasDerivAt
  have h₃ := (hs.comp_hasFDerivAt v (hasStrictFDerivAt_norm_sq v).hasFDerivAt).smul
    (hasFDerivAt_id v)
  have h₄ := DFunLike.congr_fun (hd.unique h₃) w
  rw [hw] at h₄
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    Function.comp_apply, hvw, smul_zero, zero_smul, add_zero] at h₄
  exact (smul_eq_zero.1 h₄.symm).resolve_left (Real.sqrt_pos.2 (fibreScale_pos _)).ne'

theorem isLocalDiffeomorph_fibreStretch :
    IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (fibreStretch (F := F)) := fun v =>
  Novikov.EndCollar.isLocalDiffeomorphAt_of_injective_fderiv rfl isOpen_univ
    contDiff_fibreStretch.contDiffOn (mem_univ v) (injective_fderiv_fibreStretch v)

theorem isOpenEmbedding_fibreStretch : IsOpenEmbedding (fibreStretch (F := F)) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap contDiff_fibreStretch.continuous
    injective_fibreStretch isLocalDiffeomorph_fibreStretch.isOpenMap

end Stretch

section Model

variable (k : ℕ)

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

def fibreHalf (v : F₁) : F₁ := (2 * √(1 + ‖v‖ ^ 2))⁻¹ • v

def splitHead : F₁ ≃L[ℝ] ℝ × F₂ :=
  (LinearEquiv.ofBijective (sphereSplit k) (by
    have hi : Injective (sphereSplit k) := by
      refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
      have h₁ : y 0 = 0 := congrArg Prod.fst hy
      have h₂ : ∀ i : Fin k, y i.succ = 0 := fun i =>
        congrArg (fun w : F₂ => w i) (congrArg Prod.snd hy)
      ext i
      exact Fin.cases h₁ h₂ i
    refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hi⟩
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin, add_comm])).toContinuousLinearEquiv

def modelSplit : (F₁ × F₂) ≃L[ℝ] (Fin (2 * k + 1) → ℝ) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      Module.finrank_fin_fun]
    omega)

def tubeCenter (j : ℕ) : F₁ := (5 * (j : ℝ)) • EuclideanSpace.single 0 1

def tubeShape (j : ℕ) (p : F₁ × F₁) : Fin (2 * k + 1) → ℝ :=
  modelSplit k (tubeCenter k j + (1 - fibreHalf k p.2 0) • p.1, (splitHead k (fibreHalf k p.2)).2)

def modelTube (j : ℕ) (p : HandleSphere (k + 1) × F₁) : Fin (2 * k + 1) → ℝ :=
  tubeShape k j (p.1, p.2)

def modelCore (j : ℕ) : Set (Fin (2 * k + 1) → ℝ) :=
  range fun a : HandleSphere (k + 1) => modelTube k j (a, 0)

variable {k}

theorem norm_fibreHalf_lt (v : F₁) : ‖fibreHalf k v‖ < 1 / 2 := by
  have h : (0 : ℝ) < 1 + ‖v‖ ^ 2 := by positivity
  have hs : ‖v‖ < √(1 + ‖v‖ ^ 2) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    linarith
  have hp : (0 : ℝ) < 2 * √(1 + ‖v‖ ^ 2) := mul_pos two_pos (Real.sqrt_pos.2 h)
  rw [fibreHalf, norm_smul, norm_inv, Real.norm_of_nonneg hp.le, inv_mul_eq_div,
    div_lt_iff₀ hp]
  linarith

theorem abs_fibreHalf_zero_lt (v : F₁) : |fibreHalf k v 0| < 1 / 2 := by
  have h := PiLp.norm_apply_le (fibreHalf k v) 0
  rw [Real.norm_eq_abs] at h
  exact h.trans_lt (norm_fibreHalf_lt v)

theorem one_sub_fibreHalf_pos (v : F₁) : 0 < 1 - fibreHalf k v 0 := by
  have h := (abs_lt.1 (abs_fibreHalf_zero_lt v)).2
  linarith

theorem contDiff_fibreHalf : ContDiff ℝ ∞ (fibreHalf k) := by
  have h : ∀ v : F₁, 1 + ‖v‖ ^ 2 ≠ 0 := fun v =>
    (show (0 : ℝ) < 1 + ‖v‖ ^ 2 by positivity).ne'
  exact ((contDiff_const.mul ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt h)).inv fun v =>
    mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.2
      (show (0 : ℝ) < 1 + ‖v‖ ^ 2 by positivity))).smul contDiff_id

theorem fibreHalf_zero : fibreHalf k 0 = 0 := smul_zero _

theorem hasFDerivAt_fibreHalf_zero :
    HasFDerivAt (fibreHalf k) ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ F₁) 0 := by
  have h : (0 : ℝ) < 1 + ‖(0 : F₁)‖ ^ 2 := by positivity
  have hc : DifferentiableAt ℝ (fun v : F₁ => (2 * √(1 + ‖v‖ ^ 2))⁻¹) 0 :=
    (((differentiableAt_const _).add (differentiableAt_id.norm_sq ℝ)).sqrt h.ne'
      |>.const_mul 2).inv (mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.2 h))
  have h' := hc.hasFDerivAt.smul (hasFDerivAt_id (0 : F₁))
  refine h'.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun w => ?_
  simp

theorem injective_fderiv_fibreHalf (v : F₁) : Injective (fderiv ℝ (fibreHalf k) v) := by
  set g : F₁ → F₁ := fun w => (2 * (√(1 - 4 * ‖w‖ ^ 2))⁻¹) • w with hg
  have hleft : ∀ x : F₁, g (fibreHalf k x) = x := by
    intro x
    have h : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
    have hs := Real.sqrt_pos.2 h
    have hn : ‖fibreHalf k x‖ = (2 * √(1 + ‖x‖ ^ 2))⁻¹ * ‖x‖ := by
      rw [fibreHalf, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
    have e : 1 - 4 * ‖fibreHalf k x‖ ^ 2 = (√(1 + ‖x‖ ^ 2))⁻¹ ^ 2 := by
      rw [hn]
      have hq := Real.sq_sqrt h.le
      field_simp
      rw [hq]
      ring
    change (2 * (√(1 - 4 * ‖fibreHalf k x‖ ^ 2))⁻¹) • fibreHalf k x = x
    rw [e, Real.sqrt_sq (inv_nonneg.2 hs.le), inv_inv, fibreHalf, smul_smul,
      mul_inv_cancel₀ (mul_ne_zero two_ne_zero hs.ne'), one_smul]
  have hpos : (0 : ℝ) < 1 - 4 * ‖fibreHalf k v‖ ^ 2 := by
    have h := norm_fibreHalf_lt (k := k) v
    nlinarith [norm_nonneg (fibreHalf k v)]
  have hgd : DifferentiableAt ℝ g (fibreHalf k v) :=
    ((((differentiableAt_const _).sub ((differentiableAt_id.norm_sq ℝ).const_mul 4)).sqrt
      hpos.ne').inv (Real.sqrt_ne_zero'.2 hpos) |>.const_mul 2).smul differentiableAt_id
  have hf := ((contDiff_fibreHalf (k := k)).differentiable (by simp) v).hasFDerivAt
  have hc := hgd.hasFDerivAt.comp v hf
  have e : g ∘ fibreHalf k = id := funext hleft
  rw [e] at hc
  have h := hc.unique (hasFDerivAt_id v)
  intro a b hab
  have ha := DFunLike.congr_fun h a
  have hb := DFunLike.congr_fun h b
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
  rw [← ha, ← hb, hab]

theorem injective_fibreHalf : Injective (fibreHalf k) := by
  intro v w h
  have hn : ∀ x : F₁, ‖fibreHalf k x‖ ^ 2 = ‖x‖ ^ 2 / (4 * (1 + ‖x‖ ^ 2)) := by
    intro x
    have h : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
    rw [fibreHalf, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
      mul_pow, Real.sq_sqrt h.le]
    ring
  have hr : ‖v‖ ^ 2 = ‖w‖ ^ 2 := by
    have h' := congrArg (fun x : F₁ => ‖x‖ ^ 2) h
    change ‖fibreHalf k v‖ ^ 2 = ‖fibreHalf k w‖ ^ 2 at h'
    rw [hn, hn, div_eq_div_iff (by positivity) (by positivity)] at h'
    linarith
  unfold fibreHalf at h
  rw [hr] at h
  exact smul_right_injective F₁ (inv_ne_zero (mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.2
    (show (0 : ℝ) < 1 + ‖w‖ ^ 2 by positivity)))) h

theorem splitHead_fst (y : F₁) : (splitHead k y).1 = y 0 := rfl

theorem splitHead_injective_of {x y : F₁} (h₀ : x 0 = y 0)
    (h₁ : (splitHead k x).2 = (splitHead k y).2) : x = y :=
  (splitHead k).injective (Prod.ext h₀ h₁)

theorem contDiff_tubeShape (j : ℕ) : ContDiff ℝ ∞ (tubeShape k j) := by
  have h : ContDiff ℝ ∞ fun p : F₁ × F₁ => fibreHalf k p.2 := contDiff_fibreHalf.comp contDiff_snd
  have h₀ : ContDiff ℝ ∞ fun p : F₁ × F₁ => fibreHalf k p.2 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (k + 1))).contDiff.comp h
  exact (modelSplit k).contDiff.comp
    ((contDiff_const.add ((contDiff_const.sub h₀).smul contDiff_fst)).prodMk
      (((splitHead k).contDiff.comp h).snd))

theorem contMDiff_modelTube (j : ℕ) :
    ContMDiff (tubeModel (k + 1) k) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ (modelTube k j) := by
  have : Fact (Module.finrank ℝ F₁ = k + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h₁ : ContMDiff (tubeModel (k + 1) k) 𝓘(ℝ, F₁) ∞
      fun p : HandleSphere (k + 1) × F₁ => (p.1 : F₁) :=
    (contMDiff_coe_sphere (n := k)).comp contMDiff_fst
  have h₂ : ContMDiff (tubeModel (k + 1) k) 𝓘(ℝ, F₁) ∞
      fun p : HandleSphere (k + 1) × F₁ => p.2 := contMDiff_snd
  exact (contDiff_tubeShape j).contMDiff.comp (h₁.prodMk_space h₂)

def modelDeriv (a : HandleSphere (k + 1)) (v : F₁) :
    (F₂ × F₁) →L[ℝ] (Fin (2 * k + 1) → ℝ) :=
  (modelSplit k : (F₁ × F₂) →L[ℝ] (Fin (2 * k + 1) → ℝ)).comp
    (((1 - fibreHalf k v 0) • (show F₂ →L[ℝ] F₁ from
        mvfderiv (𝓡 k) ((↑) : HandleSphere (k + 1) → F₁) a).comp (ContinuousLinearMap.fst ℝ F₂ F₁) +
      (-((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (k + 1))).comp ((fderiv ℝ (fibreHalf k) v).comp
        (ContinuousLinearMap.snd ℝ F₂ F₁)))).smulRight (a : F₁)).prod
    ((ContinuousLinearMap.snd ℝ ℝ F₂).comp ((splitHead k : F₁ →L[ℝ] ℝ × F₂).comp
      ((fderiv ℝ (fibreHalf k) v).comp (ContinuousLinearMap.snd ℝ F₂ F₁)))))

theorem modelDeriv_apply (a : HandleSphere (k + 1)) (v : F₁) (u : F₂) (w : F₁) :
    modelDeriv a v (u, w) = modelSplit k
      ((1 - fibreHalf k v 0) • (show F₂ →L[ℝ] F₁ from
          mvfderiv (𝓡 k) ((↑) : HandleSphere (k + 1) → F₁) a) u +
        (-(fderiv ℝ (fibreHalf k) v w 0)) • (a : F₁),
        (splitHead k (fderiv ℝ (fibreHalf k) v w)).2) := rfl

theorem hasMFDerivAt_modelTube (j : ℕ) (a : HandleSphere (k + 1)) (v : F₁) :
    HasMFDerivAt (tubeModel (k + 1) k) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (modelTube k j) (a, v)
      (modelDeriv a v) := by
  have : Fact (Module.finrank ℝ F₁ = k + 1) := ⟨finrank_euclideanSpace_fin⟩
  set C : F₂ →L[ℝ] F₁ := mvfderiv (𝓡 k) ((↑) : HandleSphere (k + 1) → F₁) a with hC
  have hco : HasMFDerivAt (𝓡 k) 𝓘(ℝ, F₁) ((↑) : HandleSphere (k + 1) → F₁) a C :=
    ((contMDiff_coe_sphere (m := ∞) (n := k) (E := F₁) a).mdifferentiableAt (by simp)).hasMFDerivAt
  have h₁ := hco.comp (a, v) (hasMFDerivAt_fst (I' := 𝓡 (k + 1)) (x := (a, v)))
  have h₂ := hasMFDerivAt_snd (I := 𝓡 k) (I' := 𝓡 (k + 1)) (M := HandleSphere (k + 1))
    (M' := F₁) (x := (a, v))
  have h₃ : HasMFDerivAt (tubeModel (k + 1) k) 𝓘(ℝ, F₁ × F₁)
      (fun p : HandleSphere (k + 1) × F₁ => ((p.1 : F₁), p.2)) (a, v)
      ((C.comp (ContinuousLinearMap.fst ℝ _ F₁)).prod (ContinuousLinearMap.snd ℝ _ F₁)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact h₁.prodMk h₂
  have hd := ((contDiff_tubeShape j).differentiable (by simp) ((a : F₁), v)).hasFDerivAt
  have h₄ := hd.hasMFDerivAt.comp (a, v) h₃
  set Dh : F₁ →L[ℝ] F₁ := fderiv ℝ (fibreHalf k) v with hDh
  have hh : HasFDerivAt (fun p : F₁ × F₁ => fibreHalf k p.2)
      (Dh.comp (ContinuousLinearMap.snd ℝ F₁ F₁)) ((a : F₁), v) := by
    have hDh' : HasFDerivAt (fibreHalf k) Dh (((a : F₁), v) : F₁ × F₁).2 :=
      (contDiff_fibreHalf.differentiable (by simp) v).hasFDerivAt
    exact hDh'.comp ((a : F₁), v) (hasFDerivAt_snd (𝕜 := ℝ) (E := F₁) (F := F₁))
  have hh₀ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (k + 1))).hasFDerivAt.comp ((a : F₁), v) hh
  have hfst := ((hh₀.const_sub 1).smul (hasFDerivAt_fst (𝕜 := ℝ) (E := F₁) (F := F₁)
    (p := ((a : F₁), v)))).const_add (tubeCenter k j)
  have hsnd := ((splitHead k).hasFDerivAt.comp ((a : F₁), v) hh).snd
  have hex := (modelSplit k).hasFDerivAt.comp ((a : F₁), v) (hfst.prodMk hsnd)
  have heq := hd.unique hex
  have e : (fderiv ℝ (tubeShape k j) ((a : F₁), v)).comp
      ((C.comp (ContinuousLinearMap.fst ℝ _ F₁)).prod (ContinuousLinearMap.snd ℝ _ F₁)) =
        modelDeriv a v := by
    refine ContinuousLinearMap.ext fun q => ?_
    change fderiv ℝ (tubeShape k j) ((a : F₁), v) (C q.1, q.2) = _
    rw [heq]
    rfl
  exact h₄.congr_mfderiv e

theorem bijective_modelDeriv (a : HandleSphere (k + 1)) (v : F₁) :
    Bijective (modelDeriv a v) := by
  have : Fact (Module.finrank ℝ F₁ = k + 1) := ⟨finrank_euclideanSpace_fin⟩
  set C : F₂ →L[ℝ] F₁ := mvfderiv (𝓡 k) ((↑) : HandleSphere (k + 1) → F₁) a with hC
  have hCi : Injective C := injective_mvfderiv_subtypeVal_sphere (n := k) a
  have horth : ∀ u, ⟪(a : F₁), C u⟫ = 0 := by
    intro u
    have h : C u ∈ (ℝ ∙ (a : F₁))ᗮ := by
      have hr := range_mvfderiv_subtypeVal (n := k) a
      have hm : C u ∈ LinearMap.range C.toLinearMap := ⟨u, rfl⟩
      exact (SetLike.ext_iff.1 hr (C u)).1 hm
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 h
  set Dh : F₁ →L[ℝ] F₁ := fderiv ℝ (fibreHalf k) v with hDh
  have hAapply : ∀ u w, modelDeriv a v (u, w) = modelSplit k
      ((1 - fibreHalf k v 0) • C u + (-(Dh w 0)) • (a : F₁), (splitHead k (Dh w)).2) :=
    fun u w => modelDeriv_apply a v u w
  have hAi : Injective (modelDeriv a v) := by
    refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
    obtain ⟨u, w⟩ := q
    rw [hAapply, map_eq_zero_iff _ (modelSplit k).injective, Prod.mk_eq_zero] at hq
    obtain ⟨h1, h2⟩ := hq
    have hna : ⟪(a : F₁), (a : F₁)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 a.2, one_pow]
    have h0 : Dh w 0 = 0 := by
      have h := congrArg (fun y : F₁ => ⟪(a : F₁), y⟫) h1
      simp only [inner_add_right, inner_smul_right, horth, hna, mul_zero, mul_one, zero_add,
        inner_zero_right] at h
      exact neg_eq_zero.1 h
    have hw : w = 0 := by
      refine injective_fderiv_fibreHalf v ?_
      rw [map_zero]
      exact splitHead_injective_of (k := k) h0 (h2.trans (by rw [map_zero]; rfl))
    rw [h0, neg_zero, zero_smul, add_zero] at h1
    have hu : u = 0 := hCi (by
      rw [map_zero]
      exact (smul_eq_zero.1 h1).resolve_left (one_sub_fibreHalf_pos v).ne')
    rw [hu, hw]
    rfl
  refine ⟨hAi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (modelDeriv a v).toLinearMap) ?_).1 hAi⟩
  rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
    Module.finrank_fin_fun]
  omega

theorem isLocalDiffeomorph_modelTube (j : ℕ) :
    IsLocalDiffeomorph (tubeModel (k + 1) k) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ (modelTube k j) := by
  rintro ⟨a, v⟩
  exact Novikov.EndCollar.isLocalDiffeomorphAt_of_hasMFDerivAt isOpen_univ
    (contMDiff_modelTube j).contMDiffOn (mem_univ _)
    (LinearEquiv.ofBijective (modelDeriv a v).toLinearMap
      (bijective_modelDeriv a v)).toContinuousLinearEquiv (hasMFDerivAt_modelTube j a v)

theorem modelTube_zero (j : ℕ) (a : HandleSphere (k + 1)) :
    modelTube k j (a, 0) = modelSplit k (tubeCenter k j + (a : F₁), 0) := by
  have h : fibreHalf k (0 : F₁) = 0 := fibreHalf_zero
  change modelSplit k (tubeCenter k j + (1 - fibreHalf k (0 : F₁) 0) • (a : F₁),
    (splitHead k (fibreHalf k (0 : F₁))).2) = _
  rw [h, map_zero, PiLp.zero_apply, sub_zero, one_smul]
  rfl

theorem modelTube_fst (j : ℕ) (p : HandleSphere (k + 1) × F₁) :
    ((modelSplit k).symm (modelTube k j p)).1 - tubeCenter k j =
      (1 - fibreHalf k p.2 0) • (p.1 : F₁) := by
  change ((modelSplit k).symm (modelSplit k _)).1 - _ = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact add_sub_cancel_left _ _

theorem modelTube_snd (j : ℕ) (p : HandleSphere (k + 1) × F₁) :
    ((modelSplit k).symm (modelTube k j p)).2 = (splitHead k (fibreHalf k p.2)).2 := by
  change ((modelSplit k).symm (modelSplit k _)).2 = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem norm_modelTube_fst (j : ℕ) (p : HandleSphere (k + 1) × F₁) :
    ‖((modelSplit k).symm (modelTube k j p)).1 - tubeCenter k j‖ = 1 - fibreHalf k p.2 0 := by
  rw [modelTube_fst, norm_smul, Real.norm_of_nonneg (one_sub_fibreHalf_pos _).le,
    mem_sphere_zero_iff_norm.1 p.1.2, mul_one]

theorem five_le_norm_tubeCenter_sub {i j : ℕ} (h : i ≠ j) :
    5 ≤ ‖tubeCenter k i - tubeCenter k j‖ := by
  rw [tubeCenter, tubeCenter, ← sub_smul, norm_smul, PiLp.norm_single, norm_one, mul_one,
    Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
  have h1 : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
    have h2 : (i : ℤ) - (j : ℤ) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h)
    exact_mod_cast Int.one_le_abs h2
  linarith

theorem eq_of_modelTube_eq {i j : ℕ} {p q : HandleSphere (k + 1) × F₁}
    (h : modelTube k i p = modelTube k j q) : i = j ∧ p = q := by
  have hij : i = j := by
    by_contra hne
    have h₁ := norm_modelTube_fst i p
    have h₂ := norm_modelTube_fst j q
    rw [h] at h₁
    have h₃ := five_le_norm_tubeCenter_sub (k := k) hne
    have h₄ := norm_sub_le_norm_sub_add_norm_sub (tubeCenter k i)
      ((modelSplit k).symm (modelTube k j q)).1 (tubeCenter k j)
    rw [norm_sub_rev (tubeCenter k i) ((modelSplit k).symm (modelTube k j q)).1, h₁, h₂] at h₄
    have h₅ := (abs_lt.1 (abs_fibreHalf_zero_lt (k := k) p.2)).1
    have h₆ := (abs_lt.1 (abs_fibreHalf_zero_lt (k := k) q.2)).1
    linarith
  subst hij
  refine ⟨rfl, ?_⟩
  have h₁ := norm_modelTube_fst i p
  rw [h, norm_modelTube_fst] at h₁
  have h₀ : fibreHalf k p.2 0 = fibreHalf k q.2 0 := by linarith
  have h₂ := modelTube_snd i p
  rw [h, modelTube_snd] at h₂
  have hv : p.2 = q.2 := injective_fibreHalf (splitHead_injective_of h₀ h₂.symm)
  have h₃ := modelTube_fst i p
  rw [h, modelTube_fst, hv] at h₃
  have ha : p.1 = q.1 :=
    Subtype.ext (smul_right_injective F₁ (one_sub_fibreHalf_pos q.2).ne' h₃).symm
  exact Prod.ext ha hv

theorem isOpenEmbedding_modelTube (j : ℕ) : IsOpenEmbedding (modelTube k j) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (contMDiff_modelTube j).continuous
    (fun _ _ h => (eq_of_modelTube_eq h).2) (isLocalDiffeomorph_modelTube j).isOpenMap

theorem isCompact_modelCore (j : ℕ) : IsCompact (modelCore k j) := by
  have : CompactSpace (HandleSphere (k + 1)) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  exact isCompact_range ((contMDiff_modelTube j).continuous.comp
    (continuous_id.prodMk continuous_const))

theorem notMem_modelCore {i j : ℕ} {a : HandleSphere (k + 1)} {v : F₁} (h : i ≠ j ∨ v ≠ 0) :
    modelTube k i (a, v) ∉ modelCore k j := by
  rintro ⟨b, hb⟩
  obtain ⟨h₁, h₂⟩ := eq_of_modelTube_eq hb
  rcases h with h | h
  · exact h h₁.symm
  · exact h (congrArg Prod.snd h₂).symm

theorem mem_modelCore_iff {j : ℕ} {y : Fin (2 * k + 1) → ℝ} :
    y ∈ modelCore k j ↔ ((modelSplit k).symm y).2 = 0 ∧
      ‖((modelSplit k).symm y).1 - tubeCenter k j‖ = 1 := by
  have h0 := modelTube_zero (k := k) j
  constructor
  · rintro ⟨a, rfl⟩
    change ((modelSplit k).symm (modelTube k j (a, 0))).2 = 0 ∧
      ‖((modelSplit k).symm (modelTube k j (a, 0))).1 - tubeCenter k j‖ = 1
    rw [h0, ContinuousLinearEquiv.symm_apply_apply]
    exact ⟨rfl, by rw [add_sub_cancel_left, mem_sphere_zero_iff_norm.1 a.2]⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨⟨_, mem_sphere_zero_iff_norm.2 h₂⟩, ?_⟩
    change modelTube k j (_, 0) = y
    rw [h0]
    conv_rhs => rw [← (modelSplit k).apply_symm_apply y]
    exact congrArg (modelSplit k) (Prod.ext (add_sub_cancel _ _) h₁.symm)

theorem exists_retraction_modelCore (j : ℕ) :
    ∃ r : C(((modelCore k j)ᶜ : Set (Fin (2 * k + 1) → ℝ)), HandleSphere (k + 1)),
      ∀ (z : HandleSphere (k + 1))
        (h : modelTube k j (basePoint k, z.1) ∈ (modelCore k j)ᶜ),
        r ⟨_, h⟩ = z := by
  set g : (Fin (2 * k + 1) → ℝ) → F₁ := fun y =>
    (splitHead k).symm (1 - ‖((modelSplit k).symm y).1 - tubeCenter k j‖,
      ((modelSplit k).symm y).2) with hg
  have hgc : Continuous g := by
    have h := (modelSplit k).symm.continuous
    exact (splitHead k).symm.continuous.comp
      ((continuous_const.sub (h.fst.sub continuous_const).norm).prodMk h.snd)
  have hne : ∀ y : ((modelCore k j)ᶜ : Set (Fin (2 * k + 1) → ℝ)), ‖g y.1‖ ≠ 0 := by
    intro y hy
    have h := congrArg (splitHead k) (norm_eq_zero.1 hy)
    rw [map_zero, hg] at h
    dsimp only at h
    rw [ContinuousLinearEquiv.apply_symm_apply, Prod.mk_eq_zero] at h
    exact y.2 (mem_modelCore_iff.2 ⟨h.2, (sub_eq_zero.1 h.1).symm⟩)
  have hmem : ∀ y : ((modelCore k j)ᶜ : Set (Fin (2 * k + 1) → ℝ)),
      ‖g y.1‖⁻¹ • g y.1 ∈ sphere (0 : F₁) 1 := by
    intro y
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hne y)]
  have hc : Continuous fun y : ((modelCore k j)ᶜ : Set (Fin (2 * k + 1) → ℝ)) =>
      ‖g y.1‖⁻¹ • g y.1 :=
    ((hgc.comp continuous_subtype_val).norm.inv₀ hne).smul (hgc.comp continuous_subtype_val)
  refine ⟨⟨fun y => ⟨_, hmem y⟩, hc.subtype_mk hmem⟩, fun z h => Subtype.ext ?_⟩
  have hgz : g (modelTube k j (basePoint k, z.1)) = fibreHalf k z.1 := by
    change (splitHead k).symm (1 - ‖((modelSplit k).symm (modelTube k j (basePoint k, z.1))).1 -
      tubeCenter k j‖, ((modelSplit k).symm (modelTube k j (basePoint k, z.1))).2) = _
    rw [norm_modelTube_fst, modelTube_snd, sub_sub_cancel]
    exact (splitHead k).symm_apply_apply _
  change ‖g (modelTube k j (basePoint k, z.1))‖⁻¹ • g (modelTube k j (basePoint k, z.1)) = z.1
  have hz : ‖(z.1 : F₁)‖ = 1 := mem_sphere_zero_iff_norm.1 z.2
  have hp : (0 : ℝ) < (2 * √(1 + ‖(z.1 : F₁)‖ ^ 2))⁻¹ :=
    inv_pos.2 (mul_pos two_pos (Real.sqrt_pos.2 (by positivity)))
  have hfh : ∃ c : ℝ, 0 < c ∧ fibreHalf k (z.1 : F₁) = c • (z.1 : F₁) := ⟨_, hp, rfl⟩
  obtain ⟨c, hc0, hce⟩ := hfh
  rw [hgz, hce, norm_smul, Real.norm_of_nonneg hc0.le, hz, mul_one, smul_smul,
    inv_mul_cancel₀ hc0.ne', one_smul]

theorem subsingleton_homology_compl_ball (hk : 1 ≤ k) {R : ℝ} (hR : 0 < R) :
    Subsingleton (Homology ℤ
      (({y : Fin (2 * k + 1) → ℝ | ‖WithLp.toLp 2 y‖ ≤ R})ᶜ : Set (Fin (2 * k + 1) → ℝ)) k) := by
  set S : Set (Fin (2 * k + 1) → ℝ) :=
    ({y : Fin (2 * k + 1) → ℝ | ‖WithLp.toLp 2 y‖ ≤ R})ᶜ with hS
  have hmem : ∀ y : S, R < ‖WithLp.toLp 2 y.1‖ := fun y => not_le.1 y.2
  have hne : ∀ y : S, ‖WithLp.toLp 2 y.1‖ ≠ 0 := fun y => (hR.trans (hmem y)).ne'
  have hsm : ∀ y : S, ‖WithLp.toLp 2 y.1‖⁻¹ • WithLp.toLp 2 y.1 ∈
      sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1 := by
    intro y
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hne y)]
  have htl : Continuous fun y : S => WithLp.toLp 2 y.1 :=
    (PiLp.continuous_toLp 2 _).comp continuous_subtype_val
  let f : C(S, sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1) :=
    ⟨fun y => ⟨_, hsm y⟩, ((htl.norm.inv₀ hne).smul htl).subtype_mk hsm⟩
  have hbig : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1,
      WithLp.ofLp ((2 * R) • u.1) ∈ S := by
    intro u h
    change ‖(2 * R) • u.1‖ ≤ R at h
    rw [norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one,
      Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * R)] at h
    linarith
  let g : C(sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1, S) :=
    ⟨fun u => ⟨_, hbig u⟩, ((PiLp.continuous_ofLp 2 _).comp
      (continuous_subtype_val.const_smul (2 * R))).subtype_mk hbig⟩
  have hfg : f.comp g = ContinuousMap.id _ := by
    refine ContinuousMap.ext fun u => Subtype.ext ?_
    change ‖(2 * R) • u.1‖⁻¹ • (2 * R) • u.1 = u.1
    rw [norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one,
      Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * R), smul_smul,
      inv_mul_cancel₀ (by linarith : (2 * R : ℝ) ≠ 0), one_smul]
  have hcoef : ∀ (t : unitInterval) (y : S),
      R < (1 - (t : ℝ)) * ‖WithLp.toLp 2 y.1‖ + t * (2 * R) := by
    intro t y
    have h := hmem y
    rcases t.2.2.lt_or_eq with ht | ht
    · have h₁ := mul_lt_mul_of_pos_left h (sub_pos.2 ht)
      nlinarith [t.2.1]
    · rw [ht]
      linarith
  have hH : ∀ q : unitInterval × S,
      ((1 - (q.1 : ℝ)) + q.1 * (2 * R) * ‖WithLp.toLp 2 q.2.1‖⁻¹) • q.2.1 ∈ S := by
    intro q h
    have hn := hne q.2
    have hpos : 0 < ‖WithLp.toLp 2 q.2.1‖ := hR.trans (hmem q.2)
    have h0 : (0 : ℝ) ≤ (1 - (q.1 : ℝ)) + q.1 * (2 * R) * ‖WithLp.toLp 2 q.2.1‖⁻¹ :=
      add_nonneg (sub_nonneg.2 q.1.2.2)
        (mul_nonneg (mul_nonneg q.1.2.1 (by linarith)) (inv_nonneg.2 hpos.le))
    change ‖((1 - (q.1 : ℝ)) + q.1 * (2 * R) * ‖WithLp.toLp 2 q.2.1‖⁻¹) •
      WithLp.toLp 2 q.2.1‖ ≤ R at h
    rw [norm_smul, Real.norm_of_nonneg h0, add_mul, mul_assoc, inv_mul_cancel₀ hn, mul_one] at h
    exact (hcoef q.1 q.2).not_ge h
  have hgf : (ContinuousMap.id S).Homotopic (g.comp f) := by
    have hc : Continuous fun q : unitInterval × S =>
        ((1 - (q.1 : ℝ)) + q.1 * (2 * R) * ‖WithLp.toLp 2 q.2.1‖⁻¹) • q.2.1 := by
      have ht : Continuous fun q : unitInterval × S => (q.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      exact ((continuous_const.sub ht).add ((ht.mul continuous_const).mul
        ((htl.comp continuous_snd).norm.inv₀ fun q => hne q.2))).smul
          (continuous_subtype_val.comp continuous_snd)
    refine ⟨⟨⟨fun q => ⟨_, hH q⟩, hc.subtype_mk hH⟩, fun y => Subtype.ext ?_,
      fun y => Subtype.ext ?_⟩⟩
    · change ((1 - ((0 : unitInterval) : ℝ)) + (0 : unitInterval) * (2 * R) *
        ‖WithLp.toLp 2 y.1‖⁻¹) • y.1 = y.1
      rw [Set.Icc.coe_zero, sub_zero, zero_mul, zero_mul, add_zero, one_smul]
    · change ((1 - ((1 : unitInterval) : ℝ)) + (1 : unitInterval) * (2 * R) *
        ‖WithLp.toLp 2 y.1‖⁻¹) • y.1 = (2 * R) • (‖WithLp.toLp 2 y.1‖⁻¹ • y.1)
      rw [Set.Icc.coe_one, sub_self, zero_add, one_mul, smul_smul]
  let e : ContinuousMap.HomotopyEquiv S (sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1) :=
    { toFun := f
      invFun := g
      left_inv := hgf.symm
      right_inv := by rw [hfg] }
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have : Subsingleton (Homology ℤ
      (sphere (0 : EuclideanSpace ℝ (Fin (2 * (m + 1) + 1))) 1) (m + 1)) :=
    Novikov.HomotopySphere.subsingleton_homology_sphere (2 * m + 1) m (by omega)
  exact Novikov.HomotopySphere.subsingleton_homology_of_homotopyEquiv e (m + 1)

theorem eq_zero_of_zsmul_sphereClass (hk : 2 ≤ k) (n : ℤ) (h : n • sphereClass k = 0) :
    n = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  obtain ⟨⟨e⟩, -⟩ := Novikov.HomotopySphere.OddSurgery.exists_homology_sphere_equiv m
  have hgen : ∀ y : Homology ℤ (HandleSphere (m + 2 + 1)) (m + 2), ∃ c : ℤ,
      y = c • sphereClass (m + 2) := by
    refine Classical.epsilon_spec (p := fun z : Homology ℤ (HandleSphere (m + 2 + 1)) (m + 2) =>
      ∀ y, ∃ c : ℤ, y = c • z) ⟨e.symm 1, fun y => ⟨e y, e.injective ?_⟩⟩
    rw [map_zsmul, e.apply_symm_apply, smul_eq_mul, mul_one]
  obtain ⟨c, hc⟩ := hgen (e.symm 1)
  have h₁ : (1 : ℤ) = c * e (sphereClass (m + 2)) := by
    have h' := congrArg e hc
    rwa [e.apply_symm_apply, map_zsmul, smul_eq_mul] at h'
  have h₂ : n * e (sphereClass (m + 2)) = 0 := by
    have h' := congrArg e h
    rwa [map_zsmul, map_zero, smul_eq_mul] at h'
  refine (mul_eq_zero.1 h₂).resolve_right fun h0 => ?_
  rw [h0, mul_zero] at h₁
  exact one_ne_zero h₁

end Model

end Novikov.WallSurgery.Odd
