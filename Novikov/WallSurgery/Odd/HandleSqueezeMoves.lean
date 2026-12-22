module

public import Novikov.WallSurgery.Odd.HandleSqueezeModel

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Odd

def squeezeGate (t : ℝ) : ℝ := Real.smoothTransition ((t ^ 2 - 1) / 2)

def squeezeScale (l t : ℝ) : ℝ := l + (1 - l) * squeezeGate t

theorem contDiff_squeezeGate : ContDiff ℝ ∞ squeezeGate :=
  Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const 2)

theorem contDiff_squeezeScale (l : ℝ) : ContDiff ℝ ∞ (squeezeScale l) :=
  contDiff_const.add (contDiff_const.mul contDiff_squeezeGate)

theorem squeezeGate_nonneg (t : ℝ) : 0 ≤ squeezeGate t := Real.smoothTransition.nonneg _

theorem squeezeGate_le_one (t : ℝ) : squeezeGate t ≤ 1 := Real.smoothTransition.le_one _

theorem squeezeGate_of_abs_le {t : ℝ} (ht : |t| ≤ 1) : squeezeGate t = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h : t ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one t).2 ht
  linarith

theorem squeezeGate_of_three_le {t : ℝ} (ht : 3 ≤ t ^ 2) : squeezeGate t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem squeezeScale_pos {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (t : ℝ) : 0 < squeezeScale l t :=
  add_pos_of_pos_of_nonneg hl (mul_nonneg (sub_nonneg.2 hl1) (squeezeGate_nonneg t))

theorem monotone_mul_squeezeGate : Monotone fun t => t * squeezeGate t := by
  have hg : ∀ {a b : ℝ}, a ^ 2 ≤ b ^ 2 → squeezeGate a ≤ squeezeGate b := fun h =>
    Real.smoothTransition.monotone (by linarith)
  intro a b hab
  change a * squeezeGate a ≤ b * squeezeGate b
  rcases le_total 0 a with ha | ha
  · exact mul_le_mul hab (hg (pow_le_pow_left₀ ha hab 2)) (squeezeGate_nonneg a) (ha.trans hab)
  rcases le_total b 0 with hb | hb
  · have h : squeezeGate b ≤ squeezeGate a := hg (by nlinarith)
    have h' := mul_le_mul (neg_le_neg hab) h (squeezeGate_nonneg b) (neg_nonneg.2 ha)
    linarith
  · exact (mul_nonpos_of_nonpos_of_nonneg ha (squeezeGate_nonneg a)).trans
      (mul_nonneg hb (squeezeGate_nonneg b))

theorem strictMono_squeeze {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) :
    StrictMono fun t => squeezeScale l t * t := by
  have e : (fun t => squeezeScale l t * t) = fun t => l * t + (1 - l) * (t * squeezeGate t) :=
    funext fun t => by
      unfold squeezeScale
      ring
  rw [e]
  exact (strictMono_id.const_mul hl).add_monotone
    (monotone_mul_squeezeGate.const_mul (sub_nonneg.2 hl1))

theorem squeeze_derivative_pos {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (t : ℝ) :
    0 < squeezeScale l t + t * deriv (squeezeScale l) t := by
  have hs : HasDerivAt (squeezeScale l) (deriv (squeezeScale l) t) t :=
    ((contDiff_squeezeScale l).differentiable (by simp) t).hasDerivAt
  have h₁ : HasDerivAt (fun t => squeezeScale l t * t)
      (deriv (squeezeScale l) t * t + squeezeScale l t * 1) t := hs.mul (hasDerivAt_id t)
  have hm : Monotone fun t => squeezeScale l t * t - l * t := by
    have e : (fun t => squeezeScale l t * t - l * t) = fun t => (1 - l) * (t * squeezeGate t) :=
      funext fun t => by
        unfold squeezeScale
        ring
    rw [e]
    exact monotone_mul_squeezeGate.const_mul (sub_nonneg.2 hl1)
  have h₂ : HasDerivAt (fun t => squeezeScale l t * t - l * t)
      (deriv (squeezeScale l) t * t + squeezeScale l t * 1 - l * 1) t :=
    h₁.sub ((hasDerivAt_id t).const_mul l)
  have h₃ := hm.deriv_nonneg (x := t)
  rw [h₂.deriv] at h₃
  linarith

variable (k : ℕ)

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "S" => HandleSphere (k + 1)

local notation "e₀" => (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (k + 1)))

def squeezeFibre (p : F₁ × F₂) : F₁ × F₂ :=
  (p.1, (√(1 + (1 - squeezeGate (p.1 0)) * ‖p.2‖ ^ 2))⁻¹ • p.2)

def squeezeRadial (l : ℝ) (p : F₁ × F₂) : F₁ × F₂ :=
  (squeezeScale l (p.1 0) • p.1, squeezeScale l (p.1 0) • p.2)

def handleSqueeze (l : ℝ) (p : F₁ × F₂) : F₁ × F₂ := squeezeRadial k l (squeezeFibre k p)

theorem squeezeFibre_radicand (p : F₁ × F₂) :
    0 < 1 + (1 - squeezeGate (p.1 0)) * ‖p.2‖ ^ 2 :=
  add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (sub_nonneg.2 (squeezeGate_le_one _)) (sq_nonneg _))

theorem contDiff_gate_fst : ContDiff ℝ ∞ fun p : F₁ × F₂ => squeezeGate (p.1 0) :=
  contDiff_squeezeGate.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (k + 1))).contDiff.comp contDiff_fst)

theorem contDiff_squeezeFibre : ContDiff ℝ ∞ (squeezeFibre k) := by
  have h : ContDiff ℝ ∞ fun p : F₁ × F₂ => 1 + (1 - squeezeGate (p.1 0)) * ‖p.2‖ ^ 2 :=
    contDiff_const.add ((contDiff_const.sub (contDiff_gate_fst k)).mul (contDiff_snd.norm_sq ℝ))
  exact contDiff_fst.prodMk (((h.sqrt fun p => (squeezeFibre_radicand k p).ne').inv fun p =>
    (Real.sqrt_pos.2 (squeezeFibre_radicand k p)).ne').smul contDiff_snd)

def squeezeFibreInv (p : F₁ × F₂) : F₁ × F₂ :=
  (p.1, (√(1 - (1 - squeezeGate (p.1 0)) * ‖p.2‖ ^ 2))⁻¹ • p.2)

theorem squeezeFibre_inverse_radicand (p : F₁ × F₂) :
    1 - (1 - squeezeGate ((squeezeFibre k p).1 0)) * ‖(squeezeFibre k p).2‖ ^ 2 =
      (1 + (1 - squeezeGate (p.1 0)) * ‖p.2‖ ^ 2)⁻¹ := by
  have h := squeezeFibre_radicand k p
  change 1 - (1 - squeezeGate (p.1 0)) *
    ‖(√(1 + (1 - squeezeGate (p.1 0)) * ‖p.2‖ ^ 2))⁻¹ • p.2‖ ^ 2 = _
  rw [norm_smul, mul_pow, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), inv_pow,
    Real.sq_sqrt h.le]
  field_simp
  ring

theorem squeezeFibreInv_squeezeFibre (p : F₁ × F₂) :
    squeezeFibreInv k (squeezeFibre k p) = p := by
  have h := squeezeFibre_radicand k p
  refine Prod.ext rfl ?_
  change (√(1 - (1 - squeezeGate ((squeezeFibre k p).1 0)) * ‖(squeezeFibre k p).2‖ ^ 2))⁻¹ •
    ((√(1 + (1 - squeezeGate (p.1 0)) * ‖p.2‖ ^ 2))⁻¹ • p.2) = p.2
  rw [squeezeFibre_inverse_radicand, Real.sqrt_inv, inv_inv, smul_smul,
    mul_inv_cancel₀ (Real.sqrt_pos.2 h).ne', one_smul]

theorem injective_squeezeFibre : Injective (squeezeFibre k) :=
  LeftInverse.injective (squeezeFibreInv_squeezeFibre k)

theorem injective_fderiv_squeezeFibre (p : F₁ × F₂) : Injective (fderiv ℝ (squeezeFibre k) p) := by
  set q := squeezeFibre k p with hq
  have hpos : 0 < 1 - (1 - squeezeGate (q.1 0)) * ‖q.2‖ ^ 2 := by
    rw [hq, squeezeFibre_inverse_radicand]
    exact inv_pos.2 (squeezeFibre_radicand k p)
  have h : ContDiffAt ℝ ∞ (fun q : F₁ × F₂ => 1 - (1 - squeezeGate (q.1 0)) * ‖q.2‖ ^ 2) q :=
    (contDiff_const.sub ((contDiff_const.sub (contDiff_gate_fst k)).mul
      (contDiff_snd.norm_sq ℝ))).contDiffAt
  have hG : ContDiffAt ℝ ∞ (squeezeFibreInv k) q :=
    contDiffAt_fst.prodMk (((h.sqrt hpos.ne').inv (Real.sqrt_pos.2 hpos).ne').smul contDiffAt_snd)
  have h₁ := (hG.differentiableAt (by simp)).hasFDerivAt.comp p
    ((contDiff_squeezeFibre k).differentiable (by simp) p).hasFDerivAt
  have e : squeezeFibreInv k ∘ squeezeFibre k = id := funext (squeezeFibreInv_squeezeFibre k)
  rw [e] at h₁
  have h₂ := h₁.unique (hasFDerivAt_id p)
  intro x y hxy
  have hx := DFunLike.congr_fun h₂ x
  have hy := DFunLike.congr_fun h₂ y
  rw [ContinuousLinearMap.comp_apply] at hx hy
  rw [hxy] at hx
  exact hx.symm.trans hy

theorem contDiff_squeezeRadial (l : ℝ) : ContDiff ℝ ∞ (squeezeRadial k l) := by
  have h : ContDiff ℝ ∞ fun p : F₁ × F₂ => squeezeScale l (p.1 0) :=
    (contDiff_squeezeScale l).comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (k + 1))).contDiff.comp contDiff_fst)
  exact (h.smul contDiff_fst).prodMk (h.smul contDiff_snd)

theorem injective_squeezeRadial {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) :
    Injective (squeezeRadial k l) := by
  intro p q h
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  change squeezeScale l (p.1 0) • p.1 = squeezeScale l (q.1 0) • q.1 at h₁
  change squeezeScale l (p.1 0) • p.2 = squeezeScale l (q.1 0) • q.2 at h₂
  have h0 : p.1 0 = q.1 0 :=
    (strictMono_squeeze hl hl1).injective (congrArg (fun v : F₁ => v 0) h₁)
  rw [h0] at h₁ h₂
  have hne := (squeezeScale_pos hl hl1 (q.1 0)).ne'
  exact Prod.ext (smul_right_injective F₁ hne h₁) (smul_right_injective F₂ hne h₂)

theorem injective_fderiv_squeezeRadial {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (p : F₁ × F₂) :
    Injective (fderiv ℝ (squeezeRadial k l) p) := by
  set P : F₁ × F₂ →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (k + 1))).comp
    (ContinuousLinearMap.fst ℝ F₁ F₂) with hP
  have hs : HasDerivAt (squeezeScale l) (deriv (squeezeScale l) (p.1 0)) (p.1 0) :=
    ((contDiff_squeezeScale l).differentiable (by simp) _).hasDerivAt
  have hf : HasFDerivAt (fun q : F₁ × F₂ => q.1 0) P p := P.hasFDerivAt
  have hm : HasFDerivAt (fun q : F₁ × F₂ => squeezeScale l (q.1 0))
      (deriv (squeezeScale l) (p.1 0) • P) p :=
    HasDerivAt.comp_hasFDerivAt (f := fun q : F₁ × F₂ => q.1 0) p hs hf
  have h₁ : HasFDerivAt (squeezeRadial k l)
      ((squeezeScale l (p.1 0) • ContinuousLinearMap.fst ℝ F₁ F₂ +
        (deriv (squeezeScale l) (p.1 0) • P).smulRight p.1).prod
      (squeezeScale l (p.1 0) • ContinuousLinearMap.snd ℝ F₁ F₂ +
        (deriv (squeezeScale l) (p.1 0) • P).smulRight p.2)) p :=
    (hm.smul hasFDerivAt_fst).prodMk (hm.smul hasFDerivAt_snd)
  rw [h₁.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨u, v⟩ := x
  obtain ⟨hu, hv⟩ := Prod.ext_iff.1 hx
  change squeezeScale l (p.1 0) • u + (deriv (squeezeScale l) (p.1 0) * u 0) • p.1 = 0 at hu
  change squeezeScale l (p.1 0) • v + (deriv (squeezeScale l) (p.1 0) * u 0) • p.2 = 0 at hv
  have hne := (squeezeScale_pos hl hl1 (p.1 0)).ne'
  have h0 : u 0 = 0 := by
    have h := congrArg (fun w : F₁ => w 0) hu
    change squeezeScale l (p.1 0) * u 0 + deriv (squeezeScale l) (p.1 0) * u 0 * p.1 0 = 0 at h
    have h' : (squeezeScale l (p.1 0) + p.1 0 * deriv (squeezeScale l) (p.1 0)) * u 0 = 0 := by
      linear_combination h
    exact (mul_eq_zero.1 h').resolve_left (squeeze_derivative_pos hl hl1 _).ne'
  rw [h0, mul_zero, zero_smul, add_zero] at hu hv
  exact Prod.ext ((smul_eq_zero.1 hu).resolve_left hne) ((smul_eq_zero.1 hv).resolve_left hne)

theorem contDiff_squeeze (l : ℝ) : ContDiff ℝ ∞ (handleSqueeze k l) :=
  (contDiff_squeezeRadial k l).comp (contDiff_squeezeFibre k)

theorem injective_squeeze {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) : Injective (handleSqueeze k l) :=
  (injective_squeezeRadial k hl hl1).comp (injective_squeezeFibre k)

theorem isLocalDiffeomorph_squeeze {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) :
    IsLocalDiffeomorph 𝓘(ℝ, F₁ × F₂) 𝓘(ℝ, F₁ × F₂) ∞ (handleSqueeze k l) := fun p => by
  refine Novikov.EndCollar.isLocalDiffeomorphAt_of_injective_fderiv rfl isOpen_univ
    (contDiff_squeeze k l).contDiffOn (mem_univ p) ?_
  have h := (((contDiff_squeezeRadial k l).differentiable (by simp)
    (squeezeFibre k p)).hasFDerivAt).comp p
    ((contDiff_squeezeFibre k).differentiable (by simp) p).hasFDerivAt
  change HasFDerivAt (handleSqueeze k l) _ p at h
  rw [h.fderiv]
  exact (injective_fderiv_squeezeRadial k hl hl1 _).comp (injective_fderiv_squeezeFibre k p)

theorem squeeze_fst_zero (l : ℝ) (p : F₁ × F₂) :
    (handleSqueeze k l p).1 0 = squeezeScale l (p.1 0) * p.1 0 := rfl

theorem squeeze_of_three_le (l : ℝ) {p : F₁ × F₂} (hp : 3 ≤ p.1 0 ^ 2) : handleSqueeze k l p = p := by
  have hg := squeezeGate_of_three_le hp
  have h₁ : squeezeFibre k p = p := by
    refine Prod.ext rfl ?_
    change (√(1 + (1 - squeezeGate (p.1 0)) * ‖p.2‖ ^ 2))⁻¹ • p.2 = p.2
    rw [hg, sub_self, zero_mul, add_zero, Real.sqrt_one, inv_one, one_smul]
  have h₂ : squeezeScale l (p.1 0) = 1 := by
    rw [squeezeScale, hg, mul_one, add_sub_cancel]
  rw [handleSqueeze, h₁]
  change (squeezeScale l (p.1 0) • p.1, squeezeScale l (p.1 0) • p.2) = p
  rw [h₂, one_smul, one_smul]

theorem norm_squeeze_le {l : ℝ} (hl : 0 ≤ l) {p : F₁ × F₂} (h0 : |p.1 0| ≤ 1) {R : ℝ}
    (hR : 1 ≤ R) (hp : ‖p.1‖ ≤ R) : ‖handleSqueeze k l p‖ ≤ l * R := by
  have hg := squeezeGate_of_abs_le h0
  have hs : squeezeScale l (p.1 0) = l := by rw [squeezeScale, hg, mul_zero, add_zero]
  have hy : ‖(√(1 + (1 - squeezeGate (p.1 0)) * ‖p.2‖ ^ 2))⁻¹ • p.2‖ ≤ 1 := by
    have h := norm_ballSquash_lt_one p.2
    rw [hg, sub_zero, one_mul]
    exact h.le
  have e : handleSqueeze k l p =
      (l • p.1, l • ((√(1 + (1 - squeezeGate (p.1 0)) * ‖p.2‖ ^ 2))⁻¹ • p.2)) := by
    change (squeezeScale l (p.1 0) • p.1, squeezeScale l (p.1 0) •
      ((√(1 + (1 - squeezeGate (p.1 0)) * ‖p.2‖ ^ 2))⁻¹ • p.2)) = _
    rw [hs]
  rw [e, Prod.norm_def]
  refine max_le ?_ ?_
  · change ‖l • p.1‖ ≤ l * R
    rw [norm_smul, Real.norm_of_nonneg hl]
    exact mul_le_mul_of_nonneg_left hp hl
  · change ‖l • ((√(1 + (1 - squeezeGate (p.1 0)) * ‖p.2‖ ^ 2))⁻¹ • p.2)‖ ≤ l * R
    rw [norm_smul, Real.norm_of_nonneg hl]
    exact mul_le_mul_of_nonneg_left (hy.trans hR) hl

end Novikov.WallSurgery.Odd
