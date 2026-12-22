module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.Order.Round
public import Mathlib.Topology.Algebra.Order.Floor

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

namespace Novikov

def NearInteger {m : ℕ} (η : ℝ) (x : Fin m → ℝ) : Prop :=
  ∃ i, |x i - round (x i)| ≤ η

def IsLatticePeriodic {m : ℕ} {Y : Type*} (f : (Fin m → ℝ) → Y) : Prop :=
  ∀ (x : Fin m → ℝ) (k : Fin m → ℤ), f (x + fun i => (k i : ℝ)) = f x

theorem IsLatticePeriodic.exists_mem_Icc {m : ℕ} {Y : Type*} {f : (Fin m → ℝ) → Y}
    (hf : IsLatticePeriodic f) (x : Fin m → ℝ) :
    ∃ y ∈ Icc (0 : Fin m → ℝ) 1, f x = f y ∧ ∀ η, NearInteger η x → NearInteger η y := by
  refine ⟨fun i => Int.fract (x i), ⟨fun i => Int.fract_nonneg _,
    fun i => (Int.fract_lt_one _).le⟩, ?_, ?_⟩
  · have h : x = (fun i => Int.fract (x i)) + fun i => ((⌊x i⌋ : ℤ) : ℝ) :=
      funext fun i => (Int.fract_add_floor (x i)).symm
    conv_lhs => rw [h]
    exact hf _ _
  · rintro η ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have h : Int.fract (x i) - round (Int.fract (x i)) = x i - round (x i) := by
      rw [← Int.self_sub_floor, round_sub_intCast]
      push_cast
      ring
    rwa [h]

theorem isClosed_nearInteger {m : ℕ} (η : ℝ) : IsClosed {x : Fin m → ℝ | NearInteger η x} := by
  have h : {x : Fin m → ℝ | NearInteger η x} = ⋃ i, {x : Fin m → ℝ | |x i - round (x i)| ≤ η} := by
    ext x
    simp [NearInteger]
  rw [h]
  refine isClosed_iUnion_of_finite fun i => ?_
  have hc : Continuous fun t : ℝ => |t - round t| := by
    have h : (fun t : ℝ => |t - round t|) = fun t => min (Int.fract t) (1 - Int.fract t) :=
      funext abs_sub_round_eq_min
    rw [h]
    refine ContinuousOn.comp_fract'' (f := fun t : ℝ => min t (1 - t)) ?_ (by simp)
    exact (continuous_id.min (continuous_const.sub continuous_id)).continuousOn
  exact isClosed_le (hc.comp (continuous_apply i)) continuous_const

theorem exists_pos_le_of_lattice {m : ℕ} {η : ℝ} {f : (Fin m → ℝ) → ℝ} (hf : Continuous f)
    (hp : IsLatticePeriodic f) (h : ∀ x, NearInteger η x → 0 < f x) :
    ∃ c > 0, ∀ x, NearInteger η x → c ≤ f x := by
  have hK : IsCompact (Icc (0 : Fin m → ℝ) 1 ∩ {x | NearInteger η x}) :=
    isCompact_Icc.inter_right (isClosed_nearInteger η)
  obtain ⟨c, hc, hcf⟩ := hK.exists_forall_le' hf.continuousOn (a := 0) fun x hx => h x hx.2
  refine ⟨c, hc, fun x hx => ?_⟩
  obtain ⟨y, hy, hfy, hny⟩ := hp.exists_mem_Icc x
  rw [hfy]
  exact hcf y ⟨hy, hny η hx⟩

theorem exists_le_of_lattice {m : ℕ} {f : (Fin m → ℝ) → ℝ} (hf : Continuous f)
    (hp : IsLatticePeriodic f) : ∃ C, ∀ x, f x ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : Fin m → ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨C, fun x => ?_⟩
  obtain ⟨y, hy, hfy, -⟩ := hp.exists_mem_Icc x
  rw [hfy]
  exact (le_abs_self _).trans (hC y hy)

structure TorusImmersion (m : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  map : (Fin m → ℝ) → V
  normal : (Fin m → ℝ) → V
  direction : V
  axis : V
  radius : ℝ
  contDiff_map : ContDiff ℝ ∞ map
  contDiff_normal : ContDiff ℝ ∞ normal
  periodic_map : IsLatticePeriodic map
  periodic_normal : IsLatticePeriodic normal
  norm_normal : ∀ x, ‖normal x‖ = 1
  inner_normal_fderiv : ∀ x z, ⟪normal x, fderiv ℝ map x z⟫ = 0
  injective_fderiv : ∀ x, Function.Injective (fderiv ℝ map x)
  norm_direction : ‖direction‖ = 1
  norm_axis : ‖axis‖ = 1
  inner_direction_axis : ⟪direction, axis⟫ = 0
  inner_map_axis_pos : ∀ x, 0 < ⟪map x, axis⟫
  radius_pos : 0 < radius
  inner_normal_direction_pos : ∀ x, NearInteger radius x → 0 < ⟪normal x, direction⟫

namespace TorusImmersion

variable {m : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def wave (c κ θ : ℝ) : ℝ :=
  c * Real.sin (2 * Real.pi * θ) / Real.sqrt (Real.sin (2 * Real.pi * θ) ^ 2 + κ ^ 2)

def waveDeriv (c κ θ : ℝ) : ℝ :=
  c * κ ^ 2 * (2 * Real.pi) * Real.cos (2 * Real.pi * θ) /
    Real.sqrt (Real.sin (2 * Real.pi * θ) ^ 2 + κ ^ 2) ^ 3

theorem contDiff_wave (c : ℝ) {κ : ℝ} (hκ : κ ≠ 0) : ContDiff ℝ ∞ (wave c κ) := by
  have h : ∀ θ, Real.sin (2 * Real.pi * θ) ^ 2 + κ ^ 2 ≠ 0 := fun θ =>
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)).ne'
  have hs : ContDiff ℝ ∞ fun θ => Real.sin (2 * Real.pi * θ) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  refine (contDiff_const.mul hs).div (((hs.pow 2).add contDiff_const).sqrt h) fun θ => ?_
  exact (Real.sqrt_pos.mpr
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity))).ne'

theorem hasDerivAt_wave (c : ℝ) {κ : ℝ} (hκ : κ ≠ 0) (θ : ℝ) :
    HasDerivAt (wave c κ) (waveDeriv c κ θ) θ := by
  have hp : 0 < Real.sin (2 * Real.pi * θ) ^ 2 + κ ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)
  have hr := Real.sqrt_pos.mpr hp
  have h1 : HasDerivAt (fun θ => 2 * Real.pi * θ) (2 * Real.pi) θ := by
    simpa using (hasDerivAt_id θ).const_mul (2 * Real.pi)
  have hs := h1.sin
  have hq := (((hs.pow 2).add_const (κ ^ 2)).sqrt hp.ne')
  have h := (hs.const_mul c).div hq hr.ne'
  refine h.congr_deriv ?_
  unfold waveDeriv
  set S := Real.sin (2 * Real.pi * θ) with hS
  set C := Real.cos (2 * Real.pi * θ) with hC
  set R := Real.sqrt (S ^ 2 + κ ^ 2) with hR
  have hR2 : R ^ 2 = S ^ 2 + κ ^ 2 := Real.sq_sqrt hp.le
  simp only [Pi.pow_apply, ← hS, ← hR]
  field_simp
  rw [hR2]
  ring

theorem abs_wave_le {c : ℝ} (hc : 0 ≤ c) {κ : ℝ} (hκ : κ ≠ 0) (θ : ℝ) : |wave c κ θ| ≤ c := by
  have hp : 0 < Real.sin (2 * Real.pi * θ) ^ 2 + κ ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)
  have hr := Real.sqrt_pos.mpr hp
  have h : |Real.sin (2 * Real.pi * θ)| ≤ Real.sqrt (Real.sin (2 * Real.pi * θ) ^ 2 + κ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  rw [wave, abs_div, abs_mul, abs_of_nonneg hc, abs_of_pos hr, div_le_iff₀ hr]
  exact mul_le_mul_of_nonneg_left h hc

theorem wave_add_intCast (c κ θ : ℝ) (k : ℤ) : wave c κ (θ + k) = wave c κ θ := by
  have h : 2 * Real.pi * (θ + k) = 2 * Real.pi * θ + k * (2 * Real.pi) := by ring
  rw [wave, wave, h, Real.sin_add_int_mul_two_pi]

variable (D : TorusImmersion m V)

def height (x : Fin m → ℝ) : ℝ := ⟪D.map x, D.axis⟫

def init (y : Fin (m + 1) → ℝ) : Fin m → ℝ := fun i => y i.castSucc

def initL (m : ℕ) : (Fin (m + 1) → ℝ) →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.castSucc

def lift (z : V) (t : ℝ) : WithLp 2 (V × ℝ) := WithLp.toLp 2 (z, t)

def liftL (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    (V × ℝ) →L[ℝ] WithLp 2 (V × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V ℝ).symm.toContinuousLinearMap

theorem inner_lift (z z' : V) (t t' : ℝ) : ⟪lift z t, lift z' t'⟫ = ⟪z, z'⟫ + t * t' := by
  rw [lift, lift, WithLp.prod_inner_apply]
  simp [mul_comm]

def rotate (c s : ℝ) (z : V) : WithLp 2 (V × ℝ) :=
  lift (z + (⟪z, D.axis⟫ * (c - 1)) • D.axis) (⟪z, D.axis⟫ * s)

def tangent (c s : ℝ) : WithLp 2 (V × ℝ) := lift (-(s • D.axis)) c

theorem inner_axis_axis : ⟪D.axis, D.axis⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, D.norm_axis, one_pow]

theorem inner_rotate_rotate {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (z z' : V) :
    ⟪D.rotate c s z, D.rotate c s z'⟫ = ⟪z, z'⟫ := by
  have h1 : ⟪D.axis, z'⟫ = ⟪z', D.axis⟫ := real_inner_comm _ _
  rw [rotate, rotate, inner_lift]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    D.inner_axis_axis, h1]
  linear_combination (⟪z, D.axis⟫ * ⟪z', D.axis⟫) * h

theorem inner_rotate_tangent {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (z : V) :
    ⟪D.rotate c s z, D.tangent c s⟫ = 0 := by
  rw [rotate, tangent, inner_lift]
  simp only [inner_add_left, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
    D.inner_axis_axis]
  linear_combination (⟪z, D.axis⟫ * 0) * h

theorem inner_tangent_tangent {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    ⟪D.tangent c s, D.tangent c s⟫ = 1 := by
  rw [tangent, inner_lift]
  simp only [inner_neg_left, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
    D.inner_axis_axis]
  linear_combination h

def cosθ (y : Fin (m + 1) → ℝ) : ℝ := Real.cos (2 * Real.pi * y (Fin.last m))

def sinθ (y : Fin (m + 1) → ℝ) : ℝ := Real.sin (2 * Real.pi * y (Fin.last m))

theorem cos_sq_add_sin_sq' (y : Fin (m + 1) → ℝ) : cosθ y ^ 2 + sinθ y ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq _

def pushed (c κ : ℝ) (y : Fin (m + 1) → ℝ) : V :=
  D.map (init y) + wave c κ (y (Fin.last m)) • D.normal (init y)

def newMap (c κ b : ℝ) (y : Fin (m + 1) → ℝ) : WithLp 2 (V × ℝ) :=
  D.rotate (cosθ y) (sinθ y) (D.pushed c κ y) + lift (b • D.axis) 0

def newConormal (c κ : ℝ) (y : Fin (m + 1) → ℝ) : WithLp 2 (V × ℝ) :=
  ⟪D.pushed c κ y, D.axis⟫ • D.rotate (cosθ y) (sinθ y) (D.normal (init y)) -
    (waveDeriv c κ (y (Fin.last m)) / (2 * Real.pi)) • D.tangent (cosθ y) (sinθ y)

theorem contDiff_init : ContDiff ℝ ∞ (init (m := m)) :=
  (initL m).contDiff

theorem init_add_intCast (y : Fin (m + 1) → ℝ) (k : Fin (m + 1) → ℤ) :
    init (y + fun i => (k i : ℝ)) = init y + fun i => (k i.castSucc : ℝ) := rfl

theorem contDiff_rotate {c s : (Fin (m + 1) → ℝ) → ℝ} {z : (Fin (m + 1) → ℝ) → V}
    (hc : ContDiff ℝ ∞ c) (hs : ContDiff ℝ ∞ s) (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ fun y => D.rotate (c y) (s y) (z y) := by
  have h : ContDiff ℝ ∞ fun y => ⟪z y, D.axis⟫ := hz.inner ℝ contDiff_const
  exact (liftL V).contDiff.comp
    ((hz.add ((h.mul (hc.sub contDiff_const)).smul contDiff_const)).prodMk (h.mul hs))

theorem contDiff_cosθ : ContDiff ℝ ∞ (cosθ (m := m)) :=
  Real.contDiff_cos.comp (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin (m + 1) => ℝ) (Fin.last m)))

theorem contDiff_sinθ : ContDiff ℝ ∞ (sinθ (m := m)) :=
  Real.contDiff_sin.comp (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin (m + 1) => ℝ) (Fin.last m)))

theorem contDiff_pushed (c : ℝ) {κ : ℝ} (hκ : κ ≠ 0) : ContDiff ℝ ∞ (D.pushed c κ) :=
  (D.contDiff_map.comp contDiff_init).add
    (((contDiff_wave c hκ).comp (contDiff_apply ℝ (fun _ : Fin (m + 1) => ℝ) (Fin.last m))).smul
      (D.contDiff_normal.comp contDiff_init))

theorem contDiff_newMap (c : ℝ) {κ : ℝ} (hκ : κ ≠ 0) (b : ℝ) :
    ContDiff ℝ ∞ (D.newMap c κ b) :=
  (D.contDiff_rotate contDiff_cosθ contDiff_sinθ (D.contDiff_pushed c hκ)).add contDiff_const

theorem contDiff_newConormal (c : ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    ContDiff ℝ ∞ (D.newConormal c κ) := by
  have h1 : ContDiff ℝ ∞ fun y => ⟪D.pushed c κ y, D.axis⟫ :=
    (D.contDiff_pushed c hκ).inner ℝ contDiff_const
  have h2 := D.contDiff_rotate (contDiff_cosθ (m := m)) contDiff_sinθ
    (D.contDiff_normal.comp contDiff_init)
  have h3 : ContDiff ℝ ∞ fun y : Fin (m + 1) → ℝ => waveDeriv c κ (y (Fin.last m)) := by
    have hw : ContDiff ℝ ∞ (waveDeriv c κ) := by
      have h := (contDiff_infty_iff_deriv.mp (contDiff_wave c hκ)).2
      have he : deriv (wave c κ) = waveDeriv c κ :=
        funext fun θ => (hasDerivAt_wave c hκ θ).deriv
      rwa [he] at h
    exact hw.comp (contDiff_apply ℝ (fun _ : Fin (m + 1) => ℝ) (Fin.last m))
  have h4 : ContDiff ℝ ∞ fun y : Fin (m + 1) → ℝ => D.tangent (cosθ y) (sinθ y) :=
    (liftL V).contDiff.comp ((contDiff_sinθ.smul contDiff_const).neg.prodMk contDiff_cosθ)
  exact (h1.smul h2).sub ((h3.div_const _).smul h4)

theorem cosθ_add_intCast (y : Fin (m + 1) → ℝ) (k : Fin (m + 1) → ℤ) :
    cosθ (y + fun i => (k i : ℝ)) = cosθ y := by
  have h : 2 * Real.pi * (y (Fin.last m) + k (Fin.last m)) =
      2 * Real.pi * y (Fin.last m) + k (Fin.last m) * (2 * Real.pi) := by ring
  change Real.cos (2 * Real.pi * (y (Fin.last m) + k (Fin.last m))) = _
  rw [h, Real.cos_add_int_mul_two_pi]
  rfl

theorem sinθ_add_intCast (y : Fin (m + 1) → ℝ) (k : Fin (m + 1) → ℤ) :
    sinθ (y + fun i => (k i : ℝ)) = sinθ y := by
  have h : 2 * Real.pi * (y (Fin.last m) + k (Fin.last m)) =
      2 * Real.pi * y (Fin.last m) + k (Fin.last m) * (2 * Real.pi) := by ring
  change Real.sin (2 * Real.pi * (y (Fin.last m) + k (Fin.last m))) = _
  rw [h, Real.sin_add_int_mul_two_pi]
  rfl

theorem waveDeriv_add_intCast (c κ θ : ℝ) (k : ℤ) : waveDeriv c κ (θ + k) = waveDeriv c κ θ := by
  have h : 2 * Real.pi * (θ + k) = 2 * Real.pi * θ + k * (2 * Real.pi) := by ring
  rw [waveDeriv, waveDeriv, h, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

theorem pushed_add_intCast (c κ : ℝ) (y : Fin (m + 1) → ℝ) (k : Fin (m + 1) → ℤ) :
    D.pushed c κ (y + fun i => (k i : ℝ)) = D.pushed c κ y := by
  have h : (y + fun i => (k i : ℝ)) (Fin.last m) = y (Fin.last m) + k (Fin.last m) := rfl
  rw [pushed, pushed, init_add_intCast, D.periodic_map _ (fun i => k i.castSucc),
    D.periodic_normal _ (fun i => k i.castSucc), h, wave_add_intCast]

theorem periodic_newMap (c κ b : ℝ) : IsLatticePeriodic (D.newMap c κ b) := by
  intro y k
  rw [newMap, newMap, cosθ_add_intCast, sinθ_add_intCast, pushed_add_intCast]

theorem periodic_newConormal (c κ : ℝ) : IsLatticePeriodic (D.newConormal c κ) := by
  intro y k
  have h : (y + fun i => (k i : ℝ)) (Fin.last m) = y (Fin.last m) + k (Fin.last m) := rfl
  rw [newConormal, newConormal, cosθ_add_intCast, sinθ_add_intCast, pushed_add_intCast,
    init_add_intCast, D.periodic_normal _ (fun i => k i.castSucc), h, waveDeriv_add_intCast]

theorem norm_newConormal_sq (c κ : ℝ) (y : Fin (m + 1) → ℝ) :
    ‖D.newConormal c κ y‖ ^ 2 = ⟪D.pushed c κ y, D.axis⟫ ^ 2 +
      (waveDeriv c κ (y (Fin.last m)) / (2 * Real.pi)) ^ 2 := by
  have h := cos_sq_add_sin_sq' (m := m) y
  have hn : ⟪D.normal (init y), D.normal (init y)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, D.norm_normal, one_pow]
  have h1 := D.inner_rotate_tangent h (D.normal (init y))
  have h2 : ⟪D.tangent (cosθ y) (sinθ y),
      D.rotate (cosθ y) (sinθ y) (D.normal (init y))⟫ = 0 := by
    rw [real_inner_comm, h1]
  rw [← real_inner_self_eq_norm_sq, newConormal]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    D.inner_rotate_rotate h, D.inner_tangent_tangent h, hn, h1, h2]
  ring

theorem hasFDerivAt_pushed (c : ℝ) {κ : ℝ} (hκ : κ ≠ 0) (y : Fin (m + 1) → ℝ) :
    HasFDerivAt (D.pushed c κ)
      ((fderiv ℝ D.map (init y)).comp (initL m) +
        (wave c κ (y (Fin.last m)) • (fderiv ℝ D.normal (init y)).comp (initL m) +
          (waveDeriv c κ (y (Fin.last m)) •
            ContinuousLinearMap.proj (R := ℝ) (Fin.last m)).smulRight (D.normal (init y)))) y := by
  have hi : HasFDerivAt (init (m := m)) (initL m) y := (initL m).hasFDerivAt
  have hF : HasFDerivAt D.map (fderiv ℝ D.map (init y)) (init y) :=
    (D.contDiff_map.differentiable (by simp) _).hasFDerivAt
  have hN : HasFDerivAt D.normal (fderiv ℝ D.normal (init y)) (init y) :=
    (D.contDiff_normal.differentiable (by simp) _).hasFDerivAt
  have hw : HasFDerivAt (fun y : Fin (m + 1) → ℝ => wave c κ (y (Fin.last m)))
      (waveDeriv c κ (y (Fin.last m)) • ContinuousLinearMap.proj (R := ℝ) (Fin.last m)) y :=
    (hasDerivAt_wave c hκ _).comp_hasFDerivAt y (hasFDerivAt_apply (Fin.last m) y)
  exact (hF.comp y hi).add (hw.smul (hN.comp y hi))

theorem inner_normal_fderiv_normal (x z : Fin m → ℝ) :
    ⟪D.normal x, fderiv ℝ D.normal x z⟫ = 0 := by
  have h : HasFDerivAt D.normal (fderiv ℝ D.normal x) x :=
    (D.contDiff_normal.differentiable (by simp) _).hasFDerivAt
  have h1 := h.norm_sq
  have h2 : (fun x => ‖D.normal x‖ ^ 2) = fun _ => (1 : ℝ) := by
    funext x
    rw [D.norm_normal, one_pow]
  rw [h2] at h1
  have h3 := h1.unique (hasFDerivAt_const (1 : ℝ) x)
  have h4 := DFunLike.congr_fun h3 z
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, zero_apply, nsmul_eq_mul,
    Nat.cast_ofNat, mul_eq_zero] at h4
  exact h4.resolve_left two_ne_zero

def spatialDeriv (c κ : ℝ) (y : Fin (m + 1) → ℝ) (z : Fin m → ℝ) : V :=
  fderiv ℝ D.map (init y) z +
    wave c κ (y (Fin.last m)) • fderiv ℝ D.normal (init y) z

theorem inner_normal_spatialDeriv (c κ : ℝ) (y : Fin (m + 1) → ℝ) (z : Fin m → ℝ) :
    ⟪D.normal (init y), D.spatialDeriv c κ y z⟫ = 0 := by
  rw [spatialDeriv, inner_add_right, real_inner_smul_right, D.inner_normal_fderiv,
    D.inner_normal_fderiv_normal, mul_zero, add_zero]

theorem fderiv_newMap_apply (c : ℝ) {κ : ℝ} (hκ : κ ≠ 0) (b : ℝ) (y z : Fin (m + 1) → ℝ) :
    fderiv ℝ (D.newMap c κ b) y z =
      D.rotate (cosθ y) (sinθ y) (D.spatialDeriv c κ y (init z) +
          (z (Fin.last m) * waveDeriv c κ (y (Fin.last m))) • D.normal (init y)) +
        (z (Fin.last m) * (2 * Real.pi) * ⟪D.pushed c κ y, D.axis⟫) •
          D.tangent (cosθ y) (sinθ y) := by
  have hp := D.hasFDerivAt_pushed c hκ y
  have hθ : HasFDerivAt (fun y : Fin (m + 1) → ℝ => 2 * Real.pi * y (Fin.last m))
      ((2 * Real.pi) • ContinuousLinearMap.proj (R := ℝ) (Fin.last m)) y :=
    (hasFDerivAt_apply (Fin.last m) y).const_mul (2 * Real.pi)
  have hc := hθ.cos
  have hs := hθ.sin
  have hh := hp.inner ℝ (hasFDerivAt_const D.axis y)
  have h1 := hp.add ((hh.mul (hc.sub_const 1)).smul (hasFDerivAt_const D.axis y))
  have h2 := hh.mul hs
  have h := ((liftL V).hasFDerivAt.comp y (h1.prodMk h2)).add
    (hasFDerivAt_const (lift (b • D.axis) 0) y)
  have he : D.newMap c κ b = fun y => liftL V
      (D.pushed c κ y + (⟪D.pushed c κ y, D.axis⟫ *
        (Real.cos (2 * Real.pi * y (Fin.last m)) - 1)) • D.axis,
        ⟪D.pushed c κ y, D.axis⟫ * Real.sin (2 * Real.pi * y (Fin.last m))) +
      lift (b • D.axis) 0 := rfl
  rw [he]
  refine (DFunLike.congr_fun h.fderiv z).trans ?_
  have hz : initL m z = init z := rfl
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, ContinuousLinearMap.proj_apply,
    zero_apply, fderivInnerCLM_apply, smul_eq_mul, Pi.mul_apply,
    inner_zero_right, smul_zero, zero_add, add_zero, hz]
  change liftL V _ = liftL V _ + _ • liftL V _
  rw [← map_smul (liftL V), ← map_add (liftL V)]
  congr 1
  refine Prod.ext ?_ ?_
  · simp only [spatialDeriv, cosθ, sinθ, Prod.fst_add, Prod.smul_fst, inner_add_left,
      real_inner_smul_left, smul_neg]
    module
  · simp only [spatialDeriv, cosθ, sinθ, Prod.snd_add, Prod.smul_snd, inner_add_left,
      real_inner_smul_left, smul_eq_mul]
    ring

theorem inner_newConormal_fderiv (c : ℝ) {κ : ℝ} (hκ : κ ≠ 0) (b : ℝ)
    (y z : Fin (m + 1) → ℝ) :
    ⟪D.newConormal c κ y, fderiv ℝ (D.newMap c κ b) y z⟫ = 0 := by
  have h := cos_sq_add_sin_sq' (m := m) y
  have hn : ⟪D.normal (init y), D.normal (init y)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, D.norm_normal, one_pow]
  have h1 := D.inner_rotate_tangent h (D.normal (init y))
  have h2 : ∀ a : V, ⟪D.tangent (cosθ y) (sinθ y), D.rotate (cosθ y) (sinθ y) a⟫ = 0 :=
    fun a => by rw [real_inner_comm, D.inner_rotate_tangent h]
  rw [D.fderiv_newMap_apply c hκ b y z, newConormal]
  simp only [inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    D.inner_rotate_rotate h, D.inner_tangent_tangent h, D.inner_normal_spatialDeriv, hn, h1, h2]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

theorem injective_fderiv_newMap (c : ℝ) {κ : ℝ} (hκ : κ ≠ 0) (b : ℝ)
    (hpos : ∀ y, 0 < ⟪D.pushed c κ y, D.axis⟫)
    (hinj : ∀ (y : Fin (m + 1) → ℝ) (z : Fin m → ℝ), D.spatialDeriv c κ y z = 0 → z = 0)
    (y : Fin (m + 1) → ℝ) : Function.Injective (fderiv ℝ (D.newMap c κ b) y) := by
  have h := cos_sq_add_sin_sq' (m := m) y
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  rw [D.fderiv_newMap_apply c hκ b y z] at hz
  have h1 := congrArg (fun a => ⟪D.tangent (cosθ y) (sinθ y), a⟫) hz
  have h2 : ∀ a : V, ⟪D.tangent (cosθ y) (sinθ y), D.rotate (cosθ y) (sinθ y) a⟫ = 0 :=
    fun a => by rw [real_inner_comm, D.inner_rotate_tangent h]
  simp only [inner_add_right, real_inner_smul_right, D.inner_tangent_tangent h, h2, zero_add,
    mul_one, inner_zero_right] at h1
  have hz0 : z (Fin.last m) = 0 := by
    have h2π : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (hpos y).ne')).resolve_right h2π
  rw [hz0, zero_mul, zero_smul, add_zero, zero_mul, zero_mul, zero_smul, add_zero] at hz
  have h3 : ⟪D.spatialDeriv c κ y (init z), D.spatialDeriv c κ y (init z)⟫ = 0 := by
    rw [← D.inner_rotate_rotate h, hz, inner_zero_left]
  have h4 := hinj y (init z) (inner_self_eq_zero.mp h3)
  funext i
  induction i using Fin.lastCases with
  | last => exact hz0
  | cast i => exact congrFun h4 i

end TorusImmersion

theorem periodic_fderiv {m : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : (Fin m → ℝ) → Y} (hf : IsLatticePeriodic f) : IsLatticePeriodic (fderiv ℝ f) := by
  intro x k
  have h : (fun y => f (y + fun i => (k i : ℝ))) = f := funext fun y => hf y k
  rw [← fderiv_comp_add_right, h]

theorem exists_lower_bound_fderiv {m : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : (Fin m → ℝ) → Y} (hf : ContDiff ℝ ∞ f) (hp : IsLatticePeriodic f)
    (hinj : ∀ x, Function.Injective (fderiv ℝ f x)) :
    ∃ c > 0, ∀ x z, c * ‖z‖ ≤ ‖fderiv ℝ f x z‖ := by
  have hd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hK : IsCompact (Icc (0 : Fin m → ℝ) 1 ×ˢ sphere (0 : Fin m → ℝ) 1) :=
    isCompact_Icc.prod (isCompact_sphere _ _)
  have hc : Continuous fun q : (Fin m → ℝ) × (Fin m → ℝ) => ‖fderiv ℝ f q.1 q.2‖ :=
    ((hd.comp continuous_fst).clm_apply continuous_snd).norm
  obtain ⟨c, hc0, hcf⟩ := hK.exists_forall_le' hc.continuousOn (a := 0) fun q hq => by
    refine norm_pos_iff.mpr fun h => ?_
    have h0 : q.2 = 0 := hinj q.1 (by rw [h, map_zero])
    have h1 := mem_sphere_zero_iff_norm.mp hq.2
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  refine ⟨c, hc0, fun x z => ?_⟩
  obtain ⟨y, hy, hfy, -⟩ := (periodic_fderiv hp).exists_mem_Icc x
  rw [hfy]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h1 := hcf (y, ‖z‖⁻¹ • z) ⟨hy, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hz)⟩
  simp only [map_smul, norm_smul, norm_inv, norm_norm] at h1
  rwa [inv_mul_eq_div, le_div_iff₀ hz'] at h1

theorem exists_pos_le_of_periodic {m : ℕ} {f : (Fin m → ℝ) → ℝ} (hf : Continuous f)
    (hp : IsLatticePeriodic f) (h : ∀ x, 0 < f x) : ∃ c > 0, ∀ x, c ≤ f x := by
  obtain ⟨c, hc, hcf⟩ := (isCompact_Icc (a := (0 : Fin m → ℝ)) (b := 1)).exists_forall_le'
    hf.continuousOn (a := 0) fun x _ => h x
  refine ⟨c, hc, fun x => ?_⟩
  obtain ⟨y, hy, hfy, -⟩ := hp.exists_mem_Icc x
  rw [hfy]
  exact hcf y hy

theorem exists_pos_near_integer_last {m : ℕ} {f : (Fin (m + 1) → ℝ) → ℝ} (hf : Continuous f)
    (hp : IsLatticePeriodic f) (h : ∀ x : Fin m → ℝ, 0 < f (Fin.snoc x 0)) :
    ∃ δ > 0, ∀ y : Fin (m + 1) → ℝ,
      |y (Fin.last m) - round (y (Fin.last m))| ≤ δ → 0 < f y := by
  have hsnoc : Continuous fun q : (Fin m → ℝ) × ℝ => (Fin.snoc q.1 q.2 : Fin (m + 1) → ℝ) :=
    Continuous.finSnoc continuous_fst continuous_snd
  set S : Set ((Fin m → ℝ) × ℝ) :=
    Icc (0 : Fin m → ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∩ {q | f (Fin.snoc q.1 q.2) ≤ 0} with hS
  have hSc : IsCompact S :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le (hf.comp hsnoc) continuous_const)
  obtain ⟨δ, hδ, hδS⟩ := hSc.exists_forall_le' (f := fun q => |q.2|)
    (continuous_snd.abs).continuousOn (a := 0) fun q hq => by
      refine abs_pos.mpr fun h0 => ?_
      have h1 : f (Fin.snoc q.1 0) ≤ 0 := h0 ▸ hq.2
      exact (h q.1).not_ge h1
  refine ⟨min (δ / 2) (1 / 2), lt_min (half_pos hδ) one_half_pos, fun y hy => ?_⟩
  set x : Fin m → ℝ := fun i => Int.fract (y i.castSucc) with hx
  set θ : ℝ := y (Fin.last m) - round (y (Fin.last m)) with hθ
  have hfy : f y = f (Fin.snoc x θ) := by
    set k : Fin (m + 1) → ℤ :=
      Fin.snoc (fun i => ⌊y i.castSucc⌋) (round (y (Fin.last m))) with hk
    have h1 : y = (Fin.snoc x θ : Fin (m + 1) → ℝ) + fun i => (k i : ℝ) := by
      funext i
      induction i using Fin.lastCases with
      | last => simp [hk, hθ]
      | cast i => simp [hk, hx, Int.fract_add_floor]
    conv_lhs => rw [h1]
    exact hp _ _
  rw [hfy]
  by_contra hneg
  have h1 : (x, θ) ∈ S := by
    refine ⟨⟨⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩, ?_⟩,
      not_lt.mp hneg⟩
    have h2 := abs_le.mp (hy.trans (min_le_right _ _))
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have h2 := hδS _ h1
  have h3 := hy.trans (min_le_left _ _)
  change δ ≤ |θ| at h2
  linarith

namespace TorusImmersion

variable {m : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem exists_succ (D : TorusImmersion m V) :
    Nonempty (TorusImmersion (m + 1) (WithLp 2 (V × ℝ))) := by
  have hνc : Continuous D.normal := D.contDiff_normal.continuous
  have hFc : Continuous D.map := D.contDiff_map.continuous
  have hheight : Continuous D.height := hFc.inner continuous_const
  have hheightp : IsLatticePeriodic D.height := fun x k => by
    rw [height, height, D.periodic_map]
  obtain ⟨c₁, hc₁, hc₁f⟩ := exists_pos_le_of_lattice (η := D.radius)
    (f := fun x => ⟪D.normal x, D.direction⟫) (hνc.inner continuous_const)
    (fun x k => by simp only [D.periodic_normal x k]) D.inner_normal_direction_pos
  set a : ℝ := c₁ / 2 with ha
  have ha0 : 0 < a := half_pos hc₁
  obtain ⟨h₀, hh₀, hh₀f⟩ := exists_pos_le_of_periodic hheight hheightp D.inner_map_axis_pos
  obtain ⟨β₀, hβ₀⟩ := exists_le_of_lattice hheight hheightp
  set β : ℝ := max β₀ 1 with hβ
  have hβ0 : 0 < β := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨cF, hcF, hcFf⟩ := exists_lower_bound_fderiv D.contDiff_map D.periodic_map
    D.injective_fderiv
  obtain ⟨C₀, hC₀⟩ := exists_le_of_lattice (f := fun x => ‖fderiv ℝ D.normal x‖)
    (D.contDiff_normal.continuous_fderiv (by simp)).norm
    (fun x k => by simp only [periodic_fderiv D.periodic_normal x k])
  set CN : ℝ := max C₀ 0 + 1 with hCN
  have hCN0 : 0 < CN := by positivity
  set ε : ℝ := min (h₀ / 2) (cF / (2 * CN)) with hε
  have hε0 : 0 < ε := lt_min (half_pos hh₀) (div_pos hcF (by positivity))
  set κ : ℝ := a * ε / (2 * β) with hκdef
  have hκ0 : 0 < κ := by positivity
  have hκ : κ ≠ 0 := hκ0.ne'
  have hnw : ∀ x, |⟪D.normal x, D.axis⟫| ≤ 1 := fun x => by
    have h := abs_real_inner_le_norm (D.normal x) D.axis
    rwa [D.norm_normal, D.norm_axis, one_mul] at h
  have hnu : ∀ x, |⟪D.normal x, D.direction⟫| ≤ 1 := fun x => by
    have h := abs_real_inner_le_norm (D.normal x) D.direction
    rwa [D.norm_normal, D.norm_direction, one_mul] at h
  have htn : ∀ y : Fin (m + 1) → ℝ,
      |wave ε κ (y (Fin.last m)) * ⟪D.normal (init y), D.axis⟫| ≤ ε := by
    intro y
    rw [abs_mul]
    exact (mul_le_mul (abs_wave_le hε0.le hκ _) (hnw _) (abs_nonneg _) hε0.le).trans
      (mul_one ε).le
  have hyw : ∀ y, ⟪D.pushed ε κ y, D.axis⟫ =
      D.height (init y) + wave ε κ (y (Fin.last m)) * ⟪D.normal (init y), D.axis⟫ := by
    intro y
    rw [pushed, inner_add_left, real_inner_smul_left]
    rfl
  have hpos : ∀ y, 0 < ⟪D.pushed ε κ y, D.axis⟫ := by
    intro y
    have h1 := (abs_le.mp (htn y)).1
    have h2 := hh₀f (init y)
    have h3 : ε ≤ h₀ / 2 := min_le_left _ _
    rw [hyw]
    linarith
  have hupper : ∀ y, ⟪D.pushed ε κ y, D.axis⟫ ≤ β + ε := by
    intro y
    rw [hyw]
    exact add_le_add ((hβ₀ _).trans (le_max_left _ _)) (le_abs_self _ |>.trans (htn y))
  have hspat : ∀ (y : Fin (m + 1) → ℝ) (z : Fin m → ℝ),
      D.spatialDeriv ε κ y z = 0 → z = 0 := by
    intro y z hz
    have h1 := hcFf (init y) z
    have h2 : fderiv ℝ D.map (init y) z =
        -(wave ε κ (y (Fin.last m)) • fderiv ℝ D.normal (init y) z) :=
      eq_neg_of_add_eq_zero_left hz
    have h3 : ‖fderiv ℝ D.normal (init y) z‖ ≤ CN * ‖z‖ := by
      refine ((fderiv ℝ D.normal (init y)).le_opNorm z).trans ?_
      exact mul_le_mul_of_nonneg_right
        ((hC₀ _).trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)))
        (norm_nonneg _)
    have h4 : cF * ‖z‖ ≤ ε * (CN * ‖z‖) := by
      rw [h2, norm_neg, norm_smul] at h1
      exact h1.trans (mul_le_mul (abs_wave_le hε0.le hκ _) h3 (norm_nonneg _) hε0.le)
    have h5 : ε * CN ≤ cF / 2 := by
      have h6 : ε ≤ cF / (2 * CN) := min_le_right _ _
      refine (mul_le_mul_of_nonneg_right h6 hCN0.le).trans (le_of_eq ?_)
      field_simp
    have h7 : ‖z‖ ≤ 0 := by
      have h8 := mul_le_mul_of_nonneg_right h5 (norm_nonneg z)
      rw [mul_assoc] at h8
      have h9 : cF / 2 * ‖z‖ ≤ 0 := by linarith
      exact le_of_mul_le_mul_left (by rwa [mul_zero]) (half_pos hcF)
    exact norm_le_zero_iff.mp h7
  set v : WithLp 2 (V × ℝ) := lift D.direction (-a) with hv
  have hpv : ∀ y, ⟪D.newConormal ε κ y, v⟫ =
      ⟪D.pushed ε κ y, D.axis⟫ *
        (⟪D.normal (init y), D.direction⟫ - a * ⟪D.normal (init y), D.axis⟫ * sinθ y) +
      a * (waveDeriv ε κ (y (Fin.last m)) / (2 * Real.pi)) * cosθ y := by
    intro y
    have hwu : ⟪D.axis, D.direction⟫ = 0 := by rw [real_inner_comm, D.inner_direction_axis]
    rw [newConormal, inner_sub_left, real_inner_smul_left, real_inner_smul_left, rotate,
      tangent, hv, inner_lift, inner_lift]
    simp only [inner_add_left, inner_neg_left, real_inner_smul_left, hwu]
    ring
  have hzero : ∀ x : Fin m → ℝ, 0 < ⟪D.newConormal ε κ (Fin.snoc x 0), v⟫ := by
    intro x
    set y : Fin (m + 1) → ℝ := Fin.snoc x 0 with hy
    have hl : y (Fin.last m) = 0 := Fin.snoc_last _ _
    have hs : sinθ y = 0 := by simp [sinθ, hl]
    have hc : cosθ y = 1 := by simp [cosθ, hl]
    have hw : waveDeriv ε κ (y (Fin.last m)) / (2 * Real.pi) = ε / κ := by
      have h1 : Real.sqrt (κ ^ 2) = κ := Real.sqrt_sq hκ0.le
      have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
      rw [hl, waveDeriv, mul_zero, Real.sin_zero, Real.cos_zero,
        zero_pow two_ne_zero, zero_add, h1]
      field_simp
    rw [hpv, hs, hc, hw, mul_zero, sub_zero, mul_one]
    have h1 : -1 ≤ ⟪D.normal (init y), D.direction⟫ := (abs_le.mp (hnu _)).1
    have h2 : ⟪D.pushed ε κ y, D.axis⟫ ≤ β := by
      rw [hyw, hl]
      have h3 : wave ε κ 0 = 0 := by simp [wave]
      rw [h3, zero_mul, add_zero]
      exact (hβ₀ _).trans (le_max_left _ _)
    have h4 : a * (ε / κ) = 2 * β := by
      rw [hκdef]
      field_simp
    have h5 := mul_le_mul_of_nonneg_left h1 (hpos y).le
    linarith
  have hgc : Continuous fun y => ⟪D.newConormal ε κ y, v⟫ :=
    (D.contDiff_newConormal ε hκ).continuous.inner continuous_const
  obtain ⟨δ, hδ, hδf⟩ := exists_pos_near_integer_last hgc
    (fun y k => by rw [D.periodic_newConormal]) hzero
  have hp0 : ∀ y, D.newConormal ε κ y ≠ 0 := by
    intro y h
    have h1 := D.norm_newConormal_sq ε κ y
    rw [h, norm_zero, zero_pow two_ne_zero] at h1
    have h2 := pow_pos (hpos y) 2
    have h3 := sq_nonneg (waveDeriv ε κ (y (Fin.last m)) / (2 * Real.pi))
    linarith
  have hv0 : 0 < ‖v‖ := by
    refine norm_pos_iff.mpr fun h => ?_
    have h1 : ⟪v, v⟫ = 0 := by rw [h, inner_zero_left]
    rw [hv, inner_lift, real_inner_self_eq_norm_sq, D.norm_direction] at h1
    nlinarith
  set b : ℝ := β + ε + 1 with hb
  have haxis : ⟪D.axis, D.axis⟫ = 1 := D.inner_axis_axis
  refine ⟨{
    map := D.newMap ε κ b
    normal := fun y => ‖D.newConormal ε κ y‖⁻¹ • D.newConormal ε κ y
    direction := ‖v‖⁻¹ • v
    axis := lift D.axis 0
    radius := min D.radius δ
    contDiff_map := D.contDiff_newMap ε hκ b
    contDiff_normal := ?_
    periodic_map := D.periodic_newMap ε κ b
    periodic_normal := fun y k => by simp only [D.periodic_newConormal ε κ y k]
    norm_normal := fun y => norm_smul_inv_norm (hp0 y)
    inner_normal_fderiv := fun y z => by
      rw [real_inner_smul_left, D.inner_newConormal_fderiv ε hκ, mul_zero]
    injective_fderiv := D.injective_fderiv_newMap ε hκ b hpos hspat
    norm_direction := norm_smul_inv_norm (norm_pos_iff.mp hv0)
    norm_axis := ?_
    inner_direction_axis := ?_
    inner_map_axis_pos := ?_
    radius_pos := lt_min D.radius_pos hδ
    inner_normal_direction_pos := ?_ }⟩
  · exact ((D.contDiff_newConormal ε hκ).norm ℝ hp0 |>.inv
      fun y => norm_ne_zero_iff.mpr (hp0 y)).smul (D.contDiff_newConormal ε hκ)
  · have h1 : ‖lift D.axis 0‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_lift, haxis, mul_zero, add_zero]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [h1, one_pow])
  · have hwu : ⟪D.direction, D.axis⟫ = 0 := D.inner_direction_axis
    rw [real_inner_smul_left, hv, inner_lift, hwu, mul_zero, add_zero, mul_zero]
  · intro y
    have h1 : ⟪D.newMap ε κ b y, lift D.axis 0⟫ =
        ⟪D.pushed ε κ y, D.axis⟫ * cosθ y + b := by
      rw [newMap, inner_add_left, rotate, inner_lift, inner_lift]
      simp only [inner_add_left, real_inner_smul_left, haxis]
      ring
    have h2 : -1 ≤ cosθ y := Real.neg_one_le_cos _
    have h3 := mul_le_mul_of_nonneg_left h2 (hpos y).le
    have h4 := hupper y
    rw [h1, hb]
    linarith
  · intro y hy
    rw [real_inner_smul_left, real_inner_smul_right]
    refine mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hp0 y))) (mul_pos (inv_pos.mpr hv0) ?_)
    obtain ⟨i, hi⟩ := hy
    induction i using Fin.lastCases with
    | last => exact hδf y (hi.trans (min_le_right _ _))
    | cast i =>
      have hold : NearInteger D.radius (init y) := ⟨i, hi.trans (min_le_left _ _)⟩
      have h1 : 2 * a ≤ ⟪D.normal (init y), D.direction⟫ := by
        have h := hc₁f _ hold
        rw [ha]
        linarith
      have h2 : a * ⟪D.normal (init y), D.axis⟫ * sinθ y ≤ a := by
        have h3 : |⟪D.normal (init y), D.axis⟫ * sinθ y| ≤ 1 := by
          rw [abs_mul]
          exact (mul_le_mul (hnw _) (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans
            (mul_one 1).le
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h3) ha0.le).trans
          (mul_one a).le
      have h4 : 0 ≤ a * (waveDeriv ε κ (y (Fin.last m)) / (2 * Real.pi)) * cosθ y := by
        have h5 : waveDeriv ε κ (y (Fin.last m)) * cosθ y =
            ε * κ ^ 2 * (2 * Real.pi) * cosθ y ^ 2 /
              Real.sqrt (Real.sin (2 * Real.pi * y (Fin.last m)) ^ 2 + κ ^ 2) ^ 3 := by
          rw [waveDeriv, cosθ]
          ring
        have h6 : 0 ≤ waveDeriv ε κ (y (Fin.last m)) * cosθ y := by
          rw [h5]
          positivity
        have h7 : a * (waveDeriv ε κ (y (Fin.last m)) / (2 * Real.pi)) * cosθ y =
            a / (2 * Real.pi) * (waveDeriv ε κ (y (Fin.last m)) * cosθ y) := by ring
        rw [h7]
        exact mul_nonneg (by positivity) h6
      rw [hpv]
      have h8 := mul_pos (hpos y) (show 0 < ⟪D.normal (init y), D.direction⟫ -
        a * ⟪D.normal (init y), D.axis⟫ * sinθ y by linarith)
      linarith

def circle : TorusImmersion 1 (WithLp 2 (ℝ × ℝ)) where
  map x := lift (Real.cos (2 * Real.pi * x 0)) (2 + Real.sin (2 * Real.pi * x 0))
  normal x := lift (Real.cos (2 * Real.pi * x 0)) (Real.sin (2 * Real.pi * x 0))
  direction := lift 1 0
  axis := lift 0 1
  radius := 1 / 6
  contDiff_map := by
    have h : ContDiff ℝ ∞ fun x : Fin 1 → ℝ => 2 * Real.pi * x 0 :=
      contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0)
    exact (liftL ℝ).contDiff.comp
      ((Real.contDiff_cos.comp h).prodMk (contDiff_const.add (Real.contDiff_sin.comp h)))
  contDiff_normal := by
    have h : ContDiff ℝ ∞ fun x : Fin 1 → ℝ => 2 * Real.pi * x 0 :=
      contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0)
    exact (liftL ℝ).contDiff.comp
      ((Real.contDiff_cos.comp h).prodMk (Real.contDiff_sin.comp h))
  periodic_map x k := by
    have h : 2 * Real.pi * (x 0 + k 0) = 2 * Real.pi * x 0 + k 0 * (2 * Real.pi) := by ring
    simp only [Pi.add_apply, h, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  periodic_normal x k := by
    have h : 2 * Real.pi * (x 0 + k 0) = 2 * Real.pi * x 0 + k 0 * (2 * Real.pi) := by ring
    simp only [Pi.add_apply, h, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  norm_normal x := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [← real_inner_self_eq_norm_sq, inner_lift, one_pow]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [← sq, ← sq, Real.cos_sq_add_sin_sq]
  inner_normal_fderiv x z := by
    have h : HasFDerivAt (fun x : Fin 1 → ℝ => 2 * Real.pi * x 0)
        ((2 * Real.pi) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)) x :=
      (hasFDerivAt_apply 0 x).const_mul (2 * Real.pi)
    have hF := (liftL ℝ).hasFDerivAt.comp x (h.cos.prodMk (h.sin.const_add 2))
    have he : (fun x : Fin 1 → ℝ => lift (Real.cos (2 * Real.pi * x 0))
        (2 + Real.sin (2 * Real.pi * x 0))) = fun x => liftL ℝ
        (Real.cos (2 * Real.pi * x 0), 2 + Real.sin (2 * Real.pi * x 0)) := rfl
    have hd := DFunLike.congr_fun hF.fderiv z
    rw [he]
    refine (congrArg (fun a => ⟪lift (Real.cos (2 * Real.pi * x 0))
      (Real.sin (2 * Real.pi * x 0)), a⟫) hd).trans ?_
    change ⟪lift _ _, lift (-Real.sin (2 * Real.pi * x 0) * (2 * Real.pi * z 0))
      (Real.cos (2 * Real.pi * x 0) * (2 * Real.pi * z 0))⟫ = 0
    rw [inner_lift]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  injective_fderiv x := by
    have h : HasFDerivAt (fun x : Fin 1 → ℝ => 2 * Real.pi * x 0)
        ((2 * Real.pi) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)) x :=
      (hasFDerivAt_apply 0 x).const_mul (2 * Real.pi)
    have hF := (liftL ℝ).hasFDerivAt.comp x (h.cos.prodMk (h.sin.const_add 2))
    refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
    have hd := DFunLike.congr_fun hF.fderiv z
    have hz' : lift (-Real.sin (2 * Real.pi * x 0) * (2 * Real.pi * z 0))
        (Real.cos (2 * Real.pi * x 0) * (2 * Real.pi * z 0)) = 0 := hd.symm.trans hz
    have h1 := congrArg (fun a => ⟪a, a⟫) hz'
    simp only [inner_lift, inner_zero_left, RCLike.inner_apply, conj_trivial] at h1
    have h2 : (2 * Real.pi * z 0) ^ 2 = 0 := by
      have h3 := Real.sin_sq_add_cos_sq (2 * Real.pi * x 0)
      linear_combination h1 - (2 * Real.pi * z 0) ^ 2 * h3
    have h4 : z 0 = 0 := by
      have h5 := pow_eq_zero_iff two_ne_zero |>.mp h2
      exact (mul_eq_zero.mp h5).resolve_left Real.two_pi_pos.ne'
    funext i
    rw [Subsingleton.elim i 0, h4, Pi.zero_apply]
  norm_direction := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [← real_inner_self_eq_norm_sq, inner_lift]
    simp
  norm_axis := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [← real_inner_self_eq_norm_sq, inner_lift]
    simp
  inner_direction_axis := by
    rw [inner_lift]
    simp
  inner_map_axis_pos x := by
    rw [inner_lift]
    simp only [inner_zero_right, mul_one, zero_add]
    linarith [Real.neg_one_le_sin (2 * Real.pi * x 0)]
  radius_pos := by norm_num
  inner_normal_direction_pos x := by
    rintro ⟨i, hi⟩
    rw [Subsingleton.elim i 0] at hi
    rw [inner_lift]
    simp only [RCLike.inner_apply, conj_trivial, mul_zero, add_zero, one_mul]
    set t : ℝ := x 0 - round (x 0) with ht
    have h1 : Real.cos (2 * Real.pi * x 0) = Real.cos (2 * Real.pi * t) := by
      have h2 : 2 * Real.pi * x 0 = 2 * Real.pi * t + round (x 0) * (2 * Real.pi) := by
        rw [ht]
        ring
      rw [h2, Real.cos_add_int_mul_two_pi]
    rw [h1]
    have h3 := abs_le.mp hi
    have h4 := Real.pi_pos
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left h3.1 (by positivity : 0 ≤ 2 * Real.pi)]
    · nlinarith [mul_le_mul_of_nonneg_left h3.2 (by positivity : 0 ≤ 2 * Real.pi)]

end TorusImmersion

theorem exists_torusImmersion (m : ℕ) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V),
      FiniteDimensional ℝ V ∧ Module.finrank ℝ V = m + 2 ∧
        Nonempty (TorusImmersion (m + 1) V) := by
  induction m with
  | zero =>
    have h : FiniteDimensional ℝ (WithLp 2 (ℝ × ℝ)) :=
      (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).symm.finiteDimensional
    refine ⟨WithLp 2 (ℝ × ℝ), inferInstance, inferInstance, h, ?_, ⟨TorusImmersion.circle⟩⟩
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]
  | succ m ih =>
    obtain ⟨V, _, _, hfin, hr, ⟨D⟩⟩ := ih
    have h : FiniteDimensional ℝ (WithLp 2 (V × ℝ)) :=
      (WithLp.linearEquiv 2 ℝ (V × ℝ)).symm.finiteDimensional
    refine ⟨WithLp 2 (V × ℝ), inferInstance, inferInstance, h, ?_, D.exists_succ⟩
    rw [(WithLp.linearEquiv 2 ℝ (V × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self,
      hr]

theorem exists_puncturedTorus_immersion (m : ℕ) :
    ∃ η > 0, ∃ α : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ), ContDiff ℝ ∞ α ∧
      IsLatticePeriodic α ∧ ∀ x, NearInteger η x → Function.Injective (fderiv ℝ α x) := by
  obtain ⟨V, _, _, hfin, hr, ⟨D⟩⟩ := exists_torusImmersion m
  have hu : D.direction ≠ 0 := by
    intro h
    have h1 := D.norm_direction
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  set K : Submodule ℝ V := (ℝ ∙ D.direction)ᗮ with hK
  have hKr : Module.finrank ℝ K = m + 1 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ D.direction)
    rw [finrank_span_singleton hu, hr, ← hK] at h1
    omega
  let e : K ≃L[ℝ] (Fin (m + 1) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [hKr, Module.finrank_fin_fun])
  set Q : V →L[ℝ] (Fin (m + 1) → ℝ) :=
    (e : K →L[ℝ] (Fin (m + 1) → ℝ)).comp K.orthogonalProjectionOnto with hQ
  refine ⟨D.radius, D.radius_pos, fun x => Q (D.map x), Q.contDiff.comp D.contDiff_map,
    fun x k => by simp only [D.periodic_map x k], fun x hx => ?_⟩
  have hd : HasFDerivAt (fun x => Q (D.map x)) (Q.comp (fderiv ℝ D.map x)) x :=
    Q.hasFDerivAt.comp x (D.contDiff_map.differentiable (by simp) x).hasFDerivAt
  rw [hd.fderiv]
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  have h1 : K.orthogonalProjectionOnto (fderiv ℝ D.map x z) = 0 := by
    apply e.injective
    rw [map_zero]
    exact hz
  rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, hK,
    Submodule.orthogonal_orthogonal] at h1
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h1
  have h2 := D.inner_normal_fderiv x z
  rw [← hc, real_inner_smul_right] at h2
  have hc0 : c = 0 := (mul_eq_zero.mp h2).resolve_right (D.inner_normal_direction_pos x hx).ne'
  rw [hc0, zero_smul] at hc
  exact D.injective_fderiv x (by rw [← hc, map_zero])

end Novikov
