module

public import Novikov.HomotopySphere.StandardSphere
public import Novikov.HomotopySphere.Disc.Discs
public import Novikov.HomotopySphere.Disc.Orientation
public import Novikov.HomotopySphere.Disc.Sum
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Matrix
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel IsSmoothOpenEmbedding openUnitBall HandleSphere)

variable {n : ℕ}

def coordinateNorm (x : Fin n → ℝ) : ℝ :=
  √(∑ i, x i ^ 2)

theorem coordinateNorm_nonneg (x : Fin n → ℝ) : 0 ≤ coordinateNorm x :=
  Real.sqrt_nonneg _

theorem coordinateNorm_sq (x : Fin n → ℝ) : coordinateNorm x ^ 2 = ∑ i, x i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem coordinateNorm_eq_norm (x : Fin n → ℝ) : coordinateNorm x = ‖discCoords n x‖ :=
  (norm_discCoords x).symm

theorem coordinateNorm_zero : coordinateNorm (0 : Fin n → ℝ) = 0 := by
  simp [coordinateNorm_eq_norm]

theorem coordinateNorm_pos {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < coordinateNorm x := by
  rw [coordinateNorm_eq_norm, norm_pos_iff]
  exact fun h => hx ((discCoords n).injective (h.trans (map_zero _).symm))

theorem coordinateNorm_smul {c : ℝ} (hc : 0 ≤ c) (x : Fin n → ℝ) :
    coordinateNorm (c • x) = c * coordinateNorm x := by
  rw [coordinateNorm_eq_norm, coordinateNorm_eq_norm, map_smul, norm_smul,
    Real.norm_of_nonneg hc]

theorem continuous_coordinateNorm : Continuous (coordinateNorm (n := n)) :=
  (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).sqrt

theorem contDiffAt_coordinateNorm {x : Fin n → ℝ} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (coordinateNorm (n := n)) x := by
  have h : ContDiff ℝ ∞ fun z : Fin n → ℝ => ∑ i, z i ^ 2 :=
    ContDiff.sum fun i _ => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ)
      i).contDiff).pow 2
  refine h.contDiffAt.sqrt ?_
  rw [← coordinateNorm_sq]
  exact (pow_pos (coordinateNorm_pos hx) 2).ne'

def radialMap (κ : ℝ → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  κ (coordinateNorm x) • x

theorem hasFDerivAt_radialMap {κ : ℝ → ℝ} {x : Fin n → ℝ} (hx : x ≠ 0) {d : ℝ}
    (hκ : HasDerivAt κ d (coordinateNorm x)) (h₁ : 0 < κ (coordinateNorm x))
    (h₂ : 0 < κ (coordinateNorm x) + coordinateNorm x * d) :
    ∃ A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ), HasFDerivAt (radialMap κ) A x ∧ 0 < A.det := by
  set r := coordinateNorm x with hr
  have hr0 : 0 < r := coordinateNorm_pos hx
  set ds : (Fin n → ℝ) →L[ℝ] ℝ := ∑ i, (2 * x i) • ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin n => ℝ) i with hds
  have hs : HasFDerivAt (fun z : Fin n → ℝ => ∑ i, z i ^ 2) ds x := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt
      (x := x)).pow 2
    simpa using h
  have hsum : ∑ i, x i ^ 2 = r ^ 2 := (coordinateNorm_sq x).symm
  have hn : HasFDerivAt (coordinateNorm (n := n)) ((1 / (2 * r)) • ds) x := by
    have h := hs.sqrt (by
      rw [hsum]
      exact (pow_pos hr0 2).ne')
    exact h
  set dc : (Fin n → ℝ) →L[ℝ] ℝ := d • ((1 / (2 * r)) • ds) with hdc
  have hc : HasFDerivAt (fun z => κ (coordinateNorm z)) dc x := hκ.comp_hasFDerivAt x hn
  set A := κ r • ContinuousLinearMap.id ℝ (Fin n → ℝ) + dc.smulRight x with hA
  have hA' : HasFDerivAt (radialMap κ) A x := hc.smul (hasFDerivAt_id x)
  refine ⟨A, hA', ?_⟩
  have hm : LinearMap.toMatrix' A.toLinearMap =
      κ r • (1 + vecMulVec ((d / (r * κ r)) • x) x) := by
    ext a b
    rw [LinearMap.toMatrix'_apply]
    change κ r * (Pi.single b 1 : Fin n → ℝ) a + dc (Pi.single b 1) * x a = _
    have hb : ds (Pi.single b 1) = 2 * x b := by
      rw [hds, _root_.sum_apply, Finset.sum_eq_single b]
      · simp
      · intro i _ hi
        simp [hi]
      · simp
    rw [hdc, _root_.smul_apply, _root_.smul_apply, hb]
    simp only [Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, Pi.smul_apply,
      smul_eq_mul, one_apply, Pi.single_apply]
    split_ifs <;> field_simp
  change 0 < LinearMap.det A.toLinearMap
  rw [← LinearMap.det_toMatrix', hm, det_smul, Fintype.card_fin, vecMulVec_eq (Fin 1),
    det_one_add_replicateCol_mul_replicateRow]
  have e : x ⬝ᵥ ((d / (r * κ r)) • x) = r * d / κ r := by
    rw [dotProduct_smul, smul_eq_mul, show x ⬝ᵥ x = r ^ 2 by
      rw [← hsum]
      simp only [dotProduct, pow_two]]
    field_simp
  rw [e]
  refine mul_pos (pow_pos h₁ n) ?_
  have h : 1 + r * d / κ r = (κ r + r * d) / κ r := by field_simp
  rw [h]
  exact div_pos h₂ h₁

def profile (r : ℝ) : ℝ :=
  (1 - Real.smoothTransition ((r - 2) / 2)) * (r / 8) +
    Real.smoothTransition ((r - 2) / 2) * (1 - (max r 1)⁻¹)

theorem profile_of_le {r : ℝ} (h : r ≤ 2) : profile r = r / 8 := by
  rw [profile, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem profile_of_ge {r : ℝ} (h : 4 ≤ r) : profile r = 1 - r⁻¹ := by
  rw [profile, Real.smoothTransition.one_of_one_le (by linarith),
    max_eq_left (by linarith : (1 : ℝ) ≤ r)]
  ring

theorem contDiff_profile : ContDiff ℝ ∞ profile := by
  have hχ : ContDiff ℝ ∞ fun r : ℝ => Real.smoothTransition ((r - 2) / 2) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const 2)
  refine contDiff_iff_contDiffAt.2 fun r => ?_
  rcases lt_or_ge r 2 with h | h
  · refine (contDiffAt_id.div_const 8).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with s hs
    exact profile_of_le (le_of_lt hs)
  · have h1 : (1 : ℝ) < r := by linarith
    have e : profile =ᶠ[𝓝 r] fun s => (1 - Real.smoothTransition ((s - 2) / 2)) * (s / 8) +
        Real.smoothTransition ((s - 2) / 2) * (1 - s⁻¹) := by
      filter_upwards [Ioi_mem_nhds h1] with s hs
      rw [profile, max_eq_left (le_of_lt hs)]
    refine ContDiffAt.congr_of_eventuallyEq ?_ e
    exact ((contDiffAt_const.sub hχ.contDiffAt).mul (contDiffAt_id.div_const 8)).add
      (hχ.contDiffAt.mul (contDiffAt_const.sub (contDiffAt_inv ℝ (by linarith))))

theorem hasDerivAt_profile_pos (r : ℝ) : ∃ d, 0 < d ∧ HasDerivAt profile d r := by
  rcases lt_or_ge r 2 with h | h
  · refine ⟨1 / 8, by norm_num, ((hasDerivAt_id r).div_const 8).congr_of_eventuallyEq ?_⟩
    filter_upwards [Iio_mem_nhds h] with s hs
    exact profile_of_le (le_of_lt hs)
  have h1 : (1 : ℝ) < r := by linarith
  have e : profile =ᶠ[𝓝 r] fun s => (1 - Real.smoothTransition ((s - 2) / 2)) * (s / 8) +
      Real.smoothTransition ((s - 2) / 2) * (1 - s⁻¹) := by
    filter_upwards [Ioi_mem_nhds h1] with s hs
    rw [profile, max_eq_left (le_of_lt hs)]
  set χ := fun s : ℝ => Real.smoothTransition ((s - 2) / 2) with hχ
  have hχd : DifferentiableAt ℝ χ r :=
    ((Real.smoothTransition.contDiff (n := 1)).comp
      ((contDiff_id.sub contDiff_const).div_const 2)).differentiable (by simp) r
  set c := deriv χ r with hc
  have hmono : Monotone χ := fun a b hab =>
    Real.smoothTransition.monotone (by linarith)
  have hc0 : 0 ≤ c := hmono.deriv_nonneg
  have hχ' : HasDerivAt χ c r := hχd.hasDerivAt
  have hd := (((hasDerivAt_const r (1 : ℝ)).sub hχ').mul ((hasDerivAt_id r).div_const 8)).add
    (hχ'.mul ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_inv (by linarith : r ≠ 0))))
  refine ⟨_, ?_, hd.congr_of_eventuallyEq e⟩
  have hχ0 : 0 ≤ χ r := Real.smoothTransition.nonneg _
  have hχ1 : χ r ≤ 1 := Real.smoothTransition.le_one _
  have hr0 : 0 < r := by linarith
  have hinv : 0 < (r ^ 2)⁻¹ := by positivity
  simp only [Pi.sub_apply, id]
  have hgap : 0 ≤ c * ((1 - r⁻¹) - r / 8) := by
    rcases le_or_gt r 4 with h4 | h4
    · refine mul_nonneg hc0 ?_
      have h5 : (1 - r⁻¹) - r / 8 = (8 * r - 8 - r ^ 2) / (8 * r) := by
        field_simp
      rw [h5]
      exact div_nonneg (by nlinarith) (by linarith)
    · have h6 : c = 0 := by
        have h7 : χ =ᶠ[𝓝 r] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds h4] with s hs
          exact Real.smoothTransition.one_of_one_le (by
            have : (4 : ℝ) < s := hs
            linarith)
        rw [hc, h7.deriv_eq, deriv_const]
      rw [h6, zero_mul]
  have hmix : 0 < (1 - χ r) * (1 / 8) + χ r * (r ^ 2)⁻¹ := by
    rcases eq_or_lt_of_le hχ0 with h0 | h0
    · rw [← h0]
      norm_num
    · have h8 : 0 ≤ (1 - χ r) * (1 / 8) := mul_nonneg (sub_nonneg.2 hχ1) (by norm_num)
      exact add_pos_of_nonneg_of_pos h8 (mul_pos h0 hinv)
  nlinarith

theorem strictMono_profile : StrictMono profile := by
  refine strictMono_of_deriv_pos fun r => ?_
  obtain ⟨d, hd, h⟩ := hasDerivAt_profile_pos r
  rwa [h.deriv]

theorem profile_zero : profile 0 = 0 := by
  rw [profile_of_le (by norm_num)]
  norm_num

theorem profile_pos {r : ℝ} (h : 0 < r) : 0 < profile r := by
  have := strictMono_profile h
  rwa [profile_zero] at this

theorem profile_lt_one (r : ℝ) : profile r < 1 := by
  have h : ∀ s, 4 ≤ s → profile s < 1 := fun s hs => by
    rw [profile_of_ge hs]
    have : 0 < s⁻¹ := inv_pos.2 (by linarith)
    linarith
  rcases le_or_gt 4 r with h4 | h4
  · exact h r h4
  · exact (strictMono_profile h4).trans (h 4 le_rfl)

theorem profile_one : profile 1 = 1 / 8 :=
  profile_of_le (by norm_num)

theorem exists_profile_eq {v : ℝ} (h0 : 0 ≤ v) (h1 : v < 1) : ∃ r, 0 ≤ r ∧ profile r = v := by
  set R := max 4 (2 / (1 - v)) with hR
  have h2 : (0 : ℝ) < 1 - v := by linarith
  have h4 : (4 : ℝ) ≤ R := le_max_left _ _
  have hv : v ≤ profile R := by
    rw [profile_of_ge h4]
    have h5 : R⁻¹ ≤ (1 - v) / 2 := by
      have h6 : 2 / (1 - v) ≤ R := le_max_right _ _
      have h7 := inv_anti₀ (div_pos two_pos h2) h6
      rwa [inv_div] at h7
    linarith
  have h := intermediate_value_Icc (show (0 : ℝ) ≤ R by linarith)
    contDiff_profile.continuous.continuousOn
  obtain ⟨r, hr, e⟩ := h ⟨by rw [profile_zero]; exact h0, hv⟩
  exact ⟨r, hr.1, e⟩

def pushFactor (r : ℝ) : ℝ :=
  if r ≤ 1 then 1 / 8 else profile r / r

theorem pushFactor_of_lt {r : ℝ} (h : r < 2) : pushFactor r = 1 / 8 := by
  rw [pushFactor]
  split_ifs with h1
  · rfl
  · rw [profile_of_le h.le]
    have : r ≠ 0 := by linarith
    field_simp

theorem pushFactor_of_pos {r : ℝ} (h : 0 < r) : pushFactor r = profile r / r := by
  rcases le_or_gt r 1 with h1 | h1
  · rw [pushFactor_of_lt (by linarith), profile_of_le (by linarith)]
    field_simp
  · rw [pushFactor, ite_eq_right h1.not_ge]

theorem pushFactor_pos {r : ℝ} (h : 0 ≤ r) : 0 < pushFactor r := by
  rcases eq_or_lt_of_le h with h0 | h0
  · rw [← h0, pushFactor_of_lt (by norm_num)]
    norm_num
  · rw [pushFactor_of_pos h0]
    exact div_pos (profile_pos h0) h0

def pushMap (x : Fin n → ℝ) : Fin n → ℝ :=
  radialMap pushFactor x

theorem coordinateNorm_pushMap (x : Fin n → ℝ) :
    coordinateNorm (pushMap x) = profile (coordinateNorm x) := by
  rcases eq_or_ne x 0 with h | h
  · subst h
    simp [pushMap, radialMap, coordinateNorm_zero, profile_zero]
  have hr := coordinateNorm_pos h
  rw [pushMap, radialMap, coordinateNorm_smul (pushFactor_pos hr.le).le, pushFactor_of_pos hr,
    div_mul_cancel₀ _ hr.ne']

theorem injective_pushMap : Injective (pushMap (n := n)) := fun x y h => by
  have h₁ : coordinateNorm x = coordinateNorm y := by
    refine strictMono_profile.injective ?_
    rw [← coordinateNorm_pushMap, ← coordinateNorm_pushMap, h]
  have h₂ : pushFactor (coordinateNorm x) • x = pushFactor (coordinateNorm x) • y := by
    have e : pushMap x = pushFactor (coordinateNorm x) • x := rfl
    have e' : pushMap y = pushFactor (coordinateNorm x) • y := by
      rw [h₁]
      rfl
    rw [← e, ← e', h]
  exact smul_right_injective _ (pushFactor_pos (coordinateNorm_nonneg x)).ne' h₂

theorem exists_pushMap_eq {y : Fin n → ℝ} (hy : coordinateNorm y < 1) : ∃ x, pushMap x = y := by
  rcases eq_or_ne y 0 with h | h
  · exact ⟨0, by simp [pushMap, radialMap, h]⟩
  have hv := coordinateNorm_pos h
  obtain ⟨r, hr0, hr⟩ := exists_profile_eq hv.le hy
  have hrpos : 0 < r := by
    refine lt_of_le_of_ne hr0 fun h0 => ?_
    rw [← h0, profile_zero] at hr
    exact hv.ne hr
  refine ⟨(r / coordinateNorm y) • y, ?_⟩
  have hx : coordinateNorm ((r / coordinateNorm y) • y) = r := by
    rw [coordinateNorm_smul (div_nonneg hr0 hv.le), div_mul_cancel₀ _ hv.ne']
  rw [pushMap, radialMap, hx, pushFactor_of_pos hrpos, hr, smul_smul,
    div_mul_div_cancel₀ hrpos.ne', div_self hv.ne', one_smul]

theorem regular_pushMap (x : Fin n → ℝ) : ContDiffAt ℝ ∞ pushMap x ∧
    ∃ A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ), HasFDerivAt pushMap A x ∧ 0 < A.det := by
  rcases lt_or_ge (coordinateNorm x) 2 with h | h
  · have e : (pushMap (n := n)) =ᶠ[𝓝 x]
        fun z => ((1 / 8 : ℝ) • ContinuousLinearMap.id ℝ (Fin n → ℝ)) z := by
      filter_upwards [continuous_coordinateNorm.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds h)] with z hz
      rw [pushMap, radialMap, pushFactor_of_lt hz]
      rfl
    refine ⟨((1 / 8 : ℝ) • ContinuousLinearMap.id ℝ (Fin n → ℝ)).contDiff.contDiffAt.congr_of_eventuallyEq
      e, _, ((1 / 8 : ℝ) • ContinuousLinearMap.id ℝ (Fin n → ℝ)).hasFDerivAt.congr_of_eventuallyEq
      e, ?_⟩
    change 0 < LinearMap.det ((1 / 8 : ℝ) • LinearMap.id)
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    positivity
  have hx : x ≠ 0 := fun h0 => by
    rw [h0, coordinateNorm_zero] at h
    norm_num at h
  have hr := coordinateNorm_pos hx
  have hev : pushFactor =ᶠ[𝓝 (coordinateNorm x)] fun r => profile r / r := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact pushFactor_of_pos hs
  obtain ⟨d, hd, hdp⟩ := hasDerivAt_profile_pos (coordinateNorm x)
  have hκ := (hdp.div (hasDerivAt_id _) hr.ne').congr_of_eventuallyEq hev
  refine ⟨?_, hasFDerivAt_radialMap hx hκ (pushFactor_pos hr.le) ?_⟩
  · have hs : ContDiffAt ℝ ∞ pushFactor (coordinateNorm x) :=
      (contDiff_profile.contDiffAt.div contDiffAt_id hr.ne').congr_of_eventuallyEq hev
    exact (hs.comp x (contDiffAt_coordinateNorm hx)).smul contDiffAt_id
  · rw [pushFactor_of_pos hr]
    have e : profile (coordinateNorm x) / coordinateNorm x + coordinateNorm x *
        ((d * id (coordinateNorm x) - profile (coordinateNorm x) * 1) /
          id (coordinateNorm x) ^ 2) = d := by
      simp only [id]
      field_simp
      ring
    rw [e]
    exact hd

def collarFactor (s : ℝ) : ℝ :=
  profile (1 - s)⁻¹ / s

def collarPush (w : Fin n → ℝ) : Fin n → ℝ :=
  radialMap collarFactor w

theorem coordinateNorm_collarPush {w : Fin n → ℝ} (h0 : w ≠ 0) (h1 : coordinateNorm w < 1) :
    coordinateNorm (collarPush w) = profile (1 - coordinateNorm w)⁻¹ := by
  have hr := coordinateNorm_pos h0
  have hp : 0 < profile (1 - coordinateNorm w)⁻¹ :=
    profile_pos (inv_pos.2 (sub_pos.2 h1))
  rw [collarPush, radialMap, collarFactor, coordinateNorm_smul (div_pos hp hr).le,
    div_mul_cancel₀ _ hr.ne']

theorem collarPush_of_ge {w : Fin n → ℝ} (h : 3 / 4 ≤ coordinateNorm w)
    (h1 : coordinateNorm w < 1) : collarPush w = w := by
  set s := coordinateNorm w with hs
  have h2 : (0 : ℝ) < 1 - s := by linarith
  have h4 : (4 : ℝ) ≤ (1 - s)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) h2]
    linarith
  have h5 : collarFactor s = 1 := by
    rw [collarFactor, profile_of_ge h4, inv_inv, sub_sub_cancel]
    exact div_self (by linarith)
  rw [collarPush, radialMap, ← hs, h5, one_smul]

theorem strictMonoOn_profile_inv :
    StrictMonoOn (fun s : ℝ => profile (1 - s)⁻¹) (Iio 1) := fun a (ha : a < 1) b (hb : b < 1) h =>
  strictMono_profile (inv_strictAnti₀ (sub_pos.2 hb) (by linarith))

theorem injOn_collarPush :
    InjOn (collarPush (n := n)) {w | w ≠ 0 ∧ coordinateNorm w < 1} := by
  rintro v ⟨hv0, hv1⟩ w ⟨hw0, hw1⟩ h
  have h₁ : coordinateNorm v = coordinateNorm w := by
    refine strictMonoOn_profile_inv.injOn hv1 hw1 ?_
    rw [← coordinateNorm_collarPush hv0 hv1, ← coordinateNorm_collarPush hw0 hw1, h]
  have h₂ : collarFactor (coordinateNorm v) • v = collarFactor (coordinateNorm v) • w := by
    have e : collarPush v = collarFactor (coordinateNorm v) • v := rfl
    have e' : collarPush w = collarFactor (coordinateNorm v) • w := by
      rw [h₁]
      rfl
    rw [← e, ← e', h]
  refine smul_right_injective _ (div_pos (profile_pos (inv_pos.2 (sub_pos.2 hv1)))
    (coordinateNorm_pos hv0)).ne' h₂

theorem regular_collarPush {w : Fin n → ℝ} (h0 : w ≠ 0) (h1 : coordinateNorm w < 1) :
    ContDiffAt ℝ ∞ collarPush w ∧
      ∃ A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ), HasFDerivAt collarPush A w ∧ 0 < A.det := by
  set s := coordinateNorm w with hs
  have hs0 : 0 < s := coordinateNorm_pos h0
  have h2 : (0 : ℝ) < 1 - s := by linarith
  have hinner : HasDerivAt (fun t : ℝ => (1 - t)⁻¹) (1 / (1 - s) ^ 2) s := by
    have h := (hasDerivAt_inv h2.ne').comp s ((hasDerivAt_id s).const_sub 1)
    have e : 1 / (1 - s) ^ 2 = -((1 - s) ^ 2)⁻¹ * -1 := by ring
    rw [e]
    exact h
  obtain ⟨d, hd, hdp⟩ := hasDerivAt_profile_pos (1 - s)⁻¹
  have hnum : HasDerivAt (fun t : ℝ => profile (1 - t)⁻¹) (d * (1 / (1 - s) ^ 2)) s :=
    HasDerivAt.comp (h₂ := profile) (h := fun t : ℝ => (1 - t)⁻¹) s hdp hinner
  have hκ := hnum.div (hasDerivAt_id s) hs0.ne'
  have hp : 0 < profile (1 - s)⁻¹ := profile_pos (inv_pos.2 h2)
  refine ⟨?_, hasFDerivAt_radialMap h0 hκ (div_pos hp hs0) ?_⟩
  · have hsm : ContDiffAt ℝ ∞ collarFactor s := by
      refine ContDiffAt.div ?_ contDiffAt_id hs0.ne'
      exact contDiff_profile.contDiffAt.comp s
        ((contDiffAt_const.sub contDiffAt_id).inv h2.ne')
    exact (hsm.comp w (contDiffAt_coordinateNorm h0)).smul contDiffAt_id
  · rw [← hs, collarFactor]
    have e : profile (1 - s)⁻¹ / s + s * ((d * (1 / (1 - s) ^ 2) * id s -
        profile (1 - s)⁻¹ * 1) / id s ^ 2) = d * (1 / (1 - s) ^ 2) := by
      simp only [id]
      field_simp
      ring
    rw [e]
    exact mul_pos hd (by positivity)

theorem exists_collarPush_eq {y : Fin n → ℝ} (h8 : 1 / 8 < coordinateNorm y)
    (h1 : coordinateNorm y < 1) :
    ∃ w, w ≠ 0 ∧ coordinateNorm w < 1 ∧ collarPush w = y := by
  set v := coordinateNorm y with hv
  have hv0 : 0 < v := lt_trans (by norm_num) h8
  obtain ⟨r, hr0, hr⟩ := exists_profile_eq hv0.le h1
  have hr1 : 1 < r := by
    refine lt_of_not_ge fun h => ?_
    have := strictMono_profile.monotone h
    rw [hr, profile_one] at this
    linarith
  set s := 1 - r⁻¹ with hs
  have hrinv : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr1
  have hrpos : 0 < r⁻¹ := inv_pos.2 (by linarith)
  have hs0 : 0 < s := by rw [hs]; linarith
  have hs1 : s < 1 := by rw [hs]; linarith
  set w := (s / v) • y with hw
  have hwn : coordinateNorm w = s := by
    rw [hw, coordinateNorm_smul (div_nonneg hs0.le hv0.le), ← hv, div_mul_cancel₀ _ hv0.ne']
  have hw0 : w ≠ 0 := fun h => by
    rw [h, coordinateNorm_zero] at hwn
    exact hs0.ne hwn
  refine ⟨w, hw0, hwn ▸ hs1, ?_⟩
  have he : (1 - s)⁻¹ = r := by
    rw [hs, sub_sub_cancel, inv_inv]
  rw [collarPush, radialMap, hwn, collarFactor, he, hr, hw, smul_smul,
    div_mul_div_cancel₀ hs0.ne', div_self hv0.ne', one_smul]

theorem exists_local_smooth_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → E} {x : E} (hf : ContDiffAt ℝ ∞ f x) {A : E →L[ℝ] E}
    (hA : HasFDerivAt f A x) (hdet : 0 < A.det) :
    ∃ g : E → E, ContDiffAt ℝ ∞ g (f x) ∧ (∀ᶠ y in 𝓝 x, g (f y) = y) ∧
      (∀ᶠ y in 𝓝 (f x), f (g y) = y) ∧ HasFDerivAt g (A.inverse) (f x) ∧ 0 < A.inverse.det := by
  have hinj : Injective A := by
    have h : LinearMap.det A.toLinearMap ≠ 0 := hdet.ne'
    have h' := (LinearMap.isUnit_iff_isUnit_det A.toLinearMap).2 (isUnit_iff_ne_zero.2 h)
    exact ((Module.End.isUnit_iff _).1 h').injective
  set e : E ≃L[ℝ] E :=
    (LinearEquiv.ofInjectiveEndo A.toLinearMap hinj).toContinuousLinearEquiv with he
  have hAe : A = (e : E →L[ℝ] E) := by
    ext v
    rfl
  have hfd : HasFDerivAt f (e : E →L[ℝ] E) x := hAe ▸ hA
  have hs : HasStrictFDerivAt f (e : E →L[ℝ] E) x := hf.hasStrictFDerivAt' hfd (by simp)
  have hinv : A.inverse = (e.symm : E →L[ℝ] E) := by
    rw [hAe, ContinuousLinearMap.inverse_equiv]
  refine ⟨hf.localInverse hfd (by simp), hf.to_localInverse hfd (by simp),
    hs.eventually_left_inverse, hs.eventually_right_inverse, ?_, ?_⟩
  · rw [hinv]
    exact hs.to_localInverse.hasFDerivAt
  · have h : A.det * A.inverse.det = 1 := by
      change LinearMap.det A.toLinearMap * LinearMap.det A.inverse.toLinearMap = 1
      rw [← LinearMap.det_comp]
      have e1 : A.toLinearMap ∘ₗ A.inverse.toLinearMap = LinearMap.id := by
        refine LinearMap.ext fun v => ?_
        rw [hinv]
        change A (e.symm v) = v
        exact e.apply_symm_apply v
      rw [e1, LinearMap.det_id]
    exact pos_of_mul_pos_right (h ▸ one_pos) hdet.le

theorem isSmoothOpenEmbedding_of_local_inverse {E H E' H' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {V Y : Type*} [TopologicalSpace V] [ChartedSpace H V] [TopologicalSpace Y] [ChartedSpace H' Y]
    [Nonempty V] {f : V → Y} (hinj : Injective f) (hf : ContMDiff I J ∞ f)
    (hinv : ∀ a, ∃ g : Y → V, ContMDiffAt J I ∞ g (f a) ∧ g (f a) = a ∧
      ∀ᶠ y in 𝓝 (f a), f (g y) = y) :
    IsSmoothOpenEmbedding I J f := by
  have ho : IsOpenMap f := by
    refine fun O hO => isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨g, hg, hga, hge⟩ := hinv a
    have h : ∀ᶠ y in 𝓝 (f a), g y ∈ O :=
      hg.continuousAt.preimage_mem_nhds (hga.symm ▸ hO.mem_nhds ha)
    filter_upwards [h, hge] with y hy hy'
    exact ⟨g y, hy, hy'⟩
  refine ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap hf.continuous hinj ho, fun a => ?_⟩
  set F : PartialDiffeomorph I J V Y ∞ :=
    { toFun := f
      invFun := invFun f
      source := univ
      target := range f
      map_source' := fun v _ => mem_range_self v
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun v _ => leftInverse_invFun hinj v
      right_inv' := fun _ hy => invFun_eq hy
      open_source := isOpen_univ
      open_target := ho.isOpen_range
      contMDiffOn_toFun := hf.contMDiffOn
      contMDiffOn_invFun := by
        rintro _ ⟨b, rfl⟩
        obtain ⟨g, hg, -, hge⟩ := hinv b
        refine (hg.congr_of_eventuallyEq ?_).contMDiffWithinAt
        filter_upwards [hge] with y hy
        conv_lhs => rw [← hy]
        exact leftInverse_invFun hinj _ } with hF
  exact F.isLocalDiffeomorphAt _ _ _ (mem_univ a)

theorem isPositiveChart_of_det_pos {M : OrientedHomotopySphere.{u} n}
    (ψ : OpenPartialHomeomorph M.space (Fin n → ℝ))
    (h : ∀ x ∈ ψ.source, ∃ φ : OpenPartialHomeomorph M.space (Fin n → ℝ),
      IsPositiveChart M φ ∧ x ∈ φ.source ∧ 0 < (fderiv ℝ (φ.symm.trans ψ) (φ x)).det) :
    IsPositiveChart M ψ := by
  rw [isPositiveChart_iff]
  intro x hx
  obtain ⟨φ, hφ, hxφ, hdet⟩ := h x hx
  have e := chartSign_eq_mul_sign M φ ψ x hxφ hx hdet.ne'
  rw [(isPositiveChart_iff M φ).1 hφ x hxφ, sign_pos hdet] at e
  simpa using e

theorem nonempty_connectedSum_of_diffeomorph_sphere (hn : 5 ≤ n)
    (S : OrientedHomotopySphere.{u} n)
    (Φ : S.space ≃ₘ⟮closedModel n, 𝓡 n⟯ HandleSphere (n + 1))
    (M : OrientedHomotopySphere.{u} n) : Nonempty (ConnectedSum S M M) := by
  have : NeZero n := ⟨by omega⟩
  have : PathConnectedSpace M.space := M.pathConnectedSpace (by omega)
  obtain ⟨p₂⟩ : Nonempty M.space := inferInstance
  obtain ⟨d₂, h₂, hd₂p, -, q₂⟩ := exists_positiveDisc M p₂ isOpen_univ (mem_univ _)
  set e := discChart h₂ with he
  have hepos : IsPositiveChart M e.symm := q₂
  have hesrc : ∀ w : Fin n → ℝ, w ∈ e.source ↔ coordinateNorm w < 1 := fun w => by
    rw [he, discChart_source, mem_preimage, mem_ball_zero_iff, coordinateNorm_eq_norm]
  have h0src : (0 : Fin n → ℝ) ∈ e.source := by
    rw [hesrc, coordinateNorm_zero]
    exact one_pos
  have he0 : e 0 = d₂ (ballCenter n) := by
    have h := discChart_coords h₂ (ballCenter n)
    change e ((discCoords n).symm 0) = _ at h
    rwa [map_zero] at h
  set j : Fin n := ⟨0, by omega⟩ with hj
  let := orientedSphereCharts n j
  have := isManifold_orientedSphereCharts j
  set N : OpenPartialHomeomorph (RoundSphere n) (Fin n → ℝ) := northChart n with hN
  have hNtarget : N.target = univ := by
    rw [hN]
    rfl
  have hNsm : ContMDiffOn (𝓡 n) 𝓘(ℝ, Fin n → ℝ) ∞ N N.source := (contMDiffOn_northChart j).1
  have hNsymm : ContMDiff (closedModel n) (𝓡 n) ∞ N.symm := (contMDiff_northChart_symm j).1
  set σ₀ : OpenPartialHomeomorph S.space (Fin n → ℝ) :=
    Φ.toHomeomorph.transOpenPartialHomeomorph N with hσ₀
  set p : S.space := Φ.symm (northPoint n) with hp
  have hσ₀src : σ₀.source = {p}ᶜ := by
    ext x
    change Φ x ∈ N.source ↔ x ≠ p
    have h : N.source = {northPoint n}ᶜ := by
      rw [hN]
      exact stereographic_source (norm_northPole (n := n))
    rw [h, mem_compl_singleton_iff, not_iff_not]
    constructor
    · intro hx
      rw [hp, ← hx]
      exact (Φ.symm_apply_apply x).symm
    · intro hx
      rw [hx, hp]
      exact Φ.apply_symm_apply _
  have hcard : ∃ b : S.space, b ∈ σ₀.source := by
    refine ⟨Φ.symm (southPoint n), ?_⟩
    change Φ (Φ.symm (southPoint n)) ∈ N.source
    rw [Φ.apply_symm_apply]
    exact southPoint_mem_northChart_source
  obtain ⟨b, hb⟩ := hcard
  have hσ₀target : σ₀.target = univ := hNtarget
  have hconn : IsPreconnected σ₀.source := by
    rw [← σ₀.symm_image_target_eq_source, hσ₀target]
    exact (isPreconnected_univ).image _ (σ₀.continuousOn_symm.mono (by rw [hσ₀target]))
  obtain ⟨ρ, hρρ, hρn, hσpos⟩ : ∃ ρ : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ),
      (∀ x, ρ (ρ x) = x) ∧ (∀ x, coordinateNorm (ρ x) = coordinateNorm x) ∧
        IsPositiveChart S (σ₀.transHomeomorph ρ.toHomeomorph) := by
    by_cases h : chartSign S σ₀ b hb = generatorSign.{u} n
    · refine ⟨ContinuousLinearEquiv.refl ℝ _, fun _ => rfl, fun _ => rfl, ?_⟩
      have h' := isPositiveChart_of_isPreconnected S σ₀ hconn b hb h
      exact h'
    have hflipflip : ∀ x : Fin n → ℝ, flipCoordinate j (flipCoordinate j x) = x := fun x => by
      ext i
      by_cases hi : i = j
      · subst hi
        simp [flipCoordinate_apply]
      · simp [flipCoordinate_apply, hi]
    have hflipn : ∀ x : Fin n → ℝ, coordinateNorm (flipCoordinate j x) = coordinateNorm x :=
      fun x => by
      refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
      by_cases hi : i = j
      · subst hi
        simp [flipCoordinate_apply]
      · simp [flipCoordinate_apply, hi]
    refine ⟨flipCoordinate j, hflipflip, hflipn, ?_⟩
    set σ₁ := σ₀.transHomeomorph (flipCoordinate j).toHomeomorph with hσ₁
    have hb₁ : b ∈ σ₁.source := hb
    refine isPositiveChart_of_isPreconnected S σ₁ hconn b hb₁ ?_
    have htr : (σ₀.symm.trans σ₁) =ᶠ[𝓝 (σ₀ b)] flipCoordinate j := by
      have hopen : (σ₀.symm.trans σ₁).source ∈ 𝓝 (σ₀ b) := by
        refine (σ₀.symm.trans σ₁).open_source.mem_nhds ⟨σ₀.map_source hb, ?_⟩
        change σ₀.symm (σ₀ b) ∈ σ₀.source
        rw [σ₀.left_inv hb]
        exact hb
      filter_upwards [hopen] with y hy
      change flipCoordinate j (σ₀ (σ₀.symm y)) = flipCoordinate j y
      rw [σ₀.right_inv hy.1]
    have hdet : (fderiv ℝ (σ₀.symm.trans σ₁) (σ₀ b)).det = -1 := by
      rw [htr.fderiv_eq, (flipCoordinate j).fderiv]
      exact det_flipCoordinate j
    have e' := chartSign_eq_mul_sign S σ₀ σ₁ b hb hb₁ (by rw [hdet]; norm_num)
    rw [hdet, sign_neg (by norm_num : (-1 : ℝ) < 0)] at e'
    have hu := isUnit_generatorSign.{u} n
    have hu0 := isUnit_chartSign S σ₀ b hb
    have e'' : chartSign S σ₁ b hb₁ = -chartSign S σ₀ b hb := by simpa using e'
    rcases Int.isUnit_iff.1 hu with g1 | g1 <;> rcases Int.isUnit_iff.1 hu0 with g0 | g0 <;> omega
  set σ : OpenPartialHomeomorph S.space (Fin n → ℝ) := σ₀.transHomeomorph ρ.toHomeomorph with hσ
  have hσsrc : σ.source = {p}ᶜ := hσ₀src
  have hσtarget : σ.target = univ := by
    ext x
    change ρ.symm x ∈ σ₀.target ↔ x ∈ univ
    rw [hσ₀target]
    simp
  have hσsm : ContMDiffOn (closedModel n) 𝓘(ℝ, Fin n → ℝ) ∞ σ σ.source := by
    have h₁ : ContMDiffOn (closedModel n) 𝓘(ℝ, Fin n → ℝ) ∞ (fun x => N (Φ x)) σ.source :=
      hNsm.comp Φ.contMDiff.contMDiffOn fun x hx => hx
    exact ρ.contDiff.contMDiff.comp_contMDiffOn h₁
  have hσsymm : ContMDiff (closedModel n) (closedModel n) ∞ σ.symm := by
    have h₁ : ContMDiff (closedModel n) (closedModel n) ∞ fun y => Φ.symm (N.symm (ρ.symm y)) :=
      Φ.symm.contMDiff.comp (hNsymm.comp ρ.symm.contDiff.contMDiff)
    exact h₁
  set four : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (4 : ℝ) four_ne_zero) with hfour
  set L : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := (ρ.trans (flipCoordinate j)).trans four with hL
  have hLapply : ∀ x, L x = (4 : ℝ) • flipCoordinate j (ρ x) := fun x => rfl
  set d₀ : (Fin n → ℝ) → S.space := fun w => Φ.symm ((southChart n j).symm (L w)) with hd₀
  have hStarget : (southChart n j).target = univ := rfl
  have hSsymm : ContMDiff (closedModel n) (𝓡 n) ∞ (southChart n j).symm :=
    (contMDiff_northChart_symm j).2
  have hSsm : ContMDiffOn (𝓡 n) 𝓘(ℝ, Fin n → ℝ) ∞ (southChart n j) (southChart n j).source :=
    (contMDiffOn_northChart j).2
  have hd₀sm : ContMDiff (closedModel n) (closedModel n) ∞ d₀ :=
    Φ.symm.contMDiff.comp (hSsymm.comp L.contDiff.contMDiff)
  have hd₀inj : Injective d₀ := fun a b' h => by
    have h₁ := Φ.symm.injective h
    have h₂ := (southChart n j).symm.injOn (show L a ∈ (southChart n j).symm.source by
      change L a ∈ (southChart n j).target
      rw [hStarget]; exact mem_univ _) (show L b' ∈ (southChart n j).symm.source by
      change L b' ∈ (southChart n j).target
      rw [hStarget]; exact mem_univ _) h₁
    exact L.injective h₂
  have hd₀open : IsOpenMap d₀ := by
    intro O hO
    have h₁ : IsOpen (L '' O) := L.toHomeomorph.isOpenMap O hO
    have h₂ : IsOpen ((southChart n j).symm '' (L '' O)) :=
      (southChart n j).symm.isOpen_image_of_subset_source h₁ (by
        change L '' O ⊆ (southChart n j).target
        rw [hStarget]; exact subset_univ _)
    have e' : d₀ '' O = Φ.symm '' ((southChart n j).symm '' (L '' O)) := by
      rw [image_image, image_image]
    rw [e']
    exact Φ.symm.toHomeomorph.isOpenMap _ h₂
  have hd₀0 : d₀ 0 = p := by
    change Φ.symm ((southChart n j).symm (L 0)) = Φ.symm (northPoint n)
    rw [map_zero, ← southChart_northPoint j,
      (southChart n j).left_inv (northPoint_mem_southChart_source j)]
  have hσd₀ : ∀ w : Fin n → ℝ, w ≠ 0 → d₀ w ≠ p ∧ σ (d₀ w) = (∑ i, w i ^ 2)⁻¹ • w := by
    intro w hw
    have hne : d₀ w ≠ p := fun h => hw (hd₀inj (h.trans hd₀0.symm))
    refine ⟨hne, ?_⟩
    have hLw : L w ≠ 0 := fun h => hw (L.injective (h.trans (map_zero L).symm))
    change ρ (N (Φ (Φ.symm ((southChart n j).symm (L w))))) = _
    rw [Φ.apply_symm_apply, hN, southChart_symm_trans_northChart j _ hLw]
    have hsum : ∑ i, (L w) i ^ 2 = 16 * ∑ i, w i ^ 2 := by
      have h₁ : ∀ x : Fin n → ℝ, ∑ i, x i ^ 2 = coordinateNorm x ^ 2 := fun x =>
        (coordinateNorm_sq x).symm
      rw [h₁, h₁, hLapply, coordinateNorm_smul (by norm_num : (0 : ℝ) ≤ 4)]
      have h₂ : coordinateNorm (flipCoordinate j (ρ w)) = coordinateNorm w := by
        have h₃ : coordinateNorm (flipCoordinate j (ρ w)) = coordinateNorm (ρ w) := by
          refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
          by_cases hi : i = j
          · subst hi
            simp [flipCoordinate_apply]
          · simp [flipCoordinate_apply, hi]
        rw [h₃, hρn]
      rw [h₂]
      ring
    have hs := sum_sq_pos hw
    have hinv : inversionFour (L w) = (∑ i, w i ^ 2)⁻¹ • flipCoordinate j (ρ w) := by
      rw [inversionFour, hsum, hLapply, smul_smul]
      congr 1
      field_simp
      ring
    rw [hinv, map_smul, map_smul]
    have hff : flipCoordinate j (flipCoordinate j (ρ w)) = ρ w := by
      ext i
      by_cases hi : i = j
      · subst hi
        simp [flipCoordinate_apply]
      · simp [flipCoordinate_apply, hi]
    rw [hff, hρρ]
  set d₁ : openUnitBall n → S.space := fun z => d₀ ((discCoords n).symm z.1) with hd₁
  have hballne : Nonempty (openUnitBall n) := ⟨ballCenter n⟩
  have hd₁c : d₁ (ballCenter n) = p := by
    change d₀ ((discCoords n).symm 0) = p
    rw [map_zero, hd₀0]
  have h₁ : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d₁ := by
    refine isSmoothOpenEmbedding_of_local_inverse (fun a b' h => ?_) ?_ ?_
    · exact Subtype.ext ((discCoords n).symm.injective (hd₀inj h))
    · exact hd₀sm.comp ((discCoords n).symm.contDiff.contMDiff.comp contMDiff_subtype_val)
    · intro a
      set w := (discCoords n).symm a.1 with hw
      have hLw : (southChart n j).symm (L w) ∈ (southChart n j).source :=
        (southChart n j).map_target (by rw [hStarget]; exact mem_univ _)
      set back : S.space → EuclideanSpace ℝ (Fin n) :=
        fun y => discCoords n (L.symm (southChart n j (Φ y))) with hback
      have hbackd : ∀ v, back (d₀ v) = discCoords n v := fun v => by
        change discCoords n (L.symm (southChart n j (Φ (Φ.symm
          ((southChart n j).symm (L v)))))) = _
        rw [Φ.apply_symm_apply, (southChart n j).right_inv (by rw [hStarget]; exact mem_univ _),
          L.symm_apply_apply]
      have hbacksm : ContMDiffAt (closedModel n) (𝓡 n) ∞ back (d₀ w) := by
        have h₃ : ContMDiffAt (𝓡 n) 𝓘(ℝ, Fin n → ℝ) ∞ (southChart n j) (Φ (d₀ w)) := by
          refine hSsm.contMDiffAt ((southChart n j).open_source.mem_nhds ?_)
          change Φ (Φ.symm ((southChart n j).symm (L w))) ∈ _
          rw [Φ.apply_symm_apply]
          exact hLw
        exact ((discCoords n).contDiff.comp L.symm.contDiff).contMDiff.contMDiffAt.comp _
          (h₃.comp _ Φ.contMDiff.contMDiffAt)
      have hback0 : back (d₀ w) = a.1 := by
        rw [hbackd, hw, (discCoords n).apply_symm_apply]
      classical
      set g : S.space → openUnitBall n := fun y =>
        if hy : back y ∈ openUnitBall n then ⟨back y, hy⟩ else a with hg
      have hmem : ∀ᶠ y in 𝓝 (d₀ w), back y ∈ openUnitBall n :=
        hbacksm.continuousAt.preimage_mem_nhds
          ((openUnitBall n).isOpen.mem_nhds (by rw [hback0]; exact a.2))
      refine ⟨g, ?_, ?_, ?_⟩
      · refine contMDiffAt_opens (hbacksm.congr_of_eventuallyEq ?_)
        filter_upwards [hmem] with y hy
        simp only [hg, dite_eq_left hy]
      · have hb' : back (d₀ w) ∈ openUnitBall n := hmem.self_of_nhds
        change g (d₀ w) = a
        simp only [hg, dite_eq_left hb']
        exact Subtype.ext hback0
      · have hrange : ∀ᶠ y in 𝓝 (d₀ w), y ∈ range d₀ :=
          (hd₀open.isOpen_range).mem_nhds (mem_range_self w)
        change ∀ᶠ y in 𝓝 (d₀ w), d₀ ((discCoords n).symm (g y).1) = y
        filter_upwards [hmem, hrange] with y hy hyr
        obtain ⟨v, rfl⟩ := hyr
        simp only [hg, dite_eq_left hy]
        rw [hbackd, (discCoords n).symm_apply_apply]
  have hp₁ : p = d₁ (ballCenter n) := hd₁c.symm
  have hp₂ : d₂ (ballCenter n) = e 0 := he0.symm
  set f₁ : puncture S (d₁ (ballCenter n)) → M.space := fun a => e (pushMap (σ a.1)) with hf₁
  have hpushsrc : ∀ x, pushMap (σ x) ∈ e.source := fun x => by
    rw [hesrc, coordinateNorm_pushMap]
    exact profile_lt_one _
  have hmemσ : ∀ a : puncture S (d₁ (ballCenter n)), a.1 ∈ σ.source := fun a => by
    rw [hσsrc, hp₁]
    exact a.2
  have hf₁inj : Injective f₁ := fun a a' h => by
    have h₃ := e.injOn (hpushsrc a.1) (hpushsrc a'.1) h
    exact Subtype.ext (σ.injOn (hmemσ a) (hmemσ a') (injective_pushMap h₃))
  have hesm : ContMDiffOn (closedModel n) (closedModel n) ∞ e e.source :=
    contMDiffOn_discChart h₂
  have hesymm : ContMDiffOn (closedModel n) (closedModel n) ∞ e.symm e.target :=
    contMDiffOn_discChart_symm h₂
  have hf₁sm : ContMDiff (closedModel n) (closedModel n) ∞ f₁ := fun a => by
    have h₃ : ContMDiffAt (closedModel n) (closedModel n) ∞ (fun x => e (pushMap (σ x))) a.1 := by
      have h₄ : ContMDiffAt (closedModel n) 𝓘(ℝ, Fin n → ℝ) ∞ σ a.1 :=
        hσsm.contMDiffAt (σ.open_source.mem_nhds (hmemσ a))
      have h₅ : ContMDiffAt (closedModel n) (closedModel n) ∞ pushMap (σ a.1) :=
        (regular_pushMap (σ a.1)).1.contMDiffAt
      have h₆ : ContMDiffAt (closedModel n) (closedModel n) ∞ e (pushMap (σ a.1)) :=
        hesm.contMDiffAt (e.open_source.mem_nhds (hpushsrc _))
      exact ContMDiffAt.comp (g := e) (f := fun x => pushMap (σ x)) a.1 h₆
        (ContMDiffAt.comp (g := pushMap) (f := σ) a.1 h₅ h₄)
    exact contMDiffAt_subtype_iff.2 h₃
  have hne₁ : Nonempty (puncture S (d₁ (ballCenter n))) := ⟨⟨b, by
    change b ≠ d₁ (ballCenter n)
    rw [hd₁c]
    have h := hb
    rw [hσ₀src] at h
    exact h⟩⟩
  have inv₁ : ∀ a : puncture S (d₁ (ballCenter n)), ∃ g : (Fin n → ℝ) → (Fin n → ℝ),
      ContDiffAt ℝ ∞ g (pushMap (σ a.1)) ∧ g (pushMap (σ a.1)) = σ a.1 ∧
        (∀ᶠ z in 𝓝 (pushMap (σ a.1)), pushMap (g z) = z) ∧
          ∃ B : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ), HasFDerivAt g B (pushMap (σ a.1)) ∧ 0 < B.det := by
    intro a
    obtain ⟨hs, A, hA, hdet⟩ := regular_pushMap (σ a.1)
    obtain ⟨g, hg, hgl, hgr, hgd, hgdet⟩ := exists_local_smooth_inverse hs hA hdet
    exact ⟨g, hg, hgl.self_of_nhds, hgr, _, hgd, hgdet⟩
  have s₁ : IsSmoothOpenEmbedding (closedModel n) (closedModel n) f₁ := by
    refine isSmoothOpenEmbedding_of_local_inverse hf₁inj hf₁sm fun a => ?_
    obtain ⟨g, hg, hga, hgr, -⟩ := inv₁ a
    classical
    set back : M.space → S.space := fun y => σ.symm (g (e.symm y)) with hback
    set h' : M.space → puncture S (d₁ (ballCenter n)) := fun y =>
      if hy : back y ∈ puncture S (d₁ (ballCenter n)) then ⟨back y, hy⟩ else a with hh'
    have hsy : e.symm (f₁ a) = pushMap (σ a.1) := e.left_inv (hpushsrc _)
    have htgt : f₁ a ∈ e.target := e.map_source (hpushsrc _)
    have hbacksm : ContMDiffAt (closedModel n) (closedModel n) ∞ back (f₁ a) := by
      have h₃ : ContMDiffAt (closedModel n) (closedModel n) ∞ e.symm (f₁ a) :=
        hesymm.contMDiffAt (e.open_target.mem_nhds htgt)
      have h₄ : ContMDiffAt (closedModel n) (closedModel n) ∞ g (e.symm (f₁ a)) := by
        rw [hsy]
        exact hg.contMDiffAt
      exact ContMDiffAt.comp (g := σ.symm) (f := fun y => g (e.symm y)) (f₁ a) hσsymm.contMDiffAt
        (ContMDiffAt.comp (g := g) (f := e.symm) (f₁ a) h₄ h₃)
    have hback0 : back (f₁ a) = a.1 := by
      change σ.symm (g (e.symm (f₁ a))) = a.1
      rw [hsy, hga]
      exact σ.left_inv (hmemσ a)
    have hmem : ∀ᶠ y in 𝓝 (f₁ a), back y ∈ puncture S (d₁ (ballCenter n)) :=
      hbacksm.continuousAt.preimage_mem_nhds
        ((puncture S (d₁ (ballCenter n))).isOpen.mem_nhds (by rw [hback0]; exact a.2))
    refine ⟨h', contMDiffAt_opens (hbacksm.congr_of_eventuallyEq ?_), ?_, ?_⟩
    · filter_upwards [hmem] with y hy
      simp only [hh', dite_eq_left hy]
    · have hy : back (f₁ a) ∈ puncture S (d₁ (ballCenter n)) := hmem.self_of_nhds
      simp only [hh', dite_eq_left hy]
      exact Subtype.ext hback0
    · have hcont : ContinuousAt e.symm (f₁ a) := e.continuousAt_symm htgt
      have hr : ∀ᶠ y in 𝓝 (f₁ a), pushMap (g (e.symm y)) = e.symm y :=
        hcont.tendsto.eventually (hsy.symm ▸ hgr)
      filter_upwards [hmem, hr, e.open_target.mem_nhds htgt] with y hy hy₁ hy₂
      simp only [hh', dite_eq_left hy]
      change e (pushMap (σ (σ.symm (g (e.symm y))))) = y
      rw [σ.right_inv (by rw [hσtarget]; exact mem_univ _), hy₁]
      exact e.right_inv hy₂
  set f₂ : puncture M (d₂ (ballCenter n)) → M.space := fun y => by
    classical
    exact if (y.1 ∈ e.target) then e (collarPush (e.symm y.1)) else y.1 with hf₂
  have hf₂in : ∀ y : puncture M (d₂ (ballCenter n)), y.1 ∈ e.target →
      f₂ y = e (collarPush (e.symm y.1)) := fun y hy => by
    classical
    exact ite_eq_left hy
  have hf₂out : ∀ y : puncture M (d₂ (ballCenter n)), y.1 ∉ e.target → f₂ y = y.1 := fun y hy => by
    classical
    exact ite_eq_right hy
  have hcoord : ∀ y : puncture M (d₂ (ballCenter n)), y.1 ∈ e.target →
      e.symm y.1 ≠ 0 ∧ coordinateNorm (e.symm y.1) < 1 := fun y hy => by
    refine ⟨fun h => y.2 ?_, (hesrc _).1 (e.map_target hy)⟩
    exact (e.right_inv hy).symm.trans ((congrArg e h).trans hp₂.symm)
  have hcpsrc : ∀ u : Fin n → ℝ, u ≠ 0 → coordinateNorm u < 1 → collarPush u ∈ e.source :=
    fun u h0 h1 => by
    rw [hesrc, coordinateNorm_collarPush h0 h1]
    exact profile_lt_one _
  have hf₂tgt : ∀ y : puncture M (d₂ (ballCenter n)), y.1 ∈ e.target → f₂ y ∈ e.target ∧
      e.symm (f₂ y) = collarPush (e.symm y.1) := fun y hy => by
    have h := hcpsrc _ (hcoord y hy).1 (hcoord y hy).2
    rw [hf₂in y hy]
    exact ⟨e.map_source h, e.left_inv h⟩
  set K : Set M.space := e '' {w | coordinateNorm w ≤ 3 / 4} with hK
  have hKsrc : {w : Fin n → ℝ | coordinateNorm w ≤ 3 / 4} ⊆ e.source := fun w hw =>
    (hesrc w).2 (lt_of_le_of_lt hw (by norm_num))
  have hKc : IsCompact K := by
    have h : IsCompact {w : Fin n → ℝ | coordinateNorm w ≤ 3 / 4} := by
      have e' : {w : Fin n → ℝ | coordinateNorm w ≤ 3 / 4} =
          (discCoords n).symm '' closedBall 0 (3 / 4) := by
        ext w
        rw [mem_ofPred_eq, coordinateNorm_eq_norm]
        constructor
        · intro hw
          exact ⟨discCoords n w, mem_closedBall_zero_iff.2 hw, (discCoords n).symm_apply_apply w⟩
        · rintro ⟨v, hv, rfl⟩
          rw [(discCoords n).apply_symm_apply]
          exact mem_closedBall_zero_iff.1 hv
      rw [e']
      exact (isCompact_closedBall _ _).image (discCoords n).symm.continuous
    exact h.image_of_continuousOn (e.continuousOn.mono hKsrc)
  have hf₂K : ∀ y : puncture M (d₂ (ballCenter n)), y.1 ∉ K → f₂ y = y.1 := fun y hy => by
    by_cases ht : y.1 ∈ e.target
    swap
    · exact hf₂out y ht
    have h34 : 3 / 4 ≤ coordinateNorm (e.symm y.1) :=
      le_of_lt (lt_of_not_ge fun h => hy ⟨_, h, e.right_inv ht⟩)
    rw [hf₂in y ht, collarPush_of_ge h34 (hcoord y ht).2]
    exact e.right_inv ht
  have hf₂inj : Injective f₂ := fun y y' h => by
    refine Subtype.ext ?_
    by_cases ht : y.1 ∈ e.target <;> by_cases ht' : y'.1 ∈ e.target
    · have h₃ := congrArg e.symm h
      rw [(hf₂tgt y ht).2, (hf₂tgt y' ht').2] at h₃
      have h₄ := injOn_collarPush (hcoord y ht) (hcoord y' ht') h₃
      exact e.symm.injOn ht ht' h₄
    · exact absurd (show y'.1 ∈ e.target by
        rw [← hf₂out y' ht', ← h]
        exact (hf₂tgt y ht).1) ht'
    · exact absurd (show y.1 ∈ e.target by
        rw [← hf₂out y ht, h]
        exact (hf₂tgt y' ht').1) ht
    · rwa [hf₂out y ht, hf₂out y' ht'] at h
  have inv₂ : ∀ y : puncture M (d₂ (ballCenter n)), y.1 ∈ e.target →
      ∃ g : (Fin n → ℝ) → (Fin n → ℝ), ContDiffAt ℝ ∞ g (collarPush (e.symm y.1)) ∧
        g (collarPush (e.symm y.1)) = e.symm y.1 ∧
        (∀ᶠ z in 𝓝 (collarPush (e.symm y.1)), collarPush (g z) = z) ∧
          ∃ B : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ),
            HasFDerivAt g B (collarPush (e.symm y.1)) ∧ 0 < B.det := by
    intro y hy
    obtain ⟨hs, A, hA, hdet⟩ := regular_collarPush (hcoord y hy).1 (hcoord y hy).2
    obtain ⟨g, hg, hgl, hgr, hgd, hgdet⟩ := exists_local_smooth_inverse hs hA hdet
    exact ⟨g, hg, hgl.self_of_nhds, hgr, _, hgd, hgdet⟩
  have hf₂sm : ContMDiff (closedModel n) (closedModel n) ∞ f₂ := fun y => by
    by_cases ht : y.1 ∈ e.target
    · have h₃ : ContMDiffAt (closedModel n) (closedModel n) ∞
          (fun x => e (collarPush (e.symm x))) y.1 := by
        have h₄ : ContMDiffAt (closedModel n) (closedModel n) ∞ e.symm y.1 :=
          hesymm.contMDiffAt (e.open_target.mem_nhds ht)
        have h₅ : ContMDiffAt (closedModel n) (closedModel n) ∞ collarPush (e.symm y.1) :=
          (regular_collarPush (hcoord y ht).1 (hcoord y ht).2).1.contMDiffAt
        have h₆ : ContMDiffAt (closedModel n) (closedModel n) ∞ e (collarPush (e.symm y.1)) :=
          hesm.contMDiffAt (e.open_source.mem_nhds (hcpsrc _ (hcoord y ht).1 (hcoord y ht).2))
        exact ContMDiffAt.comp (g := e) (f := fun x => collarPush (e.symm x)) y.1 h₆
          (ContMDiffAt.comp (g := collarPush) (f := e.symm) y.1 h₅ h₄)
      refine (contMDiffAt_subtype_iff.2 h₃).congr_of_eventuallyEq ?_
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
        (e.open_target.mem_nhds ht)] with x hx
      exact hf₂in x hx
    · have hyK : y.1 ∉ K := fun ⟨w, hw, he'⟩ => ht (he' ▸ e.map_source (hKsrc hw))
      refine (contMDiff_subtype_val.contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
        (hKc.isClosed.isOpen_compl.mem_nhds hyK)] with x hx
      exact hf₂K x hx
  have hne₂ : Nonempty (puncture M (d₂ (ballCenter n))) := nonempty_puncture h₂.isOpenEmbedding
  have s₂ : IsSmoothOpenEmbedding (closedModel n) (closedModel n) f₂ := by
    refine isSmoothOpenEmbedding_of_local_inverse hf₂inj hf₂sm fun a => ?_
    classical
    by_cases ht : a.1 ∈ e.target
    · obtain ⟨g, hg, hga, hgr, -⟩ := inv₂ a ht
      set back : M.space → M.space := fun y => e (g (e.symm y)) with hback
      set h' : M.space → puncture M (d₂ (ballCenter n)) := fun y =>
        if hy : back y ∈ puncture M (d₂ (ballCenter n)) then ⟨back y, hy⟩ else a with hh'
      have hsy : e.symm (f₂ a) = collarPush (e.symm a.1) := (hf₂tgt a ht).2
      have htgt : f₂ a ∈ e.target := (hf₂tgt a ht).1
      have hbacksm : ContMDiffAt (closedModel n) (closedModel n) ∞ back (f₂ a) := by
        have h₃ : ContMDiffAt (closedModel n) (closedModel n) ∞ e.symm (f₂ a) :=
          hesymm.contMDiffAt (e.open_target.mem_nhds htgt)
        have h₄ : ContMDiffAt (closedModel n) (closedModel n) ∞ g (e.symm (f₂ a)) := by
          rw [hsy]
          exact hg.contMDiffAt
        have h₅ : ContMDiffAt (closedModel n) (closedModel n) ∞ e (g (e.symm (f₂ a))) := by
          rw [hsy, hga]
          exact hesm.contMDiffAt (e.open_source.mem_nhds (e.map_target ht))
        exact ContMDiffAt.comp (g := e) (f := fun y => g (e.symm y)) (f₂ a) h₅
          (ContMDiffAt.comp (g := g) (f := e.symm) (f₂ a) h₄ h₃)
      have hback0 : back (f₂ a) = a.1 := by
        change e (g (e.symm (f₂ a))) = a.1
        rw [hsy, hga]
        exact e.right_inv ht
      have hmem : ∀ᶠ y in 𝓝 (f₂ a), back y ∈ puncture M (d₂ (ballCenter n)) :=
        hbacksm.continuousAt.preimage_mem_nhds
          ((puncture M (d₂ (ballCenter n))).isOpen.mem_nhds (by rw [hback0]; exact a.2))
      refine ⟨h', contMDiffAt_opens (hbacksm.congr_of_eventuallyEq ?_), ?_, ?_⟩
      · filter_upwards [hmem] with y hy
        simp only [hh', dite_eq_left hy]
      · have hy : back (f₂ a) ∈ puncture M (d₂ (ballCenter n)) := hmem.self_of_nhds
        simp only [hh', dite_eq_left hy]
        exact Subtype.ext hback0
      · have hcont : ContinuousAt e.symm (f₂ a) := e.continuousAt_symm htgt
        have hr : ∀ᶠ y in 𝓝 (f₂ a), collarPush (g (e.symm y)) = e.symm y :=
          hcont.tendsto.eventually (hsy.symm ▸ hgr)
        have hsrc : ∀ᶠ y in 𝓝 (f₂ a), g (e.symm y) ∈ e.source := by
          have h₆ : ContinuousAt (fun y => g (e.symm y)) (f₂ a) := by
            refine ContinuousAt.comp (g := g) ?_ hcont
            rw [hsy]
            exact hg.continuousAt
          refine h₆.preimage_mem_nhds (e.open_source.mem_nhds ?_)
          rw [hsy, hga]
          exact e.map_target ht
        filter_upwards [hmem, hr, hsrc, e.open_target.mem_nhds htgt] with y hy hy₁ hy₂ hy₃
        simp only [hh', dite_eq_left hy]
        have hb' : back y ∈ e.target := e.map_source hy₂
        rw [hf₂in _ hb']
        change e (collarPush (e.symm (e (g (e.symm y))))) = y
        rw [e.left_inv hy₂, hy₁]
        exact e.right_inv hy₃
    · have haK : a.1 ∉ K := fun ⟨w, hw, he'⟩ => ht (he' ▸ e.map_source (hKsrc hw))
      set h' : M.space → puncture M (d₂ (ballCenter n)) := fun y =>
        if hy : y ∈ puncture M (d₂ (ballCenter n)) then ⟨y, hy⟩ else a with hh'
      have hfa : f₂ a = a.1 := hf₂out a ht
      have hmem : ∀ᶠ y in 𝓝 (f₂ a), y ∈ puncture M (d₂ (ballCenter n)) ∧ y ∉ K := by
        rw [hfa]
        exact Filter.Eventually.and ((puncture M (d₂ (ballCenter n))).isOpen.mem_nhds a.2)
          (hKc.isClosed.isOpen_compl.mem_nhds haK)
      refine ⟨h', contMDiffAt_opens (contMDiffAt_id.congr_of_eventuallyEq ?_), ?_, ?_⟩
      · filter_upwards [hmem] with y hy
        simp only [hh', dite_eq_left hy.1, id]
      · have hy : f₂ a ∈ puncture M (d₂ (ballCenter n)) := hmem.self_of_nhds.1
        simp only [hh', dite_eq_left hy]
        exact Subtype.ext hfa
      · filter_upwards [hmem] with y hy
        simp only [hh', dite_eq_left hy.1]
        exact hf₂K _ hy.2
  have hcovers : range f₁ ∪ range f₂ = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases ht : y ∈ e.target
    swap
    · have hy : y ∈ puncture M (d₂ (ballCenter n)) := fun h => ht (by
        rw [mem_singleton_iff.1 h, hp₂]
        exact e.map_source h0src)
      exact Or.inr ⟨⟨y, hy⟩, hf₂out ⟨y, hy⟩ ht⟩
    set w := e.symm y with hw
    have hwsrc : coordinateNorm w < 1 := (hesrc _).1 (e.map_target ht)
    rcases lt_or_ge (1 / 8) (coordinateNorm w) with h8 | h8
    · obtain ⟨u, hu0, hu1, hu⟩ := exists_collarPush_eq h8 hwsrc
      have husrc : u ∈ e.source := (hesrc _).2 hu1
      have hy : e u ∈ puncture M (d₂ (ballCenter n)) := fun h => hu0 (by
        refine e.injOn husrc h0src ?_
        rw [mem_singleton_iff.1 h, hp₂])
      refine Or.inr ⟨⟨e u, hy⟩, ?_⟩
      rw [hf₂in ⟨e u, hy⟩ (e.map_source husrc)]
      change e (collarPush (e.symm (e u))) = y
      rw [e.left_inv husrc, hu]
      exact e.right_inv ht
    · obtain ⟨x, hx⟩ := exists_pushMap_eq hwsrc
      have hsx : σ.symm x ∈ σ.source := σ.map_target (by rw [hσtarget]; exact mem_univ _)
      have hxp : σ.symm x ∈ puncture S (d₁ (ballCenter n)) := by
        rw [hσsrc, hp₁] at hsx
        exact hsx
      refine Or.inl ⟨⟨σ.symm x, hxp⟩, ?_⟩
      change e (pushMap (σ (σ.symm x))) = y
      rw [σ.right_inv (by rw [hσtarget]; exact mem_univ _), hx]
      exact e.right_inv ht
  have hsphere : ∀ s : HandleSphere n, coordinateNorm ((discCoords n).symm s.1) = 1 := fun s => by
    rw [coordinateNorm_eq_norm, (discCoords n).apply_symm_apply]
    exact mem_sphere_zero_iff_norm.1 s.2
  have hd₁σ : ∀ (s : HandleSphere n) (t : ℝ) (z : openUnitBall n), 0 < t →
      (z : EuclideanSpace ℝ (Fin n)) = t • (s : EuclideanSpace ℝ (Fin n)) →
      d₁ z ≠ p ∧ σ (d₁ z) = t⁻¹ • (discCoords n).symm s.1 := by
    intro s t z ht hz
    set v := (discCoords n).symm s.1 with hv
    have hv1 : coordinateNorm v = 1 := hsphere s
    have hzv : (discCoords n).symm z.1 = t • v := by rw [hz, map_smul]
    have hv0 : t • v ≠ 0 := fun h => by
      have := congrArg coordinateNorm h
      rw [coordinateNorm_smul ht.le, hv1, mul_one, coordinateNorm_zero] at this
      exact ht.ne' this
    have h := hσd₀ (t • v) hv0
    change d₀ ((discCoords n).symm z.1) ≠ p ∧ σ (d₀ ((discCoords n).symm z.1)) = _
    rw [hzv]
    refine ⟨h.1, h.2.trans ?_⟩
    have hsum : ∑ i, (t • v) i ^ 2 = t ^ 2 := by
      rw [← coordinateNorm_sq, coordinateNorm_smul ht.le, hv1, mul_one]
    rw [hsum, smul_smul]
    congr 1
    field_simp
  have hpushv : ∀ (v : Fin n → ℝ) (t : ℝ), coordinateNorm v = 1 → 0 < t →
      pushMap (t⁻¹ • v) = profile t⁻¹ • v := by
    intro v t hv ht
    have hn' : coordinateNorm (t⁻¹ • v) = t⁻¹ := by
      rw [coordinateNorm_smul (inv_nonneg.2 ht.le), hv, mul_one]
    rw [pushMap, radialMap, hn', pushFactor_of_pos (inv_pos.2 ht), smul_smul]
    congr 1
    field_simp
  have hcollarv : ∀ (v : Fin n → ℝ) (t : ℝ), coordinateNorm v = 1 → 0 < t → t < 1 →
      collarPush ((1 - t) • v) = profile t⁻¹ • v := by
    intro v t hv ht ht1
    have h₁ : (0 : ℝ) < 1 - t := sub_pos.2 ht1
    have hn' : coordinateNorm ((1 - t) • v) = 1 - t := by
      rw [coordinateNorm_smul h₁.le, hv, mul_one]
    rw [collarPush, radialMap, hn', collarFactor, sub_sub_cancel, smul_smul,
      div_mul_cancel₀ _ h₁.ne']
  have hglue : ∀ a b, f₁ a = f₂ b ↔
      ∃ (s : HandleSphere n) (t : ℝ) (z w : openUnitBall n), t ∈ Ioo (0 : ℝ) 1 ∧
        (z : EuclideanSpace ℝ (Fin n)) = t • (s : EuclideanSpace ℝ (Fin n)) ∧
        (w : EuclideanSpace ℝ (Fin n)) = (1 - t) • (s : EuclideanSpace ℝ (Fin n)) ∧
        d₁ z = a ∧ d₂ w = b := by
    intro a b'
    constructor
    · intro h
      have htgt : f₁ a ∈ e.target := e.map_source (hpushsrc _)
      have hb' : b'.1 ∈ e.target := by
        by_contra hb'
        exact hb' (by rw [← hf₂out b' hb', ← h]; exact htgt)
      set u := e.symm b'.1 with hu
      have hu0 := (hcoord b' hb').1
      have hu1 := (hcoord b' hb').2
      have heq : pushMap (σ a.1) = collarPush u := by
        have h₃ := congrArg e.symm h
        rw [(hf₂tgt b' hb').2] at h₃
        rw [← h₃]
        exact (e.left_inv (hpushsrc _)).symm
      have hun := coordinateNorm_pos hu0
      set t := 1 - coordinateNorm u with ht
      have ht0 : 0 < t := sub_pos.2 hu1
      have ht1 : t < 1 := by rw [ht]; linarith
      set v := (coordinateNorm u)⁻¹ • u with hv
      have hv1 : coordinateNorm v = 1 := by
        rw [hv, coordinateNorm_smul (inv_nonneg.2 hun.le), inv_mul_cancel₀ hun.ne']
      have huv : u = (1 - t) • v := by
        rw [ht, sub_sub_cancel, hv, smul_smul, mul_inv_cancel₀ hun.ne', one_smul]
      have hσa : σ a.1 = t⁻¹ • v := by
        refine injective_pushMap ?_
        rw [hpushv v t hv1 ht0, heq, huv, hcollarv v t hv1 ht0 ht1]
      have hvn : ‖discCoords n v‖ = 1 := by rw [← coordinateNorm_eq_norm, hv1]
      set s : HandleSphere n := ⟨discCoords n v, mem_sphere_zero_iff_norm.2 hvn⟩ with hs
      have hz : t • discCoords n v ∈ openUnitBall n := by
        change t • discCoords n v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1
        rw [mem_ball_zero_iff, norm_smul, hvn, mul_one, Real.norm_of_nonneg ht0.le]
        exact ht1
      have hw : discCoords n u ∈ openUnitBall n := by
        change discCoords n u ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1
        rw [mem_ball_zero_iff, ← coordinateNorm_eq_norm]
        exact hu1
      refine ⟨s, t, ⟨_, hz⟩, ⟨_, hw⟩, ⟨ht0, ht1⟩, rfl, ?_, ?_, ?_⟩
      · change discCoords n u = (1 - t) • discCoords n v
        rw [huv, map_smul]
      · have h₃ := hd₁σ s t ⟨_, hz⟩ ht0 rfl
        have e' : (discCoords n).symm s.1 = v := (discCoords n).symm_apply_apply v
        refine σ.injOn (by rw [hσsrc]; exact h₃.1) (hmemσ a) ?_
        rw [h₃.2, e', hσa]
      · rw [← discChart_apply h₂ hw]
        exact e.right_inv hb'
    · rintro ⟨s, t, z, w, ⟨ht0, ht1⟩, hz, hw, ha, hb'⟩
      set v := (discCoords n).symm s.1 with hv
      have hv1 : coordinateNorm v = 1 := hsphere s
      have hσa : σ a.1 = t⁻¹ • v := by
        rw [← ha]
        exact (hd₁σ s t z ht0 hz).2
      have hwv : (discCoords n).symm w.1 = (1 - t) • v := by rw [hw, map_smul]
      have hwsrc : (1 - t) • v ∈ e.source := by
        rw [hesrc, coordinateNorm_smul (sub_pos.2 ht1).le, hv1, mul_one]
        linarith
      have hbe : b'.1 = e ((1 - t) • v) := by
        rw [← hb', ← hwv]
        exact (discChart_coords h₂ w).symm
      have hbt : b'.1 ∈ e.target := hbe ▸ e.map_source hwsrc
      have hsymm : e.symm b'.1 = (1 - t) • v := by
        rw [hbe]
        exact e.left_inv hwsrc
      rw [hf₂in b' hbt, hsymm]
      change e (pushMap (σ a.1)) = _
      rw [hσa, hpushv v t hv1 ht0, hcollarv v t hv1 ht0 ht1]
  have hor₁ : ∀ x, PreservesOrientationAt S M _ f₁ s₁.isOpenEmbedding x := by
    intro x
    set old := oldChart S (d₁ (ballCenter n)) f₁ s₁.isOpenEmbedding with hold
    have hsrc : σ.source = (puncture S (d₁ (ballCenter n)) : Set S.space) := by
      rw [hσsrc, hp₁]
      rfl
    have hos : old.source = (puncture S (d₁ (ballCenter n)) : Set S.space) := by
      rw [hold, oldChart_source]
      rfl
    refine preservesOrientationAt_of_isPositiveChart S M old _ f₁
      (fun z => (oldChart_coe z).symm) _ x σ
      (by rw [hsrc]; exact x.2) (by rw [hsrc]) (by rw [hsrc, hos]) hσpos ?_
    refine isPositiveChart_of_det_pos _ fun z hz => ?_
    have hzt : z ∈ old.target := hz.1
    rw [hold, oldChart_target] at hzt
    obtain ⟨y, rfl⟩ := hzt
    have htgt : f₁ y ∈ e.target := e.map_source (hpushsrc _)
    have hsy : e.symm (f₁ y) = pushMap (σ y.1) := e.left_inv (hpushsrc _)
    refine ⟨e.symm, hepos, htgt, ?_⟩
    obtain ⟨g, hg, hga, hgr, B, hB, hBdet⟩ := inv₁ y
    have hev : (e.symm.symm.trans (old.symm.trans σ)) =ᶠ[𝓝 (e.symm (f₁ y))] g := by
      rw [hsy]
      have h₁ : ∀ᶠ u in 𝓝 (pushMap (σ y.1)), u ∈ e.source :=
        e.open_source.mem_nhds (hpushsrc _)
      filter_upwards [hgr, h₁] with u hu hu'
      have hgu : σ.symm (g u) ∈ σ.source := σ.map_target (by rw [hσtarget]; exact mem_univ _)
      have hgp : σ.symm (g u) ∈ puncture S (d₁ (ballCenter n)) := by
        have h := hgu
        rw [hsrc] at h
        exact h
      have hfu : f₁ ⟨σ.symm (g u), hgp⟩ = e u := by
        change e (pushMap (σ (σ.symm (g u)))) = e u
        rw [σ.right_inv (by rw [hσtarget]; exact mem_univ _), hu]
      have hinv : old.symm (e u) = σ.symm (g u) := by
        rw [← hfu]
        exact oldChart_symm_apply ⟨_, hgp⟩
      change σ (old.symm (e u)) = g u
      rw [hinv]
      exact σ.right_inv (by rw [hσtarget]; exact mem_univ _)
    rw [hev.fderiv_eq, hsy, hB.fderiv]
    exact hBdet
  have hor₂ : ∀ x, PreservesOrientationAt M M _ f₂ s₂.isOpenEmbedding x := by
    intro x
    set old := oldChart M (d₂ (ballCenter n)) f₂ s₂.isOpenEmbedding with hold
    have hos : old.source = (puncture M (d₂ (ballCenter n)) : Set M.space) := by
      rw [hold, oldChart_source]
      rfl
    by_cases ht : x.1 ∈ e.target
    · set φ := e.symm.restrOpen (puncture M (d₂ (ballCenter n)) : Set M.space)
        (puncture M (d₂ (ballCenter n))).isOpen with hφ
      have hφs : φ.source ⊆ (puncture M (d₂ (ballCenter n)) : Set M.space) := fun _ h => h.2
      have hφpos : IsPositiveChart M φ :=
        isPositiveChart_congr (φ := e.symm) (ψ := φ) (fun _ h => h.1) (fun _ _ => rfl) hepos
      refine preservesOrientationAt_of_isPositiveChart M M old _ f₂
        (fun z => (oldChart_coe z).symm) _ x φ ⟨ht, x.2⟩ hφs
        (by rw [hos]; exact hφs) hφpos ?_
      refine isPositiveChart_of_det_pos _ fun z hz => ?_
      have hzt : z ∈ old.target := hz.1
      rw [hold, oldChart_target] at hzt
      obtain ⟨y, rfl⟩ := hzt
      have hinv : old.symm (f₂ y) = y.1 := oldChart_symm_apply y
      have hyt : y.1 ∈ e.target := by
        have h : old.symm (f₂ y) ∈ φ.source := hz.2
        rw [hinv] at h
        exact h.1
      have hsy := (hf₂tgt y hyt).2
      refine ⟨e.symm, hepos, (hf₂tgt y hyt).1, ?_⟩
      obtain ⟨g, hg, hga, hgr, B, hB, hBdet⟩ := inv₂ y hyt
      have hev : (e.symm.symm.trans (old.symm.trans φ)) =ᶠ[𝓝 (e.symm (f₂ y))] g := by
        rw [hsy]
        have h₁ : ∀ᶠ u in 𝓝 (collarPush (e.symm y.1)), g u ∈ e.source := by
          refine hg.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds ?_)
          rw [hga]
          exact e.map_target hyt
        have h₂' : ∀ᶠ u in 𝓝 (collarPush (e.symm y.1)), e (g u) ∈
            puncture M (d₂ (ballCenter n)) := by
          have h₃ : ContinuousAt (fun u => e (g u)) (collarPush (e.symm y.1)) := by
            refine ContinuousAt.comp (g := e) ?_ hg.continuousAt
            rw [hga]
            exact e.continuousAt (e.map_target hyt)
          refine h₃.preimage_mem_nhds ((puncture M (d₂ (ballCenter n))).isOpen.mem_nhds ?_)
          rw [hga, e.right_inv hyt]
          exact y.2
        filter_upwards [hgr, h₁, h₂'] with u hu hu₁ hu₂
        have hfu : f₂ ⟨e (g u), hu₂⟩ = e u := by
          rw [hf₂in ⟨e (g u), hu₂⟩ (e.map_source hu₁)]
          change e (collarPush (e.symm (e (g u)))) = e u
          rw [e.left_inv hu₁, hu]
        have hinv' : old.symm (e u) = e (g u) := by
          rw [← hfu]
          exact oldChart_symm_apply ⟨_, hu₂⟩
        change e.symm (old.symm (e u)) = g u
        rw [hinv']
        exact e.left_inv hu₁
      rw [hev.fderiv_eq, hsy, hB.fderiv]
      exact hBdet
    · have hxK : x.1 ∉ K := fun ⟨w, hw, he'⟩ => ht (he' ▸ e.map_source (hKsrc hw))
      obtain ⟨ξ, -, hxξ, -, hξ⟩ := exists_isPositiveChart (by omega : 1 ≤ n) M x.1
      set O : Set M.space := (puncture M (d₂ (ballCenter n)) : Set M.space) ∩ Kᶜ with hO
      have hOo : IsOpen O :=
        (puncture M (d₂ (ballCenter n))).isOpen.inter hKc.isClosed.isOpen_compl
      set φ := ξ.restrOpen O hOo with hφ
      have hφs : φ.source ⊆ (puncture M (d₂ (ballCenter n)) : Set M.space) := fun _ h => h.2.1
      have hφpos : IsPositiveChart M φ :=
        isPositiveChart_congr (φ := ξ) (ψ := φ) (fun _ h => h.1) (fun _ _ => rfl) hξ
      refine preservesOrientationAt_of_isPositiveChart M M old _ f₂
        (fun z => (oldChart_coe z).symm) _ x φ ⟨hxξ, x.2, hxK⟩ hφs
        (by rw [hos]; exact hφs) hφpos ?_
      have key : ∀ z ∈ (old.symm.trans φ).source, z ∈ φ.source ∧ old.symm z = z := by
        intro z hz
        have hzt : z ∈ old.target := hz.1
        rw [hold, oldChart_target] at hzt
        obtain ⟨y, rfl⟩ := hzt
        have hinv : old.symm (f₂ y) = y.1 := oldChart_symm_apply y
        have hyφ : y.1 ∈ φ.source := by
          have h : old.symm (f₂ y) ∈ φ.source := hz.2
          rwa [hinv] at h
        have hfy : f₂ y = y.1 := hf₂K y hyφ.2.2
        rw [hinv, hfy]
        exact ⟨hyφ, rfl⟩
      refine isPositiveChart_congr (φ := φ) (ψ := old.symm.trans φ) (fun z hz => (key z hz).1)
        (fun z hz => ?_) hφpos
      change φ (old.symm z) = φ z
      rw [(key z hz).2]
  exact ⟨{
    disc₁ := d₁
    disc₂ := d₂
    disc₁_isSmoothOpenEmbedding := h₁
    disc₂_isSmoothOpenEmbedding := h₂
    old₁ := f₁
    old₂ := f₂
    old₁_isSmoothOpenEmbedding := s₁
    old₂_isSmoothOpenEmbedding := s₂
    covers := hcovers
    old_eq_old := hglue
    old₁_preservesOrientation := hor₁
    old₂_preservesOrientation := hor₂ }⟩

end Novikov.HomotopySphere
