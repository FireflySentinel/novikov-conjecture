module

public import Novikov.WallSurgery.Immersion.Smale.Spaces
public import Mathlib.Analysis.Calculus.FDeriv.WithLp

@[expose] public section

noncomputable section

open Set Function Metric Topology
open scoped ContDiff

namespace Novikov.WallSurgery.Smale

variable {k n : ℕ}

def hemispherePoint (k n : ℕ) (x : 𝔼 k) : 𝔼 n :=
  WithLp.toLp 2 fun j => if hj : j.val < k then 2 * x ⟨j.val, hj⟩ / (1 + ‖x‖ ^ 2)
    else if j.val = k then (1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2) else 0

theorem contDiff_hemispherePoint : ContDiff ℝ ∞ (hemispherePoint k n) := by
  have hd : ∀ x : 𝔼 k, 1 + ‖x‖ ^ 2 ≠ 0 := fun x => by positivity
  have hs : ContDiff ℝ ∞ fun x : 𝔼 k => 1 + ‖x‖ ^ 2 := contDiff_const.add (contDiff_norm_sq ℝ)
  refine contDiff_euclidean.2 fun j => ?_
  by_cases hj : j.val < k
  · simp only [hemispherePoint, dite_eq_left hj]
    have hc : ContDiff ℝ ∞ fun x : 𝔼 k => x ⟨j.val, hj⟩ :=
      contDiff_euclidean.1 (contDiff_id (E := 𝔼 k)) ⟨j.val, hj⟩
    exact (contDiff_const.mul hc).div hs hd
  · by_cases hj' : j.val = k
    · simp only [hemispherePoint, dite_eq_right hj, ite_eq_left hj']
      exact (contDiff_const.sub (contDiff_norm_sq ℝ)).div hs hd
    · simp only [hemispherePoint, dite_eq_right hj, ite_eq_right hj']
      exact contDiff_const

def inclusionLinear (k n : ℕ) : 𝔼 k →ₗ[ℝ] 𝔼 n where
  toFun x := WithLp.toLp 2 fun j => if hj : j.val < k then x ⟨j.val, hj⟩ else 0
  map_add' x y := by
    ext j
    by_cases hj : j.val < k <;> simp [hj]
  map_smul' a x := by
    ext j
    by_cases hj : j.val < k <;> simp [hj]

theorem sum_castLE (h : k ≤ n) (f : Fin n → ℝ) (hf : ∀ j : Fin n, ¬j.val < k → f j = 0) :
    ∑ j, f j = ∑ i : Fin k, f (Fin.castLE h i) := by
  refine (Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ f ?_ fun _ => rfl).symm
  intro j hj
  refine hf j fun hlt => hj ⟨⟨j.val, hlt⟩, Fin.ext rfl⟩

def inclusion (h : k ≤ n) : 𝔼 k →ₗᵢ[ℝ] 𝔼 n :=
  { inclusionLinear k n with
    norm_map' := fun x => by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      rw [sum_castLE h]
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp [inclusionLinear]
      · intro j hj
        simp [inclusionLinear, hj] }

theorem inclusion_apply (h : k ≤ n) (x : 𝔼 k) (j : Fin n) :
    inclusion h x j = if hj : j.val < k then x ⟨j.val, hj⟩ else 0 :=
  rfl

def lastVector (h : k < n) : 𝔼 n := EuclideanSpace.single ⟨k, h⟩ 1

theorem norm_lastVector (h : k < n) : ‖lastVector h‖ = 1 := by
  simp [lastVector]

theorem inner_lastVector (h : k < n) (x : 𝔼 n) : inner ℝ (lastVector h) x = x ⟨k, h⟩ := by
  simp [lastVector, EuclideanSpace.inner_single_left]

theorem inner_lastVector_inclusion (h : k < n) (y : 𝔼 k) :
    inner ℝ (lastVector h) (inclusion h.le y) = (0 : ℝ) := by
  rw [inner_lastVector, inclusion_apply, dite_eq_right (lt_irrefl k)]

theorem hemispherePoint_eq (h : k < n) (x : 𝔼 k) :
    hemispherePoint k n x = inclusion h.le ((2 / (1 + ‖x‖ ^ 2)) • x) +
      ((1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2)) • lastVector h := by
  ext j
  simp only [hemispherePoint, PiLp.add_apply, PiLp.smul_apply, inclusion_apply, lastVector,
    PiLp.single_apply, smul_eq_mul]
  by_cases hj : j.val < k
  · have hne : j ≠ ⟨k, h⟩ := fun he => by
      rw [he] at hj
      exact lt_irrefl k hj
    simp only [dite_eq_left hj, ite_eq_right hne, mul_zero, add_zero]
    ring
  by_cases hj' : j.val = k
  · have he : j = ⟨k, h⟩ := Fin.ext hj'
    simp only [dite_eq_right hj, ite_eq_left hj', ite_eq_left he, mul_one, zero_add]
  have hne : j ≠ ⟨k, h⟩ := fun he => hj' (by rw [he])
  simp only [dite_eq_right hj, ite_eq_right hj', ite_eq_right hne, mul_zero, add_zero]

theorem inclusion_hemispherePoint {K : ℕ} (hK : K = k + 1) (hKn : K ≤ n)
    (x : 𝔼 k) : inclusion hKn (hemispherePoint k K x) = hemispherePoint k n x := by
  ext j
  rw [inclusion_apply]
  by_cases hj : j.val < K
  · rw [dite_eq_left hj]
    rfl
  · rw [dite_eq_right hj]
    have h1 : ¬j.val < k := by omega
    have h2 : j.val ≠ k := by omega
    simp only [hemispherePoint, dite_eq_right h1, ite_eq_right h2]

def head (k : ℕ) (q : 𝔼 (k + 1)) : 𝔼 k := WithLp.toLp 2 fun i => q i.castSucc

def height (k : ℕ) (q : 𝔼 (k + 1)) : ℝ := q (Fin.last k)

theorem contDiff_head : ContDiff ℝ ∞ (head k) :=
  contDiff_euclidean.2 fun i => contDiff_euclidean.1 (contDiff_id (E := 𝔼 (k + 1))) i.castSucc

theorem contDiff_height : ContDiff ℝ ∞ (height k) :=
  contDiff_euclidean.1 (contDiff_id (E := 𝔼 (k + 1))) (Fin.last k)

theorem norm_sq_head_height (q : 𝔼 (k + 1)) : ‖q‖ ^ 2 = ‖head k q‖ ^ 2 + height k q ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  rfl

def stereo (k : ℕ) (q : 𝔼 (k + 1)) : 𝔼 k := (1 + height k q)⁻¹ • head k q

abbrev cap (k : ℕ) (x : 𝔼 k) : 𝔼 (k + 1) := hemispherePoint k (k + 1) x

theorem head_cap (x : 𝔼 k) : head k (cap k x) = (2 / (1 + ‖x‖ ^ 2)) • x := by
  ext i
  change hemispherePoint k (k + 1) x i.castSucc = (2 / (1 + ‖x‖ ^ 2)) * x i
  have hi : (i.castSucc : Fin (k + 1)).val < k := i.isLt
  simp only [hemispherePoint, dite_eq_left hi]
  change 2 * x i / (1 + ‖x‖ ^ 2) = 2 / (1 + ‖x‖ ^ 2) * x i
  ring

theorem height_cap (x : 𝔼 k) : height k (cap k x) = (1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2) := by
  change hemispherePoint k (k + 1) x (Fin.last k) = _
  simp only [hemispherePoint, Fin.val_last, lt_irrefl, dite_false, ite_true]

theorem norm_cap (x : 𝔼 k) : ‖cap k x‖ = 1 := by
  have h : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  have h1 : ‖cap k x‖ ^ 2 = 1 := by
    rw [norm_sq_head_height, head_cap, height_cap, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  nlinarith [norm_nonneg (cap k x)]

theorem cap_mem_sphere (x : 𝔼 k) : cap k x ∈ sphere (0 : 𝔼 (k + 1)) 1 :=
  mem_sphere_zero_iff_norm.2 (norm_cap x)

theorem one_add_height_cap (x : 𝔼 k) : 1 + height k (cap k x) = 2 / (1 + ‖x‖ ^ 2) := by
  have h : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  rw [height_cap]
  field_simp
  ring

theorem stereo_cap (x : 𝔼 k) : stereo k (cap k x) = x := by
  have h : (2 : ℝ) / (1 + ‖x‖ ^ 2) ≠ 0 := div_ne_zero two_ne_zero (by positivity)
  rw [stereo, one_add_height_cap, head_cap, inv_smul_smul₀ h]

theorem sq_norm_stereo {q : 𝔼 (k + 1)} (hq : ‖q‖ = 1) (h : 1 + height k q ≠ 0) :
    ‖stereo k q‖ ^ 2 = (1 - height k q) / (1 + height k q) := by
  have h1 : ‖head k q‖ ^ 2 = 1 - height k q ^ 2 := by
    have := norm_sq_head_height q
    rw [hq] at this
    linarith
  rw [stereo, norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs, h1]
  field_simp
  ring

theorem cap_stereo {q : 𝔼 (k + 1)} (hq : ‖q‖ = 1) (h : 1 + height k q ≠ 0) :
    cap k (stereo k q) = q := by
  have h1 := sq_norm_stereo hq h
  have h2 : 1 + ‖stereo k q‖ ^ 2 = 2 / (1 + height k q) := by
    rw [h1]
    field_simp
    ring
  have h3 : head k (cap k (stereo k q)) = head k q := by
    rw [head_cap, h2, stereo, smul_smul]
    have : 2 / (2 / (1 + height k q)) * (1 + height k q)⁻¹ = 1 := by field_simp
    rw [this, one_smul]
  have h4 : height k (cap k (stereo k q)) = height k q := by
    have := one_add_height_cap (stereo k q)
    rw [h2] at this
    have e : 2 / (2 / (1 + height k q)) = 1 + height k q := by field_simp
    rw [e] at this
    linarith
  ext j
  induction j using Fin.lastCases with
  | last => exact h4
  | cast i => exact congrArg (fun v : 𝔼 k => v i) h3

theorem height_cap_nonneg_iff (x : 𝔼 k) : 0 ≤ height k (cap k x) ↔ ‖x‖ ≤ 1 := by
  have h : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
  rw [height_cap, le_div_iff₀ h, zero_mul, sub_nonneg]
  exact pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero

theorem one_le_norm_stereo {q : 𝔼 (k + 1)} (hq : ‖q‖ = 1) (h : 1 + height k q ≠ 0)
    (h0 : height k q ≤ 0) : 1 ≤ ‖stereo k q‖ := by
  by_contra hc
  have h1 : height k (cap k (stereo k q)) ≤ 0 := by rwa [cap_stereo hq h]
  have h2 : 0 < height k (cap k (stereo k q)) := by
    have hp : (0 : ℝ) < 1 + ‖stereo k q‖ ^ 2 := by positivity
    rw [height_cap]
    refine div_pos ?_ hp
    have := pow_lt_one₀ (norm_nonneg (stereo k q)) (not_le.1 hc) two_ne_zero
    linarith
  linarith

theorem norm_stereo_le_one {q : 𝔼 (k + 1)} (hq : ‖q‖ = 1) (h0 : 0 ≤ height k q) :
    ‖stereo k q‖ ≤ 1 := by
  have h : 1 + height k q ≠ 0 := by positivity
  rw [← height_cap_nonneg_iff, cap_stereo hq h]
  exact h0

theorem contDiffAt_stereo {q : 𝔼 (k + 1)} (h : 1 + height k q ≠ 0) :
    ContDiffAt ℝ ∞ (stereo k) q :=
  ((contDiffAt_const.add contDiff_height.contDiffAt).inv h).smul contDiff_head.contDiffAt

theorem contDiff_cap : ContDiff ℝ ∞ (cap k) := contDiff_hemispherePoint

theorem fderiv_stereo_fderiv_cap (x v : 𝔼 k) :
    fderiv ℝ (stereo k) (cap k x) (fderiv ℝ (cap k) x v) = v := by
  have h : 1 + height k (cap k x) ≠ 0 := by
    rw [one_add_height_cap]
    exact div_ne_zero two_ne_zero (by positivity)
  have he : stereo k ∘ cap k = id := funext stereo_cap
  have hc := fderiv_comp x ((contDiffAt_stereo h).differentiableAt (by simp))
    ((contDiff_cap.differentiable (by simp)) x)
  rw [he, fderiv_id] at hc
  exact (DFunLike.congr_fun hc v).symm

theorem inner_cap_fderiv_cap (x v : 𝔼 k) : inner ℝ (cap k x) (fderiv ℝ (cap k) x v) = (0 : ℝ) := by
  have hc := ((contDiff_cap.differentiable (by simp)) x).hasFDerivAt (f := cap k)
  have h1 := hc.norm_sq
  have h2 : (fun y : 𝔼 k => ‖cap k y‖ ^ 2) = fun _ => 1 := funext fun y => by
    rw [norm_cap, one_pow]
  rw [h2] at h1
  have h3 := DFunLike.congr_fun (h1.unique (hasFDerivAt_const (1 : ℝ) x)) v
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    _root_.zero_apply, nsmul_eq_mul, Nat.cast_ofNat] at h3
  linarith

theorem fderiv_cap_fderiv_stereo {q w : 𝔼 (k + 1)} (hq : q ∈ sphere (0 : 𝔼 (k + 1)) 1)
    (h : 1 + height k q ≠ 0) (hw : inner ℝ q w = (0 : ℝ)) :
    fderiv ℝ (cap k) (stereo k q) (fderiv ℝ (stereo k) q w) = w := by
  have hq1 : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq
  have hq0 : q ≠ 0 := Sphere.ne_zero ⟨q, hq⟩
  have hr : retraction q = q := retraction_of_mem hq
  have he : (cap k ∘ stereo k) ∘ retraction =ᶠ[𝓝 q] retraction := by
    have hc : ContinuousAt (fun y : 𝔼 (k + 1) => 1 + height k (retraction y)) q :=
      continuousAt_const.add (contDiff_height.continuous.continuousAt.comp
        (contDiffAt_retraction hq0).continuousAt)
    filter_upwards [hc.eventually_ne (by rwa [hr]), isOpen_compl_singleton.mem_nhds hq0]
      with y hy hy0
    exact cap_stereo (norm_retraction hy0) hy
  have hrd : DifferentiableAt ℝ retraction q :=
    (contDiffAt_retraction hq0).differentiableAt (by simp)
  have hsd : DifferentiableAt ℝ (stereo k) (retraction q) := by
    rw [hr]
    exact (contDiffAt_stereo h).differentiableAt (by simp)
  have hcd : DifferentiableAt ℝ (cap k) (stereo k (retraction q)) :=
    (contDiff_cap.differentiable (by simp)) _
  have h1 := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp q (hcd.comp _ hsd) hrd, fderiv_comp (retraction q) hcd hsd, hr] at h1
  have h2 := DFunLike.congr_fun h1 w
  have h3 : fderiv ℝ retraction q w = w := by
    rw [fderiv_retraction hq, hw, zero_smul, sub_zero]
  simpa only [ContinuousLinearMap.comp_apply, h3] using h2

end Novikov.WallSurgery.Smale
