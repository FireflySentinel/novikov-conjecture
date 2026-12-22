module

public import Novikov.WallSurgery.Immersion.Smale.Psi
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

noncomputable section

open Set Function Metric Topology ContinuousMap
open scoped ContDiff unitInterval

namespace Novikov.WallSurgery.Smale

variable {k n m : ℕ}

def assemble (v : 𝔼 k) (t : ℝ) : 𝔼 (k + 1) :=
  WithLp.toLp 2 (Fin.lastCases (motive := fun _ => ℝ) t fun i => v i)

theorem assemble_last (v : 𝔼 k) (t : ℝ) : assemble v t (Fin.last k) = t := by
  change Fin.lastCases (motive := fun _ => ℝ) t (fun i => v i) (Fin.last k) = t
  rw [Fin.lastCases_last]

theorem assemble_castSucc (v : 𝔼 k) (t : ℝ) (i : Fin k) : assemble v t i.castSucc = v i := by
  change Fin.lastCases (motive := fun _ => ℝ) t (fun i => v i) i.castSucc = v i
  rw [Fin.lastCases_castSucc]

theorem head_assemble (v : 𝔼 k) (t : ℝ) : head k (assemble v t) = v := by
  ext i
  exact assemble_castSucc v t i

theorem height_assemble (v : 𝔼 k) (t : ℝ) : height k (assemble v t) = t :=
  assemble_last v t

theorem assemble_head_height (q : 𝔼 (k + 1)) : assemble (head k q) (height k q) = q := by
  ext j
  induction j using Fin.lastCases with
  | last => exact assemble_last _ _
  | cast i => exact assemble_castSucc _ _ i

theorem contDiff_assemble {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E → 𝔼 k}
    {t : E → ℝ} {x : E} (hv : ContDiffAt ℝ ∞ v x) (ht : ContDiffAt ℝ ∞ t x) :
    ContDiffAt ℝ ∞ (fun y => assemble (v y) (t y)) x := by
  refine (contDiffAt_piLp 2).2 fun j => ?_
  induction j using Fin.lastCases with
  | last => exact ht.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => assemble_last _ _)
  | cast i =>
    exact ((contDiffAt_piLp 2).1 hv i).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => assemble_castSucc _ _ i)

theorem norm_sq_assemble (v : 𝔼 k) (t : ℝ) : ‖assemble v t‖ ^ 2 = ‖v‖ ^ 2 + t ^ 2 := by
  rw [norm_sq_head_height, head_assemble, height_assemble]

def southPole (k : ℕ) : 𝔼 (k + 1) := assemble 0 (-1)

theorem height_southPole : height k (southPole k) = -1 :=
  height_assemble _ _

theorem head_southPole : head k (southPole k) = 0 :=
  head_assemble _ _

theorem norm_southPole : ‖southPole k‖ = 1 := by
  have h : ‖southPole k‖ ^ 2 = 1 := by
    rw [norm_sq_head_height, head_southPole, height_southPole, norm_zero]
    norm_num
  nlinarith [norm_nonneg (southPole k)]

def southPoint (k : ℕ) : Sphere (k + 1) :=
  ⟨southPole k, mem_sphere_zero_iff_norm.2 norm_southPole⟩

theorem norm_sq_sub_southPole {p : 𝔼 (k + 1)} (hp : ‖p‖ = 1) :
    ‖p - southPole k‖ ^ 2 = 2 * (1 + height k p) := by
  have h : inner ℝ p (southPole k) = -height k p := by
    conv_lhs => rw [← assemble_head_height p]
    rw [southPole, PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp only [assemble_castSucc, assemble_last, PiLp.zero_apply, inner_zero_right,
      Finset.sum_const_zero, zero_add]
    simp
  rw [norm_sub_sq_real, hp, norm_southPole, h]
  ring

def mobiusDen (s : ℝ) (q : 𝔼 (k + 1)) : ℝ := (1 + s ^ 2) * ‖q‖ - height k q * (1 - s ^ 2)

def mobius (s : ℝ) (q : 𝔼 (k + 1)) : 𝔼 (k + 1) :=
  assemble ((2 * s * ‖q‖ / mobiusDen s q) • head k q)
    (‖q‖ * (height k q * (1 + s ^ 2) - ‖q‖ * (1 - s ^ 2)) / mobiusDen s q)

theorem abs_height_le (q : 𝔼 (k + 1)) : |height k q| ≤ ‖q‖ := by
  have h := norm_sq_head_height q
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  nlinarith [sq_nonneg ‖head k q‖]

theorem mobiusDen_pos {s : ℝ} (hs : 0 < s) {q : 𝔼 (k + 1)} (hq : q ≠ 0) : 0 < mobiusDen s q := by
  have hn : 0 < ‖q‖ := norm_pos_iff.2 hq
  have h := abs_le.1 (abs_height_le q)
  have hs2 : 0 < s ^ 2 := pow_pos hs 2
  rw [mobiusDen]
  have h1 : 0 < s ^ 2 * (‖q‖ + height k q) + (‖q‖ - height k q) := by
    rcases lt_or_ge (height k q) ‖q‖ with h2 | h2
    · have : 0 ≤ s ^ 2 * (‖q‖ + height k q) := mul_nonneg hs2.le (by linarith [h.1])
      linarith
    · have : 0 < s ^ 2 * (‖q‖ + height k q) := mul_pos hs2 (by linarith)
      linarith [h.2]
  linarith

theorem norm_mobius {s : ℝ} (hs : 0 < s) (q : 𝔼 (k + 1)) : ‖mobius s q‖ = ‖q‖ := by
  by_cases hq : q = 0
  · subst hq
    have h : ‖mobius s (0 : 𝔼 (k + 1))‖ ^ 2 = 0 := by
      rw [mobius, norm_sq_assemble, norm_zero]
      simp [head, height]
    rw [norm_zero]
    exact pow_eq_zero_iff two_ne_zero |>.1 h
  have hD := (mobiusDen_pos hs hq).ne'
  have h : ‖mobius s q‖ ^ 2 = ‖q‖ ^ 2 := by
    have h1 : ‖head k q‖ ^ 2 = ‖q‖ ^ 2 - height k q ^ 2 := by
      have := norm_sq_head_height q
      linarith
    rw [mobius, norm_sq_assemble, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, h1]
    field_simp
    rw [mobiusDen]
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem mobius_one (q : 𝔼 (k + 1)) : mobius 1 q = q := by
  by_cases hq : q = 0
  · have h := norm_mobius one_pos q
    rw [hq, norm_zero, norm_eq_zero] at h
    rw [hq, h]
  have hn : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 hq
  have hD : mobiusDen 1 q = 2 * ‖q‖ := by
    rw [mobiusDen]
    ring
  have h1 : 2 * 1 * ‖q‖ / mobiusDen 1 q = 1 := by
    rw [hD]
    field_simp
  have h2 : ‖q‖ * (height k q * (1 + 1 ^ 2) - ‖q‖ * (1 - 1 ^ 2)) / mobiusDen 1 q =
      height k q := by
    rw [hD]
    field_simp
    ring
  rw [mobius, h1, h2, one_smul, assemble_head_height]

theorem mobius_inv_mobius {s : ℝ} (hs : 0 < s) (q : 𝔼 (k + 1)) :
    mobius s⁻¹ (mobius s q) = q := by
  by_cases hq : q = 0
  · have h := norm_mobius (inv_pos.2 hs) (mobius s q)
    rw [norm_mobius hs, hq, norm_zero, norm_eq_zero] at h
    rw [hq, h]
  have hn : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 hq
  have hD := (mobiusDen_pos hs hq).ne'
  have hq' : mobius s q ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_mobius hs]
    exact hn
  have hD' := (mobiusDen_pos (inv_pos.2 hs) hq').ne'
  have hs0 := hs.ne'
  have hh : height k (mobius s q) =
      ‖q‖ * (height k q * (1 + s ^ 2) - ‖q‖ * (1 - s ^ 2)) / mobiusDen s q :=
    height_assemble _ _
  have hhd : head k (mobius s q) = (2 * s * ‖q‖ / mobiusDen s q) • head k q := head_assemble _ _
  have hDD : mobiusDen s⁻¹ (mobius s q) * mobiusDen s q = 4 * ‖q‖ ^ 2 := by
    rw [mobiusDen, norm_mobius hs, hh]
    field_simp
    rw [mobiusDen]
    ring
  have h1 : 2 * s⁻¹ * ‖mobius s q‖ / mobiusDen s⁻¹ (mobius s q) *
      (2 * s * ‖q‖ / mobiusDen s q) = 1 := by
    rw [norm_mobius hs, div_mul_div_comm, hDD]
    field_simp
    ring
  have h2 : ‖mobius s q‖ * (height k (mobius s q) * (1 + s⁻¹ ^ 2) -
      ‖mobius s q‖ * (1 - s⁻¹ ^ 2)) / mobiusDen s⁻¹ (mobius s q) = height k q := by
    rw [div_eq_iff hD', norm_mobius hs]
    rw [mobiusDen, norm_mobius hs, hh]
    field_simp
    rw [mobiusDen]
    ring
  conv_lhs => rw [mobius, h2, hhd, smul_smul, h1, one_smul, assemble_head_height]

theorem contDiffAt_mobius {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : E → ℝ}
    {q : E → 𝔼 (k + 1)} {x : E} (hs : ContDiffAt ℝ ∞ s x) (hq : ContDiffAt ℝ ∞ q x)
    (hs0 : 0 < s x) (hq0 : q x ≠ 0) : ContDiffAt ℝ ∞ (fun y => mobius (s y) (q y)) x := by
  have hn : ContDiffAt ℝ ∞ (fun y => ‖q y‖) x := hq.norm ℝ hq0
  have hh : ContDiffAt ℝ ∞ (fun y => height k (q y)) x := contDiff_height.contDiffAt.comp x hq
  have hhd : ContDiffAt ℝ ∞ (fun y => head k (q y)) x := contDiff_head.contDiffAt.comp x hq
  have h1 : ContDiffAt ℝ ∞ (fun y => 1 + s y ^ 2) x := contDiffAt_const.add (hs.pow 2)
  have h2 : ContDiffAt ℝ ∞ (fun y => 1 - s y ^ 2) x := contDiffAt_const.sub (hs.pow 2)
  have hD : ContDiffAt ℝ ∞ (fun y => mobiusDen (s y) (q y)) x := (h1.mul hn).sub (hh.mul h2)
  have hD0 := (mobiusDen_pos hs0 hq0).ne'
  exact contDiff_assemble ((((contDiffAt_const.mul hs).mul hn).div hD hD0).smul hhd)
    ((hn.mul ((hh.mul h1).sub (hn.mul h2))).div hD hD0)

theorem height_mobius_le {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {q : 𝔼 (k + 1)} (hq : ‖q‖ = 1) :
    height k (mobius s q) ≤ height k q := by
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at hq
  have hD := mobiusDen_pos hs hq0
  have h := abs_le.1 (abs_height_le q)
  rw [hq] at h
  have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs.le hs1
  rw [mobius, height_assemble, div_le_iff₀ hD, mobiusDen, hq]
  nlinarith [mul_nonneg (sub_nonneg.2 hs2)
    (mul_nonneg (sub_nonneg.2 h.2) (by linarith [h.1] : (0 : ℝ) ≤ 1 + height k q))]

theorem height_mobius_le_of_lower {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hsa : s ^ 2 ≤ a / 2) {q : 𝔼 (k + 1)} (hq : ‖q‖ = 1) (hh : height k q ≤ 0) :
    height k (mobius s q) ≤ -1 + a := by
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at hq
  have hD := mobiusDen_pos hs hq0
  have h := abs_le.1 (abs_height_le q)
  rw [hq] at h
  rw [mobius, height_assemble, div_le_iff₀ hD, mobiusDen, hq]
  have h2 : 0 ≤ a - 2 * s ^ 2 + a * s ^ 2 := by
    have := mul_nonneg ha (sq_nonneg s)
    linarith
  have h3 : 0 ≤ -height k q * (s ^ 2 * (2 - a) + a) := by
    refine mul_nonneg (by linarith) (add_nonneg (mul_nonneg (sq_nonneg s) (by linarith)) ha)
  nlinarith

def stretchParameter (s ρ : ℝ) : ℝ := 1 + (s⁻¹ - 1) * Real.smoothTransition (4 * ρ - 1)

theorem stretchParameter_pos {s : ℝ} (hs : 0 < s) (ρ : ℝ) : 0 < stretchParameter s ρ := by
  have h0 := Real.smoothTransition.nonneg (4 * ρ - 1)
  have h1 := Real.smoothTransition.le_one (4 * ρ - 1)
  have hi : 0 < s⁻¹ := inv_pos.2 hs
  rw [stretchParameter]
  nlinarith [mul_nonneg hi.le h0]

theorem stretchParameter_of_ge (s : ℝ) {ρ : ℝ} (hρ : 1 / 2 ≤ ρ) : stretchParameter s ρ = s⁻¹ := by
  rw [stretchParameter, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem stretchParameter_of_le (s : ℝ) {ρ : ℝ} (hρ : ρ ≤ 1 / 4) : stretchParameter s ρ = 1 := by
  rw [stretchParameter, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

def radialMobius (l : ℝ → ℝ) (a : 𝔼 (k + 1)) : 𝔼 (k + 1) := mobius (l ‖a‖) a

theorem radialMobius_inverse {l l' : ℝ → ℝ} (hl : ∀ ρ, 0 < l ρ) (h : ∀ ρ, l' ρ = (l ρ)⁻¹)
    (a : 𝔼 (k + 1)) : radialMobius l' (radialMobius l a) = a := by
  rw [radialMobius, radialMobius, norm_mobius (hl _), h, mobius_inv_mobius (hl _)]

variable (g : 𝔼 (k + 1) →ₗᵢ[ℝ] 𝔼 n)

def coordinates : 𝔼 n →L[ℝ] 𝔼 (k + 1) := ContinuousLinearMap.adjoint g.toContinuousLinearMap

theorem coordinates_apply (a : 𝔼 (k + 1)) : coordinates g (g a) = a := by
  refine ext_inner_right ℝ fun z => ?_
  rw [coordinates, ContinuousLinearMap.adjoint_inner_left]
  exact g.inner_map_map a z

def ambient (l : ℝ → ℝ) (x : 𝔼 n) : 𝔼 n :=
  x + g (radialMobius l (coordinates g x) - coordinates g x)

theorem ambient_apply (l : ℝ → ℝ) (a : 𝔼 (k + 1)) : ambient g l (g a) = g (radialMobius l a) := by
  rw [ambient, coordinates_apply, map_sub, add_sub_cancel]

theorem coordinates_ambient (l : ℝ → ℝ) (x : 𝔼 n) :
    coordinates g (ambient g l x) = radialMobius l (coordinates g x) := by
  rw [ambient, map_add, coordinates_apply, add_sub_cancel]

theorem ambient_inverse {l l' : ℝ → ℝ} (hl : ∀ ρ, 0 < l ρ) (h : ∀ ρ, l' ρ = (l ρ)⁻¹)
    (x : 𝔼 n) : ambient g l' (ambient g l x) = x := by
  conv_lhs => rw [ambient, coordinates_ambient, radialMobius_inverse hl h]
  rw [ambient, map_sub, map_sub]
  abel

theorem contDiffAt_ambient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : E → ℝ}
    {x : E → 𝔼 n} {e : E} (hs : ContDiffAt ℝ ∞ s e) (hx : ContDiffAt ℝ ∞ x e) (hs0 : 0 < s e) :
    ContDiffAt ℝ ∞ (fun y => ambient g (stretchParameter (s y)) (x y)) e := by
  have hc : ContDiffAt ℝ ∞ (fun y => coordinates g (x y)) e :=
    (coordinates g).contDiff.contDiffAt.comp e hx
  refine hx.add (g.toContinuousLinearMap.contDiff.contDiffAt.comp e (ContDiffAt.sub ?_ hc))
  by_cases h0 : ‖coordinates g (x e)‖ < 1 / 4
  · refine hc.congr_of_eventuallyEq ?_
    filter_upwards [hc.continuousAt.norm.eventually_lt_const h0] with y hy
    rw [radialMobius, stretchParameter_of_le _ (le_of_lt hy), mobius_one]
  have hne : coordinates g (x e) ≠ 0 := by
    intro h
    rw [h, norm_zero] at h0
    exact h0 (by norm_num)
  have hn : ContDiffAt ℝ ∞ (fun y => ‖coordinates g (x y)‖) e := hc.norm ℝ hne
  have hl : ContDiffAt ℝ ∞ (fun y => stretchParameter (s y) ‖coordinates g (x y)‖) e :=
    contDiffAt_const.add (((hs.inv hs0.ne').sub contDiffAt_const).mul
      (Real.smoothTransition.contDiff.contDiffAt.comp e
        ((contDiffAt_const.mul hn).sub contDiffAt_const)))
  exact contDiffAt_mobius hl hc (stretchParameter_pos hs0 _) hne

theorem fderiv_ambient_self {s : ℝ} {a : 𝔼 (k + 1)} (hs : 0 < s) (ha : ‖a‖ = 1)
    (hd : DifferentiableAt ℝ (ambient g (stretchParameter s)) (g a)) :
    fderiv ℝ (ambient g (stretchParameter s)) (g a) (g a) =
      ambient g (stretchParameter s) (g a) := by
  have h1 : HasDerivAt (fun t : ℝ => ambient g (stretchParameter s) (t • g a))
      (fderiv ℝ (ambient g (stretchParameter s)) (g a) (g a)) 1 := by
    have h : HasFDerivAt (ambient g (stretchParameter s))
        (fderiv ℝ (ambient g (stretchParameter s)) (g a)) ((1 : ℝ) • g a) := by
      rw [one_smul]
      exact hd.hasFDerivAt
    have h' := h.comp_hasDerivAt (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).smul_const (g a))
    rwa [one_smul] at h'
  have h2 : (fun t : ℝ => ambient g (stretchParameter s) (t • g a)) =ᶠ[𝓝 1]
      fun t => t • ambient g (stretchParameter s) (g a) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1)] with t ht
    have ht0 : 0 < t := lt_trans (by norm_num) ht
    have hn : ‖t • a‖ = t := by rw [norm_smul, ha, mul_one, Real.norm_of_nonneg ht0.le]
    have hm : mobius s⁻¹ (t • a) = t • mobius s⁻¹ a := by
      have hh : height k (t • a) = t * height k a := rfl
      have hhd : head k (t • a) = t • head k a := rfl
      have ha0 : a ≠ 0 := by
        rintro rfl
        simp at ha
      have hD := (mobiusDen_pos (inv_pos.2 hs) ha0).ne'
      have hD' : mobiusDen s⁻¹ (t • a) = t * mobiusDen s⁻¹ a := by
        rw [mobiusDen, mobiusDen, hn, ha, hh]
        ring
      rw [mobius, mobius, hD', hh, hhd, hn, ha]
      ext j
      induction j using Fin.lastCases with
      | last =>
        rw [assemble_last, PiLp.smul_apply, assemble_last, smul_eq_mul]
        field_simp
      | cast i =>
        simp only [assemble_castSucc, PiLp.smul_apply, smul_eq_mul]
        field_simp
    rw [← map_smul g t a, ambient_apply, ambient_apply, radialMobius, radialMobius, hn, ha,
      stretchParameter_of_ge s (le_of_lt ht), stretchParameter_of_ge s (by norm_num), hm,
      map_smul]
  have h3 : HasDerivAt (fun t : ℝ => t • ambient g (stretchParameter s) (g a))
      (ambient g (stretchParameter s) (g a)) 1 := by
    have h := (hasDerivAt_id (1 : ℝ)).smul_const (ambient g (stretchParameter s) (g a))
    rwa [one_smul] at h
  exact h1.unique (h3.congr_of_eventuallyEq h2)

end Novikov.WallSurgery.Smale
