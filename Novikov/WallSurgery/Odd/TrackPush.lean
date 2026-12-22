module

public import Novikov.WallSurgery.Odd.TrackShrunk
public import Novikov.WallSurgery.Odd.FingerChart

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

def plateau (x : ℝ) : ℝ := Real.smoothTransition (2 - x)

theorem plateau_of_le {x : ℝ} (hx : x ≤ 1) : plateau x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem plateau_of_ge {x : ℝ} (hx : 2 ≤ x) : plateau x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem contDiff_plateau : ContDiff ℝ ∞ plateau :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

def heightCut (T : ℝ) : ℝ := plateau (T ^ 2 / 16)

theorem contDiff_heightCut : ContDiff ℝ ∞ heightCut :=
  contDiff_plateau.comp ((contDiff_id.pow 2).div_const 16)

theorem heightCut_of_abs_le {T : ℝ} (hT : |T| ≤ 4) : heightCut T = 1 := by
  refine plateau_of_le ?_
  have h : T ^ 2 ≤ 4 ^ 2 := sq_le_sq' (abs_le.1 hT).1 (abs_le.1 hT).2
  linarith

theorem heightCut_of_le_abs {T : ℝ} (hT : 6 ≤ |T|) : heightCut T = 0 := by
  refine plateau_of_ge ?_
  have h : (6 : ℝ) ^ 2 ≤ |T| ^ 2 := pow_le_pow_left₀ (by norm_num) hT 2
  rw [sq_abs] at h
  linarith

theorem exists_heightCut_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ T, |deriv heightCut T| ≤ C := by
  have hc : Continuous (deriv heightCut) := contDiff_heightCut.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-7 : ℝ)) (b := 7)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun T => ?_⟩
  by_cases hT : T ∈ Icc (-7 : ℝ) 7
  · exact (hC T hT).trans (le_max_left _ _)
  have h6 : 6 < |T| := by
    by_contra h
    refine hT (abs_le.1 ((not_lt.1 h).trans (by norm_num)))
  have he : heightCut =ᶠ[𝓝 T] fun _ => (0 : ℝ) := by
    filter_upwards [continuous_abs.continuousAt.eventually_const_lt h6] with x hx
    exact heightCut_of_le_abs hx.le
  rw [he.deriv_eq, deriv_const, abs_zero]
  exact le_max_right _ _

variable (k : ℕ)

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "V" => FingerSpace k

def shearSize (v : V) : ℝ := fingerHeight v.2.2 / 2 * plateau (‖v.1‖ ^ 2)

def shearStep (a : ℝ) (v : V) : V := (v.1, v.2.1 + a * shearSize k v * heightCut v.2.1, v.2.2)

def shearBox : Set V := {v | ‖v.1‖ ≤ 2 ∧ |v.2.1| ≤ 6 ∧ ‖v.2.2‖ ≤ 1}

theorem contDiff_shearSize : ContDiff ℝ ∞ (shearSize k) := by
  have h₁ : ContDiff ℝ ∞ fun v : V => fingerHeight v.2.2 :=
    contDiff_fingerHeight.comp (contDiff_snd.comp contDiff_snd)
  exact (h₁.div_const 2).mul (contDiff_plateau.comp (contDiff_fst.norm_sq ℝ))

theorem contDiff_shearStep : ContDiff ℝ ∞ fun q : ℝ × V => shearStep k q.1 q.2 := by
  have h₁ : ContDiff ℝ ∞ fun q : ℝ × V => q.2.1 := contDiff_fst.comp contDiff_snd
  have h₂ : ContDiff ℝ ∞ fun q : ℝ × V => q.2.2.1 :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have h₃ : ContDiff ℝ ∞ fun q : ℝ × V => q.2.2.2 :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  exact h₁.prodMk ((h₂.add ((contDiff_fst.mul ((contDiff_shearSize k).comp contDiff_snd)).mul
    (contDiff_heightCut.comp h₂))).prodMk h₃)

theorem shearSize_nonneg (v : V) : 0 ≤ shearSize k v :=
  mul_nonneg (div_nonneg (isFingerHeight.nonneg (k := k) _) zero_le_two)
    (Real.smoothTransition.nonneg _)

theorem shearSize_le (v : V) : shearSize k v ≤ 2 := by
  have h₁ := isFingerHeight.le_four (k := k) v.2.2
  have h₂ := isFingerHeight.nonneg (k := k) v.2.2
  have h₃ : plateau (‖v.1‖ ^ 2) ≤ 1 := Real.smoothTransition.le_one _
  have h₄ := mul_le_of_le_one_right (div_nonneg h₂ zero_le_two) h₃
  unfold shearSize
  linarith

theorem shearStep_of_notMem (a : ℝ) {v : V} (hv : v ∉ shearBox k) : shearStep k a v = v := by
  have h : shearSize k v = 0 ∨ heightCut v.2.1 = 0 := by
    by_cases h₃ : ‖v.2.2‖ ≤ 1
    · by_cases h₁ : ‖v.1‖ ≤ 2
      · refine Or.inr (heightCut_of_le_abs ?_)
        exact (not_le.1 fun h₂ => hv ⟨h₁, h₂, h₃⟩).le
      · have h : 2 ≤ ‖v.1‖ ^ 2 := by
          have h' := pow_le_pow_left₀ zero_le_two (not_le.1 h₁).le 2
          linarith
        exact Or.inl (by rw [shearSize, plateau_of_ge h, mul_zero])
    · refine Or.inl ?_
      rw [shearSize, fingerHeight_eq_zero (not_le.1 h₃).le, zero_div, zero_mul]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  change v.2.1 + a * shearSize k v * heightCut v.2.1 = v.2.1
  rcases h with h | h
  · rw [h, mul_zero, zero_mul, add_zero]
  · rw [h, mul_zero, add_zero]

theorem shearStep_strictMono {C : ℝ} (hC : ∀ T, |deriv heightCut T| ≤ C) {a s : ℝ}
    (ha : |a| * (2 * C) < 1) (hs₀ : 0 ≤ s) (hs : s ≤ 2) :
    (∀ T, 0 < 1 + a * s * deriv heightCut T) ∧
      StrictMono fun T => T + a * s * heightCut T := by
  have hpos : ∀ T, 0 < 1 + a * s * deriv heightCut T := by
    intro T
    have h₁ : |a * s * deriv heightCut T| ≤ |a| * (2 * C) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hs₀, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hs (hC T) (abs_nonneg _) zero_le_two)
        (abs_nonneg _)
    have h₂ := (abs_le.1 (h₁.trans_lt ha |>.le)).1
    have h₃ := abs_lt.1 (h₁.trans_lt ha)
    linarith [h₃.1]
  refine ⟨hpos, strictMono_of_hasDerivAt_pos (f' := fun T => 1 + a * s * deriv heightCut T)
    (fun T => ?_) hpos⟩
  exact (hasDerivAt_id T).add
    (((contDiff_heightCut.differentiable (by simp)) T).hasDerivAt.const_mul (a * s))

theorem injective_shearStep {C : ℝ} (hC : ∀ T, |deriv heightCut T| ≤ C) {a : ℝ}
    (ha : |a| * (2 * C) < 1) : Injective (shearStep k a) := by
  intro v v' h
  have h₁ : v.1 = v'.1 := by
    have h₀ := congrArg Prod.fst h
    exact h₀
  have h₃ : v.2.2 = v'.2.2 := by
    have h₀ := congrArg (fun q : V => q.2.2) h
    exact h₀
  have hs : shearSize k v = shearSize k v' := by
    unfold shearSize
    rw [h₁, h₃]
  have h₂ := congrArg (fun q : V => q.2.1) h
  change v.2.1 + a * shearSize k v * heightCut v.2.1 =
    v'.2.1 + a * shearSize k v' * heightCut v'.2.1 at h₂
  rw [← hs] at h₂
  have h := (shearStep_strictMono hC ha (shearSize_nonneg k v) (shearSize_le k v)).2.injective h₂
  exact Prod.ext h₁ (Prod.ext h h₃)

theorem injective_fderiv_shearStep {C : ℝ} (hC : ∀ T, |deriv heightCut T| ≤ C) {a : ℝ}
    (ha : |a| * (2 * C) < 1) (v : V) : Injective (fderiv ℝ (shearStep k a) v) := by
  set g : V → ℝ := fun v => a * shearSize k v with hg
  have hgd : HasFDerivAt g (fderiv ℝ g v) v :=
    ((contDiff_const.mul (contDiff_shearSize k)).differentiable (by simp) v).hasFDerivAt
  set T₀ : V →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ F₂).comp
    (ContinuousLinearMap.snd ℝ F₂ (ℝ × F₂)) with hT₀
  have hT : HasFDerivAt (fun v : V => v.2.1) T₀ v := T₀.hasFDerivAt
  have hc : HasFDerivAt (fun v : V => heightCut v.2.1) (deriv heightCut v.2.1 • T₀) v :=
    HasDerivAt.comp_hasFDerivAt (f := fun v : V => v.2.1) v
      ((contDiff_heightCut.differentiable (by simp)) v.2.1).hasDerivAt hT
  have h₂ := hT.add (hgd.mul hc)
  have h : HasFDerivAt (shearStep k a)
      ((ContinuousLinearMap.fst ℝ F₂ (ℝ × F₂)).prod
        ((T₀ + (g v • (deriv heightCut v.2.1 • T₀) + heightCut v.2.1 • fderiv ℝ g v)).prod
          ((ContinuousLinearMap.snd ℝ ℝ F₂).comp
            (ContinuousLinearMap.snd ℝ F₂ (ℝ × F₂))))) v :=
    hasFDerivAt_fst.prodMk (h₂.prodMk (((ContinuousLinearMap.snd ℝ ℝ F₂).comp
      (ContinuousLinearMap.snd ℝ F₂ (ℝ × F₂))).hasFDerivAt))
  rw [h.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨u, T, z⟩ := x
  have hu : u = 0 := congrArg Prod.fst hx
  have hz : z = 0 := congrArg (fun q : V => q.2.2) hx
  have h₃ := congrArg (fun q : V => q.2.1) hx
  have hg0 : fderiv ℝ g v (0, T, 0) = 0 := by
    have he : ∀ t : ℝ, g (v + t • ((0 : F₂), (1 : ℝ), (0 : F₂))) = g v := by
      intro t
      change a * (fingerHeight (v.2.2 + t • (0 : F₂)) / 2 *
        plateau (‖v.1 + t • (0 : F₂)‖ ^ 2)) = a * shearSize k v
      rw [smul_zero, add_zero, add_zero]
      rfl
    have hl : HasLineDerivAt ℝ g 0 v ((0 : F₂), (1 : ℝ), (0 : F₂)) := by
      unfold HasLineDerivAt
      simp only [he]
      exact hasDerivAt_const _ _
    have h1 : fderiv ℝ g v ((0 : F₂), (1 : ℝ), (0 : F₂)) = 0 :=
      (hgd.hasLineDerivAt _).unique hl
    have e : (((0 : F₂), T, (0 : F₂)) : V) = T • (((0 : F₂), (1 : ℝ), (0 : F₂)) : V) := by
      rw [Prod.smul_mk, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
    rw [e, map_smul, h1, smul_zero]
  subst hu hz
  change T + (g v * (deriv heightCut v.2.1 * T) +
    heightCut v.2.1 * fderiv ℝ g v (0, T, 0)) = 0 at h₃
  rw [hg0, mul_zero, add_zero] at h₃
  have hpos := (shearStep_strictMono hC ha (shearSize_nonneg k v) (shearSize_le k v)).1 v.2.1
  have h₄ : (1 + a * shearSize k v * deriv heightCut v.2.1) * T = 0 := by
    change T + a * shearSize k v * (deriv heightCut v.2.1 * T) = 0 at h₃
    linear_combination h₃
  have hT0 := (mul_eq_zero.1 h₄).resolve_left hpos.ne'
  rw [hT0]
  rfl

def shear (N : ℕ) (μ : ℝ) (v : V) : V := (shearStep k (μ / N))^[N] v

theorem contDiff_shear_iterate (N n : ℕ) :
    ContDiff ℝ ∞ fun q : ℝ × V => (shearStep k (q.1 / N))^[n] q.2 := by
  induction n with
  | zero => exact contDiff_snd
  | succ n ih =>
    have h : ContDiff ℝ ∞ fun q : ℝ × V =>
        ((q.1 / N, (shearStep k (q.1 / N))^[n] q.2) : ℝ × V) :=
      (contDiff_fst.div_const _).prodMk ih
    have e : (fun q : ℝ × V => (shearStep k (q.1 / N))^[n + 1] q.2) =
        (fun q : ℝ × V => shearStep k q.1 q.2) ∘
          fun q => (q.1 / N, (shearStep k (q.1 / N))^[n] q.2) :=
      funext fun q => iterate_succ_apply' _ _ _
    rw [e]
    exact (contDiff_shearStep k).comp h

theorem contDiff_shear (N : ℕ) : ContDiff ℝ ∞ fun q : ℝ × V => shear k N q.1 q.2 :=
  contDiff_shear_iterate k N N

theorem shear_of_notMem (N : ℕ) (μ : ℝ) {v : V} (hv : v ∉ shearBox k) : shear k N μ v = v :=
  iterate_fixed (shearStep_of_notMem k _ hv) N

theorem shear_zero (N : ℕ) (v : V) : shear k N 0 v = v := by
  refine iterate_fixed ?_ N
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  change v.2.1 + 0 / (N : ℝ) * shearSize k v * heightCut v.2.1 = v.2.1
  rw [zero_div, zero_mul, zero_mul, add_zero]

theorem exists_shear_count : ∃ N : ℕ, 0 < N ∧ ∀ μ : ℝ, |μ| ≤ 1 →
    Injective (shear k N μ) ∧ ∀ v, Injective (fderiv ℝ (shear k N μ) v) := by
  obtain ⟨C, hC0, hC⟩ := exists_heightCut_bound
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C + 1)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hNp : 0 < N := Nat.cast_pos.1 hN0
  refine ⟨N, hNp, fun μ hμ => ?_⟩
  have ha : |μ / N| * (2 * C) < 1 := by
    rw [abs_div, Nat.abs_cast, div_mul_eq_mul_div, div_lt_one hN0]
    have h := mul_le_of_le_one_left (show 0 ≤ 2 * C by positivity) hμ
    linarith
  have hs : ∀ n : ℕ, Injective ((shearStep k (μ / N))^[n]) := fun n =>
    (injective_shearStep k hC ha).iterate n
  refine ⟨hs N, fun v => ?_⟩
  have hd : ContDiff ℝ ∞ (shearStep k (μ / N)) :=
    (contDiff_shearStep k).comp (contDiff_const.prodMk contDiff_id)
  have hn : ∀ n : ℕ, ContDiff ℝ ∞ ((shearStep k (μ / N))^[n]) := by
    intro n
    induction n with
    | zero => exact contDiff_id
    | succ n ih =>
      rw [iterate_succ']
      exact hd.comp ih
  have key : ∀ n : ℕ, Injective (fderiv ℝ ((shearStep k (μ / N))^[n]) v) := by
    intro n
    induction n with
    | zero =>
      rw [iterate_zero, fderiv_id]
      exact injective_id
    | succ n ih =>
      rw [iterate_succ', fderiv_comp v (hd.differentiable (by simp) _)
        ((hn n).differentiable (by simp) v)]
      exact (injective_fderiv_shearStep k hC ha _).comp ih
  exact key N

theorem shear_axis (N : ℕ) (hN : 0 < N) {μ c : ℝ} {u : F₂} (z : F₂) (hu : ‖u‖ ≤ 1)
    (hc : |c| ≤ 4) (hc' : |c + μ * (fingerHeight z / 2)| ≤ 4) :
    shear k N μ (u, c, z) = (u, c + μ * (fingerHeight z / 2), z) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have key : ∀ n : ℕ, n ≤ N → (shearStep k (μ / N))^[n] (u, c, z) =
      (u, c + (n : ℝ) / N * (μ * (fingerHeight z / 2)), z) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [iterate_zero_apply, Nat.cast_zero, zero_div, zero_mul, add_zero]
    | succ n ih =>
      intro hn
      rw [iterate_succ_apply', ih (by omega)]
      have ht : (n : ℝ) / N ∈ Icc (0 : ℝ) 1 := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_one hN0]
        exact_mod_cast (show n ≤ N by omega)
      have hmem : c + (n : ℝ) / N * (μ * (fingerHeight z / 2)) ∈ Icc (-4 : ℝ) 4 := by
        have h := convex_Icc (-4 : ℝ) 4 (abs_le.1 hc) (abs_le.1 hc')
          (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel _ _)
        have e : (1 - (n : ℝ) / N) • c + ((n : ℝ) / N) • (c + μ * (fingerHeight z / 2)) =
            c + (n : ℝ) / N * (μ * (fingerHeight z / 2)) := by
          simp only [smul_eq_mul]
          ring
        rwa [e] at h
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      have hs : shearSize k (u, c + (n : ℝ) / N * (μ * (fingerHeight z / 2)), z) =
          fingerHeight z / 2 := by
        unfold shearSize
        change fingerHeight z / 2 * plateau (‖u‖ ^ 2) = _
        rw [plateau_of_le (pow_le_one₀ (norm_nonneg _) hu), mul_one]
      change c + (n : ℝ) / N * (μ * (fingerHeight z / 2)) +
        μ / N * shearSize k (u, c + (n : ℝ) / N * (μ * (fingerHeight z / 2)), z) *
          heightCut (c + (n : ℝ) / N * (μ * (fingerHeight z / 2))) = _
      rw [hs, heightCut_of_abs_le (abs_le.2 hmem), mul_one, Nat.cast_succ]
      ring
  have h := key N le_rfl
  rwa [div_self hN0.ne', one_mul] at h

end Novikov.WallSurgery.Odd
