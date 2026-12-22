module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

noncomputable section

open Set Function Metric Real
open scoped ContDiff RealInnerProductSpace

namespace Novikov.HomotopySphere.EvenSurgery.Kink

theorem smoothTransition_eq_half_iff (x : ℝ) : smoothTransition x = 1 / 2 ↔ x = 1 / 2 := by
  have hd := smoothTransition.pos_denom x
  have hlt {a b : ℝ} (hab : a < b) (hb : 0 < b) : expNegInvGlue a < expNegInvGlue b := by
    rcases le_or_gt a 0 with ha | ha
    · rw [expNegInvGlue.zero_of_nonpos ha]
      exact expNegInvGlue.pos_of_pos hb
    · simp only [expNegInvGlue, ite_eq_right (not_le.2 ha), ite_eq_right (not_le.2 hb)]
      refine Real.exp_lt_exp.2 (neg_lt_neg ?_)
      exact (inv_lt_inv₀ hb ha).2 hab
  have key : smoothTransition x = 1 / 2 ↔ expNegInvGlue x = expNegInvGlue (1 - x) := by
    change expNegInvGlue x / (expNegInvGlue x + expNegInvGlue (1 - x)) = 1 / 2 ↔ _
    rw [div_eq_iff hd.ne']
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  rw [key]
  refine ⟨fun h => ?_, fun h => by rw [h]; norm_num⟩
  rcases lt_trichotomy x (1 / 2) with hx | hx | hx
  · exact absurd h (hlt (by linarith) (by linarith)).ne
  · exact hx
  · exact absurd h (hlt (by linarith) (by linarith)).ne'

theorem hasDerivAt_smoothTransition_half : HasDerivAt smoothTransition 2 (1 / 2) := by
  set f : ℝ → ℝ := fun x => Real.exp (-x⁻¹) with hf
  set g : ℝ → ℝ := fun x => Real.exp (-(1 - x)⁻¹) with hg
  have he : smoothTransition =ᶠ[nhds (1 / 2 : ℝ)] fun x => f x / (f x + g x) := by
    filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num)] with x hx
    have h₁ : ¬x ≤ 0 := not_le.2 hx.1
    have h₂ : ¬1 - x ≤ 0 := not_le.2 (sub_pos.2 hx.2)
    simp only [smoothTransition, expNegInvGlue, ite_eq_right h₁, ite_eq_right h₂, hf, hg]
  have hf' : HasDerivAt f (Real.exp (-2) * 4) (1 / 2) := by
    have h := ((hasDerivAt_inv (show (1 / 2 : ℝ) ≠ 0 by norm_num)).neg).exp
    refine h.congr_deriv ?_
    norm_num
  have hg' : HasDerivAt g (-(Real.exp (-2) * 4)) (1 / 2) := by
    have h₁ : HasDerivAt (fun x : ℝ => 1 - x) (-1) (1 / 2) := (hasDerivAt_id _).const_sub 1
    have h := ((h₁.inv (by norm_num)).neg).exp
    refine h.congr_deriv ?_
    norm_num
  have h₁ : f (1 / 2) = Real.exp (-2) := by norm_num [hf]
  have h₂ : g (1 / 2) = Real.exp (-2) := by norm_num [hg]
  have hne : f (1 / 2) + g (1 / 2) ≠ 0 := by
    rw [h₁, h₂]
    positivity
  refine ((hf'.div (hf'.add hg') hne).congr_of_eventuallyEq he).congr_deriv ?_
  simp only [Pi.add_apply]
  rw [h₁, h₂]
  have := (Real.exp_pos (-2)).ne'
  field_simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def bump (u : E) : ℝ := smoothTransition (1 - ‖u‖ ^ 2)

def model (e u : E) : E × E :=
  (u - (2 * bump u * ⟪e, u⟫) • e, bump u • (e + ⟪e, u⟫ • (u - ⟪e, u⟫ • e)))

theorem contDiff_bump : ContDiff ℝ ∞ (bump : E → ℝ) :=
  smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

theorem contDiff_model (e : E) : ContDiff ℝ ∞ (model e) := by
  have h : ContDiff ℝ ∞ fun u : E => ⟪e, u⟫ := contDiff_const.inner ℝ contDiff_id
  exact (contDiff_id.sub (((contDiff_const.mul contDiff_bump).mul h).smul contDiff_const)).prodMk
    (contDiff_bump.smul (contDiff_const.add (h.smul (contDiff_id.sub (h.smul contDiff_const)))))

omit [InnerProductSpace ℝ E] in
theorem bump_of_one_le {u : E} (hu : 1 ≤ ‖u‖) : bump u = 0 :=
  smoothTransition.zero_of_nonpos (sub_nonpos.2 (one_le_pow₀ hu))

theorem model_of_bump_eq_zero (e : E) {u : E} (hu : bump u = 0) : model e u = (u, 0) := by
  simp [model, hu]

theorem model_of_one_le (e : E) {u : E} (hu : 1 ≤ ‖u‖) : model e u = (u, 0) :=
  model_of_bump_eq_zero e (bump_of_one_le hu)

variable {e : E} (he : ‖e‖ = 1)

include he

theorem inner_self_unit : ⟪e, e⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, he, one_pow]

theorem inner_perp (u : E) : ⟪e, u - ⟪e, u⟫ • e⟫ = 0 := by
  rw [inner_sub_right, real_inner_smul_right, inner_self_unit he, mul_one, sub_self]

theorem inner_snd_model (u : E) : ⟪e, (model e u).2⟫ = bump u := by
  simp only [model, real_inner_smul_right, inner_add_right, inner_self_unit he, inner_perp he,
    mul_zero, add_zero, mul_one]

theorem bump_eq_zero_of_snd {u : E} (h : (model e u).2 = 0) : bump u = 0 := by
  rw [← inner_snd_model he u, h, inner_zero_right]

theorem norm_model_le {u : E} (hu : ‖u‖ ≤ 1) : ‖model e u‖ ≤ 3 := by
  have h0 : 0 ≤ bump u := smoothTransition.nonneg _
  have h1 : bump u ≤ 1 := smoothTransition.le_one _
  have hl : |⟪e, u⟫| ≤ 1 := (abs_real_inner_le_norm e u).trans (by rw [he, one_mul]; exact hu)
  have hp : ‖u - ⟪e, u⟫ • e‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, he, mul_one]
    linarith
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, he, mul_one, abs_mul, abs_mul, abs_two, abs_of_nonneg h0]
    have := mul_le_mul h1 hl (abs_nonneg _) zero_le_one
    nlinarith
  · change ‖bump u • (e + ⟪e, u⟫ • (u - ⟪e, u⟫ • e))‖ ≤ 3
    rw [norm_smul, Real.norm_of_nonneg h0]
    have h2 : ‖e + ⟪e, u⟫ • (u - ⟪e, u⟫ • e)‖ ≤ 3 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, he]
      have := mul_le_mul hl hp (norm_nonneg _) zero_le_one
      linarith
    have := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    linarith

def doubleRadius : ℝ := Real.sqrt (1 / 2)

omit he in
theorem doubleRadius_sq : doubleRadius ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)

omit he in
theorem doubleRadius_pos : 0 < doubleRadius := Real.sqrt_pos.2 (by norm_num)

theorem norm_smul_unit (t : ℝ) : ‖t • e‖ ^ 2 = t ^ 2 := by
  rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]

theorem inner_smul_unit (t : ℝ) : ⟪e, t • e⟫ = t := by
  rw [real_inner_smul_right, inner_self_unit he, mul_one]

theorem bump_smul_unit_eq_half_iff (t : ℝ) : bump (t • e) = 1 / 2 ↔ t ^ 2 = 1 / 2 := by
  rw [bump, smoothTransition_eq_half_iff, norm_smul_unit he]
  exact ⟨fun h => by linarith, fun h => by linarith⟩

theorem model_smul_unit {t : ℝ} (ht : t ^ 2 = 1 / 2) : model e (t • e) = (0, (1 / 2 : ℝ) • e) := by
  have hb := (bump_smul_unit_eq_half_iff he t).2 ht
  refine Prod.ext ?_ ?_
  · change t • e - (2 * bump (t • e) * ⟪e, t • e⟫) • e = 0
    rw [hb, inner_smul_unit he, show 2 * (1 / 2) * t = t by ring, sub_self]
  · change bump (t • e) • (e + ⟪e, t • e⟫ • (t • e - ⟪e, t • e⟫ • e)) = (1 / 2 : ℝ) • e
    rw [hb, inner_smul_unit he, sub_self, smul_zero, add_zero]

theorem eq_of_model_eq {u v : E} (h : model e u = model e v) (hne : u ≠ v) :
    ∃ t : ℝ, t ^ 2 = 1 / 2 ∧ u = t • e ∧ v = (-t) • e := by
  have hb : bump u = bump v := by
    rw [← inner_snd_model he u, ← inner_snd_model he v, h]
  have h₁ : u - (2 * bump u * ⟪e, u⟫) • e = v - (2 * bump v * ⟪e, v⟫) • e := congrArg Prod.fst h
  have h₂ : bump u • (e + ⟪e, u⟫ • (u - ⟪e, u⟫ • e)) =
      bump v • (e + ⟪e, v⟫ • (v - ⟪e, v⟫ • e)) := congrArg Prod.snd h
  rw [← hb] at h₁ h₂
  have hl : (1 - 2 * bump u) * ⟪e, u⟫ = (1 - 2 * bump u) * ⟪e, v⟫ := by
    have := congrArg (fun w => ⟪e, w⟫) h₁
    simp only [inner_sub_right, inner_smul_unit he] at this
    linear_combination this
  have hperp : u - ⟪e, u⟫ • e = v - ⟪e, v⟫ • e := by
    have := congrArg (fun w => w - ⟪e, w⟫ • e) h₁
    simp only [inner_sub_right, inner_smul_unit he, sub_smul] at this
    refine Eq.trans ?_ (this.trans ?_) <;> abel
  have hℓ : ⟪e, u⟫ ≠ ⟪e, v⟫ := fun hc => hne (by
    rw [hc] at hperp
    exact sub_left_injective hperp)
  have hhalf : bump u = 1 / 2 := by
    rcases mul_eq_mul_left_iff.1 hl with h | h
    · exact absurd h hℓ
    · linarith
  have hu0 : u - ⟪e, u⟫ • e = 0 := by
    rw [← hperp, smul_add, smul_add] at h₂
    have h₃ := add_left_cancel h₂
    rw [smul_smul, smul_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at h₃
    refine h₃.resolve_left fun hc => hℓ ?_
    rw [hhalf] at hc
    linarith
  have hv0 : v - ⟪e, v⟫ • e = 0 := hperp ▸ hu0
  have hu := sub_eq_zero.1 hu0
  have hv := sub_eq_zero.1 hv0
  have ht : ⟪e, u⟫ ^ 2 = 1 / 2 := by
    rw [← bump_smul_unit_eq_half_iff he, ← hu, hhalf]
  have hs : ⟪e, v⟫ ^ 2 = 1 / 2 := by
    rw [← bump_smul_unit_eq_half_iff he, ← hv, ← hb, hhalf]
  refine ⟨⟪e, u⟫, ht, hu, ?_⟩
  have hsum : ⟪e, v⟫ = -⟪e, u⟫ :=
    (sq_eq_sq_iff_eq_or_eq_neg.1 (hs.trans ht.symm)).resolve_left (Ne.symm hℓ)
  rw [← hsum]
  exact hv

omit he in
def bumpDeriv (u : E) : E →L[ℝ] ℝ :=
  deriv smoothTransition (1 - ‖u‖ ^ 2) • (-(2 • innerSL ℝ u))

omit he in
theorem hasFDerivAt_bump (u : E) : HasFDerivAt (bump : E → ℝ) (bumpDeriv u) u := by
  have h₁ : HasDerivAt smoothTransition (deriv smoothTransition (1 - ‖u‖ ^ 2)) (1 - ‖u‖ ^ 2) :=
    (smoothTransition.contDiff.differentiable (n := 1) one_ne_zero _).hasDerivAt
  have h₂ := ((hasStrictFDerivAt_norm_sq u).hasFDerivAt).const_sub 1
  exact h₁.comp_hasFDerivAt u h₂

omit he in
def modelDeriv (e u : E) : E →L[ℝ] E × E :=
  (ContinuousLinearMap.id ℝ E -
    ((2 * bump u) • innerSL ℝ e + (2 * ⟪e, u⟫) • bumpDeriv u).smulRight e).prod
    (bump u • (⟪e, u⟫ • (ContinuousLinearMap.id ℝ E - (innerSL ℝ e).smulRight e) +
      (innerSL ℝ e).smulRight (u - ⟪e, u⟫ • e)) +
      (bumpDeriv u).smulRight (e + ⟪e, u⟫ • (u - ⟪e, u⟫ • e)))

omit he in
theorem hasFDerivAt_model (e u : E) : HasFDerivAt (model e) (modelDeriv e u) u := by
  have hl : HasFDerivAt (fun v : E => ⟪e, v⟫) (innerSL ℝ e) u := (innerSL ℝ e).hasFDerivAt
  have hb := hasFDerivAt_bump u
  have h₁ := (hasFDerivAt_id u).sub (((hb.const_mul 2).mul hl).smul_const e)
  have h₂ := hb.smul ((hl.smul ((hasFDerivAt_id u).sub (hl.smul_const e))).const_add e)
  refine (h₁.prodMk h₂).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => Prod.ext ?_ ?_
  · simp only [modelDeriv, ContinuousLinearMap.prod_apply, sub_apply,
      ContinuousLinearMap.smulRight_apply, add_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    congr 2
    ring
  · rfl

theorem modelDeriv_snd_inner (u v : E) : ⟪e, (modelDeriv e u v).2⟫ = bumpDeriv u v := by
  change ⟪e, bump u • (⟪e, u⟫ • (v - ⟪e, v⟫ • e) + ⟪e, v⟫ • (u - ⟪e, u⟫ • e)) +
    bumpDeriv u v • (e + ⟪e, u⟫ • (u - ⟪e, u⟫ • e))⟫ = bumpDeriv u v
  simp only [inner_add_right, real_inner_smul_right, inner_perp he, inner_self_unit he,
    mul_zero, add_zero, zero_add, mul_one]

theorem bumpDeriv_smul_unit {t : ℝ} (ht : t ^ 2 = 1 / 2) (v : E) :
    bumpDeriv (t • e) v = -(4 * t * ⟪e, v⟫) := by
  have h : 1 - ‖t • e‖ ^ 2 = 1 / 2 := by
    rw [norm_smul_unit he, ht]
    norm_num
  change deriv smoothTransition (1 - ‖t • e‖ ^ 2) * -(2 • ⟪t • e, v⟫) = _
  rw [h, hasDerivAt_smoothTransition_half.deriv, real_inner_smul_left, two_nsmul]
  ring

theorem injective_modelDeriv (u : E) : Injective (modelDeriv e u) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have ha : bumpDeriv u v = 0 := by
    rw [← modelDeriv_snd_inner he, hv]
    exact inner_zero_right _
  have h₁ : v - (2 * bump u * ⟪e, v⟫ + 2 * ⟪e, u⟫ * bumpDeriv u v) • e = 0 := congrArg Prod.fst hv
  have h₂ : bump u • (⟪e, u⟫ • (v - ⟪e, v⟫ • e) + ⟪e, v⟫ • (u - ⟪e, u⟫ • e)) +
      bumpDeriv u v • (e + ⟪e, u⟫ • (u - ⟪e, u⟫ • e)) = 0 := congrArg Prod.snd hv
  rw [ha, mul_zero, add_zero, sub_eq_zero] at h₁
  rw [ha, zero_smul, add_zero] at h₂
  have hb : ⟪e, v⟫ = 2 * bump u * ⟪e, v⟫ := by
    conv_lhs => rw [h₁]
    rw [inner_smul_unit he]
  rcases eq_or_ne ⟪e, v⟫ 0 with h0 | h0
  · rw [h₁, h0, mul_zero, zero_smul]
  have hhalf : bump u = 1 / 2 := by
    have : (1 - 2 * bump u) * ⟪e, v⟫ = 0 := by linear_combination hb
    have := (mul_eq_zero.1 this).resolve_right h0
    linarith
  have hv' : v = ⟪e, v⟫ • e := by
    conv_lhs => rw [h₁, hhalf]
    rw [show 2 * (1 / 2) * ⟪e, v⟫ = ⟪e, v⟫ by ring]
  rw [← hv', sub_self, smul_zero, zero_add, smul_smul, smul_eq_zero] at h₂
  have hu : u = ⟪e, u⟫ • e := by
    refine sub_eq_zero.1 (h₂.resolve_left (mul_ne_zero ?_ h0))
    rw [hhalf]
    norm_num
  have ht : ⟪e, u⟫ ^ 2 = 1 / 2 := by
    rw [← bump_smul_unit_eq_half_iff he, ← hu, hhalf]
  rw [hu, bumpDeriv_smul_unit he ht] at ha
  have ht0 : ⟪e, u⟫ ≠ 0 := fun h => by
    rw [h] at ht
    norm_num at ht
  have : 4 * ⟪e, u⟫ * ⟪e, v⟫ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ht0) h0
  exact absurd (neg_eq_zero.1 ha) this

theorem surjective_modelDeriv_pair {t : ℝ} (ht : t ^ 2 = 1 / 2) :
    Surjective fun p : E × E => modelDeriv e (t • e) p.1 + modelDeriv e ((-t) • e) p.2 := by
  have ht0 : t ≠ 0 := fun h => by
    rw [h] at ht
    norm_num at ht
  have key (s : ℝ) (hs : s ^ 2 = 1 / 2) (v : E) : modelDeriv e (s • e) v =
      ((v - ⟪e, v⟫ • e) + (4 * ⟪e, v⟫) • e,
        (s / 2) • (v - ⟪e, v⟫ • e) - (4 * s * ⟪e, v⟫) • e) := by
    have hb := (bump_smul_unit_eq_half_iff he s).2 hs
    refine Prod.ext ?_ ?_
    · change v - (2 * bump (s • e) * ⟪e, v⟫ + 2 * ⟪e, s • e⟫ * bumpDeriv (s • e) v) • e = _
      rw [hb, inner_smul_unit he, bumpDeriv_smul_unit he hs,
        show 2 * (1 / 2) * ⟪e, v⟫ + 2 * s * -(4 * s * ⟪e, v⟫) =
          ⟪e, v⟫ - 4 * ⟪e, v⟫ by linear_combination -8 * ⟪e, v⟫ * hs]
      module
    · change bump (s • e) • (⟪e, s • e⟫ • (v - ⟪e, v⟫ • e) +
        ⟪e, v⟫ • (s • e - ⟪e, s • e⟫ • e)) +
        bumpDeriv (s • e) v • (e + ⟪e, s • e⟫ • (s • e - ⟪e, s • e⟫ • e)) = _
      rw [hb, inner_smul_unit he, bumpDeriv_smul_unit he hs, sub_self, smul_zero, smul_zero,
        add_zero, add_zero]
      module
  rintro ⟨P, Q⟩
  set p := P - ⟪e, P⟫ • e with hp
  set q := Q - ⟪e, Q⟫ • e with hq
  have hp0 : ⟪e, p⟫ = 0 := inner_perp he P
  have hq0 : ⟪e, q⟫ = 0 := inner_perp he Q
  set a := (⟪e, P⟫ / 4 - ⟪e, Q⟫ / (4 * t)) / 2 with ha
  set b := (⟪e, P⟫ / 4 + ⟪e, Q⟫ / (4 * t)) / 2 with hb
  set v := (1 / 2 : ℝ) • p + t⁻¹ • q + a • e with hv
  set w := (1 / 2 : ℝ) • p - t⁻¹ • q + b • e with hw
  have hlv : ⟪e, v⟫ = a := by
    simp only [hv, inner_add_right, real_inner_smul_right, hp0, hq0, inner_self_unit he,
      mul_zero, add_zero, zero_add, mul_one]
  have hlw : ⟪e, w⟫ = b := by
    simp only [hw, inner_add_right, inner_sub_right, real_inner_smul_right, hp0, hq0,
      inner_self_unit he, mul_zero, sub_zero, zero_add, mul_one]
  have hpv : v - a • e = (1 / 2 : ℝ) • p + t⁻¹ • q := by rw [hv, add_sub_cancel_right]
  have hpw : w - b • e = (1 / 2 : ℝ) • p - t⁻¹ • q := by rw [hw, add_sub_cancel_right]
  have hP : p + ⟪e, P⟫ • e = P := by rw [hp, sub_add_cancel]
  have hQ : q + ⟪e, Q⟫ • e = Q := by rw [hq, sub_add_cancel]
  have hab : 4 * a + 4 * b = ⟪e, P⟫ := by rw [ha, hb]; ring
  have hab' : 4 * t * b - 4 * t * a = ⟪e, Q⟫ := by
    rw [ha, hb]
    field_simp
    ring
  refine ⟨(v, w), ?_⟩
  change modelDeriv e (t • e) v + modelDeriv e ((-t) • e) w = (P, Q)
  rw [key t ht, key (-t) (by rw [neg_sq, ht]), hlv, hlw, hpv, hpw]
  refine Prod.ext ?_ ?_
  · change (1 / 2 : ℝ) • p + t⁻¹ • q + (4 * a) • e +
      ((1 / 2 : ℝ) • p - t⁻¹ • q + (4 * b) • e) = P
    refine Eq.trans ?_ hP
    rw [← hab]
    module
  · change (t / 2) • ((1 / 2 : ℝ) • p + t⁻¹ • q) - (4 * t * a) • e +
      ((-t / 2) • ((1 / 2 : ℝ) • p - t⁻¹ • q) - (4 * -t * b) • e) = Q
    refine Eq.trans ?_ hQ
    rw [← hab']
    have h₁ : t / 2 * t⁻¹ = 1 / 2 := by field_simp
    have h₂ : -t / 2 * t⁻¹ = -(1 / 2) := by field_simp
    simp only [smul_add, smul_sub, smul_smul, h₁, h₂]
    module

end Novikov.HomotopySphere.EvenSurgery.Kink
