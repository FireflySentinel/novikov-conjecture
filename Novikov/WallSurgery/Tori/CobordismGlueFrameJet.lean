module

public import Novikov.WallSurgery.Tori.CobordismGlueFrameDet

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Real
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

variable {k : ℕ}

def meridian (v : EuclideanSpace ℝ (Fin k)) (σ : ℝ) : EuclideanSpace ℝ (Fin (k + 1)) :=
  cos (π * σ / 4) • embCoords v + sin (π * σ / 4) • lastAxis k

def latitude (v : EuclideanSpace ℝ (Fin k)) (σ : ℝ) : EuclideanSpace ℝ (Fin (k + 1)) :=
  -sin (π * σ / 4) • embCoords v + cos (π * σ / 4) • lastAxis k

theorem merPt_eq_smul (v : EuclideanSpace ℝ (Fin k)) (σ s : ℝ) :
    merPt v σ s = (1 - s / 2) • meridian v σ := by
  refine eq_of_initCoords_eq ?_ ?_
  · change discX (merPt v σ s) = _
    rw [discX_merPt, meridian, map_smul, map_add, map_smul, map_smul, initCoords_embCoords,
      initCoords_lastAxis, smul_zero, add_zero, smul_smul]
  · rw [merPt_last, PiLp.smul_apply, meridian, PiLp.add_apply, PiLp.smul_apply,
      PiLp.smul_apply, embCoords_last, lastAxis_last, smul_zero, zero_add, smul_eq_mul,
      smul_eq_mul, mul_one]

theorem hasDerivAt_merPt {v : ℝ → EuclideanSpace ℝ (Fin k)} {a b : ℝ → ℝ}
    {v' : EuclideanSpace ℝ (Fin k)} {a' b' : ℝ} (hv : HasDerivAt v v' 0)
    (ha : HasDerivAt a a' 0) (hb : HasDerivAt b b' 0) :
    HasDerivAt (fun τ => merPt (v τ) (a τ) (b τ))
      ((-b' / 2) • meridian (v 0) (a 0) + ((1 - b 0 / 2) * (π * a' / 4)) • latitude (v 0) (a 0) +
        ((1 - b 0 / 2) * cos (π * a 0 / 4)) • embCoords v') 0 := by
  have e : (fun τ => merPt (v τ) (a τ) (b τ)) = fun τ => (1 - b τ / 2) • meridian (v τ) (a τ) :=
    funext fun τ => merPt_eq_smul _ _ _
  rw [e]
  have hang : HasDerivAt (fun τ => π * a τ / 4) (π * a' / 4) 0 := (ha.const_mul π).div_const 4
  have hm : HasDerivAt (fun τ => meridian (v τ) (a τ))
      ((π * a' / 4) • latitude (v 0) (a 0) + cos (π * a 0 / 4) • embCoords v') 0 := by
    have h := ((hang.cos).smul (embCoords.hasFDerivAt.comp_hasDerivAt 0 hv)).add
      (hang.sin.smul_const (lastAxis k))
    refine h.congr_deriv ?_
    rw [latitude, comp_apply, smul_add, smul_smul, smul_smul]
    have e₁ : -sin (π * a 0 / 4) * (π * a' / 4) = π * a' / 4 * -sin (π * a 0 / 4) := mul_comm _ _
    have e₂ : cos (π * a 0 / 4) * (π * a' / 4) = π * a' / 4 * cos (π * a 0 / 4) := mul_comm _ _
    rw [e₁, e₂]
    abel
  have h1 : HasDerivAt (fun τ => 1 - b τ / 2) (-b' / 2) 0 := by
    have h := (hb.div_const 2).const_sub 1
    rwa [← neg_div] at h
  refine (h1.smul hm).congr_deriv ?_
  rw [smul_add, smul_smul, smul_smul]
  abel

theorem hasDerivAt_halfRoot {σ s : ℝ → ℝ} {σ' s' : ℝ} (hσ : HasDerivAt σ σ' 0)
    (hs : HasDerivAt s s' 0) (h : 0 < s 0 ∨ σ 0 ≠ 0) :
    ∃ h' : ℂ, HasDerivAt (fun τ => halfRoot (σ τ) (s τ)) h' 0 ∧
      2 * halfRoot (σ 0) (s 0) * h' =
        (((σ 0 * σ' + s 0 * s') / √(σ 0 ^ 2 + s 0 ^ 2) : ℝ) : ℂ) *
            ((σ 0 : ℂ) + s 0 * Complex.I) +
          (√(σ 0 ^ 2 + s 0 ^ 2) : ℂ) * ((σ' : ℂ) + s' * Complex.I) := by
  have h0 : σ 0 ^ 2 + s 0 ^ 2 ≠ 0 := by
    rcases h with h | h
    · exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos h 2)).ne'
    · exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)).ne'
  have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ => halfRoot p.1 p.2) (σ 0, s 0) :=
    (contDiffAt_halfRoot (y := (σ 0, s 0)) contDiffAt_fst contDiffAt_snd h).differentiableAt
      (by simp)
  have hc0 := hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun τ => (σ τ, s τ)) (hσ.prodMk hs)
  have hc : HasDerivAt (fun τ => halfRoot (σ τ) (s τ))
      (fderiv ℝ (fun p : ℝ × ℝ => halfRoot p.1 p.2) (σ 0, s 0) (σ', s')) 0 :=
    hc0.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  refine ⟨_, hc, ?_⟩
  set h' := fderiv ℝ (fun p : ℝ × ℝ => halfRoot p.1 p.2) (σ 0, s 0) (σ', s') with hh'
  have h1 := hc.pow 2
  have h2 : (fun τ => halfRoot (σ τ) (s τ) ^ 2) =
      fun τ => (√(σ τ ^ 2 + s τ ^ 2) : ℂ) * ((σ τ : ℂ) + s τ * Complex.I) :=
    funext fun τ => halfRoot_sq _ _
  have hn : HasDerivAt (fun τ => √(σ τ ^ 2 + s τ ^ 2))
      ((σ 0 * σ' + s 0 * s') / √(σ 0 ^ 2 + s 0 ^ 2)) 0 := by
    have h := ((hσ.pow 2).add (hs.pow 2)).sqrt h0
    have e : (2 * σ 0 ^ (2 - 1) * σ' + 2 * s 0 ^ (2 - 1) * s') / (2 * √(σ 0 ^ 2 + s 0 ^ 2)) =
        (σ 0 * σ' + s 0 * s') / √(σ 0 ^ 2 + s 0 ^ 2) := by
      rw [show 2 - 1 = 1 from rfl, pow_one, pow_one, mul_assoc, mul_assoc, ← mul_add,
        mul_div_mul_left _ _ two_ne_zero]
    exact h.congr_deriv e
  have h3 : HasDerivAt (fun τ => (√(σ τ ^ 2 + s τ ^ 2) : ℂ) * ((σ τ : ℂ) + s τ * Complex.I))
      ((((σ 0 * σ' + s 0 * s') / √(σ 0 ^ 2 + s 0 ^ 2) : ℝ) : ℂ) *
          ((σ 0 : ℂ) + s 0 * Complex.I) +
        (√(σ 0 ^ 2 + s 0 ^ 2) : ℂ) * ((σ' : ℂ) + s' * Complex.I)) 0 :=
    (hn.ofReal_comp).mul (hσ.ofReal_comp.add (hs.ofReal_comp.mul_const Complex.I))
  have h4 : HasDerivAt (fun τ => halfRoot (σ τ) (s τ) ^ 2)
      (2 * halfRoot (σ 0) (s 0) * h') 0 := by
    refine h1.congr_deriv ?_
    rw [show 2 - 1 = 1 from rfl, pow_one, Nat.cast_ofNat]
  rw [h2] at h4
  exact h4.unique h3

theorem fderiv_halfAmb_curve {w w' : EuclideanSpace ℝ (Fin (k + 1))} (hd : w ∈ halfDom k)
    {γ : ℝ → EuclideanSpace ℝ (Fin (k + 1))} (hγ : HasDerivAt γ w' 0) (h0 : γ 0 = w)
    {v : ℝ → EuclideanSpace ℝ (Fin k)} {a b : ℝ → ℝ}
    (he : ∀ᶠ τ in 𝓝 0, γ τ = merPt (v τ) (a τ) (b τ) ∧ ‖v τ‖ = 1 ∧ |a τ| < 2 ∧ b τ < 2)
    {v' : EuclideanSpace ℝ (Fin k)} {a' b' : ℝ} (hv : HasDerivAt v v' 0)
    (ha : HasDerivAt a a' 0) (hb : HasDerivAt b b' 0) (hab : 0 < b 0 ∨ a 0 ≠ 0) :
    ∃ h' : ℂ, 2 * halfRoot (a 0) (b 0) * h' =
        (((a 0 * a' + b 0 * b') / √(a 0 ^ 2 + b 0 ^ 2) : ℝ) : ℂ) *
            ((a 0 : ℂ) + b 0 * Complex.I) +
          (√(a 0 ^ 2 + b 0 ^ 2) : ℂ) * ((a' : ℂ) + b' * Complex.I) ∧
      fderiv ℝ halfAmb w w' =
        (-2 * h'.re) • meridian (v 0) (-(halfRoot (a 0) (b 0)).im) +
          ((1 - 2 * (halfRoot (a 0) (b 0)).re) * (π * -h'.im / 4)) •
            latitude (v 0) (-(halfRoot (a 0) (b 0)).im) +
          ((1 - 2 * (halfRoot (a 0) (b 0)).re) *
            cos (π * -(halfRoot (a 0) (b 0)).im / 4)) • embCoords v' := by
  obtain ⟨h', hh, e⟩ := hasDerivAt_halfRoot ha hb hab
  refine ⟨h', e, ?_⟩
  have hF : HasFDerivAt halfAmb (fderiv ℝ halfAmb w) (γ 0) := by
    rw [h0]
    exact ((contDiffAt_halfAmb hd).differentiableAt (by simp)).hasFDerivAt
  have h1 := hF.comp_hasDerivAt (0 : ℝ) hγ
  have hre : HasDerivAt (fun τ => (halfRoot (a τ) (b τ)).re) h'.re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hh
  have him : HasDerivAt (fun τ => (halfRoot (a τ) (b τ)).im) h'.im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hh
  have h2 := hasDerivAt_merPt hv him.neg (hre.const_mul 4)
  have h3 : halfAmb ∘ γ =ᶠ[𝓝 0] fun τ => merPt (v τ) (-(halfRoot (a τ) (b τ)).im)
      (4 * (halfRoot (a τ) (b τ)).re) := by
    filter_upwards [he] with τ ⟨h₁, h₂, h₃, h₄⟩
    have h₅ : |a τ| < 2 := h₃
    change halfAmb (γ τ) = _
    rw [halfAmb, h₁, merDir_merPt h₂ h₅ h₄, merSig_merPt h₂ h₅ h₄, merDep_merPt h₂ _ h₄.le]
  have h4 := (h1.congr_of_eventuallyEq h3.symm).unique h2
  rw [h4]
  have e₁ : -(4 * h'.re) / 2 = -2 * h'.re := by ring
  have e₂ : 1 - 4 * (halfRoot (a 0) (b 0)).re / 2 = 1 - 2 * (halfRoot (a 0) (b 0)).re := by ring
  simp only [Pi.neg_apply]
  rw [e₁, e₂]

theorem rotE_smul_add {w : EuclideanSpace ℝ (Fin (k + 1))} {v : EuclideanSpace ℝ (Fin k)}
    (hv : ‖v‖ = 1) {X : ℝ} (hX : initCoords w = X • v) (hX0 : X ^ 2 ≤ 1) (p ζ : ℝ) :
    rotE w (p • embCoords v + ζ • lastAxis k) =
      (p * √(1 - X ^ 2) - ζ * X) • embCoords v + (X * p + √(1 - X ^ 2) * ζ) • lastAxis k := by
  set c := √(1 - X ^ 2) with hc
  have hc0 : 0 ≤ c := sqrt_nonneg _
  have hc2 : c ^ 2 = 1 - X ^ 2 := sq_sqrt (by linarith)
  have hh : rotHeight w = c := by
    rw [rotHeight, hX, norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs]
  have hi : initCoords (p • embCoords v + ζ • lastAxis k) = p • v := by
    rw [map_add, map_smul, map_smul, initCoords_embCoords, initCoords_lastAxis, smul_zero,
      add_zero]
  have hl : (p • embCoords v + ζ • lastAxis k) (Fin.last k) = ζ := by
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, embCoords_last, lastAxis_last,
      smul_zero, zero_add, smul_eq_mul, mul_one]
  have hin : inner ℝ (initCoords w) (p • v) = X * p := by
    rw [hX, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hv,
      one_pow, mul_one]
  refine eq_of_initCoords_eq ?_ ?_
  · rw [initCoords_rotE, hi, hl, hin, hh, hX, map_add, map_smul, map_smul, initCoords_embCoords,
      initCoords_lastAxis, smul_zero, add_zero, smul_smul, ← sub_smul]
    congr 1
    have h1 : 1 + c ≠ 0 := (show 0 < 1 + c by linarith).ne'
    field_simp
    linear_combination (-p) * hc2
  · rw [rotE_last, hi, hl, hin, hh, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      embCoords_last, lastAxis_last, smul_zero, zero_add, smul_eq_mul, mul_one]

theorem rotE_embCoords {w : EuclideanSpace ℝ (Fin (k + 1))} {δ : EuclideanSpace ℝ (Fin k)}
    (h : inner ℝ (initCoords w) δ = 0) : rotE w (embCoords δ) = embCoords δ := by
  refine eq_of_initCoords_eq ?_ ?_
  · rw [initCoords_rotE, initCoords_embCoords, h, embCoords_last, mul_zero, add_zero, zero_smul,
      sub_zero]
  · rw [rotE_last, initCoords_embCoords, h, embCoords_last, mul_zero, add_zero]

theorem eq_zero_of_plane {v δ : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ = 1) (hδ : inner ℝ v δ = 0)
    {σ P Q μ : ℝ} (hμ : μ ≠ 0)
    (h : P • meridian v σ + Q • latitude v σ + μ • embCoords δ = 0) : P = 0 ∧ Q = 0 ∧ δ = 0 := by
  have hl := congrArg (fun z : EuclideanSpace ℝ (Fin (k + 1)) => z (Fin.last k)) h
  have hi := congrArg (initCoords (k := k)) h
  have e₁ : initCoords (meridian v σ) = cos (π * σ / 4) • v := by
    rw [meridian, map_add, map_smul, map_smul, initCoords_embCoords, initCoords_lastAxis,
      smul_zero, add_zero]
  have e₂ : initCoords (latitude v σ) = -sin (π * σ / 4) • v := by
    rw [latitude, map_add, map_smul, map_smul, initCoords_embCoords, initCoords_lastAxis,
      smul_zero, add_zero]
  have e₃ : meridian v σ (Fin.last k) = sin (π * σ / 4) := by
    rw [meridian, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, embCoords_last,
      lastAxis_last, smul_zero, zero_add, smul_eq_mul, mul_one]
  have e₄ : latitude v σ (Fin.last k) = cos (π * σ / 4) := by
    rw [latitude, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, embCoords_last,
      lastAxis_last, smul_zero, zero_add, smul_eq_mul, mul_one]
  simp only [PiLp.add_apply, PiLp.smul_apply, e₃, e₄, embCoords_last, smul_eq_mul, mul_zero,
    add_zero, PiLp.zero_apply] at hl
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_zero, e₁, e₂,
    initCoords_embCoords] at hi
  have hin := congrArg (fun z : EuclideanSpace ℝ (Fin k) => inner ℝ v z) hi
  simp only [inner_add_right, real_inner_smul_right, hδ, mul_zero, add_zero, inner_zero_right,
    real_inner_self_eq_norm_sq, hv, one_pow, mul_one] at hin
  have hcs := cos_sq_add_sin_sq (π * σ / 4)
  have hP : P = 0 := by
    linear_combination cos (π * σ / 4) * hin + sin (π * σ / 4) * hl - P * hcs
  have hQ : Q = 0 := by
    linear_combination (-sin (π * σ / 4)) * hin + cos (π * σ / 4) * hl - Q * hcs
  refine ⟨hP, hQ, ?_⟩
  rw [hP, hQ, zero_smul, zero_smul, zero_add, zero_add] at hi
  exact (smul_eq_zero.1 hi).resolve_left hμ

theorem eq_zero_of_det {a b c d α β : ℝ} (h₁ : α * a + β * b = 0) (h₂ : α * c + β * d = 0)
    (hd : a * d - b * c ≠ 0) : α = 0 ∧ β = 0 := by
  have hα : α * (a * d - b * c) = 0 := by linear_combination d * h₁ - b * h₂
  have hβ : β * (a * d - b * c) = 0 := by linear_combination a * h₂ - c * h₁
  exact ⟨(mul_eq_zero.1 hα).resolve_right hd, (mul_eq_zero.1 hβ).resolve_right hd⟩

theorem injective_blend {w : EuclideanSpace ℝ (Fin (k + 1))} (hw : ‖w‖ ≤ 1)
    (hx : 0 < ‖discX w‖) (hnc : 0 < merDep w ∨ merSig w ≠ 0)
    (hu : (halfRoot (merSig w) (merDep w)).re < 7 / 40)
    (hv : (halfRoot (merSig w) (merDep w)).im < 11 / 20) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Injective ((1 - t) • fderiv ℝ halfAmb w + t • rotE w) := by
  refine (injective_iff_map_eq_zero _).2 fun ξ hξ => ?_
  set V := merDir w with hV
  set σ := merSig w with hσ
  set s := merDep w with hsd
  have hV1 : ‖V‖ = 1 := norm_merDir hx
  have hs0 : 0 ≤ s := mul_nonneg zero_le_two (sub_nonneg.2 hw)
  have hwm : merPt V σ s = w := merPt_mer hx
  have hdom : w ∈ halfDom k := ⟨hx, hnc⟩
  set h := halfRoot σ s with hh
  set u := h.re with hud
  set vv := h.im with hvd
  obtain ⟨hu0, hv0⟩ := halfRoot_re_nonneg_and_im (σ := σ) hs0
  rw [← hh, ← hud] at hu0
  rw [← hh, ← hvd] at hv0
  set r := √(σ ^ 2 + s ^ 2) with hr
  have hr0 : 0 < r := by
    refine sqrt_pos.2 ?_
    rcases hnc with h | h
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos h 2)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  have hr2 : r ^ 2 = σ ^ 2 + s ^ 2 := sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hn : u ^ 2 + vv ^ 2 = r ^ 2 := by
    rw [hr2]
    exact normSq_halfRoot σ s
  obtain ⟨hsub, hmul⟩ := halfRoot_re_sq_sub σ s
  rw [← hh, ← hud, ← hvd, ← hr] at hsub hmul
  have hσu : σ = (u ^ 2 - vv ^ 2) / r := by
    rw [eq_div_iff hr0.ne', mul_comm]
    exact hsub.symm
  have hsu : s = 2 * u * vv / r := by
    rw [eq_div_iff hr0.ne', mul_comm]
    exact hmul.symm
  have hru : u ≤ r := by
    have h : u ^ 2 ≤ r ^ 2 := hn ▸ le_add_of_nonneg_right (sq_nonneg _)
    exact (pow_le_pow_iff_left₀ hu0 hr0.le two_ne_zero).1 h
  have hr58 : r ≤ 29 / 50 := by
    have h : r ^ 2 ≤ (29 / 50) ^ 2 := by
      rw [← hn]
      nlinarith
    exact (pow_le_pow_iff_left₀ hr0.le (by norm_num) two_ne_zero).1 h
  have hσr : |σ| ≤ r := by
    have h : |σ| ^ 2 ≤ r ^ 2 := by
      rw [sq_abs, hr2]
      exact le_add_of_nonneg_right (sq_nonneg _)
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) hr0.le two_ne_zero).1 h
  have hσ2 : |σ| < 2 := lt_of_le_of_lt (hσr.trans hr58) (by norm_num)
  have hs35 : s ≤ 7 / 20 := by
    have h1 : s ≤ 2 * u := by
      rw [hsu, div_le_iff₀ hr0]
      have hvr : vv ≤ r := by
        have h : vv ^ 2 ≤ r ^ 2 := hn ▸ le_add_of_nonneg_left (sq_nonneg _)
        exact (pow_le_pow_iff_left₀ hv0 hr0.le two_ne_zero).1 h
      exact mul_le_mul_of_nonneg_left hvr (mul_nonneg zero_le_two hu0)
    linarith
  have hs2 : s < 2 := by linarith
  set R := 1 - s / 2 with hR
  set R' := 1 - 2 * u with hR'
  have hRp : 0 < R := by linarith
  have hR'p : 0 < R' := by linarith
  set φ := π * σ / 4 with hφ
  set X := R * cos φ with hX
  have hcφ : 0 < cos φ := cos_angle_pos hσ2
  have hXp : 0 < X := mul_pos hRp hcφ
  have hX1 : X ≤ 1 :=
    (mul_le_mul (show R ≤ 1 by linarith) (cos_le_one φ) hcφ.le zero_le_one).trans_eq (one_mul 1)
  have hinit : initCoords w = X • V := by
    conv_lhs => rw [← hwm]
    exact discX_merPt V σ s
  set φ' := π * -vv / 4 with hφ'
  have hφ'a : |-vv| < 2 := by
    rw [abs_neg, abs_of_nonneg hv0]
    linarith
  have hcφ' : 0 < cos φ' := cos_angle_pos hφ'a
  set C := u / r with hC
  set S := vv / r with hS
  set β := arcsin X with hβ
  set ψ := φ + β + π * vv / 4 with hψ
  obtain ⟨hdet, htr⟩ := seam_trace (C := C) (S := S) (s := s) (σ := σ) (R := R) (R' := R')
    (ψ := ψ) (u := u) (v := vv) (r := r) hu0 hv0 hu hv hr0 (by rw [← hn]) rfl rfl hsu hσu hR hR'
    rfl
  set a := 2 * S * (2 * C ^ 2 + 1) with ha
  set b := -(8 * C ^ 3 / (π * R)) with hb
  set c := R' * π * C * (2 * S ^ 2 + 1) / 4 with hc
  set dd := R' * S ^ 3 / R with hdd
  have hhne : h ≠ 0 := by
    intro e
    rw [hud, hvd, e, Complex.zero_re, Complex.zero_im, zero_pow two_ne_zero, add_zero] at hn
    exact (pow_pos hr0 2).ne hn
  have hsq : h ^ 2 = (r : ℂ) * ((σ : ℂ) + s * Complex.I) := halfRoot_sq σ s
  have hnorm : h * (starRingEnd ℂ) h = (r : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_apply]
    have e : h.re * h.re + h.im * h.im = r ^ 2 := by
      rw [← hn, hud, hvd]
      ring
    rw [e, Complex.ofReal_pow]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
  have her : meridian V σ = (1 : ℝ) • (cos φ • embCoords V + sin φ • lastAxis k) := by
    rw [one_smul]
    rfl
  have h0r : w + (0 : ℝ) • meridian V σ = w := by rw [zero_smul, add_zero]
  have Jr : fderiv ℝ halfAmb w (meridian V σ) =
      a • meridian V (-vv) + c • latitude V (-vv) := by
    have hγ : HasDerivAt (fun τ : ℝ => w + τ • meridian V σ) (meridian V σ) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const (meridian V σ)).const_add w
      rwa [one_smul] at h
    have hb' : HasDerivAt (fun τ : ℝ => s - 2 * τ) (-2) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_sub s
      rwa [mul_one] at h
    have he : ∀ᶠ τ : ℝ in 𝓝 0, w + τ • meridian V σ = merPt V σ (s - 2 * τ) ∧ ‖V‖ = 1 ∧
        |σ| < 2 ∧ s - 2 * τ < 2 := by
      have h₁ : ∀ᶠ τ : ℝ in 𝓝 0, s - 2 * τ < 2 :=
        (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt.eventually_lt_const
          (show s - 2 * 0 < 2 by linarith)
      filter_upwards [h₁] with τ h₂
      refine ⟨?_, hV1, hσ2, h₂⟩
      conv_lhs => rw [← hwm]
      rw [merPt_eq_smul, merPt_eq_smul, ← add_smul]
      congr 1
      ring
    obtain ⟨h', e, hJ⟩ := fderiv_halfAmb_curve hdom hγ h0r (v := fun _ => V) (a := fun _ => σ)
      (b := fun τ => s - 2 * τ) he (hasDerivAt_const _ _) (hasDerivAt_const _ _) hb'
      (by simpa using hnc)
    simp only [mul_zero, sub_zero, ← hr, ← hh, ← hud, ← hvd, map_zero, smul_zero,
      add_zero, zero_add] at e hJ
    have hh' : h' = -((s / r ^ 2 : ℝ) : ℂ) * h - Complex.I * (starRingEnd ℂ) h / (r : ℂ) := by
      refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hhne) ?_
      rw [e]
      have e₁ : (σ : ℂ) + s * Complex.I = h ^ 2 / r := by
        rw [hsq]
        field_simp
      have e₂ : (2 : ℂ) * h * (-((s / r ^ 2 : ℝ) : ℂ) * h -
          Complex.I * (starRingEnd ℂ) h / (r : ℂ)) =
          -(2 * ((s / r ^ 2 : ℝ) : ℂ) * h ^ 2) -
            2 * Complex.I * (h * (starRingEnd ℂ) h) / r := by
        ring
      rw [e₂, hnorm, e₁]
      push_cast
      field_simp
      ring
    have hre : h'.re = -(s * u / r ^ 2) - vv / r := by
      rw [hh', Complex.sub_re, neg_mul, Complex.neg_re, Complex.re_ofReal_mul,
        Complex.div_ofReal_re, Complex.I_mul_re, Complex.conj_im, neg_neg, ← hud, ← hvd]
      ring
    have him : h'.im = -(s * vv / r ^ 2) - u / r := by
      rw [hh', Complex.sub_im, neg_mul, Complex.neg_im, Complex.im_ofReal_mul,
        Complex.div_ofReal_im, Complex.I_mul_im, Complex.conj_re, ← hud, ← hvd]
      ring
    rw [hJ, hre, him]
    congr 1
    · congr 1
      rw [ha, hC, hS, hsu]
      field_simp
      ring
    · congr 1
      rw [hc, hC, hS, hsu, hR']
      field_simp
      ring
  have Jp : fderiv ℝ halfAmb w (latitude V σ) =
      b • meridian V (-vv) + dd • latitude V (-vv) := by
    set q := 4 / (π * R) with hq
    have hγ : HasDerivAt (fun τ : ℝ => merPt V (σ + q * τ) s) (latitude V σ) 0 := by
      have hq' : HasDerivAt (fun τ : ℝ => σ + q * τ) q 0 := by
        have h := ((hasDerivAt_id (0 : ℝ)).const_mul q).const_add σ
        rwa [mul_one] at h
      refine (hasDerivAt_merPt (hasDerivAt_const (0 : ℝ) V) hq'
        (hasDerivAt_const (0 : ℝ) s)).congr_deriv ?_
      rw [neg_zero, zero_div, zero_smul, zero_add, map_zero, smul_zero, add_zero, mul_zero,
        add_zero]
      have e : (1 - s / 2) * (π * q / 4) = 1 := by
        rw [← hR, hq]
        field_simp
      rw [e, one_smul]
    have hb' : HasDerivAt (fun τ : ℝ => σ + q * τ) q 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).const_mul q).const_add σ
      rwa [mul_one] at h
    have he : ∀ᶠ τ : ℝ in 𝓝 0, merPt V (σ + q * τ) s = merPt V (σ + q * τ) s ∧ ‖V‖ = 1 ∧
        |σ + q * τ| < 2 ∧ s < 2 := by
      have h₁ : ∀ᶠ τ : ℝ in 𝓝 0, |σ + q * τ| < 2 :=
        (continuous_const.add (continuous_const.mul continuous_id)).abs.continuousAt.eventually_lt_const
          (show |σ + q * 0| < 2 by rwa [mul_zero, add_zero])
      filter_upwards [h₁] with τ h₂
      exact ⟨rfl, hV1, h₂, hs2⟩
    have h0p : merPt V (σ + q * 0) s = w := by rw [mul_zero, add_zero, hwm]
    obtain ⟨h', e, hJ⟩ := fderiv_halfAmb_curve hdom hγ h0p (v := fun _ => V)
      (a := fun τ => σ + q * τ) (b := fun _ => s) he (hasDerivAt_const _ _) hb'
      (hasDerivAt_const _ _) (by simpa using hnc)
    simp only [mul_zero, add_zero, ← hr, ← hh, ← hud, ← hvd, map_zero, smul_zero,
      Complex.ofReal_zero, zero_mul] at e hJ
    have hh' : h' = ((q / 2 : ℝ) : ℂ) *
        (((σ / r ^ 2 : ℝ) : ℂ) * h + (starRingEnd ℂ) h / (r : ℂ)) := by
      refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hhne) ?_
      rw [e]
      have e₁ : (σ : ℂ) + s * Complex.I = h ^ 2 / r := by
        rw [hsq]
        field_simp
      have e₂ : (2 : ℂ) * h * (((q / 2 : ℝ) : ℂ) *
          (((σ / r ^ 2 : ℝ) : ℂ) * h + (starRingEnd ℂ) h / (r : ℂ))) =
          2 * ((q / 2 : ℝ) : ℂ) * ((σ / r ^ 2 : ℝ) : ℂ) * h ^ 2 +
            2 * ((q / 2 : ℝ) : ℂ) * (h * (starRingEnd ℂ) h) / r := by
        ring
      rw [e₂, hnorm, e₁]
      push_cast
      field_simp
    have hre : h'.re = q / 2 * (σ * u / r ^ 2 + u / r) := by
      rw [hh', Complex.re_ofReal_mul, Complex.add_re, Complex.re_ofReal_mul,
        Complex.div_ofReal_re, Complex.conj_re, ← hud]
      ring
    have him : h'.im = q / 2 * (σ * vv / r ^ 2 - vv / r) := by
      rw [hh', Complex.im_ofReal_mul, Complex.add_im, Complex.im_ofReal_mul,
        Complex.div_ofReal_im, Complex.conj_im, ← hvd]
      ring
    have hσr1 : σ * r = u ^ 2 - vv ^ 2 := by rw [hσu, div_mul_cancel₀ _ hr0.ne']
    have hσp : σ / r + 1 = 2 * u ^ 2 / r ^ 2 := by
      field_simp
      linear_combination hσr1 - hn
    have hσm : 1 - σ / r = 2 * vv ^ 2 / r ^ 2 := by
      field_simp
      linear_combination -hσr1 - hn
    rw [hJ, hre, him]
    congr 1
    · congr 1
      have e₃ : σ * u / r ^ 2 + u / r = u / r * (σ / r + 1) := by ring
      rw [e₃, hσp, hb, hC, hq]
      field_simp
      ring
    · congr 1
      have e₃ : σ * vv / r ^ 2 - vv / r = -(vv / r * (1 - σ / r)) := by ring
      rw [e₃, hσm, hdd, hS, hq, hR']
      field_simp
  set p := inner ℝ V (initCoords ξ) with hp
  set ζ := ξ (Fin.last k) with hζ
  set α := cos φ * p + sin φ * ζ with hα
  set β₀ := -sin φ * p + cos φ * ζ with hβ₀
  set δ := initCoords ξ - p • V with hδ
  have hVδ : inner ℝ V δ = 0 := by
    rw [hδ, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hV1, one_pow,
      mul_one, ← hp, sub_self]
  have hcs := cos_sq_add_sin_sq φ
  have hdec : ξ = α • meridian V σ + β₀ • latitude V σ + embCoords δ := by
    have e : α • meridian V σ + β₀ • latitude V σ = p • embCoords V + ζ • lastAxis k := by
      rw [meridian, latitude, ← hφ, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
        smul_smul]
      have e₁ : α * cos φ + β₀ * -sin φ = p := by
        rw [hα, hβ₀]
        linear_combination p * hcs
      have e₂ : α * sin φ + β₀ * cos φ = ζ := by
        rw [hα, hβ₀]
        linear_combination ζ * hcs
      conv_rhs => rw [← e₁, ← e₂]
      rw [add_smul, add_smul]
      abel
    rw [e, hδ, map_sub, map_smul]
    conv_lhs => rw [← embCoords_add_lastAxis ξ, ← hζ]
    abel
  have Jδ : fderiv ℝ halfAmb w (embCoords δ) = (R' * cos φ' / X) • embCoords δ := by
    set δ' := X⁻¹ • δ with hδ'
    have hVδ' : inner ℝ V δ' = 0 := by rw [hδ', real_inner_smul_right, hVδ, mul_zero]
    set m : ℝ → EuclideanSpace ℝ (Fin k) := fun τ => ‖V + τ • δ'‖⁻¹ • (V + τ • δ') with hm
    have hline : HasDerivAt (fun τ : ℝ => V + τ • δ') δ' 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const δ').const_add V
      rwa [one_smul] at h
    have h00 : V + (0 : ℝ) • δ' = V := by rw [zero_smul, add_zero]
    have hnd : HasDerivAt (fun τ : ℝ => ‖V + τ • δ'‖) 0 0 := by
      have h := hline.norm_sq.sqrt (by rw [h00, hV1]; norm_num)
      have e : (fun τ : ℝ => √(‖V + τ • δ'‖ ^ 2)) = fun τ => ‖V + τ • δ'‖ :=
        funext fun τ => sqrt_sq (norm_nonneg _)
      rw [e] at h
      refine h.congr_deriv ?_
      rw [h00, hVδ', mul_zero, zero_div]
    have hmd : HasDerivAt m δ' 0 := by
      have h := (hnd.inv (by rw [h00, hV1]; exact one_ne_zero)).smul hline
      refine h.congr_deriv ?_
      simp only [Pi.inv_apply, hV1, inv_one, one_smul, neg_zero, zero_div, zero_smul,
        add_zero]
    have hm0 : m 0 = V := by
      change ‖V + (0 : ℝ) • δ'‖⁻¹ • (V + (0 : ℝ) • δ') = V
      rw [h00, hV1, inv_one, one_smul]
    have hγ : HasDerivAt (fun τ : ℝ => merPt (m τ) σ s) (embCoords δ) 0 := by
      refine (hasDerivAt_merPt hmd (hasDerivAt_const (0 : ℝ) σ)
        (hasDerivAt_const (0 : ℝ) s)).congr_deriv ?_
      rw [neg_zero, zero_div, zero_smul, zero_add, mul_zero, zero_div, mul_zero, zero_smul,
        zero_add, ← hR, ← hφ, ← hX, hδ', map_smul, smul_smul, mul_inv_cancel₀ hXp.ne', one_smul]
    have he : ∀ᶠ τ : ℝ in 𝓝 0, merPt (m τ) σ s = merPt (m τ) σ s ∧ ‖m τ‖ = 1 ∧
        |σ| < 2 ∧ s < 2 := by
      have h₁ : ∀ᶠ τ : ℝ in 𝓝 0, V + τ • δ' ≠ 0 :=
        hline.continuousAt.eventually_ne (by
          rw [h00]
          exact norm_ne_zero_iff.1 (hV1.symm ▸ one_ne_zero))
      filter_upwards [h₁] with τ h₂
      refine ⟨rfl, ?_, hσ2, hs2⟩
      rw [hm]
      dsimp only
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h₂)]
    have h0d : merPt (m 0) σ s = w := by rw [hm0, hwm]
    obtain ⟨h', e, hJ⟩ := fderiv_halfAmb_curve hdom hγ h0d (v := m) (a := fun _ => σ)
      (b := fun _ => s) he hmd (hasDerivAt_const _ _) (hasDerivAt_const _ _) (by simpa using hnc)
    simp only [mul_zero, add_zero, zero_div, Complex.ofReal_zero, zero_mul, ← hr, ← hh, ← hud,
      ← hvd] at e hJ
    have h'0 : h' = 0 := (mul_eq_zero.1 e).resolve_left (mul_ne_zero two_ne_zero hhne)
    rw [hJ, h'0, Complex.zero_re, Complex.zero_im, mul_zero, zero_smul, zero_add, neg_zero,
      mul_zero, zero_div, mul_zero, zero_smul, zero_add, ← hR', ← hφ', hδ', map_smul, smul_smul]
    rfl
  have hsβ : sin β = X := sin_arcsin (by linarith) hX1
  have hcβ : cos β = √(1 - X ^ 2) := cos_arcsin X
  have hX2 : X ^ 2 ≤ 1 := pow_le_one₀ hXp.le hX1
  have hψsum : ψ + φ' = φ + β := by
    rw [hψ, hφ']
    ring
  have Rr : rotE w (meridian V σ) =
      cos ψ • meridian V (-vv) + sin ψ • latitude V (-vv) := by
    have e₁ : cos φ * √(1 - X ^ 2) - sin φ * X = cos (ψ + φ') := by
      rw [hψsum, cos_add, hcβ, hsβ]
    have e₂ : X * cos φ + √(1 - X ^ 2) * sin φ = sin (ψ + φ') := by
      rw [hψsum, sin_add, hcβ, hsβ]
      ring
    rw [meridian, ← hφ, rotE_smul_add hV1 hinit hX2, e₁, e₂, meridian, latitude, ← hφ',
      cos_add ψ φ', sin_add ψ φ']
    module
  have Rp : rotE w (latitude V σ) =
      -sin ψ • meridian V (-vv) + cos ψ • latitude V (-vv) := by
    have e₁ : -sin φ * √(1 - X ^ 2) - cos φ * X = -sin (ψ + φ') := by
      rw [hψsum, sin_add, hcβ, hsβ]
      ring
    have e₂ : X * -sin φ + √(1 - X ^ 2) * cos φ = cos (ψ + φ') := by
      rw [hψsum, cos_add, hcβ, hsβ]
      ring
    rw [latitude, ← hφ, rotE_smul_add hV1 hinit hX2, e₁, e₂, meridian, latitude, ← hφ',
      cos_add ψ φ', sin_add ψ φ']
    module
  have Rδ : rotE w (embCoords δ) = embCoords δ :=
    rotE_embCoords (by rw [hinit, real_inner_smul_left, hVδ, mul_zero])
  set lam := R' * cos φ' / X with hlam
  have hlam0 : 0 < lam := div_pos (mul_pos hR'p hcφ') hXp
  have hμ : 0 < (1 - t) * lam + t := by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, sub_zero, one_mul, add_zero]
      exact hlam0
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) hlam0.le) h
  have hsum : (α * ((1 - t) * a + t * cos ψ) + β₀ * ((1 - t) * b - t * sin ψ)) • meridian V (-vv) +
      (α * ((1 - t) * c + t * sin ψ) + β₀ * ((1 - t) * dd + t * cos ψ)) • latitude V (-vv) +
        ((1 - t) * lam + t) • embCoords δ = 0 := by
    rw [← hξ]
    conv_rhs => rw [hdec]
    rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, map_add, map_add, map_add,
      map_add, map_smul, map_smul, map_smul, map_smul, Jr, Jp, Jδ, Rr, Rp, Rδ]
    module
  obtain ⟨h₁, h₂, h₃⟩ := eq_zero_of_plane hV1 hVδ hμ.ne' hsum
  have hD : ((1 - t) * a + t * cos ψ) * ((1 - t) * dd + t * cos ψ) -
      ((1 - t) * b - t * sin ψ) * ((1 - t) * c + t * sin ψ) =
      (1 - t) ^ 2 * (a * dd - b * c) + t * (1 - t) * ((a + dd) * cos ψ + (c - b) * sin ψ) +
        t ^ 2 := by
    linear_combination t ^ 2 * cos_sq_add_sin_sq ψ
  have hD0 : 0 < (1 - t) ^ 2 * (a * dd - b * c) +
      t * (1 - t) * ((a + dd) * cos ψ + (c - b) * sin ψ) + t ^ 2 := by
    have h4 : 0 ≤ t * (1 - t) * ((a + dd) * cos ψ + (c - b) * sin ψ) :=
      mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) htr
    rcases ht.2.eq_or_lt with h | h
    · rw [h, sub_self, zero_pow two_ne_zero, zero_mul, zero_add, mul_zero, zero_mul, zero_add,
        one_pow]
      exact one_pos
    · have h5 := mul_pos (pow_pos (sub_pos.2 h) 2) hdet
      nlinarith [sq_nonneg t]
  obtain ⟨hα0, hβ0⟩ := eq_zero_of_det h₁ h₂ (hD ▸ hD0.ne')
  rw [hdec, hα0, hβ0, h₃, zero_smul, zero_smul, map_zero, add_zero, add_zero]

end Novikov.WallSurgery.Tori
