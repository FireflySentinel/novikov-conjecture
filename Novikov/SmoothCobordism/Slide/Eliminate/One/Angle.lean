module

public import Novikov.SmoothCobordism.Slide.Eliminate.One.Path
public import Novikov.SmoothCobordism.LevelGroup.Complement

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology TopologicalSpace Module Real
open scoped Manifold ContDiff unitInterval

namespace Novikov.SmoothCobordism.Slide

theorem coe_circleLoop_zero (t : ℝ) :
    (circleLoop t : EuclideanSpace ℝ (Fin 2)) 0 = Real.cos (2 * π * t) := by
  change Complex.orthonormalBasisOneI.repr (Circle.exp (2 * π * t)) 0 = _
  rw [Complex.orthonormalBasisOneI_repr_apply]
  have h := Complex.exp_ofReal_mul_I_re (2 * π * t)
  push_cast at h
  simpa [Circle.coe_exp] using h

theorem coe_circleLoop_one (t : ℝ) :
    (circleLoop t : EuclideanSpace ℝ (Fin 2)) 1 = Real.sin (2 * π * t) := by
  change Complex.orthonormalBasisOneI.repr (Circle.exp (2 * π * t)) 1 = _
  rw [Complex.orthonormalBasisOneI_repr_apply]
  have h := Complex.exp_ofReal_mul_I_im (2 * π * t)
  push_cast at h
  simpa [Circle.coe_exp] using h

theorem circle_sq (x : HandleSphere 2) :
    (x : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq (x : EuclideanSpace ℝ (Fin 2))
  rw [norm_eq_of_mem_sphere, one_pow, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs] at h
  exact h.symm

theorem circle_ext {x y : HandleSphere 2} (h1 : (x : EuclideanSpace ℝ (Fin 2)) 1 =
    (y : EuclideanSpace ℝ (Fin 2)) 1) (hx : 0 ≤ (x : EuclideanSpace ℝ (Fin 2)) 0)
    (hy : 0 ≤ (y : EuclideanSpace ℝ (Fin 2)) 0) : x = y := by
  have h0 : (x : EuclideanSpace ℝ (Fin 2)) 0 = (y : EuclideanSpace ℝ (Fin 2)) 0 := by
    have ex := circle_sq x
    have ey := circle_sq y
    rw [h1] at ex
    exact (pow_left_inj₀ hx hy two_ne_zero).1 (by linarith)
  refine Subtype.ext ?_
  ext i
  fin_cases i
  exacts [h0, h1]

theorem le_or_ge_of_sin_le {t a : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha0 : 0 ≤ a) (ha : a ≤ 1 / 4)
    (hc : 0 ≤ Real.cos (2 * π * t)) (hs : |Real.sin (2 * π * t)| ≤ Real.sin (2 * π * a)) :
    t ≤ a ∨ 1 - a ≤ t := by
  have hπ := Real.pi_pos
  have key : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 4 → Real.sin (2 * π * u) ≤ Real.sin (2 * π * a) →
      u ≤ a := by
    intro u hu0 hu h
    by_contra hc'
    have ha' : 2 * π * a ∈ Icc (-(π / 2)) (π / 2) := ⟨by nlinarith, by nlinarith⟩
    have hu' : 2 * π * u ∈ Icc (-(π / 2)) (π / 2) := ⟨by nlinarith, by nlinarith⟩
    have hau : 2 * π * a < 2 * π * u := by nlinarith [not_le.1 hc']
    exact absurd h (not_le.2 (Real.strictMonoOn_sin ha' hu' hau))
  rcases le_or_gt t (1 / 4) with h | h
  · exact Or.inl (key t ht0 h (le_trans (le_abs_self _) hs))
  rcases lt_or_ge t (3 / 4) with h' | h'
  · exact absurd hc (not_le.2 (Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith)))
  refine Or.inr ?_
  have e : Real.sin (2 * π * (1 - t)) = -Real.sin (2 * π * t) := by
    rw [show 2 * π * (1 - t) = 2 * π - 2 * π * t by ring, Real.sin_two_pi_sub]
  have := key (1 - t) (by linarith) (by linarith) (e ▸ le_trans (neg_le_abs _) hs)
  linarith

def circleAngle (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Complex.arg (-(Complex.orthonormalBasisOneI.repr.symm x)) + π) / (2 * π)

theorem circleLoop_circleAngle (x : HandleSphere 2)
    (hx : -(Complex.orthonormalBasisOneI.repr.symm (x : EuclideanSpace ℝ (Fin 2))) ∈
      Complex.slitPlane) :
    0 < circleAngle x ∧ circleAngle x < 1 ∧ circleLoop (circleAngle x) = x := by
  set w := Complex.orthonormalBasisOneI.repr.symm (x : EuclideanSpace ℝ (Fin 2)) with hw
  have hwn : ‖w‖ = 1 := by rw [hw, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]
  have hπ := Real.pi_pos
  have h1 := Complex.neg_pi_lt_arg (-w)
  have h2 : Complex.arg (-w) < π :=
    lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi hx)
  have hτv : 2 * π * circleAngle x = Complex.arg (-w) + π := by
    change 2 * π * ((Complex.arg (-w) + π) / (2 * π)) = _
    rw [mul_div_cancel₀ _ (by positivity)]
  refine ⟨div_pos (by linarith) (by positivity), ?_, Subtype.ext ?_⟩
  · change (Complex.arg (-w) + π) / (2 * π) < 1
    rw [div_lt_one (by positivity)]
    linarith
  · change Complex.orthonormalBasisOneI.repr (Circle.exp (2 * π * circleAngle x)) = x
    have h3 : (Circle.exp (2 * π * circleAngle x) : ℂ) = w := by
      rw [Circle.coe_exp, hτv, Complex.ofReal_add, add_mul, Complex.exp_add,
        Complex.exp_pi_mul_I]
      have h4 := Complex.norm_mul_exp_arg_mul_I (-w)
      rw [norm_neg, hwn, Complex.ofReal_one, one_mul] at h4
      rw [h4]
      ring
    rw [h3, hw, LinearIsometryEquiv.apply_symm_apply]

theorem mem_slitPlane_of_circle {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = 1)
    (hn : ¬(0 < x 0 ∧ |x 1| < Real.sin (π / 12))) :
    -(Complex.orthonormalBasisOneI.repr.symm x) ∈ Complex.slitPlane := by
  set w := Complex.orthonormalBasisOneI.repr.symm x with hw
  have hπ := Real.pi_pos
  have hs : 0 < Real.sin (π / 12) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hwx : x = Complex.orthonormalBasisOneI.repr w := by
    rw [hw, LinearIsometryEquiv.apply_symm_apply]
  have h0 : x 0 = w.re := by rw [hwx, Complex.orthonormalBasisOneI_repr_apply]; rfl
  have h1 : x 1 = w.im := by rw [hwx, Complex.orthonormalBasisOneI_repr_apply]; rfl
  rw [Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im]
  by_contra h
  rw [not_or, not_lt, not_not, neg_nonpos, neg_eq_zero] at h
  have hwn : ‖w‖ = 1 := by rw [hw, LinearIsometryEquiv.norm_map, hx]
  have h3 : w.re = 1 := by
    have h4 := Complex.sq_norm w
    rw [hwn, Complex.normSq_apply, h.2, mul_zero, add_zero, one_pow] at h4
    exact (pow_left_inj₀ h.1 zero_le_one two_ne_zero).1 (by rw [one_pow, sq]; exact h4.symm)
  refine hn ⟨by rw [h0, h3]; exact one_pos, ?_⟩
  rw [h1, h.2, abs_zero]
  exact hs

theorem circleAngle_bounds (x : HandleSphere 2)
    (hn : ¬(0 < (x : EuclideanSpace ℝ (Fin 2)) 0 ∧
      |(x : EuclideanSpace ℝ (Fin 2)) 1| < Real.sin (π / 12))) :
    circleLoop (circleAngle x) = x ∧ 1 / 24 ≤ circleAngle x ∧ circleAngle x ≤ 23 / 24 := by
  obtain ⟨h1, h2, h3⟩ := circleLoop_circleAngle x
    (mem_slitPlane_of_circle (norm_eq_of_mem_sphere x) hn)
  have hπ := Real.pi_pos
  have hc0 : (x : EuclideanSpace ℝ (Fin 2)) 0 = Real.cos (2 * π * circleAngle x) := by
    rw [← coe_circleLoop_zero, h3]
  have hc1 : (x : EuclideanSpace ℝ (Fin 2)) 1 = Real.sin (2 * π * circleAngle x) := by
    rw [← coe_circleLoop_one, h3]
  have key : ∀ t : ℝ, 0 < t → t < 1 / 24 → 0 < Real.cos (2 * π * t) ∧
      0 < Real.sin (2 * π * t) ∧ Real.sin (2 * π * t) < Real.sin (π / 12) := by
    intro t t0 t1
    refine ⟨Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩,
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith), ?_⟩
    have ha : 2 * π * t ∈ Icc (-(π / 2)) (π / 2) := ⟨by nlinarith, by nlinarith⟩
    have hb : π / 12 ∈ Icc (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
    exact Real.strictMonoOn_sin ha hb (by nlinarith)
  refine ⟨h3, ?_, ?_⟩
  · by_contra h
    obtain ⟨k1, k2, k3⟩ := key _ h1 (not_le.1 h)
    exact hn ⟨hc0 ▸ k1, by rw [hc1, abs_of_pos k2]; exact k3⟩
  · by_contra h
    obtain ⟨k1, k2, k3⟩ := key (1 - circleAngle x) (by linarith) (by linarith [not_le.1 h])
    rw [show 2 * π * (1 - circleAngle x) = 2 * π - 2 * π * circleAngle x by ring] at k1 k2 k3
    rw [Real.cos_two_pi_sub] at k1
    rw [Real.sin_two_pi_sub] at k2 k3
    refine hn ⟨hc0 ▸ k1, ?_⟩
    rw [hc1, abs_of_neg (neg_pos.1 k2)]
    exact k3

theorem circleAngle_circleLoop {t : ℝ} (t0 : 1 / 24 ≤ t) (t1 : t ≤ 23 / 24) :
    circleAngle (circleLoop t) = t := by
  have hπ := Real.pi_pos
  have hslit : -(Complex.orthonormalBasisOneI.repr.symm
      (circleLoop t : EuclideanSpace ℝ (Fin 2))) ∈ Complex.slitPlane := by
    have e : Complex.orthonormalBasisOneI.repr.symm (circleLoop t : EuclideanSpace ℝ (Fin 2)) =
        (Circle.exp (2 * π * t) : ℂ) :=
      Complex.orthonormalBasisOneI.repr.symm_apply_apply _
    rw [e, Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    by_contra h
    rw [not_or, not_lt, not_not, neg_nonpos, neg_eq_zero] at h
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h.2
    have h3 : (n : ℝ) = 2 * t := by
      have : (n : ℝ) * π = (2 * t) * π := by rw [hn]; ring
      exact mul_right_cancel₀ hπ.ne' this
    have h4 : (0 : ℝ) < n := by linarith
    have h5 : (n : ℝ) < 2 := by linarith
    have h6 : n = 1 := by
      have : 0 < n := by exact_mod_cast h4
      have : n < 2 := by exact_mod_cast h5
      omega
    rw [h6, Int.cast_one] at hn
    rw [show 2 * π * t = π by linarith, Real.cos_pi] at h
    linarith [h.1]
  obtain ⟨h1, h2, h3⟩ := circleLoop_circleAngle _ hslit
  obtain ⟨n, hn⟩ := circleLoop_eq_iff.1 h3
  have h4 : (n : ℝ) < 1 := by linarith
  have h5 : -1 < (n : ℝ) := by linarith
  have h6 : n = 0 := by
    have : n < 1 := by exact_mod_cast h4
    have : -1 < n := by exact_mod_cast h5
    omega
  rw [hn, h6, Int.cast_zero, add_zero]

theorem continuousOn_circleAngle :
    ContinuousOn circleAngle {x : EuclideanSpace ℝ (Fin 2) |
      ‖x‖ = 1 ∧ ¬(0 < x 0 ∧ |x 1| < Real.sin (π / 12))} := by
  refine ContinuousOn.div_const (ContinuousOn.add ?_ continuousOn_const) _
  refine Complex.continuousOn_arg.comp
    (Complex.orthonormalBasisOneI.repr.symm.continuous.neg).continuousOn fun x hx => ?_
  exact mem_slitPlane_of_circle hx.1 hx.2

theorem homotopic_refl_of_circle {X : Type*} [TopologicalSpace X] {x₀ xp xm : X}
    (A₁ : Path x₀ xp) (q : Path xp xm) (A₂ : Path xm x₀) (hq : q.Homotopic (A₂.trans A₁).symm)
    {γ : HandleSphere 2 → X} (hγ : Continuous γ) (h0 : γ (circleLoop 0) = x₀)
    (hlow : ∀ t : I, (t : ℝ) ≤ 1 / 8 → γ (circleLoop t) = A₁.extend (8 * t))
    (hhigh : ∀ t : I, 7 / 8 ≤ (t : ℝ) → γ (circleLoop t) = A₂.extend (8 * t - 7))
    {H : I × I → X} (hH : Continuous H)
    (hH0 : ∀ s t : I, 1 / 8 ≤ (t : ℝ) → (t : ℝ) ≤ 7 / 8 → s = 0 →
      H (s, t) = q.extend (((t : ℝ) - 1 / 8) * (4 / 3)))
    (hH1 : ∀ t : I, 1 / 8 ≤ (t : ℝ) → (t : ℝ) ≤ 7 / 8 → H (1, t) = γ (circleLoop t))
    (hHp : ∀ s t : I, (t : ℝ) = 1 / 8 → H (s, t) = xp)
    (hHm : ∀ s t : I, (t : ℝ) = 7 / 8 → H (s, t) = xm) :
    (pathOfCircle hγ).Homotopic (Path.refl _) := by
  set loop : Path x₀ x₀ := A₁.trans (q.trans A₂) with hloop
  have hnull : loop.Homotopic (Path.refl x₀) := by
    refine Path.Homotopic.Quotient.eq.1 ?_
    have h1 : Path.Homotopic.Quotient.mk q =
        Path.Homotopic.Quotient.mk (A₂.trans A₁).symm := Path.Homotopic.Quotient.eq.2 hq
    simp only [hloop, Path.Homotopic.Quotient.mk_trans, h1, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.mk_refl]
    rw [LevelGroup.quotient_symm_trans]
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
    rw [Path.Homotopic.Quotient.trans_symm]
  set ρ : ℝ → ℝ := fun t =>
    if t ≤ 1 / 8 then 4 * t else if t ≤ 7 / 8 then 1 / 2 + (t - 1 / 8) / 3
    else 3 / 4 + 2 * (t - 7 / 8) with hρ
  have hρc : Continuous ρ := by
    refine Continuous.if_le (continuous_const.mul continuous_id)
      (Continuous.if_le (continuous_const.add ((continuous_id.sub continuous_const).div_const _))
        (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
        continuous_id continuous_const fun t ht => ?_) continuous_id continuous_const
      fun t ht => ?_
    · rw [show t = 7 / 8 from ht]
      norm_num
    · rw [show t = 1 / 8 from ht, ite_eq_left (show (1 / 8 : ℝ) ≤ 7 / 8 by norm_num)]
      norm_num
  have hρ1 : ∀ t : ℝ, t ≤ 1 / 8 → loop.extend (ρ t) = A₁.extend (8 * t) := by
    intro t ht
    have e : ρ t = 4 * t := by simp only [hρ, ite_eq_left ht]
    rw [e, hloop, Path.extend_trans_of_le_half _ _ (by linarith)]
    congr 1
    ring
  have hρm : ∀ t : ℝ, 1 / 8 ≤ t → t ≤ 7 / 8 →
      loop.extend (ρ t) = q.extend ((t - 1 / 8) * (4 / 3)) := by
    intro t t0 t1
    have e : ρ t = 1 / 2 + (t - 1 / 8) / 3 := by
      rcases t0.eq_or_lt with h | h
      · subst h
        simp only [hρ, ite_eq_left (le_refl (1 / 8 : ℝ))]
        norm_num
      · simp only [hρ, ite_eq_right (not_le.2 h), ite_eq_left t1]
    rw [e, hloop, Path.extend_trans_of_half_le _ _ (by linarith),
      Path.extend_trans_of_le_half _ _ (by linarith)]
    congr 1
    ring
  have hρ2 : ∀ t : ℝ, 7 / 8 ≤ t → loop.extend (ρ t) = A₂.extend (8 * t - 7) := by
    intro t t0
    have h18 : ¬t ≤ 1 / 8 := not_le.2 (lt_of_lt_of_le (by norm_num) t0)
    have e : ρ t = 3 / 4 + 2 * (t - 7 / 8) := by
      rcases t0.eq_or_lt with h | h
      · subst h
        simp only [hρ, ite_eq_right h18, ite_eq_left (le_refl (7 / 8 : ℝ))]
        norm_num
      · simp only [hρ, ite_eq_right h18, ite_eq_right (not_le.2 h)]
    rw [e, hloop, Path.extend_trans_of_half_le _ _ (by linarith),
      Path.extend_trans_of_half_le _ _ (by linarith)]
    congr 1
    ring
  set φr : I → I := fun t => projIcc 0 1 zero_le_one (ρ t) with hφr
  have hφrc : Continuous φr := continuous_projIcc.comp (hρc.comp continuous_subtype_val)
  have hφr0 : φr 0 = 0 := projIcc_of_le_left _ (by
    rw [Set.Icc.coe_zero]
    simp only [hρ, ite_eq_left (show (0 : ℝ) ≤ 1 / 8 by norm_num), mul_zero, le_refl])
  have hφr1 : φr 1 = 1 := projIcc_of_right_le _ (by
    rw [Set.Icc.coe_one]
    simp only [hρ, ite_eq_right (show ¬(1 : ℝ) ≤ 1 / 8 by norm_num),
      ite_eq_right (show ¬(1 : ℝ) ≤ 7 / 8 by norm_num)]
    norm_num)
  set lr : Path x₀ x₀ := loop.reparam φr hφrc hφr0 hφr1 with hlr
  have hlr1 : lr.Homotopic loop :=
    (show loop.Homotopic lr from ⟨Path.Homotopy.reparam loop φr hφrc hφr0 hφr1⟩).symm
  have hlrv : ∀ t : I, lr t = loop.extend (ρ t) := fun t => rfl
  set G : I × I → X := fun z =>
    if (z.2 : ℝ) ≤ 1 / 8 then lr z.2 else if (z.2 : ℝ) ≤ 7 / 8 then H z else lr z.2 with hG
  have hGc : Continuous G := by
    have h2c : Continuous fun z : I × I => (z.2 : ℝ) := continuous_subtype_val.comp continuous_snd
    have hlc : Continuous fun z : I × I => lr z.2 := lr.continuous.comp continuous_snd
    refine Continuous.if_le hlc (Continuous.if_le hH hlc h2c continuous_const
      fun z hz => ?_) h2c continuous_const fun z hz => ?_
    · change H (z.1, z.2) = lr z.2
      rw [hHm z.1 z.2 hz, hlrv, hρ2 _ hz.ge, hz, show (8 : ℝ) * (7 / 8) - 7 = 0 by norm_num,
        Path.extend_zero]
    · rw [ite_eq_left (show (z.2 : ℝ) ≤ 7 / 8 by rw [hz]; norm_num)]
      change lr z.2 = H (z.1, z.2)
      rw [hHp z.1 z.2 hz, hlrv, hρ1 _ hz.le, hz, show (8 : ℝ) * (1 / 8) = 1 by norm_num,
        Path.extend_one]
  have hfin : ∀ t : I, G (1, t) = γ (circleLoop t) := by
    intro t
    by_cases h1 : (t : ℝ) ≤ 1 / 8
    · refine (ite_eq_left h1).trans ?_
      rw [hlrv, hρ1 _ h1, hlow t h1]
    by_cases h2 : (t : ℝ) ≤ 7 / 8
    · exact (ite_eq_right h1).trans ((ite_eq_left h2).trans (hH1 t (not_le.1 h1).le h2))
    refine (ite_eq_right h1).trans ((ite_eq_right h2).trans ?_)
    rw [hlrv, hρ2 _ (not_le.1 h2).le, hhigh t (not_le.1 h2).le]
  have hini : ∀ t : I, G (0, t) = lr t := by
    intro t
    by_cases h1 : (t : ℝ) ≤ 1 / 8
    · exact ite_eq_left h1
    by_cases h2 : (t : ℝ) ≤ 7 / 8
    swap
    · exact (ite_eq_right h1).trans (ite_eq_right h2)
    refine (ite_eq_right h1).trans ((ite_eq_left h2).trans ?_)
    rw [hH0 0 t (not_le.1 h1).le h2 rfl, hlrv, hρm _ (not_le.1 h1).le h2]
  have hcast : (pathOfCircle hγ).Homotopic (lr.cast h0 h0) := by
    refine Path.Homotopic.symm ⟨{
      toFun := G
      continuous_toFun := hGc
      map_zero_left := fun t => hini t
      map_one_left := fun t => hfin t
      prop' := fun s t ht => ?_ }⟩
    change G (s, t) = lr t
    rcases ht with rfl | rfl
    · exact ite_eq_left (by rw [Set.Icc.coe_zero]; norm_num)
    · exact (ite_eq_right (show ¬((1 : I) : ℝ) ≤ 1 / 8 by rw [Set.Icc.coe_one]; norm_num)).trans
        (ite_eq_right (show ¬((1 : I) : ℝ) ≤ 7 / 8 by rw [Set.Icc.coe_one]; norm_num))
  have h1 : (lr.cast h0 h0).Homotopic ((Path.refl x₀).cast h0 h0) := by
    obtain ⟨F⟩ := hlr1.trans hnull
    exact ⟨F.pathCast _ _⟩
  refine hcast.trans (h1.trans ?_)
  have e1 : (Path.refl x₀).cast h0 h0 = Path.refl (γ (circleLoop 0)) := by
    ext t
    exact h0.symm
  rw [e1]

end Novikov.SmoothCobordism.Slide
