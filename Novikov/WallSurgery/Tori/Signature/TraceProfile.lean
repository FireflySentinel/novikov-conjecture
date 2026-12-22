module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

noncomputable section

open Set Function Topology Filter
open scoped ContDiff

namespace Novikov.WallSurgery.Tori.SurgeryTrace

def switch (a : ℝ) : ℝ := Real.smoothTransition ((a ^ 2 - 1 / 16) * (16 / 3))

def damping (a : ℝ) : ℝ := 1 - switch a

def slope (a : ℝ) : ℝ := 2 * a * damping a + switch a

def radius (a s : ℝ) : ℝ := 1 + a ^ 2 - damping a * s ^ 2

def depth (a s : ℝ) : ℝ := s * slope a

theorem contDiff_switch : ContDiff ℝ ∞ switch :=
  Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).mul contDiff_const)

theorem contDiff_damping : ContDiff ℝ ∞ damping := contDiff_const.sub contDiff_switch

theorem contDiff_slope : ContDiff ℝ ∞ slope :=
  ((contDiff_const.mul contDiff_id).mul contDiff_damping).add contDiff_switch

theorem switch_nonneg (a : ℝ) : 0 ≤ switch a := Real.smoothTransition.nonneg _

theorem switch_le_one (a : ℝ) : switch a ≤ 1 := Real.smoothTransition.le_one _

theorem switch_eq_zero {a : ℝ} (h : a ^ 2 ≤ 1 / 16) : switch a = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem switch_eq_one {a : ℝ} (h : 1 / 2 ≤ a) : switch a = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith)

theorem switch_mono {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : switch a ≤ switch b :=
  Real.smoothTransition.monotone (by nlinarith [mul_le_mul h h ha (ha.trans h)])

theorem damping_eq_one {a : ℝ} (h : a ^ 2 ≤ 1 / 16) : damping a = 1 := by
  rw [damping, switch_eq_zero h, sub_zero]

theorem slope_eq_two_mul {a : ℝ} (h : a ^ 2 ≤ 1 / 16) : slope a = 2 * a := by
  rw [slope, damping_eq_one h, switch_eq_zero h, mul_one, add_zero]

theorem damping_eq_zero {a : ℝ} (h : 1 / 2 ≤ a) : damping a = 0 := by
  rw [damping, switch_eq_one h, sub_self]

theorem slope_eq_one {a : ℝ} (h : 1 / 2 ≤ a) : slope a = 1 := by
  rw [slope, damping_eq_zero h, switch_eq_one h, mul_zero, zero_add]

theorem damping_nonneg (a : ℝ) : 0 ≤ damping a := sub_nonneg.2 (switch_le_one a)

theorem damping_le_one (a : ℝ) : damping a ≤ 1 := sub_le_self _ (switch_nonneg a)

theorem antitoneOn_damping : AntitoneOn damping (Ici 0) := fun _ ha _ _ h =>
  sub_le_sub_left (switch_mono ha h) 1

theorem slope_pos {a : ℝ} (ha : 0 < a) : 0 < slope a := by
  rcases le_or_gt (1 / 2) a with h | h
  · rw [slope_eq_one h]
    exact one_pos
  · rcases (switch_nonneg a).eq_or_lt with h0 | h0
    · rw [slope, damping, ← h0]
      linarith
    · have := mul_nonneg (mul_nonneg zero_le_two ha.le) (damping_nonneg a)
      rw [slope]
      linarith

theorem slope_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ slope a :=
  add_nonneg (mul_nonneg (mul_nonneg zero_le_two ha) (damping_nonneg a)) (switch_nonneg a)

theorem slope_le_one (a : ℝ) : slope a ≤ 1 := by
  rcases le_or_gt (1 / 2) a with h | h
  · exact (slope_eq_one h).le
  · have := mul_nonneg (sub_nonneg.2 (show 2 * a ≤ 1 by linarith)) (damping_nonneg a)
    rw [slope]
    unfold damping at this ⊢
    linarith

theorem monotoneOn_slope : MonotoneOn slope (Ici 0) := by
  intro a ha b hb h
  rcases le_or_gt b (1 / 2) with hb' | hb'
  · have h₁ := mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (switch_le_one b))
    have h₂ := mul_nonneg (sub_nonneg.2 (switch_mono ha h))
      (show (0 : ℝ) ≤ 1 - 2 * a by linarith)
    simp only [slope, damping]
    nlinarith
  · rw [slope_eq_one hb'.le]
    exact slope_le_one a

theorem three_quarters_le_radius (a : ℝ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) :
    3 / 4 ≤ radius a s := by
  have h₁ := mul_le_mul_of_nonneg_right (damping_le_one a) (sq_nonneg s)
  have h₂ : s ^ 2 ≤ 1 / 4 := by nlinarith
  have h₃ := sq_nonneg a
  unfold radius
  linarith

theorem radius_pos (a : ℝ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) : 0 < radius a s :=
  lt_of_lt_of_le (by norm_num) (three_quarters_le_radius a hs hs')

theorem radius_lt_two {a s : ℝ} (ha : 0 ≤ a) (ha' : a < 1) : radius a s < 2 := by
  have := mul_nonneg (damping_nonneg a) (sq_nonneg s)
  unfold radius
  nlinarith

theorem depth_nonneg {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) : 0 ≤ depth a s :=
  mul_nonneg hs (slope_nonneg ha)

theorem depth_le (a : ℝ) {s : ℝ} (hs : 0 ≤ s) : depth a s ≤ s :=
  (mul_le_mul_of_nonneg_left (slope_le_one a) hs).trans_eq (mul_one s)

theorem strictMonoOn_level (τ : ℝ) :
    StrictMonoOn (fun a => a ^ 2 - damping a * (τ / slope a) ^ 2) (Ioi 0) := by
  intro a ha b hb h
  have h₁ : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ h (le_of_lt ha) two_ne_zero
  have h₂ : (τ / slope b) ^ 2 ≤ (τ / slope a) ^ 2 := by
    rw [div_pow, div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg τ) (pow_pos (slope_pos ha) 2)
      (pow_le_pow_left₀ (slope_pos ha).le
        (monotoneOn_slope (le_of_lt ha : (0 : ℝ) ≤ a) (le_of_lt hb : (0 : ℝ) ≤ b) h.le) 2)
  have h₃ := mul_le_mul (antitoneOn_damping (le_of_lt ha : (0 : ℝ) ≤ a)
    (le_of_lt hb : (0 : ℝ) ≤ b) h.le) h₂ (sq_nonneg _) (damping_nonneg a)
  change a ^ 2 - damping a * (τ / slope a) ^ 2 < b ^ 2 - damping b * (τ / slope b) ^ 2
  linarith

theorem eq_of_radius_depth {a b s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hr : radius a s = radius b t) (hd : depth a s = depth b t) : a = b ∧ s = t := by
  have zero (u : ℝ) : radius 0 u = 1 - u ^ 2 := by
    rw [radius, damping_eq_one (by norm_num)]
    ring
  have flat (u : ℝ) : radius u 0 = 1 + u ^ 2 := by
    rw [radius]
    ring
  have split {c u : ℝ} (hc : 0 ≤ c) (h : depth c u = 0) : c = 0 ∨ u = 0 := by
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inr h
    · rcases hc.eq_or_lt with hc | hc
      · exact Or.inl hc.symm
      · exact absurd h (slope_pos hc).ne'
  have square {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) : x = y :=
    (pow_left_inj₀ hx hy two_ne_zero).1 h
  rcases (depth_nonneg ha hs).eq_or_lt with h0 | h0
  · rcases split ha h0.symm with rfl | rfl <;>
      rcases split hb (hd.symm.trans h0.symm) with rfl | rfl
    · rw [zero, zero] at hr
      exact ⟨rfl, square hs ht (by linarith)⟩
    · rw [zero, flat] at hr
      have h₁ := sq_nonneg s
      have h₂ := sq_nonneg b
      exact ⟨square le_rfl hb (by linarith), square hs le_rfl (by linarith)⟩
    · rw [flat, zero] at hr
      have h₁ := sq_nonneg t
      have h₂ := sq_nonneg a
      exact ⟨square ha le_rfl (by linarith), square le_rfl ht (by linarith)⟩
    · rw [flat, flat] at hr
      exact ⟨square ha hb (by linarith), rfl⟩
  · have positive {c u : ℝ} (hc : 0 ≤ c) (h : 0 < depth c u) : 0 < c := by
      refine hc.lt_of_ne fun e => ?_
      rw [← e, depth, slope_eq_two_mul (by norm_num), mul_zero, mul_zero] at h
      exact lt_irrefl _ h
    have pa := positive ha h0
    have pb := positive hb (hd ▸ h0)
    have es : s = depth a s / slope a := (mul_div_cancel_right₀ s (slope_pos pa).ne').symm
    have et : t = depth a s / slope b := hd ▸ (mul_div_cancel_right₀ t (slope_pos pb).ne').symm
    have e : a = b := by
      refine (strictMonoOn_level (depth a s)).injOn pa pb ?_
      rw [← es, ← et]
      unfold radius at hr
      linarith
    subst e
    exact ⟨rfl, es.trans et.symm⟩

theorem eq_zero_of_derivative_system {a s x y : ℝ} (ha : 0 ≤ a) (hs : 0 < s)
    (h₁ : (2 * a - deriv damping a * s ^ 2) * x - 2 * damping a * s * y = 0)
    (h₂ : s * deriv slope a * x + slope a * y = 0) : x = 0 ∧ y = 0 := by
  have unique : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) a := uniqueDiffOn_Ici 0 a ha
  have hm : 0 ≤ deriv slope a := by
    rw [← (contDiff_slope.differentiable (by simp) a).derivWithin unique]
    exact monotoneOn_slope.derivWithin_nonneg
  have hl : deriv damping a ≤ 0 := by
    rw [← (contDiff_damping.differentiable (by simp) a).derivWithin unique]
    exact antitoneOn_damping.derivWithin_nonpos
  have det : 0 < (2 * a - deriv damping a * s ^ 2) * slope a +
      2 * damping a * s * (s * deriv slope a) := by
    rcases ha.eq_or_lt with h | h
    · subst h
      have e₁ : deriv slope 0 = 2 := by
        have e : slope =ᶠ[𝓝 0] fun u => 2 * u := by
          have : ∀ᶠ u : ℝ in 𝓝 0, u ^ 2 < 1 / 16 :=
            (continuous_pow 2).continuousAt.eventually_lt_const (by norm_num)
          filter_upwards [this] with u hu
          exact slope_eq_two_mul hu.le
        rw [e.deriv_eq, deriv_const_mul_field, deriv_id'', mul_one]
      rw [damping_eq_one (by norm_num), slope_eq_two_mul (by norm_num), e₁]
      have := pow_pos hs 2
      nlinarith
    · have p₁ : 0 < 2 * a * slope a := mul_pos (by linarith) (slope_pos h)
      have p₂ : 0 ≤ -deriv damping a * s ^ 2 * slope a :=
        mul_nonneg (mul_nonneg (neg_nonneg.2 hl) (sq_nonneg s)) (slope_nonneg ha)
      have p₃ : 0 ≤ 2 * damping a * s * (s * deriv slope a) :=
        mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (damping_nonneg a)) hs.le)
          (mul_nonneg hs.le hm)
      nlinarith
  constructor
  · refine (mul_eq_zero.1 (show ((2 * a - deriv damping a * s ^ 2) * slope a +
      2 * damping a * s * (s * deriv slope a)) * x = 0 by
        linear_combination slope a * h₁ + 2 * damping a * s * h₂)).resolve_left det.ne'
  · refine (mul_eq_zero.1 (show ((2 * a - deriv damping a * s ^ 2) * slope a +
      2 * damping a * s * (s * deriv slope a)) * y = 0 by
        linear_combination (2 * a - deriv damping a * s ^ 2) * h₂ -
          s * deriv slope a * h₁)).resolve_left det.ne'

theorem exists_open_profile : ∃ U : Set (ℝ × ℝ), IsOpen U ∧ ∀ R τ, 0 ≤ τ →
    ((R, τ) ∈ U ↔ ∃ a s, 0 ≤ a ∧ 0 ≤ s ∧ s < 1 / 2 ∧ radius a s = R ∧ depth a s = τ) := by
  set V : Set (ℝ × ℝ) := {p | p.1 < 1 + 1 / 64 ∧ p.2 < 1 / 16 ∧
    Real.sqrt ((p.1 - 1) ^ 2 + p.2 ^ 2) - (p.1 - 1) < 1 / 2} with hV
  set W : ℝ → Set (ℝ × ℝ) := fun a => {p | p.2 < slope a / 2 ∧
    a ^ 2 - damping a * (p.2 / slope a) ^ 2 + 1 < p.1} with hW
  refine ⟨V ∪ ⋃ a ∈ Ioi (0 : ℝ), W a, ?_, fun R τ hτ => ⟨?_, ?_⟩⟩
  · refine IsOpen.union ?_ (isOpen_biUnion fun a _ => ?_)
    · have c : Continuous fun p : ℝ × ℝ => Real.sqrt ((p.1 - 1) ^ 2 + p.2 ^ 2) - (p.1 - 1) :=
        (Real.continuous_sqrt.comp (((continuous_fst.sub continuous_const).pow 2).add
          (continuous_snd.pow 2))).sub (continuous_fst.sub continuous_const)
      have h₁ : IsOpen {p : ℝ × ℝ | p.1 < 1 + 1 / 64} := isOpen_lt continuous_fst continuous_const
      have h₂ : IsOpen {p : ℝ × ℝ | p.2 < 1 / 16} := isOpen_lt continuous_snd continuous_const
      have h₃ : IsOpen {p : ℝ × ℝ | Real.sqrt ((p.1 - 1) ^ 2 + p.2 ^ 2) - (p.1 - 1) < 1 / 2} :=
        isOpen_lt c continuous_const
      exact h₁.inter (h₂.inter h₃)
    · exact (isOpen_lt continuous_snd continuous_const).inter (isOpen_lt
        ((continuous_const.sub (continuous_const.mul ((continuous_snd.div_const _).pow 2))).add
          continuous_const) continuous_fst)
  · rintro (⟨h₁, h₂, h₃⟩ | h)
    · change R < 1 + 1 / 64 at h₁
      change τ < 1 / 16 at h₂
      change Real.sqrt ((R - 1) ^ 2 + τ ^ 2) - (R - 1) < 1 / 2 at h₃
      set r := R - 1 with hr
      set ρ := Real.sqrt (r ^ 2 + τ ^ 2) with hρ
      have abs : |r| ≤ ρ := Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg τ))
      have ρsq : ρ ^ 2 = r ^ 2 + τ ^ 2 := Real.sq_sqrt (by positivity)
      have ρle : ρ ≤ |r| + τ := by
        rw [hρ, Real.sqrt_le_left (by positivity)]
        have := mul_nonneg (abs_nonneg r) hτ
        nlinarith [sq_abs r]
      have p₁ : 0 ≤ (ρ + r) / 2 := by linarith [neg_abs_le r]
      have p₂ : 0 ≤ (ρ - r) / 2 := by linarith [le_abs_self r]
      set a := Real.sqrt ((ρ + r) / 2) with ha
      set s := Real.sqrt ((ρ - r) / 2) with hs
      have asq : a ^ 2 = (ρ + r) / 2 := Real.sq_sqrt p₁
      have ssq : s ^ 2 = (ρ - r) / 2 := Real.sq_sqrt p₂
      have small : a ^ 2 ≤ 1 / 16 := by
        rw [asq]
        rcases abs_cases r with ⟨e, _⟩ | ⟨e, _⟩ <;> linarith
      refine ⟨a, s, Real.sqrt_nonneg _, Real.sqrt_nonneg _, ?_, ?_, ?_⟩
      · exact (Real.sqrt_lt' (by norm_num)).2 (by linarith)
      · rw [radius, damping_eq_one small, asq, ssq, hr]
        ring
      · rw [depth, slope_eq_two_mul small]
        refine (pow_left_inj₀ (by positivity) hτ two_ne_zero).1 ?_
        rw [mul_pow, mul_pow, ssq, asq]
        linear_combination ρsq
    · obtain ⟨a', ha', h₁, h₂⟩ := mem_iUnion₂.1 h
      change τ < slope a' / 2 at h₁
      change a' ^ 2 - damping a' * (τ / slope a') ^ 2 + 1 < R at h₂
      have pa : (0 : ℝ) < a' := ha'
      set b := max (max a' (1 / 2)) (|R - 1| + 1) with hb
      have b₁ : a' ≤ b := (le_max_left _ _).trans (le_max_left _ _)
      have b₂ : 1 / 2 ≤ b := (le_max_right _ _).trans (le_max_left _ _)
      have b₃ : |R - 1| + 1 ≤ b := le_max_right _ _
      set g := fun a => a ^ 2 - damping a * (τ / slope a) ^ 2 with hg
      have cont : ContinuousOn g (Icc a' b) := by
        refine (continuous_pow 2).continuousOn.sub
          (contDiff_damping.continuous.continuousOn.mul ((continuousOn_const.div
            contDiff_slope.continuous.continuousOn fun x hx => ?_).pow 2))
        exact (slope_pos (pa.trans_le hx.1)).ne'
      have top : R - 1 ≤ g b := by
        have h1 : 1 ≤ b := le_trans (by linarith [abs_nonneg (R - 1)]) b₃
        have e : g b = b ^ 2 := by
          simp only [hg, damping_eq_zero b₂, zero_mul, sub_zero]
        have h2 : b ≤ b ^ 2 := le_self_pow₀ h1 two_ne_zero
        rw [e]
        linarith [le_abs_self (R - 1)]
      have low : g a' ≤ R - 1 := by
        change a' ^ 2 - damping a' * (τ / slope a') ^ 2 ≤ R - 1
        linarith
      obtain ⟨a, ha, e⟩ := intermediate_value_Icc b₁ cont ⟨low, top⟩
      have pa' : 0 < a := pa.trans_le ha.1
      have mono : slope a' ≤ slope a := monotoneOn_slope pa.le pa'.le ha.1
      refine ⟨a, τ / slope a, pa'.le, div_nonneg hτ (slope_nonneg pa'.le), ?_, ?_, ?_⟩
      · rw [div_lt_iff₀ (slope_pos pa')]
        linarith
      · change a ^ 2 - damping a * (τ / slope a) ^ 2 = R - 1 at e
        unfold radius
        linarith
      · exact div_mul_cancel₀ τ (slope_pos pa').ne'
  · rintro ⟨a, s, ha, hs, hs', rfl, rfl⟩
    rcases lt_or_ge a (1 / 16) with h | h
    · have small : a ^ 2 ≤ 1 / 16 := by nlinarith
      have e₁ : radius a s = 1 + a ^ 2 - s ^ 2 := by rw [radius, damping_eq_one small, one_mul]
      have e₂ : depth a s = 2 * a * s := by
        rw [depth, slope_eq_two_mul small]
        ring
      refine Or.inl ⟨?_, ?_, ?_⟩
      · change radius a s < 1 + 1 / 64
        rw [e₁]
        nlinarith
      · change depth a s < 1 / 16
        rw [e₂]
        nlinarith
      · change Real.sqrt ((radius a s - 1) ^ 2 + depth a s ^ 2) - (radius a s - 1) < 1 / 2
        rw [e₁, e₂,
          show (1 + a ^ 2 - s ^ 2 - 1) ^ 2 + (2 * a * s) ^ 2 = (a ^ 2 + s ^ 2) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
        nlinarith
    · have pa : 0 < a := lt_of_lt_of_le (by norm_num) h
      refine Or.inr (mem_iUnion₂.2 ?_)
      have near : ∀ᶠ b in 𝓝 a, depth a s < slope b / 2 := by
        refine (contDiff_slope.continuous.div_const 2).continuousAt.eventually_const_lt ?_
        have := mul_lt_mul_of_pos_right hs' (slope_pos pa)
        change s * slope a < slope a / 2
        linarith
      have both : ∀ᶠ b in 𝓝[<] a, b ∈ Ioo 0 a ∧ depth a s < slope b / 2 :=
        Filter.Eventually.and (Ioo_mem_nhdsLT pa) (nhdsWithin_le_nhds near)
      obtain ⟨b, hb, hd⟩ := both.exists
      refine ⟨b, hb.1, hd, ?_⟩
      have mono : b ^ 2 - damping b * (depth a s / slope b) ^ 2 <
          a ^ 2 - damping a * (depth a s / slope a) ^ 2 :=
        strictMonoOn_level (depth a s) hb.1 pa hb.2
      have e : depth a s / slope a = s := mul_div_cancel_right₀ s (slope_pos pa).ne'
      change b ^ 2 - damping b * (depth a s / slope b) ^ 2 + 1 < radius a s
      rw [e] at mono
      unfold radius
      linarith

def ramp (ρ : ℝ) : ℝ := Real.smoothTransition (4 * ρ - 5) * Real.sqrt (ρ - 1)

def neckCoordinate (ρ : ℝ) : ℝ := ramp ρ - ramp (2 / ρ)

theorem ramp_eq_zero {ρ : ℝ} (h : ρ ≤ 5 / 4) : ramp ρ = 0 := by
  rw [ramp, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

theorem ramp_eq_sqrt {ρ : ℝ} (h : 3 / 2 ≤ ρ) : ramp ρ = Real.sqrt (ρ - 1) := by
  rw [ramp, Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem contDiff_ramp : ContDiff ℝ ∞ ramp := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  rcases lt_or_ge x (5 / 4) with h | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    exact ramp_eq_zero (le_of_lt hy)
  · refine (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffAt.mul ?_
    exact (contDiffAt_id.sub contDiffAt_const).sqrt
      (show x - 1 ≠ 0 from (show (0 : ℝ) < x - 1 by linarith).ne')

theorem monotone_ramp : Monotone ramp := fun _ _ h =>
  mul_le_mul (Real.smoothTransition.monotone (by linarith))
    (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _) (Real.smoothTransition.nonneg _)

theorem ramp_lt {x y : ℝ} (h : x < y) (hy : 5 / 4 < y) : ramp x < ramp y := by
  have py : 0 < Real.smoothTransition (4 * y - 5) :=
    Real.smoothTransition.pos_of_pos (by linarith)
  have sy : 0 < Real.sqrt (y - 1) := Real.sqrt_pos.2 (by linarith)
  rcases le_or_gt x (5 / 4) with hx | hx
  · rw [ramp_eq_zero hx]
    exact mul_pos py sy
  · exact (mul_le_mul_of_nonneg_right (Real.smoothTransition.monotone (by linarith))
      (Real.sqrt_nonneg _)).trans_lt (mul_lt_mul_of_pos_left
        (Real.sqrt_lt_sqrt (by linarith) (by linarith)) py)

theorem strictMonoOn_neckCoordinate : StrictMonoOn neckCoordinate (Ioi 0) := by
  intro x hx y hy h
  have px : (0 : ℝ) < x := hx
  have inv : 2 / y < 2 / x := div_lt_div_of_pos_left two_pos px h
  unfold neckCoordinate
  rcases lt_or_ge (5 / 4) y with hy' | hy'
  · linarith [ramp_lt h hy', monotone_ramp inv.le]
  · have l : 5 / 4 < 2 / x := by
      rw [lt_div_iff₀ px]
      linarith
    linarith [ramp_lt inv l, monotone_ramp h.le]

theorem neckCoordinate_two_div (ρ : ℝ) : neckCoordinate (2 / ρ) = -neckCoordinate ρ := by
  have e : 2 / (2 / ρ) = ρ := div_div_cancel₀ two_ne_zero
  rw [neckCoordinate, neckCoordinate, e, neg_sub]

theorem five_quarters_lt_sqrt_two : (5 / 4 : ℝ) < Real.sqrt 2 :=
  (Real.lt_sqrt (by norm_num)).2 (by norm_num)

theorem sqrt_two_lt : Real.sqrt 2 < 8 / 5 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

theorem neckCoordinate_sqrt_two : neckCoordinate (Real.sqrt 2) = 0 := by
  rw [neckCoordinate, Real.div_sqrt, sub_self]

theorem neckCoordinate_eq_sqrt {ρ : ℝ} (h : 8 / 5 ≤ ρ) : neckCoordinate ρ = Real.sqrt (ρ - 1) := by
  have e : 2 / ρ ≤ 5 / 4 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [neckCoordinate, ramp_eq_zero e, sub_zero, ramp_eq_sqrt (by linarith)]

theorem neckCoordinate_two : neckCoordinate 2 = 1 := by
  rw [neckCoordinate_eq_sqrt (by norm_num), show (2 : ℝ) - 1 = 1 by norm_num, Real.sqrt_one]

theorem sqrt_two_le_of_nonneg {ρ : ℝ} (h : 0 < ρ) (ha : 0 ≤ neckCoordinate ρ) :
    Real.sqrt 2 ≤ ρ := by
  by_contra hn
  have := strictMonoOn_neckCoordinate h (Real.sqrt_pos.2 two_pos) (not_le.1 hn)
  rw [neckCoordinate_sqrt_two] at this
  exact not_lt.2 ha this

theorem neckCoordinate_lt_one {ρ : ℝ} (h : 0 < ρ) (h' : ρ < 2) : neckCoordinate ρ < 1 :=
  neckCoordinate_two ▸ strictMonoOn_neckCoordinate h (show (0 : ℝ) < 2 from two_pos) h'

theorem contDiffAt_neckCoordinate {ρ : ℝ} (h : ρ ≠ 0) : ContDiffAt ℝ ∞ neckCoordinate ρ :=
  contDiff_ramp.contDiffAt.sub
    (contDiff_ramp.contDiffAt.comp ρ (contDiffAt_const.div contDiffAt_id h))

theorem exists_neckCoordinate_eq {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    ∃ ρ, Real.sqrt 2 ≤ ρ ∧ ρ < 2 ∧ neckCoordinate ρ = a := by
  have le : Real.sqrt 2 ≤ 2 := (sqrt_two_lt.trans (by norm_num)).le
  have cont : ContinuousOn neckCoordinate (Icc (Real.sqrt 2) 2) := fun x hx =>
    (contDiffAt_neckCoordinate
      (lt_of_lt_of_le (Real.sqrt_pos.2 two_pos) hx.1).ne').continuousAt.continuousWithinAt
  obtain ⟨ρ, hρ, e⟩ := intermediate_value_Icc le cont
    (show a ∈ Icc (neckCoordinate (Real.sqrt 2)) (neckCoordinate 2) by
      rw [neckCoordinate_sqrt_two, neckCoordinate_two]
      exact ⟨ha, ha'.le⟩)
  refine ⟨ρ, hρ.1, hρ.2.lt_of_ne fun h => ?_, e⟩
  rw [h, neckCoordinate_two] at e
  exact ha'.ne' e

theorem deriv_neckCoordinate_pos {ρ : ℝ} (h : Real.sqrt 2 ≤ ρ) : 0 < deriv neckCoordinate ρ := by
  have h54 : 5 / 4 < ρ := five_quarters_lt_sqrt_two.trans_le h
  have p : ρ ≠ 0 := (lt_trans (by norm_num) h54).ne'
  have d (x : ℝ) : DifferentiableAt ℝ ramp x := contDiff_ramp.differentiable (by simp) x
  have inv : HasDerivAt (fun x : ℝ => 2 / x) (-2 / ρ ^ 2) ρ := by
    rw [show -2 / ρ ^ 2 = 2 * -(ρ ^ 2)⁻¹ by ring]
    exact (hasDerivAt_inv p).const_mul (2 : ℝ)
  have total : HasDerivAt neckCoordinate
      (deriv ramp ρ - deriv ramp (2 / ρ) * (-2 / ρ ^ 2)) ρ :=
    (d ρ).hasDerivAt.sub ((d (2 / ρ)).hasDerivAt.comp ρ inv)
  have first : 0 < deriv ramp ρ := by
    have st : DifferentiableAt ℝ Real.smoothTransition (4 * ρ - 5) :=
      (Real.smoothTransition.contDiffAt (n := 1)).differentiableAt one_ne_zero
    have lin : HasDerivAt (fun x : ℝ => 4 * x - 5) 4 ρ := by
      simpa using ((hasDerivAt_id ρ).const_mul 4).sub_const 5
    have ne : ρ - 1 ≠ 0 := (show (0 : ℝ) < ρ - 1 by linarith).ne'
    have root : HasDerivAt (fun x : ℝ => Real.sqrt (x - 1)) (1 / (2 * Real.sqrt (ρ - 1))) ρ :=
      ((hasDerivAt_id ρ).sub_const 1).sqrt ne
    have outer : HasDerivAt (fun x : ℝ => Real.smoothTransition (4 * x - 5))
        (deriv Real.smoothTransition (4 * ρ - 5) * 4) ρ :=
      HasDerivAt.comp (h₂ := Real.smoothTransition) ρ st.hasDerivAt lin
    have prod : HasDerivAt ramp (deriv Real.smoothTransition (4 * ρ - 5) * 4 * Real.sqrt (ρ - 1) +
        Real.smoothTransition (4 * ρ - 5) * (1 / (2 * Real.sqrt (ρ - 1)))) ρ :=
      outer.mul root
    rw [prod.deriv]
    have q : 0 < Real.sqrt (ρ - 1) := Real.sqrt_pos.2 (by linarith)
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (by norm_num)) q.le)
      (mul_pos (Real.smoothTransition.pos_of_pos (by linarith)) (by positivity))
  have second : 0 ≤ deriv ramp (2 / ρ) := monotone_ramp.deriv_nonneg
  rw [total.deriv]
  have : deriv ramp (2 / ρ) * (-2 / ρ ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos second
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg ρ))
  linarith

end Novikov.WallSurgery.Tori.SurgeryTrace
