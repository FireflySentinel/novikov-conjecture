module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Novikov.SmoothStructure.Handle.Inverse

@[expose] public section

noncomputable section

open Set Function Filter Real intervalIntegral
open scoped ContDiff Topology

namespace Novikov.Turning

def step (y : ℝ) : ℝ := smoothTransition ((y + 1) / 2)

theorem contDiff_step : ContDiff ℝ ∞ step :=
  smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)

theorem continuous_step : Continuous step := contDiff_step.continuous

theorem step_of_le {y : ℝ} (h : y ≤ -1) : step y = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem step_of_ge {y : ℝ} (h : 1 ≤ y) : step y = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem monotone_step : Monotone step := fun _ _ h => smoothTransition.monotone (by linarith)

theorem smoothTransition_add_one_sub (x : ℝ) :
    smoothTransition x + smoothTransition (1 - x) = 1 := by
  have h := smoothTransition.pos_denom x
  unfold smoothTransition
  rw [show (1 : ℝ) - (1 - x) = x by ring, add_comm (expNegInvGlue (1 - x))
    (expNegInvGlue x), ← add_div, div_self h.ne']

theorem step_add_step_neg (y : ℝ) : step y + step (-y) = 1 := by
  unfold step
  rw [show (-y + 1) / 2 = 1 - (y + 1) / 2 by ring]
  exact smoothTransition_add_one_sub _

def bend (z : ℝ) : ℝ := (∫ y in (-1 : ℝ)..z, (1 - step y)) - 1

theorem hasDerivAt_bend (z : ℝ) : HasDerivAt bend (1 - step z) z := by
  have c : Continuous fun y => 1 - step y := continuous_const.sub continuous_step
  exact (c.integral_hasStrictDerivAt (-1) z).hasDerivAt.sub_const 1

theorem deriv_bend : deriv bend = fun z => 1 - step z :=
  funext fun z => (hasDerivAt_bend z).deriv

theorem contDiff_bend : ContDiff ℝ ∞ bend := by
  refine contDiff_infty_iff_deriv.2 ⟨fun z => (hasDerivAt_bend z).differentiableAt, ?_⟩
  rw [deriv_bend]
  exact contDiff_const.sub contDiff_step

theorem bend_neg_one : bend (-1) = -1 := by
  rw [bend, integral_same, zero_sub]

theorem bend_of_le {z : ℝ} (h : z ≤ -1) : bend z = z := by
  have e : ∫ y in (-1 : ℝ)..z, (1 - step y) = ∫ _ in (-1 : ℝ)..z, (1 : ℝ) := by
    refine integral_congr fun y hy => ?_
    rw [uIcc_of_ge h] at hy
    simp only [step_of_le hy.2, sub_zero]
  rw [bend, e, integral_const, smul_eq_mul]
  ring

theorem bend_one : bend 1 = 0 := by
  have i : IntervalIntegrable step MeasureTheory.volume (-1) 1 :=
    continuous_step.intervalIntegrable (μ := MeasureTheory.volume) _ _
  have a : ∫ y in (-1 : ℝ)..1, step (-y) = ∫ y in (-1 : ℝ)..1, step y := by
    rw [integral_comp_neg, neg_neg]
  have b : ∫ y in (-1 : ℝ)..1, step (-y) = 2 - ∫ y in (-1 : ℝ)..1, step y := by
    have e : (fun y => step (-y)) = fun y => 1 - step y := funext fun y => by
      linarith [step_add_step_neg y]
    rw [e, integral_sub intervalIntegrable_const i, integral_const, smul_eq_mul]
    norm_num
  rw [bend, integral_sub intervalIntegrable_const i, integral_const, smul_eq_mul]
  linarith

theorem monotone_bend : Monotone bend := by
  refine monotone_of_deriv_nonneg (fun z => (hasDerivAt_bend z).differentiableAt) fun z => ?_
  rw [deriv_bend]
  exact sub_nonneg.2 (smoothTransition.le_one _)

theorem bend_of_ge {z : ℝ} (h : 1 ≤ z) : bend z = 0 := by
  have : bend z = bend 1 := by
    have e : ∫ y in (1 : ℝ)..z, (1 - step y) = 0 := by
      have e : ∫ y in (1 : ℝ)..z, (1 - step y) = ∫ _ in (1 : ℝ)..z, (0 : ℝ) := by
        refine integral_congr fun y hy => ?_
        rw [uIcc_of_le h] at hy
        simp only [step_of_ge hy.1, sub_self]
      rw [e, intervalIntegral.integral_zero]
    have c : Continuous fun y => 1 - step y := continuous_const.sub continuous_step
    have s := integral_add_adjacent_intervals
      (c.intervalIntegrable (μ := MeasureTheory.volume) (-1) 1)
      (c.intervalIntegrable (μ := MeasureTheory.volume) 1 z)
    rw [e, add_zero] at s
    rw [bend, bend, s]
  rw [this, bend_one]

theorem bend_nonpos (z : ℝ) : bend z ≤ 0 := by
  rcases le_total z 1 with h | h
  · exact bend_one ▸ monotone_bend h
  · rw [bend_of_ge h]

theorem bend_le_self (z : ℝ) : bend z ≤ z := by
  have m : Monotone fun y => y - bend y := by
    refine monotone_of_deriv_nonneg
      (fun y => differentiableAt_id.sub (hasDerivAt_bend y).differentiableAt) fun y => ?_
    rw [((hasDerivAt_id' y).fun_sub (hasDerivAt_bend y)).deriv]
    linarith [show 0 ≤ step y from smoothTransition.nonneg _]
  rcases le_total z (-1) with h | h
  · rw [bend_of_le h]
  · have := m h
    simp only [bend_neg_one] at this
    linarith

theorem neg_one_le_bend {z : ℝ} (h : -1 ≤ z) : -1 ≤ bend z := bend_neg_one ▸ monotone_bend h

def defect (z : ℝ) : ℝ := bend z - z * (1 - step z)

theorem hasDerivAt_defect (z : ℝ) : HasDerivAt defect (z * deriv step z) z := by
  have s : HasDerivAt step (deriv step z) z :=
    ((contDiff_step.differentiable (by simp)) z).hasDerivAt
  have h := (hasDerivAt_bend z).fun_sub ((hasDerivAt_id' z).fun_mul (s.const_sub 1))
  have e : 1 - step z - (1 * (1 - step z) + z * -deriv step z) = z * deriv step z := by ring
  exact e ▸ h

theorem defect_bounds (z : ℝ) : -1 ≤ defect z ∧ defect z ≤ 0 := by
  have d : Differentiable ℝ defect := fun y => (hasDerivAt_defect y).differentiableAt
  have up : MonotoneOn defect (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) d.continuous.continuousOn
      d.differentiableOn fun y hy => ?_
    rw [interior_Ici] at hy
    rw [(hasDerivAt_defect y).deriv]
    exact mul_nonneg (le_of_lt hy) monotone_step.deriv_nonneg
  have down : AntitoneOn defect (Iic 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Iic 0) d.continuous.continuousOn
      d.differentiableOn fun y hy => ?_
    rw [interior_Iic] at hy
    rw [(hasDerivAt_defect y).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hy) monotone_step.deriv_nonneg
  have l : ∀ y, y ≤ -1 → defect y = 0 := fun y hy => by
    rw [defect, bend_of_le hy, step_of_le hy, sub_zero, mul_one, sub_self]
  have r : ∀ y, 1 ≤ y → defect y = 0 := fun y hy => by
    rw [defect, bend_of_ge hy, step_of_ge hy, sub_self, mul_zero, sub_zero]
  have zero : -1 ≤ defect 0 := by
    have e : defect 0 = bend 0 := by rw [defect, zero_mul, sub_zero]
    rw [e]
    exact neg_one_le_bend (by norm_num)
  constructor
  · rcases le_total z 0 with h | h
    · exact zero.trans (down h self_mem_Iic h)
    · exact zero.trans (up self_mem_Ici h h)
  · rcases le_total z 0 with h | h
    · rcases le_total z (-1) with h' | h'
      · rw [l z h']
      · have := down (show (-1 : ℝ) ∈ Iic 0 by norm_num) h h'
        rwa [l (-1) le_rfl] at this
    · rcases le_total 1 z with h' | h'
      · rw [r z h']
      · have := up h (show (1 : ℝ) ∈ Ici 0 by norm_num) h'
        rwa [r 1 le_rfl] at this

def width (δ t : ℝ) : ℝ := 1 / 2 - (1 / 2 - δ / 8) * smoothTransition (8 * t - 1)

theorem width_of_le {δ t : ℝ} (h : t ≤ 1 / 8) : width δ t = 1 / 2 := by
  rw [width, smoothTransition.zero_of_nonpos (by linarith), mul_zero, sub_zero]

theorem width_of_ge {δ t : ℝ} (h : 1 / 4 ≤ t) : width δ t = δ / 8 := by
  rw [width, smoothTransition.one_of_one_le (by linarith), mul_one, sub_sub_cancel]

theorem width_bounds {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (t : ℝ) :
    δ / 8 ≤ width δ t ∧ width δ t ≤ 1 / 2 := by
  have a := smoothTransition.nonneg (8 * t - 1)
  have b := smoothTransition.le_one (8 * t - 1)
  have c : 0 ≤ 1 / 2 - δ / 8 := by linarith
  unfold width
  constructor
  · have := mul_le_of_le_one_right c b
    linarith
  · have := mul_nonneg c a
    linarith

theorem width_pos {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (t : ℝ) : 0 < width δ t :=
  lt_of_lt_of_le (by linarith) (width_bounds h0 h1 t).1

theorem contDiff_width : ContDiff ℝ ∞ fun p : ℝ × ℝ => width p.1 p.2 :=
  contDiff_const.sub ((contDiff_const.sub (contDiff_fst.div_const 8)).mul
    (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_snd).sub contDiff_const)))

def scale (δ t : ℝ) : ℝ := t * width δ t

theorem scale_pos {δ t : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (ht : 0 < t) : 0 < scale δ t :=
  mul_pos ht (width_pos h0 h1 t)

theorem scale_le {δ t : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (ht : 0 < t) : scale δ t ≤ t / 2 := by
  have := mul_le_mul_of_nonneg_left (width_bounds h0 h1 t).2 ht.le
  unfold scale
  linarith

def turnU (δ s t : ℝ) : ℝ := t + scale δ t * bend ((s - t) / scale δ t)

def cut (δ s t : ℝ) : ℝ := smoothTransition ((s - t - 2 * scale δ t) / scale δ t)

def turnV (δ s t : ℝ) : ℝ := t - s + turnU δ s t - cut δ s t * (t + turnU δ s t)

def turn (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, turnU p.1 p.2.1 p.2.2, (turnV p.1 p.2.1 p.2.2 + 2) / 4)

def turnDomain : Set (ℝ × ℝ × ℝ) := Ioo 0 1 ×ˢ (Ioi 0 ×ˢ Ioi 0)

theorem isOpen_turnDomain : IsOpen turnDomain := isOpen_Ioo.prod (isOpen_Ioi.prod isOpen_Ioi)

variable {δ s t : ℝ}

theorem turnU_le_right (h0 : 0 < δ) (h1 : δ < 1) (ht : 0 < t) : turnU δ s t ≤ t := by
  have := mul_nonpos_of_nonneg_of_nonpos (scale_pos h0 h1 ht).le (bend_nonpos ((s - t) / scale δ t))
  unfold turnU
  linarith

theorem turnU_le_left (h0 : 0 < δ) (h1 : δ < 1) (ht : 0 < t) : turnU δ s t ≤ s := by
  have L := scale_pos h0 h1 ht
  have := mul_le_mul_of_nonneg_left (bend_le_self ((s - t) / scale δ t)) L.le
  rw [mul_div_cancel₀ _ L.ne'] at this
  unfold turnU
  linarith

theorem turnU_eq_left (h0 : 0 < δ) (h1 : δ < 1) (ht : 0 < t) (h : s ≤ t - scale δ t) :
    turnU δ s t = s := by
  have L := scale_pos h0 h1 ht
  have : (s - t) / scale δ t ≤ -1 := by
    rw [div_le_iff₀ L]
    linarith
  rw [turnU, bend_of_le this, mul_div_cancel₀ _ L.ne']
  ring

theorem turnU_eq_right (h0 : 0 < δ) (h1 : δ < 1) (ht : 0 < t) (h : t + scale δ t ≤ s) :
    turnU δ s t = t := by
  have L := scale_pos h0 h1 ht
  have : 1 ≤ (s - t) / scale δ t := by
    rw [le_div_iff₀ L]
    linarith
  rw [turnU, bend_of_ge this, mul_zero, add_zero]

theorem turnU_pos (h0 : 0 < δ) (h1 : δ < 1) (hs : 0 < s) (ht : 0 < t) : 0 < turnU δ s t := by
  have L := scale_pos h0 h1 ht
  have Lt := scale_le h0 h1 ht
  rcases le_total s (t - scale δ t) with h | h
  · rwa [turnU_eq_left h0 h1 ht h]
  · have : -1 ≤ (s - t) / scale δ t := by
      rw [le_div_iff₀ L]
      linarith
    have := mul_le_mul_of_nonneg_left (neg_one_le_bend this) L.le
    unfold turnU
    linarith

theorem sub_scale_le_turnU (h0 : 0 < δ) (h1 : δ < 1) (ht : 0 < t) (h : t - scale δ t ≤ s) :
    t - scale δ t ≤ turnU δ s t := by
  have L := scale_pos h0 h1 ht
  have : -1 ≤ (s - t) / scale δ t := by
    rw [le_div_iff₀ L]
    linarith
  have := mul_le_mul_of_nonneg_left (neg_one_le_bend this) L.le
  unfold turnU
  linarith

theorem monotone_turnU (h0 : 0 < δ) (h1 : δ < 1) (ht : 0 < t) :
    Monotone fun s => turnU δ s t := fun a b h => by
  have L := scale_pos h0 h1 ht
  have m : bend ((a - t) / scale δ t) ≤ bend ((b - t) / scale δ t) :=
    monotone_bend (div_le_div_of_nonneg_right (by linarith) L.le)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left m L.le)

theorem cut_eq_zero (h0 : 0 < δ) (h1 : δ < 1) (ht : 0 < t) (h : s ≤ t + 2 * scale δ t) :
    cut δ s t = 0 := by
  have L := scale_pos h0 h1 ht
  refine smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ L.le)
  linarith

theorem cut_eq_one (h0 : 0 < δ) (h1 : δ < 1) (ht : 0 < t) (h : t + 3 * scale δ t ≤ s) :
    cut δ s t = 1 := by
  have L := scale_pos h0 h1 ht
  refine smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ L]
  linarith

theorem monotone_cut (h0 : 0 < δ) (h1 : δ < 1) (ht : 0 < t) : Monotone fun s => cut δ s t :=
  fun a b h => smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) (scale_pos h0 h1 ht).le)

theorem turn_eq_of_le (h0 : 0 < δ) (h1 : δ < 1) (ht : 0 < t) (h : s ≤ t - scale δ t) :
    turn (δ, s, t) = (δ, s, (t + 2) / 4) := by
  have L := scale_pos h0 h1 ht
  have u := turnU_eq_left h0 h1 ht h
  have c := cut_eq_zero h0 h1 ht (s := s) (by linarith)
  simp only [turn, turnV, u, c, zero_mul, sub_zero, sub_add_cancel]

theorem turn_eq_of_ge (h0 : 0 < δ) (h1 : δ < 1) (ht : 0 < t) (h : t + 3 * scale δ t ≤ s) :
    turn (δ, s, t) = (δ, t, (-s + 2) / 4) := by
  have L := scale_pos h0 h1 ht
  have u := turnU_eq_right h0 h1 ht (s := s) (by linarith)
  have c := cut_eq_one h0 h1 ht h
  have e : t - s + t - 1 * (t + t) = -s := by ring
  simp only [turn, turnV, u, c, e]

theorem turnV_bounds (h0 : 0 < δ) (h1 : δ < 1) (hs : 0 < s) (ht : 0 < t) :
    -s ≤ turnV δ s t ∧ turnV δ s t ≤ t := by
  have u0 := turnU_pos h0 h1 hs ht
  have us := turnU_le_left h0 h1 ht (s := s)
  have c0 : 0 ≤ cut δ s t := smoothTransition.nonneg _
  have c1 : cut δ s t ≤ 1 := smoothTransition.le_one _
  have p : 0 ≤ t + turnU δ s t := by linarith
  have a := mul_nonneg c0 p
  have b := mul_le_of_le_one_left p c1
  unfold turnV
  constructor <;> linarith

theorem contDiffOn_scale : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => scale p.1 p.2.2) turnDomain :=
  ((contDiff_snd.comp contDiff_snd).mul
    (contDiff_width.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))).contDiffOn

theorem contDiffOn_turn : ContDiffOn ℝ ∞ turn turnDomain := by
  have L := contDiffOn_scale
  have ne : ∀ p ∈ turnDomain, scale p.1 p.2.2 ≠ 0 := fun p hp =>
    (scale_pos hp.1.1 hp.1.2 hp.2.2).ne'
  have sc : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.2.1) turnDomain :=
    (contDiff_fst.comp contDiff_snd).contDiffOn
  have tc : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.2.2) turnDomain :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  have uc : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => turnU p.1 p.2.1 p.2.2) turnDomain :=
    tc.add (L.mul (contDiff_bend.comp_contDiffOn ((sc.sub tc).div L ne)))
  have cc : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => cut p.1 p.2.1 p.2.2) turnDomain :=
    smoothTransition.contDiff.comp_contDiffOn
      (((sc.sub tc).sub (contDiffOn_const.mul L)).div L ne)
  have vc : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => turnV p.1 p.2.1 p.2.2) turnDomain :=
    ((tc.sub sc).add uc).sub (cc.mul (tc.add uc))
  exact contDiff_fst.contDiffOn.prodMk
    (uc.prodMk ((vc.add contDiffOn_const).div_const 4))

theorem hasDerivAt_turnU_diagonal (h0 : 0 < δ) (h1 : δ < 1) (d : ℝ) (ht : 0 < t) :
    ∃ a, 0 < a ∧ HasDerivAt (fun τ => turnU δ (τ + d) τ) a t := by
  have L := scale_pos h0 h1 ht
  have S : HasDerivAt (fun τ => smoothTransition (8 * τ - 1))
      (deriv smoothTransition (8 * t - 1) * 8) t := by
    have a : HasDerivAt (fun τ : ℝ => 8 * τ - 1) 8 t := by
      simpa using ((hasDerivAt_id' t).const_mul 8).sub_const 1
    exact ((smoothTransition.contDiff.differentiable (n := 1) one_ne_zero) _).hasDerivAt.comp t a
  have S0 : 0 ≤ deriv smoothTransition (8 * t - 1) := smoothTransition.monotone.deriv_nonneg
  set κ' := -((1 / 2 - δ / 8) * (deriv smoothTransition (8 * t - 1) * 8)) with hκ'
  have W : HasDerivAt (width δ) κ' t := (S.const_mul _).const_sub _
  have W0 : κ' ≤ 0 := by
    have c : 0 ≤ 1 / 2 - δ / 8 := by linarith
    exact neg_nonpos.2 (mul_nonneg c (mul_nonneg S0 (by norm_num)))
  set l := 1 * width δ t + t * κ' with hl
  have D : HasDerivAt (scale δ) l t := (hasDerivAt_id' t).fun_mul W
  have z : HasDerivAt (fun τ => d / scale δ τ) ((0 * scale δ t - d * l) / scale δ t ^ 2) t :=
    HasDerivAt.div (hasDerivAt_const t d) D L.ne'
  have main := (hasDerivAt_id' t).fun_add
    (D.fun_mul ((hasDerivAt_bend (d / scale δ t)).comp t z))
  have e : (fun τ => turnU δ (τ + d) τ)
      = fun τ => τ + scale δ τ * (bend ∘ fun τ => d / scale δ τ) τ := by
    funext τ
    simp only [turnU, comp_apply, add_sub_cancel_left]
  refine ⟨1 + l * defect (d / scale δ t), ?_, ?_⟩
  · have b := defect_bounds (d / scale δ t)
    have w := (width_bounds h0 h1 t).2
    have w0 := (width_pos h0 h1 t).le
    have p : 0 ≤ t * κ' * defect (d / scale δ t) :=
      mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ht.le W0) b.2
    have q : -width δ t ≤ width δ t * defect (d / scale δ t) := by
      have := mul_le_mul_of_nonneg_left b.1 w0
      linarith
    have r : l * defect (d / scale δ t)
        = width δ t * defect (d / scale δ t) + t * κ' * defect (d / scale δ t) := by
      rw [hl]
      ring
    linarith
  · rw [e]
    have key : 1 + (l * (bend ∘ fun τ => d / scale δ τ) t
        + scale δ t * ((1 - step (d / scale δ t)) * ((0 * scale δ t - d * l) / scale δ t ^ 2)))
        = 1 + l * defect (d / scale δ t) := by
      simp only [comp_apply, defect]
      have := L.ne'
      field_simp
      ring
    exact key ▸ main

theorem strictMonoOn_turnU_diagonal (h0 : 0 < δ) (h1 : δ < 1) (d : ℝ) :
    StrictMonoOn (fun τ => turnU δ (τ + d) τ) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun τ hτ => ?_) fun τ hτ => ?_
  · obtain ⟨a, -, h⟩ := hasDerivAt_turnU_diagonal h0 h1 d hτ
    exact h.continuousAt.continuousWithinAt
  · rw [interior_Ioi] at hτ
    obtain ⟨a, a0, h⟩ := hasDerivAt_turnU_diagonal h0 h1 d hτ
    rwa [h.deriv]

theorem injOn_turn : InjOn turn turnDomain := by
  rintro ⟨δ, s, t⟩ ⟨⟨h0, h1⟩, hs, ht⟩ ⟨δ', s', t'⟩ ⟨-, hs', ht'⟩ e
  replace h0 : 0 < δ := h0
  replace h1 : δ < 1 := h1
  replace hs : 0 < s := hs
  replace ht : 0 < t := ht
  replace hs' : 0 < s' := hs'
  replace ht' : 0 < t' := ht'
  have ed : δ = δ' := congrArg Prod.fst e
  subst ed
  have eu : turnU δ s t = turnU δ s' t' := congrArg (fun p => p.2.1) e
  have ev : turnV δ s t = turnV δ s' t' := by
    have : (turnV δ s t + 2) / 4 = (turnV δ s' t' + 2) / 4 := congrArg (fun p => p.2.2) e
    linarith
  have mixed : ∀ s t s' t' : ℝ, 0 < s → 0 < t → 0 < s' → 0 < t' → s ≤ t + 2 * scale δ t →
      t' + 2 * scale δ t' < s' → turnU δ s t = turnU δ s' t' → turnV δ s t = turnV δ s' t' →
      False := by
    intro s t s' t' hs ht hs' ht' a b eu ev
    have L := scale_pos h0 h1 ht
    have L' := scale_pos h0 h1 ht'
    have u' : turnU δ s' t' = t' := turnU_eq_right h0 h1 ht' (by linarith)
    have u : turnU δ s t = t' := eu.trans u'
    have tt : t' ≤ t := u ▸ turnU_le_right h0 h1 ht
    have c' : 0 ≤ cut δ s' t' := smoothTransition.nonneg _
    have ss : s' ≤ s - t + t' := by
      rw [turnV, turnV, cut_eq_zero h0 h1 ht a, zero_mul, sub_zero, u, u'] at ev
      have := mul_nonneg c' (add_nonneg ht'.le ht'.le)
      linarith
    set d := s - t with hd
    have dt : turnU δ (t + d) t = t' := by rwa [hd, add_sub_cancel]
    have low : t' ≤ turnU δ (t' + d) t' := by
      have := monotone_turnU h0 h1 ht' (show s' ≤ t' + d by linarith)
      simp only [u'] at this
      exact this
    have mono := strictMonoOn_turnU_diagonal h0 h1 d
    have teq : t' = t := by
      by_contra n
      have := mono ht' ht (lt_of_le_of_ne tt n)
      simp only [dt] at this
      exact absurd low (not_le.2 this)
    subst teq
    linarith
  rcases le_or_gt s (t + 2 * scale δ t) with a | a <;>
    rcases le_or_gt s' (t' + 2 * scale δ t') with b | b
  · rw [turnV, turnV, cut_eq_zero h0 h1 ht a, cut_eq_zero h0 h1 ht' b, zero_mul, zero_mul,
      sub_zero, sub_zero, eu] at ev
    have dd : s - t = s' - t' := by linarith
    have mono := strictMonoOn_turnU_diagonal h0 h1 (s - t)
    have teq : t = t' := by
      refine mono.injOn ht ht' ?_
      rw [add_sub_cancel, dd, add_sub_cancel]
      exact eu
    refine Prod.ext rfl (Prod.ext ?_ teq)
    change s = s'
    linarith
  · exact (mixed s t s' t' hs ht hs' ht' a b eu ev).elim
  · exact (mixed s' t' s t hs' ht' hs ht b a eu.symm ev.symm).elim
  · have L := scale_pos h0 h1 ht
    have L' := scale_pos h0 h1 ht'
    have u : turnU δ s t = t := turnU_eq_right h0 h1 ht (by linarith)
    have u' : turnU δ s' t' = t' := turnU_eq_right h0 h1 ht' (by linarith)
    have teq : t = t' := by rw [← u, ← u', eu]
    subst teq
    have v : ∀ z, t + scale δ t ≤ z → turnV δ z t = t - z + t - cut δ z t * (t + t) :=
      fun z hz => by rw [turnV, turnU_eq_right h0 h1 ht hz]
    have m : StrictAntiOn (fun x => turnV δ x t) (Ici (t + scale δ t)) := by
      intro x hx y hy h
      have c := mul_le_mul_of_nonneg_right (monotone_cut h0 h1 ht h.le)
        (show 0 ≤ t + t by linarith)
      change turnV δ y t < turnV δ x t
      rw [v x hx, v y hy]
      linarith
    refine Prod.ext rfl (Prod.ext (m.injOn ?_ ?_ ev) rfl)
    · change t + scale δ t ≤ s
      linarith
    · change t + scale δ t ≤ s'
      linarith

theorem turn_eq_turn {δ' : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (h0' : 0 < δ') (h1' : δ' < 1)
    (ht : 0 < t) (h : s < 1 / 16 ∨ t ≤ 1 / 8) : (turn (δ, s, t)).2 = (turn (δ', s, t)).2 := by
  have same : t ≤ 1 / 8 → (turn (δ, s, t)).2 = (turn (δ', s, t)).2 := fun k => by
    have e : scale δ t = scale δ' t := by
      unfold scale
      rw [width_of_le k, width_of_le k]
    unfold turn turnV cut turnU
    simp only [e]
  rcases h with h | h
  · rcases le_or_gt t (1 / 8) with k | k
    · exact same k
    have a := scale_le h0 h1 ht
    have b := scale_le h0' h1' ht
    rw [turn_eq_of_le h0 h1 ht (by linarith), turn_eq_of_le h0' h1' ht (by linarith)]
  · exact same h

theorem injective_fderiv_turn {p : ℝ × ℝ × ℝ} (hp : p ∈ turnDomain) :
    Injective (fderiv ℝ turn p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨δ, s, t⟩ := p
  obtain ⟨a, b, c⟩ := v
  obtain ⟨⟨h0, h1⟩, hs, ht⟩ := hp
  replace h0 : 0 < δ := h0
  replace h1 : δ < 1 := h1
  replace hs : 0 < s := hs
  replace ht : 0 < t := ht
  have dom : ((δ, s, t) : ℝ × ℝ × ℝ) ∈ turnDomain := ⟨⟨h0, h1⟩, hs, ht⟩
  have d : HasFDerivAt turn (fderiv ℝ turn (δ, s, t)) (δ, s, t) :=
    ((contDiffOn_turn.contDiffAt (isOpen_turnDomain.mem_nhds dom)).differentiableAt
      (by simp)).hasFDerivAt
  have fstd : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
      (δ, s, t) := hasFDerivAt_fst
  have a0 : a = 0 := by
    have k : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.1)
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (fderiv ℝ turn (δ, s, t))) (δ, s, t) :=
      d.fst
    have e := congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ => L (a, b, c)) (k.unique fstd)
    simp only [ContinuousLinearMap.comp_apply, hv, map_zero, ContinuousLinearMap.coe_fst'] at e
    exact e.symm
  subst a0
  have line : HasDerivAt (fun τ : ℝ => ((δ, s + τ * b, t + τ * c) : ℝ × ℝ × ℝ)) (0, b, c) 0 := by
    have x : HasDerivAt (fun τ : ℝ => s + τ * b) b 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add s
    have y : HasDerivAt (fun τ : ℝ => t + τ * c) c 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const c).const_add t
    exact (hasDerivAt_const (0 : ℝ) δ).prodMk (x.prodMk y)
  have at0 : ((δ, s + 0 * b, t + 0 * c) : ℝ × ℝ × ℝ) = (δ, s, t) := by simp
  have d' : HasFDerivAt turn (fderiv ℝ turn (δ, s, t)) (δ, s + 0 * b, t + 0 * c) := by
    rw [at0]
    exact d
  have comp := d'.comp_hasDerivAt (0 : ℝ) line
  rw [hv] at comp
  have U : HasDerivAt (fun τ : ℝ => turnU δ (s + τ * b) (t + τ * c)) 0 0 :=
    (hasFDerivAt_fst.comp_hasDerivAt (0 : ℝ) (hasFDerivAt_snd.comp_hasDerivAt (0 : ℝ) comp) :)
  have V : HasDerivAt (fun τ : ℝ => (turnV δ (s + τ * b) (t + τ * c) + 2) / 4) 0 0 :=
    (hasFDerivAt_snd.comp_hasDerivAt (0 : ℝ) (hasFDerivAt_snd.comp_hasDerivAt (0 : ℝ) comp) :)
  have V' : HasDerivAt (fun τ : ℝ => turnV δ (s + τ * b) (t + τ * c)) 0 0 := by
    have k := (V.mul_const 4).sub_const 2
    rw [zero_mul] at k
    refine k.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
    change turnV δ (s + τ * b) (t + τ * c)
      = (turnV δ (s + τ * b) (t + τ * c) + 2) / 4 * 4 - 2
    ring
  have sc : ContinuousAt (fun τ : ℝ => s + τ * b) 0 := by fun_prop
  have tc : ContinuousAt (fun τ : ℝ => t + τ * c) 0 := by fun_prop
  have Lc : ContinuousAt (fun τ : ℝ => scale δ (t + τ * c)) 0 := by
    have k : Continuous fun x : ℝ => scale δ x :=
      continuous_id.mul (contDiff_width.continuous.comp (continuous_const.prodMk continuous_id))
    exact k.continuousAt.comp tc
  have tpos : ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < t + τ * c :=
    continuousAt_const.eventually_lt tc (by simpa using ht)
  have L := scale_pos h0 h1 ht
  rcases lt_or_ge s (t + 2 * scale δ t) with k | k
  · have ev : ∀ᶠ τ in 𝓝 (0 : ℝ), s + τ * b < t + τ * c + 2 * scale δ (t + τ * c) :=
      sc.eventually_lt (tc.add (continuousAt_const.mul Lc)) (by simpa using k)
    have W : HasDerivAt (fun τ : ℝ => t + τ * c - (s + τ * b)
        + turnU δ (s + τ * b) (t + τ * c)) (c - b + 0) 0 := by
      have x : HasDerivAt (fun τ : ℝ => s + τ * b) b 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add s
      have y : HasDerivAt (fun τ : ℝ => t + τ * c) c 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const c).const_add t
      exact (y.sub x).add U
    have bc : c - b + 0 = 0 := by
      refine W.unique (V'.congr_of_eventuallyEq ?_)
      filter_upwards [ev, tpos] with τ a1 a2
      rw [turnV, cut_eq_zero h0 h1 a2 a1.le, zero_mul, sub_zero]
    have bc' : b = c := by linarith
    subst bc'
    obtain ⟨m, m0, D⟩ := hasDerivAt_turnU_diagonal h0 h1 (s - t) ht
    have y : HasDerivAt (fun τ : ℝ => t + τ * b) b 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add t
    have D' : HasDerivAt (fun τ => turnU δ (τ + (s - t)) τ) m (t + 0 * b) := by
      rwa [zero_mul, add_zero]
    have E := D'.comp (0 : ℝ) y
    have e : ((fun τ => turnU δ (τ + (s - t)) τ) ∘ fun τ : ℝ => t + τ * b)
        = fun τ => turnU δ (s + τ * b) (t + τ * b) := funext fun τ => by
      change turnU δ (t + τ * b + (s - t)) (t + τ * b) = turnU δ (s + τ * b) (t + τ * b)
      congr 1
      ring
    rw [e] at E
    have z : b = 0 := (mul_eq_zero.1 (E.unique U)).resolve_left m0.ne'
    subst z
    rfl
  · have k' : t + scale δ t < s := by linarith
    have ev : ∀ᶠ τ in 𝓝 (0 : ℝ), t + τ * c + scale δ (t + τ * c) < s + τ * b :=
      (tc.add Lc).eventually_lt sc (by simpa using k')
    have y : HasDerivAt (fun τ : ℝ => t + τ * c) c 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const c).const_add t
    have c0 : c = 0 := by
      refine y.unique (U.congr_of_eventuallyEq ?_)
      filter_upwards [ev, tpos] with τ a1 a2
      exact (turnU_eq_right h0 h1 a2 a1.le).symm
    subst c0
    have x : HasDerivAt (fun τ : ℝ => s + τ * b) b 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add s
    set e := deriv smoothTransition ((s - t - 2 * scale δ t) / scale δ t) with he
    have e0 : 0 ≤ e := smoothTransition.monotone.deriv_nonneg
    have arg : HasDerivAt (fun τ : ℝ => (s + τ * b - t - 2 * scale δ t) / scale δ t)
        (b / scale δ t) 0 := ((x.sub_const t).sub_const _).div_const _
    have at1 : (s + 0 * b - t - 2 * scale δ t) / scale δ t
        = (s - t - 2 * scale δ t) / scale δ t := by rw [zero_mul, add_zero]
    have outer : HasDerivAt smoothTransition e ((s + 0 * b - t - 2 * scale δ t) / scale δ t) := by
      rw [at1]
      exact ((smoothTransition.contDiff.differentiable (n := 1) one_ne_zero) _).hasDerivAt
    have C : HasDerivAt (fun τ : ℝ => cut δ (s + τ * b) t) (e * (b / scale δ t)) 0 :=
      outer.comp (0 : ℝ) arg
    have W : HasDerivAt (fun τ : ℝ => t - (s + τ * b) + t - cut δ (s + τ * b) t * (t + t))
        (-b - e * (b / scale δ t) * (t + t)) 0 :=
      ((x.const_sub t).add_const t).sub (C.mul_const _)
    have z : -b - e * (b / scale δ t) * (t + t) = 0 := by
      refine W.unique (V'.congr_of_eventuallyEq ?_)
      filter_upwards [ev] with τ a1
      simp only [add_zero, mul_zero] at a1 ⊢
      rw [turnV, turnU_eq_right h0 h1 ht a1.le]
    have q : -b * (1 + e * (t + t) / scale δ t) = 0 := by
      rw [← z]
      ring
    have pos : 0 < 1 + e * (t + t) / scale δ t := by
      have := div_nonneg (mul_nonneg e0 (show 0 ≤ t + t by linarith)) L.le
      linarith
    have b0 : b = 0 := by
      have := (mul_eq_zero.1 q).resolve_right pos.ne'
      linarith
    subst b0
    rfl

theorem isOpen_image_turn {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O) (h : O ⊆ turnDomain) :
    IsOpen (turn '' O) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  have c := contDiffOn_turn.contDiffAt (isOpen_turnDomain.mem_nhds (h hp))
  set e := (LinearEquiv.ofInjectiveEndo (fderiv ℝ turn p : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ))
    (injective_fderiv_turn (h hp))).toContinuousLinearEquiv with he
  have d : HasStrictFDerivAt turn (e : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ)) p := by
    have k : (e : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ)) = fderiv ℝ turn p :=
      ContinuousLinearMap.ext fun v => rfl
    rw [k]
    exact c.hasStrictFDerivAt (by simp)
  rw [← d.map_nhds_eq_of_equiv]
  exact image_mem_map (hO.mem_nhds hp)

def unturn : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := invFunOn turn turnDomain

theorem unturn_turn {p : ℝ × ℝ × ℝ} (hp : p ∈ turnDomain) : unturn (turn p) = p :=
  injOn_turn.leftInvOn_invFunOn hp

theorem unturn_mem {q : ℝ × ℝ × ℝ} (hq : q ∈ turn '' turnDomain) :
    unturn q ∈ turnDomain ∧ turn (unturn q) = q :=
  ⟨invFunOn_mem hq, invFunOn_eq hq⟩

theorem continuousOn_unturn : ContinuousOn unturn (turn '' turnDomain) := by
  refine (continuousOn_open_iff (isOpen_image_turn isOpen_turnDomain Subset.rfl)).2
    fun O hO => ?_
  have e : turn '' turnDomain ∩ unturn ⁻¹' O = turn '' (turnDomain ∩ O) := by
    refine Subset.antisymm (fun q hq => ?_) ?_
    · have m := unturn_mem hq.1
      exact ⟨unturn q, ⟨m.1, hq.2⟩, m.2⟩
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨⟨p, hp.1, rfl⟩, ?_⟩
      rw [mem_preimage, unturn_turn hp.1]
      exact hp.2
  rw [e]
  exact isOpen_image_turn (isOpen_turnDomain.inter hO) inter_subset_left

theorem contDiffOn_unturn : ContDiffOn ℝ ∞ unturn (turn '' turnDomain) := by
  refine contDiffOn_of_rightInverse isOpen_turnDomain.uniqueDiffOn
    (isOpen_image_turn isOpen_turnDomain Subset.rfl).uniqueDiffOn contDiffOn_turn
    continuousOn_unturn (fun q hq => (unturn_mem hq).1) (fun q hq => (unturn_mem hq).2)
    fun q hq => ?_
  have m := (unturn_mem hq).1
  set e := (LinearEquiv.ofInjectiveEndo
    (fderiv ℝ turn (unturn q) : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ))
    (injective_fderiv_turn m)).toContinuousLinearEquiv with he
  refine ⟨e, ?_⟩
  rw [fderivWithin_of_isOpen isOpen_turnDomain m]
  exact ContinuousLinearMap.ext fun v => rfl

end Novikov.Turning
