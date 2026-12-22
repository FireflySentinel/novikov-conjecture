module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module
open scoped ContDiff RealInnerProductSpace

namespace Novikov.SmoothCobordism.SphereSum

abbrev Model (p n : ℕ) := EuclideanSpace ℝ (Fin p) × ℝ × EuclideanSpace ℝ (Fin n)

def disc (p n : ℕ) : Set (Model p n) := {q | q.2.2 = 0 ∧ ‖q.1‖ ^ 2 + (q.2.1 - 3) ^ 2 ≤ 1}

def discPoint {p : ℕ} (n : ℕ) (y : EuclideanSpace ℝ (Fin p)) : Model p n :=
  ((2 / (1 + ‖y‖ ^ 2)) • y, 2 + 2 / (1 + ‖y‖ ^ 2), 0)

theorem sq_add_sq_discPoint (a : ℝ) (ha : 0 ≤ a) :
    (2 / (1 + a)) ^ 2 * a + (2 + 2 / (1 + a) - 3) ^ 2 = 1 := by
  have h : 1 + a ≠ 0 := by positivity
  field_simp
  ring

theorem discPoint_mem_disc {p : ℕ} (n : ℕ) (y : EuclideanSpace ℝ (Fin p)) :
    discPoint n y ∈ disc p n := by
  refine ⟨rfl, le_of_eq ?_⟩
  change ‖(2 / (1 + ‖y‖ ^ 2)) • y‖ ^ 2 + (2 + 2 / (1 + ‖y‖ ^ 2) - 3) ^ 2 = 1
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  exact sq_add_sq_discPoint _ (sq_nonneg _)

def cut (u : ℝ) : ℝ := Real.smoothTransition ((1 - u) * (4 / 3))

theorem contDiff_cut : ContDiff ℝ ∞ cut :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).mul contDiff_const)

theorem cut_nonneg (u : ℝ) : 0 ≤ cut u := Real.smoothTransition.nonneg _

theorem cut_le_one (u : ℝ) : cut u ≤ 1 := Real.smoothTransition.le_one _

theorem cut_of_le {u : ℝ} (hu : u ≤ 1 / 4) : cut u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem cut_of_ge {u : ℝ} (hu : 1 ≤ u) : cut u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem cut_pos {u : ℝ} (hu : u < 1) : 0 < cut u :=
  Real.smoothTransition.pos_of_pos (by linarith)

theorem antitone_cut : Antitone cut := fun _ _ h =>
  Real.smoothTransition.monotone (by linarith)

theorem deriv_cut_of_ge {u : ℝ} (hu : 1 ≤ u) : deriv cut u = 0 :=
  IsLocalMin.deriv_eq_zero (Eventually.of_forall fun v => (cut_of_ge hu).trans_le (cut_nonneg v))

def head (k u : ℝ) : ℝ := 2 + 2 / (1 + k ^ 2 * u)

def height (k u : ℝ) : ℝ := cut u * head k u

def radial (k r u : ℝ) : ℝ := cut u * (2 * (k / r) / (1 + k ^ 2 * u)) + (1 - cut u)

def rise (s : ℝ) : ℝ := Real.smoothTransition (2 * s)

def swell (s : ℝ) : ℝ := Real.smoothTransition (2 * s - 1)

def stretch (k r s u : ℝ) : ℝ := 1 - swell s + swell s * radial k r u

def profile {p : ℕ} (n : ℕ) (k r : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin p)) : Model p n :=
  (stretch k r z.1 (‖z.2‖ ^ 2 / r ^ 2) • z.2, rise z.1 * height k (‖z.2‖ ^ 2 / r ^ 2), 0)

theorem den_pos (k : ℝ) {u : ℝ} (hu : 0 ≤ u) : 0 < 1 + k ^ 2 * u := by positivity

theorem contDiff_profile {p : ℕ} (n : ℕ) (k r : ℝ) :
    ContDiff ℝ ∞ (profile (p := p) n k r) := by
  have hu : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin p) => ‖z.2‖ ^ 2 / r ^ 2 :=
    (contDiff_snd.norm_sq ℝ).div_const _
  have hden : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin p) =>
      (1 + k ^ 2 * (‖z.2‖ ^ 2 / r ^ 2))⁻¹ :=
    (contDiff_const.add (contDiff_const.mul hu)).inv fun z => (den_pos k (by positivity)).ne'
  have hc : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin p) => cut (‖z.2‖ ^ 2 / r ^ 2) :=
    contDiff_cut.comp hu
  have hh : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin p) => height k (‖z.2‖ ^ 2 / r ^ 2) :=
    hc.mul (contDiff_const.add (contDiff_const.mul hden))
  have hrad : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin p) =>
      radial k r (‖z.2‖ ^ 2 / r ^ 2) :=
    (hc.mul (contDiff_const.mul hden)).add (contDiff_const.sub hc)
  have hw : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin p) => swell z.1 :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
  have hb : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin p) => rise z.1 :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)
  exact (((contDiff_const.sub hw).add (hw.mul hrad)).smul contDiff_snd).prodMk
    ((hb.mul hh).prodMk contDiff_const)

theorem swell_eq_zero_of_rise {s : ℝ} (h : rise s = 0) : swell s = 0 := by
  have hs : ¬0 < 2 * s := fun hs => (Real.smoothTransition.pos_of_pos hs).ne' h
  exact Real.smoothTransition.zero_of_nonpos (by linarith [not_lt.mp hs])

theorem rise_eq_one_of_swell {s : ℝ} (h : swell s ≠ 0) : rise s = 1 := by
  have hs : ¬2 * s - 1 ≤ 0 := fun hs => h (Real.smoothTransition.zero_of_nonpos hs)
  exact Real.smoothTransition.one_of_one_le (by linarith [not_le.mp hs])

theorem radial_pos {k r : ℝ} (hk : 0 < k) (hr : 0 < r) {u : ℝ} (hu : 0 ≤ u) :
    0 < radial k r u := by
  have h₁ : 0 < 2 * (k / r) / (1 + k ^ 2 * u) := by
    have := den_pos k hu
    positivity
  have h₀ := cut_nonneg u
  have h₂ := cut_le_one u
  unfold radial
  rcases h₀.lt_or_eq with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos h h₁) (by linarith)
  · rw [← h]
    norm_num

theorem stretch_pos {k r : ℝ} (hk : 0 < k) (hr : 0 < r) (s : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    0 < stretch k r s u := by
  have h := radial_pos hk hr hu
  have h₀ : 0 ≤ swell s := Real.smoothTransition.nonneg _
  have h₁ : swell s ≤ 1 := Real.smoothTransition.le_one _
  unfold stretch
  rcases h₁.lt_or_eq with hs | hs
  · exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg h₀ h.le)
  · rw [hs]
    simpa using h

theorem radial_of_ge (k r : ℝ) {u : ℝ} (hu : 1 ≤ u) : radial k r u = 1 := by
  simp [radial, cut_of_ge hu]

theorem stretch_of_ge (k r s : ℝ) {u : ℝ} (hu : 1 ≤ u) : stretch k r s u = 1 := by
  simp [stretch, radial_of_ge k r hu]

theorem height_of_ge (k : ℝ) {u : ℝ} (hu : 1 ≤ u) : height k u = 0 := by
  simp [height, cut_of_ge hu]

theorem head_pos (k : ℝ) {u : ℝ} (hu : 0 ≤ u) : 0 < head k u := by
  have := den_pos k hu
  unfold head
  positivity

theorem head_lt_head {k : ℝ} (hk : 0 < k) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    head k v < head k u := by
  unfold head
  have := den_pos k hu
  have : 1 + k ^ 2 * u < 1 + k ^ 2 * v := by
    have := mul_lt_mul_of_pos_left huv (pow_pos hk 2)
    linarith
  gcongr

theorem height_lt_height {k : ℝ} (hk : 0 < k) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hu1 : u < 1) : height k v < height k u := by
  unfold height
  calc cut v * head k v ≤ cut u * head k v :=
        mul_le_mul_of_nonneg_right (antitone_cut huv.le) (head_pos k (hu.trans huv.le)).le
    _ < cut u * head k u := mul_lt_mul_of_pos_left (head_lt_head hk hu huv) (cut_pos hu1)

theorem hasDerivAt_height (k : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (height k)
      (deriv cut u * head k u + cut u * (-(2 * k ^ 2) / (1 + k ^ 2 * u) ^ 2)) u := by
  have hc : HasDerivAt cut (deriv cut u) u :=
    (contDiff_cut.differentiable (by simp) u).hasDerivAt
  have hd : HasDerivAt (fun v => 1 + k ^ 2 * v) (k ^ 2) u := by
    simpa using ((hasDerivAt_id u).const_mul (k ^ 2)).const_add 1
  have hh : HasDerivAt (head k) (-(2 * k ^ 2) / (1 + k ^ 2 * u) ^ 2) u := by
    have h := (HasDerivAt.div (hasDerivAt_const u (2 : ℝ)) hd (den_pos k hu).ne').const_add 2
    refine h.congr_deriv ?_
    ring
  exact hc.mul hh

theorem deriv_height_neg {k : ℝ} (hk : 0 < k) {u : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) :
    deriv (height k) u < 0 := by
  rw [(hasDerivAt_height k hu).deriv]
  have h₁ : deriv cut u * head k u ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg antitone_cut.deriv_nonpos (head_pos k hu).le
  have h₂ : cut u * (-(2 * k ^ 2) / (1 + k ^ 2 * u) ^ 2) < 0 :=
    mul_neg_of_pos_of_neg (cut_pos hu1)
      (div_neg_of_neg_of_pos (by simpa using pow_pos hk 2) (pow_pos (den_pos k hu) 2))
  linarith

theorem hasDerivAt_stretch_of_ge (k r s : ℝ) {u : ℝ} (hu : 1 ≤ u) :
    HasDerivAt (stretch k r s) 0 u := by
  have hc : HasDerivAt cut 0 u := by
    rw [← deriv_cut_of_ge hu]
    exact (contDiff_cut.differentiable (by simp) u).hasDerivAt
  have hd : HasDerivAt (fun v => 1 + k ^ 2 * v) (k ^ 2) u := by
    simpa using ((hasDerivAt_id u).const_mul (k ^ 2)).const_add 1
  have hq := HasDerivAt.div (hasDerivAt_const u (2 * (k / r))) hd
    (den_pos k (zero_le_one.trans hu)).ne'
  have h := (hc.mul hq).add (hc.const_sub 1)
  have h' := (h.const_mul (swell s)).const_add (1 - swell s)
  refine h'.congr_deriv ?_
  rw [cut_of_ge hu]
  ring

variable {p n : ℕ} {k r : ℝ}

theorem profile_of_le (hr : 0 < r) (s : ℝ) {x : EuclideanSpace ℝ (Fin p)} (hx : r ≤ ‖x‖) :
    profile n k r (s, x) = (x, 0, 0) := by
  have hu : 1 ≤ ‖x‖ ^ 2 / r ^ 2 := by
    rw [le_div_iff₀ (pow_pos hr 2), one_mul]
    exact pow_le_pow_left₀ hr.le hx 2
  simp [profile, stretch_of_ge k r s hu, height_of_ge k hu]

theorem profile_zero (x : EuclideanSpace ℝ (Fin p)) : profile n k r (0, x) = (x, 0, 0) := by
  have h₁ : rise 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  simp [profile, stretch, swell_eq_zero_of_rise h₁, h₁]

theorem profile_eq_of_snd_fst (s : ℝ) (x : EuclideanSpace ℝ (Fin p))
    (h : (profile n k r (s, x)).2.1 = 0) : profile n k r (s, x) = (x, 0, 0) := by
  have h' : rise s * height k (‖x‖ ^ 2 / r ^ 2) = 0 := h
  have hu : 0 ≤ ‖x‖ ^ 2 / r ^ 2 := by positivity
  have ha : stretch k r s (‖x‖ ^ 2 / r ^ 2) = 1 := by
    rcases mul_eq_zero.mp h' with h₁ | h₁
    · simp [stretch, swell_eq_zero_of_rise h₁]
    · refine stretch_of_ge k r s (not_lt.mp fun hlt => ?_)
      exact (mul_pos (cut_pos hlt) (head_pos k hu)).ne' h₁
  refine Prod.ext ?_ (Prod.ext h rfl)
  change stretch k r s (‖x‖ ^ 2 / r ^ 2) • x = x
  rw [ha, one_smul]

theorem profile_one (hr : 0 < r) {x : EuclideanSpace ℝ (Fin p)} (hx : ‖x‖ ≤ r / 2) :
    profile n k r (1, x) = discPoint n ((k / r) • x) := by
  have hu : ‖x‖ ^ 2 / r ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (pow_pos hr 2)]
    have := pow_le_pow_left₀ (norm_nonneg x) hx 2
    linarith [this]
  have h₁ : rise 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have h₂ : swell 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have hy : ‖(k / r) • x‖ ^ 2 = k ^ 2 * (‖x‖ ^ 2 / r ^ 2) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · change stretch k r 1 (‖x‖ ^ 2 / r ^ 2) • x = (2 / (1 + ‖(k / r) • x‖ ^ 2)) • (k / r) • x
    rw [hy, smul_smul]
    congr 1
    simp only [stretch, radial, h₂, cut_of_le hu]
    ring
  · change rise 1 * height k (‖x‖ ^ 2 / r ^ 2) = 2 + 2 / (1 + ‖(k / r) • x‖ ^ 2)
    rw [hy, h₁, height, cut_of_le hu, head, one_mul, one_mul]

theorem injective_profile (hk : 0 < k) (hr : 0 < r) (s : ℝ) :
    Injective fun x : EuclideanSpace ℝ (Fin p) => profile n k r (s, x) := by
  intro x y h
  have h₁ : stretch k r s (‖x‖ ^ 2 / r ^ 2) • x = stretch k r s (‖y‖ ^ 2 / r ^ 2) • y :=
    congrArg Prod.fst h
  have h₂ : rise s * height k (‖x‖ ^ 2 / r ^ 2) = rise s * height k (‖y‖ ^ 2 / r ^ 2) :=
    congrArg (fun q => q.2.1) h
  have hx : 0 ≤ ‖x‖ ^ 2 / r ^ 2 := by positivity
  have hy : 0 ≤ ‖y‖ ^ 2 / r ^ 2 := by positivity
  by_cases hs : rise s = 0
  · simpa [stretch, swell_eq_zero_of_rise hs] using h₁
  have h₃ := mul_left_cancel₀ hs h₂
  by_cases hboth : 1 ≤ ‖x‖ ^ 2 / r ^ 2 ∧ 1 ≤ ‖y‖ ^ 2 / r ^ 2
  · rwa [stretch_of_ge k r s hboth.1, stretch_of_ge k r s hboth.2, one_smul, one_smul] at h₁
  have hlt : ‖x‖ ^ 2 / r ^ 2 < 1 ∨ ‖y‖ ^ 2 / r ^ 2 < 1 := by
    by_contra h
    rw [not_or, not_lt, not_lt] at h
    exact hboth h
  have hu : ‖x‖ ^ 2 / r ^ 2 = ‖y‖ ^ 2 / r ^ 2 := by
    rcases lt_trichotomy (‖x‖ ^ 2 / r ^ 2) (‖y‖ ^ 2 / r ^ 2) with huv | huv | huv
    · exact absurd h₃ (height_lt_height hk hx huv (hlt.elim id fun h => huv.trans h)).ne'
    · exact huv
    · exact absurd h₃ (height_lt_height hk hy huv (hlt.elim (fun h => huv.trans h) id)).ne
  rw [hu] at h₁
  exact smul_right_injective _ (stretch_pos hk hr s hy).ne' h₁

theorem injective_fderiv_profile (hk : 0 < k) (hr : 0 < r) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    Injective (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin p) => profile n k r (s, x)) x) := by
  set u := ‖x‖ ^ 2 / r ^ 2 with hu
  have hu0 : 0 ≤ u := by positivity
  have hsq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin p) => ‖x‖ ^ 2 / r ^ 2)
      ((r ^ 2)⁻¹ • (2 • innerSL ℝ x)) x := by
    have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.mul_const (r ^ 2)⁻¹
    simpa only [div_eq_mul_inv] using h
  have hstretch : DifferentiableAt ℝ (stretch k r s) u := by
    have hc : DifferentiableAt ℝ cut u := contDiff_cut.differentiable (by simp) u
    have hd : DifferentiableAt ℝ (fun w : ℝ => 1 + k ^ 2 * w) u :=
      (differentiableAt_id.const_mul _).const_add _
    have hq : DifferentiableAt ℝ (fun w : ℝ => 2 * (k / r) / (1 + k ^ 2 * w)) u :=
      DifferentiableAt.fun_div (differentiableAt_const _) hd (den_pos k hu0).ne'
    exact (((hc.mul hq).add (hc.const_sub 1)).const_mul (swell s)).const_add (1 - swell s)
  have ha := hstretch.hasDerivAt.comp_hasFDerivAt x hsq
  have hb := (((hasDerivAt_height k hu0).differentiableAt.hasDerivAt).comp_hasFDerivAt x
    hsq).const_mul (rise s)
  have h := (ha.smul (hasFDerivAt_id x)).prodMk
    (hb.prodMk (hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin n)) x))
  have h' : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin p) => profile n k r (s, x)) _ x := h
  rw [h'.fderiv]
  refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
  have h₁ : stretch k r s u • v +
      (deriv (stretch k r s) u * ((r ^ 2)⁻¹ * (2 * ⟪x, v⟫))) • x = 0 := by
    have := congrArg Prod.fst hv
    simpa [innerSL_apply_apply, two_smul, two_mul, mul_add, ← hu] using this
  have h₂ : rise s * (deriv (height k) u * ((r ^ 2)⁻¹ * (2 * ⟪x, v⟫))) = 0 := by
    have := congrArg (fun q => q.2.1) hv
    simpa [innerSL_apply_apply, two_smul, two_mul, mul_add, ← hu] using this
  have hpos := stretch_pos hk hr s hu0
  have key : deriv (stretch k r s) u * ((r ^ 2)⁻¹ * (2 * ⟪x, v⟫)) = 0 := by
    by_cases hs : rise s = 0
    · have : stretch k r s = fun _ => 1 := funext fun w => by
        simp [stretch, swell_eq_zero_of_rise hs]
      rw [this, deriv_const, zero_mul]
    by_cases hu1 : u < 1
    · have h₃ := (mul_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left hs)).resolve_left
        (deriv_height_neg hk hu0 hu1).ne
      rw [h₃, mul_zero]
    · rw [(hasDerivAt_stretch_of_ge k r s (not_lt.mp hu1)).deriv, zero_mul]
  rw [key, zero_smul, add_zero] at h₁
  exact (smul_eq_zero.mp h₁).resolve_left hpos.ne'

theorem profile_cases (hk : 0 < k) (hr : 0 < r) (s : ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    profile n k r (s, x) = (x, 0, 0) ∨
      (‖(profile n k r (s, x)).1‖ ≤ max r (4 / k) ∧
        (profile n k r (s, x)).2.1 ∈ Icc (0 : ℝ) 4) ∨
      profile n k r (s, x) ∈ disc p n := by
  rcases le_or_gt r ‖x‖ with hx | hx
  · exact Or.inl (profile_of_le hr s hx)
  refine Or.inr ?_
  set u := ‖x‖ ^ 2 / r ^ 2 with hu
  have hu0 : 0 ≤ u := by positivity
  have hb₀ : 0 ≤ rise s := Real.smoothTransition.nonneg _
  have hb₁ : rise s ≤ 1 := Real.smoothTransition.le_one _
  have hw₀ : 0 ≤ swell s := Real.smoothTransition.nonneg _
  have hw₁ : swell s ≤ 1 := Real.smoothTransition.le_one _
  have hhead : head k u ≤ 4 := by
    have h : 2 / (1 + k ^ 2 * u) ≤ 2 := by
      rw [div_le_iff₀ (den_pos k hu0)]
      nlinarith [mul_nonneg (sq_nonneg k) hu0]
    unfold head
    linarith
  have hh₀ : 0 ≤ height k u := mul_nonneg (cut_nonneg u) (head_pos k hu0).le
  have hh₄ : height k u ≤ 4 :=
    (mul_le_of_le_one_left (head_pos k hu0).le (cut_le_one u)).trans hhead
  have ht : (profile n k r (s, x)).2.1 ∈ Icc (0 : ℝ) 4 :=
    ⟨mul_nonneg hb₀ hh₀, (mul_le_of_le_one_left hh₀ hb₁).trans hh₄⟩
  have hnorm : ‖(profile n k r (s, x)).1‖ = stretch k r s u * ‖x‖ := by
    change ‖stretch k r s u • x‖ = _
    rw [norm_smul, Real.norm_of_nonneg (stretch_pos hk hr s hu0).le]
  have hmix : ∀ a b M : ℝ, a ≤ M → b ≤ M → (1 - swell s) * a + swell s * b ≤ M := by
    intro a b M ha hb
    nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hw₁),
      mul_le_mul_of_nonneg_left hb hw₀]
  have hsplit : stretch k r s u * ‖x‖ =
      (1 - swell s) * ‖x‖ + swell s * (radial k r u * ‖x‖) := by
    unfold stretch
    ring
  set A := 2 * (k / r) / (1 + k ^ 2 * u) with hA
  have hA0 : 0 ≤ A := by
    have := den_pos k hu0
    positivity
  rcases le_or_gt u (1 / 4) with hu4 | hu4
  · have hrad : radial k r u = A := by simp [radial, cut_of_le hu4, hA]
    rcases le_or_gt (A * ‖x‖) r with hAx | hAx
    · refine Or.inl ⟨?_, ht⟩
      rw [hnorm, hsplit, hrad]
      exact (hmix _ _ r hx.le hAx).trans (le_max_left _ _)
    by_cases hw : swell s = 0
    · refine Or.inl ⟨?_, ht⟩
      rw [hnorm, hsplit, hw]
      simp only [sub_zero, one_mul, zero_mul, add_zero]
      exact hx.le.trans (le_max_left _ _)
    refine Or.inr ⟨rfl, ?_⟩
    have hy : ‖(profile n k r (s, x)).1‖ ≤ A * ‖x‖ := by
      rw [hnorm, hsplit, hrad]
      exact hmix _ _ _ (hx.le.trans hAx.le) le_rfl
    have htv : (profile n k r (s, x)).2.1 = 2 + 2 / (1 + k ^ 2 * u) := by
      change rise s * height k u = _
      rw [rise_eq_one_of_swell hw, height, cut_of_le hu4, head, one_mul, one_mul]
    have hsq : (A * ‖x‖) ^ 2 = (2 / (1 + k ^ 2 * u)) ^ 2 * (k ^ 2 * u) := by
      have h : ‖x‖ ^ 2 = r ^ 2 * u := by
        rw [hu]
        field_simp
      have := den_pos k hu0
      rw [hA, mul_pow, h]
      field_simp
    have := pow_le_pow_left₀ (norm_nonneg _) hy 2
    rw [htv]
    rw [hsq] at this
    linarith [sq_add_sq_discPoint (k ^ 2 * u) (by positivity)]
  · refine Or.inl ⟨?_, ht⟩
    rw [hnorm, hsplit]
    refine hmix _ _ _ (hx.le.trans (le_max_left _ _)) ?_
    have hmain : A * ‖x‖ ≤ 4 / k := by
      have hden := den_pos k hu0
      have hkey : 2 * (k / r) * ‖x‖ * k ≤ 4 * (1 + k ^ 2 * u) := by
        have h₁ : k ^ 2 * u = (k * (‖x‖ / r)) ^ 2 := by
          rw [hu]
          ring
        have h₂ : 1 / 2 ≤ ‖x‖ / r := by
          have h : (1 / 2 : ℝ) ^ 2 < (‖x‖ / r) ^ 2 := by
            rw [div_pow ‖x‖, ← hu]
            linarith
          exact (lt_of_pow_lt_pow_left₀ 2 (by positivity) h).le
        have h₃ : 2 * (k / r) * ‖x‖ * k = 2 * k ^ 2 * (‖x‖ / r) := by ring
        rw [h₃, h₁]
        have h₄ : k ^ 2 * (‖x‖ / r) ≤ 2 * (k * (‖x‖ / r)) ^ 2 := by
          have : k ^ 2 * (‖x‖ / r) * 1 ≤ k ^ 2 * (‖x‖ / r) * (2 * (‖x‖ / r)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          nlinarith [this]
        nlinarith [h₄, sq_nonneg (k * (‖x‖ / r))]
      rw [le_div_iff₀ hk, hA, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hden]
      exact hkey
    have hrad : radial k r u * ‖x‖ = cut u * (A * ‖x‖) + (1 - cut u) * ‖x‖ := by
      unfold radial
      rw [← hA]
      ring
    rw [hrad]
    have h₀ := cut_nonneg u
    have h₁ := cut_le_one u
    nlinarith [mul_le_mul_of_nonneg_left (hmain.trans (le_max_right r _)) h₀,
      mul_le_mul_of_nonneg_left (hx.le.trans (le_max_left r (4 / k))) (sub_nonneg.mpr h₁)]

theorem profile_neck (hk : 0 < k) (hr : 0 < r) {x : EuclideanSpace ℝ (Fin p)} (hx : r / 2 ≤ ‖x‖)
    (hx' : ‖x‖ ≤ r) :
    ‖(profile n k r (1, x)).1‖ ≤ max r (4 / k) ∧
      (profile n k r (1, x)).2.1 ∈ Icc (0 : ℝ) (2 + 8 / k ^ 2) := by
  set u := ‖x‖ ^ 2 / r ^ 2 with hu
  have hu0 : 0 ≤ u := by positivity
  have hu4 : 1 / 4 ≤ u := by
    rw [hu, le_div_iff₀ (pow_pos hr 2)]
    have := pow_le_pow_left₀ (by positivity) hx 2
    linarith [this]
  have h₁ : rise 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have h₂ : swell 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have htv : (profile n k r (1, x)).2.1 = height k u := by
    change rise 1 * height k u = _
    rw [h₁, one_mul]
  have hhead : head k u ≤ 2 + 8 / k ^ 2 := by
    have h : 2 / (1 + k ^ 2 * u) ≤ 8 / k ^ 2 := by
      rw [div_le_div_iff₀ (den_pos k hu0) (pow_pos hk 2)]
      nlinarith [mul_le_mul_of_nonneg_left hu4 (sq_nonneg k)]
    unfold head
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rcases profile_cases (n := n) hk hr 1 x with h | h | h
    · rw [h]
      exact hx'.trans (le_max_left _ _)
    · exact h.1
    · have hn : ‖(profile n k r (1, x)).1‖ = radial k r u * ‖x‖ := by
        change ‖stretch k r 1 u • x‖ = _
        rw [norm_smul, Real.norm_of_nonneg (stretch_pos hk hr 1 hu0).le, stretch, h₂, sub_self,
          zero_add, one_mul]
      rw [hn]
      have hmain : 2 * (k / r) / (1 + k ^ 2 * u) * ‖x‖ ≤ 4 / k := by
        have hkx : ‖x‖ / r * (‖x‖ / r) = u := by
          rw [hu]
          ring
        have h₃ : 1 / 2 ≤ ‖x‖ / r := by
          rw [le_div_iff₀ hr]
          linarith
        rw [le_div_iff₀ hk, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (den_pos k hu0)]
        have h₄ : 2 * (k / r) * ‖x‖ * k = 2 * k ^ 2 * (‖x‖ / r) := by ring
        have h₅ : ‖x‖ / r ≤ 2 * u := by
          rw [← hkx]
          nlinarith [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ ‖x‖ / r by positivity)]
        rw [h₄]
        nlinarith [mul_le_mul_of_nonneg_left h₅ (sq_nonneg k), mul_nonneg (sq_nonneg k) hu0]
      have hrad : radial k r u * ‖x‖ =
          cut u * (2 * (k / r) / (1 + k ^ 2 * u) * ‖x‖) + (1 - cut u) * ‖x‖ := by
        unfold radial
        ring
      rw [hrad]
      have h₀ := cut_nonneg u
      have h₃ := cut_le_one u
      nlinarith [mul_le_mul_of_nonneg_left (hmain.trans (le_max_right r _)) h₀,
        mul_le_mul_of_nonneg_left (hx'.trans (le_max_left r (4 / k))) (sub_nonneg.mpr h₃)]
  · rw [htv]
    exact mul_nonneg (cut_nonneg u) (head_pos k hu0).le
  · rw [htv]
    exact (mul_le_of_le_one_left (head_pos k hu0).le (cut_le_one u)).trans hhead

end Novikov.SmoothCobordism.SphereSum
