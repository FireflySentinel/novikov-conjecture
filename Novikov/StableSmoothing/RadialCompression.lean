module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped ContDiff

namespace Novikov.StableSmoothing

def profileCut (t : ℝ) : ℝ := Real.smoothTransition (4 * t - 2)

theorem contDiff_profileCut : ContDiff ℝ ∞ profileCut :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem profileCut_of_le {t : ℝ} (h : t ≤ 1/2) : profileCut t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem profileCut_of_ge {t : ℝ} (h : 3/4 ≤ t) : profileCut t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

def profileSlope (t : ℝ) : ℝ := (1 - profileCut t) + profileCut t * (8 * (1 + t ^ 2))⁻¹

theorem contDiff_profileSlope : ContDiff ℝ ∞ profileSlope := by
  refine (contDiff_const.sub contDiff_profileCut).add (contDiff_profileCut.mul ?_)
  refine (contDiff_const.mul (contDiff_const.add (contDiff_id.pow 2))).inv fun t => ?_
  have : (0:ℝ) < 1 + t ^ 2 := by positivity
  exact (mul_pos (by norm_num) this).ne'

theorem profileSlope_pos (t : ℝ) : 0 < profileSlope t := by
  have h0 : 0 ≤ profileCut t := Real.smoothTransition.nonneg _
  have h1 : profileCut t ≤ 1 := Real.smoothTransition.le_one _
  have h2 : 0 < (8 * (1 + t ^ 2))⁻¹ := by positivity
  rcases h1.lt_or_eq with h | h
  · exact add_pos_of_pos_of_nonneg (sub_pos.mpr h) (mul_nonneg h0 h2.le)
  · change 0 < (1 - profileCut t) + profileCut t * _
    rw [h,sub_self,zero_add,one_mul]
    exact h2

def profile (s : ℝ) : ℝ := ∫ t in (0:ℝ)..s, profileSlope t

theorem hasDerivAt_profile (s : ℝ) : HasDerivAt profile (profileSlope s) s :=
  contDiff_profileSlope.continuous.integral_hasStrictDerivAt 0 s |>.hasDerivAt

theorem contDiff_profile : ContDiff ℝ ∞ profile := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun s => (hasDerivAt_profile s).differentiableAt,?_⟩
  have h : deriv profile = profileSlope := funext fun s => (hasDerivAt_profile s).deriv
  rw [h]
  exact contDiff_profileSlope

theorem strictMono_profile : StrictMono profile :=
  strictMono_of_hasDerivAt_pos hasDerivAt_profile profileSlope_pos

theorem profile_of_le {s : ℝ} (h : s ≤ 1/2) : profile s = s := by
  have e : EqOn profileSlope (fun _ => 1) (uIcc 0 s) := fun t ht => by
    have ht2 : t ≤ 1/2 := by
      rcases mem_uIcc.mp ht with h1 | h1
      · exact h1.2.trans h
      · exact h1.2.trans (by norm_num)
    change (1 - profileCut t) + profileCut t * _ = 1
    rw [profileCut_of_le ht2,sub_zero,zero_mul,add_zero]
  change (∫ t in (0:ℝ)..s, profileSlope t) = s
  rw [integral_congr e,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one]

theorem profile_lt_one (s : ℝ) : profile s < 1 := by
  have hbound (b : ℝ) (hb : 3/4 ≤ b) : profile b ≤ 11/12 := by
    have hc := contDiff_profileSlope.continuous
    have hsplit : profile b = (∫ t in (0:ℝ)..(3/4), profileSlope t) +
        ∫ t in (3/4:ℝ)..b, profileSlope t :=
      (integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _)).symm
    have hinv : Continuous fun t : ℝ => (8 * t ^ 2 + 8 : ℝ)⁻¹ :=
      ((continuous_const.mul (continuous_id.pow 2)).add continuous_const).inv₀ fun t => by
        have : (0:ℝ) < 8 * t ^ 2 + 8 := by positivity
        exact this.ne'
    have h1 : (∫ t in (0:ℝ)..(3/4), profileSlope t) ≤ ∫ _t in (0:ℝ)..(3/4), (1:ℝ) := by
      refine integral_mono_on (by norm_num) (hc.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) fun t _ => ?_
      have h0 : 0 ≤ profileCut t := Real.smoothTransition.nonneg _
      have h2 : (8 * (1 + t ^ 2))⁻¹ ≤ 1 := by
        refine inv_le_one_of_one_le₀ ?_
        nlinarith [sq_nonneg t]
      have h3 := mul_le_mul_of_nonneg_left h2 h0
      change (1 - profileCut t) + profileCut t * _ ≤ 1
      linarith
    have h2 : (∫ t in (3/4:ℝ)..b, profileSlope t) ≤
        ∫ t in (3/4:ℝ)..b, (8 * t ^ 2)⁻¹ := by
      refine integral_mono_on hb (hc.intervalIntegrable _ _) ?_ fun t ht => ?_
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hb]
        refine (continuousOn_const.mul (continuousOn_id.pow 2)).inv₀ fun t ht => ?_
        have : (0:ℝ) < t := lt_of_lt_of_le (by norm_num) ht.1
        exact (mul_pos (by norm_num) (pow_pos this 2)).ne'
      · have h3 : (0:ℝ) < t := lt_of_lt_of_le (by norm_num) ht.1
        change (1 - profileCut t) + profileCut t * _ ≤ _
        rw [profileCut_of_ge ht.1,sub_self,zero_add,one_mul]
        refine inv_anti₀ (mul_pos (by norm_num) (pow_pos h3 2)) ?_
        linarith
    have h3 : (∫ t in (3/4:ℝ)..b, (8 * t ^ 2)⁻¹) = (8 * (3/4))⁻¹ - (8 * b)⁻¹ := by
      have hd (t : ℝ) (ht : t ∈ uIcc (3/4:ℝ) b) :
          HasDerivAt (fun t : ℝ => -(8 * t)⁻¹) ((8 * t ^ 2)⁻¹) t := by
        rw [uIcc_of_le hb] at ht
        have h4 : (0:ℝ) < t := lt_of_lt_of_le (by norm_num) ht.1
        have h5 := HasDerivAt.neg (HasDerivAt.inv (HasDerivAt.const_mul (8:ℝ) (hasDerivAt_id t))
          (mul_pos (by norm_num : (0:ℝ) < 8) h4).ne')
        refine h5.congr_deriv ?_
        simp only [id_eq]
        field_simp
      rw [integral_eq_sub_of_hasDerivAt hd]
      · ring
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hb]
        refine (continuousOn_const.mul (continuousOn_id.pow 2)).inv₀ fun t ht => ?_
        have : (0:ℝ) < t := lt_of_lt_of_le (by norm_num) ht.1
        exact (mul_pos (by norm_num) (pow_pos this 2)).ne'
    have h4 : (0:ℝ) ≤ (8 * b)⁻¹ := by
      have : (0:ℝ) < b := lt_of_lt_of_le (by norm_num) hb
      positivity
    rw [hsplit]
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] at h1
    have h5 : ((8:ℝ) * (3/4))⁻¹ = 1/6 := by norm_num
    rw [h3,h5] at h2
    linarith
  have h := (strictMono_profile.monotone (le_max_left s (3/4))).trans
    (hbound _ (le_max_right _ _))
  linarith

def profileBound : ℝ := ⨆ s, profile s

theorem bddAbove_profile : BddAbove (range profile) :=
  ⟨1,by
    rintro _ ⟨s,rfl⟩
    exact (profile_lt_one s).le⟩

theorem profile_lt_bound (s : ℝ) : profile s < profileBound :=
  (strictMono_profile (lt_add_one s)).trans_le (le_ciSup bddAbove_profile (s+1))

theorem profileBound_le_one : profileBound ≤ 1 := ciSup_le fun s => (profile_lt_one s).le

theorem exists_profile_eq {w : ℝ} (h0 : 0 ≤ w) (h : w < profileBound) :
    ∃ s, 0 ≤ s ∧ profile s = w := by
  obtain ⟨b,hb⟩ := exists_lt_of_lt_ciSup h
  have h00 : profile 0 = 0 := profile_of_le (by norm_num)
  have hb0 : 0 ≤ b := by
    refine le_of_lt (strictMono_profile.lt_iff_lt.mp ?_)
    rw [h00]
    exact lt_of_le_of_lt h0 hb
  obtain ⟨s,hs,e⟩ := intermediate_value_Icc hb0 contDiff_profile.continuous.continuousOn
    ⟨by rwa [h00],hb.le⟩
  exact ⟨s,hs.1,e⟩

def profileInv (w : ℝ) : ℝ := Function.invFun profile w

theorem profileInv_profile (s : ℝ) : profileInv (profile s) = s :=
  Function.leftInverse_invFun strictMono_profile.injective s

theorem profile_profileInv {w : ℝ} (h0 : 0 ≤ w) (h : w < profileBound) :
    profile (profileInv w) = w := by
  obtain ⟨s,_,e⟩ := exists_profile_eq h0 h
  exact Function.invFun_eq ⟨s,e⟩

theorem profileInv_of_le {w : ℝ} (h : w ≤ 1/2) : profileInv w = w := by
  conv_lhs => rw [←profile_of_le h]
  exact profileInv_profile w

theorem contDiffAt_profileInv {w : ℝ} (h0 : 0 < w) (h : w < profileBound) :
    ContDiffAt ℝ ∞ profileInv w := by
  have hd (s : ℝ) : HasStrictDerivAt profile (profileSlope s) s :=
    contDiff_profileSlope.continuous.integral_hasStrictDerivAt 0 s
  have hs := profile_profileInv h0.le h
  set s := profileInv w with hsdef
  have hne := (profileSlope_pos s).ne'
  have hf := HasStrictDerivAt.hasStrictFDerivAt_equiv (hd s) hne
  let e := hf.toOpenPartialHomeomorph profile
  have hse : s ∈ e.source := hf.mem_toOpenPartialHomeomorph_source
  have hwe : w ∈ e.target := hs ▸ e.map_source hse
  have hsymm : e.symm w = s := by
    rw [←hs]
    exact e.left_inv hse
  have hc : ContDiffAt ℝ ∞ e.symm w := by
    refine e.contDiffAt_symm hwe (f₀' := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hne))
      ?_ ?_
    · rw [hsymm]
      exact hf.hasFDerivAt
    · rw [hsymm]
      exact contDiff_profile.contDiffAt
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [e.open_target.mem_nhds hwe] with y hy
  have h1 : profile (e.symm y) = y := e.right_inv hy
  conv_lhs => rw [←h1]
  exact profileInv_profile _

def radialFactor (t : ℝ) : ℝ := if t < 1/4 then 1 else profile (Real.sqrt t) / Real.sqrt t

theorem contDiff_radialFactor : ContDiff ℝ ∞ radialFactor := by
  refine contDiff_iff_contDiffAt.mpr fun t => ?_
  by_cases h : t < 1/4
  · refine (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds h] with u hu
    exact ite_eq_left hu
  · have ht : 0 < t := lt_of_lt_of_le (by norm_num) (not_lt.mp h)
    have h1 : ContDiffAt ℝ ∞ (fun u => profile (Real.sqrt u) / Real.sqrt u) t :=
      (contDiff_profile.contDiffAt.comp t (Real.contDiffAt_sqrt ht.ne')).div
        (Real.contDiffAt_sqrt ht.ne') (Real.sqrt_pos.mpr ht).ne'
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
    by_cases h2 : u < 1/4
    · have h3 : Real.sqrt u ≤ 1/2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        linarith
      change radialFactor u = _
      rw [radialFactor,ite_eq_left h2,profile_of_le h3,div_self (Real.sqrt_pos.mpr hu).ne']
    · exact ite_eq_right h2

def inverseFactor (t : ℝ) : ℝ := if t < 1/4 then 1 else profileInv (Real.sqrt t) / Real.sqrt t

theorem contDiffAt_inverseFactor {t : ℝ} (ht : Real.sqrt t < profileBound) :
    ContDiffAt ℝ ∞ inverseFactor t := by
  by_cases h : t < 1/4
  · refine (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds h] with u hu
    exact ite_eq_left hu
  · have h0 : 0 < t := lt_of_lt_of_le (by norm_num) (not_lt.mp h)
    have h1 : ContDiffAt ℝ ∞ (fun u => profileInv (Real.sqrt u) / Real.sqrt u) t :=
      ((contDiffAt_profileInv (Real.sqrt_pos.mpr h0) ht).comp t
        (Real.contDiffAt_sqrt h0.ne')).div (Real.contDiffAt_sqrt h0.ne')
        (Real.sqrt_pos.mpr h0).ne'
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds h0] with u hu
    by_cases h2 : u < 1/4
    · have h3 : Real.sqrt u ≤ 1/2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        linarith
      change inverseFactor u = _
      rw [inverseFactor,ite_eq_left h2,profileInv_of_le h3,div_self (Real.sqrt_pos.mpr hu).ne']
    · exact ite_eq_right h2

variable {d : ℕ}

def squareNorm (v : Fin d → ℝ) : ℝ := ∑ i, v i ^ 2

theorem contDiff_squareNorm : ContDiff ℝ ∞ (squareNorm (d := d)) :=
  ContDiff.sum fun i _ => (contDiff_pi.mp contDiff_id i).pow 2

theorem squareNorm_nonneg (v : Fin d → ℝ) : 0 ≤ squareNorm v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem squareNorm_smul (c : ℝ) (v : Fin d → ℝ) : squareNorm (c • v) = c ^ 2 * squareNorm v := by
  simp only [squareNorm,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

theorem norm_le_sqrt_squareNorm (v : Fin d → ℝ) : ‖v‖ ≤ Real.sqrt (squareNorm v) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
  refine Real.abs_le_sqrt ?_
  exact Finset.single_le_sum (f := fun j => v j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

def compress (r : ℝ) (v : Fin d → ℝ) : Fin d → ℝ := radialFactor (squareNorm v / r ^ 2) • v

def expand (r : ℝ) (w : Fin d → ℝ) : Fin d → ℝ := inverseFactor (squareNorm w / r ^ 2) • w

theorem sqrt_squareNorm_div {r : ℝ} (hr : 0 < r) (v : Fin d → ℝ) :
    Real.sqrt (squareNorm v / r ^ 2) = Real.sqrt (squareNorm v) / r := by
  rw [Real.sqrt_div (squareNorm_nonneg v),Real.sqrt_sq hr.le]

theorem compress_of_small {r : ℝ} (hr : 0 < r) {v : Fin d → ℝ}
    (hv : Real.sqrt (squareNorm v) < r/2) : compress r v = v := by
  have h : squareNorm v / r ^ 2 < 1/4 := by
    rw [div_lt_iff₀ (pow_pos hr 2)]
    have h1 := Real.sq_sqrt (squareNorm_nonneg v)
    nlinarith [Real.sqrt_nonneg (squareNorm v)]
  change radialFactor (squareNorm v / r ^ 2) • v = v
  rw [radialFactor,ite_eq_left h,one_smul]

theorem sqrt_squareNorm_compress {r : ℝ} (hr : 0 < r) (v : Fin d → ℝ) :
    Real.sqrt (squareNorm (compress r v)) = r * profile (Real.sqrt (squareNorm v) / r) := by
  set s := Real.sqrt (squareNorm v) / r with hs
  have hs0 : 0 ≤ s := div_nonneg (Real.sqrt_nonneg _) hr.le
  have hrf : radialFactor (squareNorm v / r ^ 2) * s = profile s := by
    by_cases h : squareNorm v / r ^ 2 < 1/4
    · have h1 : s ≤ 1/2 := by
        rw [hs,←sqrt_squareNorm_div hr,Real.sqrt_le_left (by norm_num)]
        linarith
      rw [radialFactor,ite_eq_left h,one_mul,profile_of_le h1]
    · have h0 : 0 < squareNorm v / r ^ 2 := lt_of_lt_of_le (by norm_num) (not_lt.mp h)
      have h1 : 0 < s := by
        rw [hs,←sqrt_squareNorm_div hr]
        exact Real.sqrt_pos.mpr h0
      rw [radialFactor,ite_eq_right h,sqrt_squareNorm_div hr,←hs,div_mul_cancel₀ _ h1.ne']
  have hrf0 : 0 ≤ radialFactor (squareNorm v / r ^ 2) := by
    change 0 ≤ if squareNorm v / r ^ 2 < 1/4 then (1:ℝ) else _
    split_ifs
    · exact zero_le_one
    · refine div_nonneg ?_ (Real.sqrt_nonneg _)
      have h00 : profile 0 = 0 := profile_of_le (by norm_num)
      rw [←h00]
      exact strictMono_profile.monotone (Real.sqrt_nonneg _)
  change Real.sqrt (squareNorm (radialFactor _ • v)) = _
  rw [squareNorm_smul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hrf0,←hrf,hs]
  field_simp

theorem sqrt_squareNorm_compress_lt {r : ℝ} (hr : 0 < r) (v : Fin d → ℝ) :
    Real.sqrt (squareNorm (compress r v)) < r * profileBound := by
  rw [sqrt_squareNorm_compress hr]
  exact mul_lt_mul_of_pos_left (profile_lt_bound _) hr

theorem expand_compress {r : ℝ} (hr : 0 < r) (v : Fin d → ℝ) : expand r (compress r v) = v := by
  set s := Real.sqrt (squareNorm v) / r with hs
  have hc : Real.sqrt (squareNorm (compress r v) / r ^ 2) = profile s := by
    rw [sqrt_squareNorm_div hr,sqrt_squareNorm_compress hr,←hs]
    field_simp
  by_cases h : squareNorm (compress r v) / r ^ 2 < 1/4
  · have h1 : profile s ≤ 1/2 := by
      rw [←hc,Real.sqrt_le_left (by norm_num)]
      linarith
    have h2 : s ≤ 1/2 := by
      refine strictMono_profile.le_iff_le.mp ?_
      rwa [profile_of_le le_rfl]
    have h3 : compress r v = v := by
      have h4 : squareNorm v / r ^ 2 ≤ 1/4 := by
        have h5 : Real.sqrt (squareNorm v / r ^ 2) ≤ 1/2 := by rwa [sqrt_squareNorm_div hr,←hs]
        rw [Real.sqrt_le_left (by norm_num)] at h5
        linarith
      rcases h4.lt_or_eq with h5 | h5
      · change radialFactor (squareNorm v / r ^ 2) • v = v
        rw [radialFactor,ite_eq_left h5,one_smul]
      · have h6 : Real.sqrt (squareNorm v / r ^ 2) = 1/2 := by
          rw [h5,show (1/4:ℝ) = (1/2) ^ 2 by norm_num,Real.sqrt_sq (by norm_num)]
        change radialFactor (squareNorm v / r ^ 2) • v = v
        rw [radialFactor,ite_eq_right (by rw [h5]; norm_num),h6,profile_of_le le_rfl,
          div_self (by norm_num),one_smul]
    change inverseFactor (squareNorm (compress r v) / r ^ 2) • compress r v = v
    rw [inverseFactor,ite_eq_left h,one_smul,h3]
  · have h0 : 0 < squareNorm (compress r v) / r ^ 2 := lt_of_lt_of_le (by norm_num) (not_lt.mp h)
    have h1 : 0 < profile s := by
      rw [←hc]
      exact Real.sqrt_pos.mpr h0
    have h00 : profile 0 = 0 := profile_of_le (by norm_num)
    have h2 : 0 < s := strictMono_profile.lt_iff_lt.mp (by rwa [h00])
    have h3 : radialFactor (squareNorm v / r ^ 2) = profile s / s := by
      by_cases h4 : squareNorm v / r ^ 2 < 1/4
      · have h5 : s ≤ 1/2 := by
          rw [hs,←sqrt_squareNorm_div hr,Real.sqrt_le_left (by norm_num)]
          linarith
        rw [radialFactor,ite_eq_left h4,profile_of_le h5,div_self h2.ne']
      · rw [radialFactor,ite_eq_right h4,sqrt_squareNorm_div hr,←hs]
    change inverseFactor (squareNorm (compress r v) / r ^ 2) • compress r v = v
    rw [inverseFactor,ite_eq_right h,hc,profileInv_profile]
    change (s / profile s) • (radialFactor (squareNorm v / r ^ 2) • v) = v
    rw [h3,smul_smul,div_mul_div_cancel₀ h1.ne',div_self h2.ne',one_smul]

theorem compress_expand {r : ℝ} (hr : 0 < r) {w : Fin d → ℝ}
    (hw : Real.sqrt (squareNorm w) < r * profileBound) : compress r (expand r w) = w := by
  set u := Real.sqrt (squareNorm w) / r with hu
  have hu0 : 0 ≤ u := div_nonneg (Real.sqrt_nonneg _) hr.le
  have huB : u < profileBound := by
    rw [hu,div_lt_iff₀ hr,mul_comm]
    exact hw
  have h := profile_profileInv hu0 huB
  set s := profileInv u with hs
  have h00 : profile 0 = 0 := profile_of_le (by norm_num)
  have hs0 : 0 ≤ s := strictMono_profile.le_iff_le.mp (by rw [h00,h]; exact hu0)
  have hexp : Real.sqrt (squareNorm (expand r w)) = r * s ∧
      (0 < u → expand r w = (s / u) • w) ∧ (u = 0 → expand r w = w) := by
    have hfac : 0 < u → inverseFactor (squareNorm w / r ^ 2) = s / u := fun hpos => by
      by_cases h1 : squareNorm w / r ^ 2 < 1/4
      · have h2 : u ≤ 1/2 := by
          rw [hu,←sqrt_squareNorm_div hr,Real.sqrt_le_left (by norm_num)]
          linarith
        rw [inverseFactor,ite_eq_left h1,hs,profileInv_of_le h2,div_self hpos.ne']
      · rw [inverseFactor,ite_eq_right h1,sqrt_squareNorm_div hr,←hu]
    have hzero : u = 0 → expand r w = w := fun h0 => by
      have h1 : squareNorm w / r ^ 2 < 1/4 := by
        have h2 : Real.sqrt (squareNorm w / r ^ 2) = 0 := by rw [sqrt_squareNorm_div hr,←hu,h0]
        rw [Real.sqrt_eq_zero'] at h2
        linarith
      change inverseFactor (squareNorm w / r ^ 2) • w = w
      rw [inverseFactor,ite_eq_left h1,one_smul]
    have hpos' : 0 < u → expand r w = (s / u) • w := fun hpos => by
      change inverseFactor (squareNorm w / r ^ 2) • w = _
      rw [hfac hpos]
    refine ⟨?_,hpos',hzero⟩
    have hw' : Real.sqrt (squareNorm w) = r * u := by
      rw [hu]
      field_simp
    rcases hu0.lt_or_eq with hpos | h0
    · rw [hpos' hpos,squareNorm_smul,Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (div_nonneg hs0 hpos.le),hw']
      field_simp
    · have hs00 : s = 0 := by rw [hs,←h0,profileInv_of_le (by norm_num)]
      rw [hzero h0.symm,hw',←h0,hs00]
  obtain ⟨h1,h2,h3⟩ := hexp
  rcases hu0.lt_or_eq with hpos | h0
  · have hspos : 0 < s := strictMono_profile.lt_iff_lt.mp (by rw [h00,h]; exact hpos)
    have h4 : Real.sqrt (squareNorm (expand r w) / r ^ 2) = s := by
      rw [sqrt_squareNorm_div hr,h1]
      field_simp
    have h5 : radialFactor (squareNorm (expand r w) / r ^ 2) = u / s := by
      by_cases h6 : squareNorm (expand r w) / r ^ 2 < 1/4
      · have h7 : s ≤ 1/2 := by
          rw [←h4,Real.sqrt_le_left (by norm_num)]
          linarith
        have h8 : u = s := by rw [←h,profile_of_le h7]
        rw [radialFactor,ite_eq_left h6,h8,div_self hspos.ne']
      · rw [radialFactor,ite_eq_right h6,h4,h]
    change radialFactor (squareNorm (expand r w) / r ^ 2) • expand r w = w
    rw [h5,h2 hpos,smul_smul,div_mul_div_cancel₀ hspos.ne',div_self hpos.ne',one_smul]
  · rw [h3 h0.symm]
    refine compress_of_small hr ?_
    have : Real.sqrt (squareNorm w) = 0 := by
      have h4 : Real.sqrt (squareNorm w) = r * u := by
        rw [hu]
        field_simp
      rw [h4,←h0,mul_zero]
    rw [this]
    positivity

theorem contDiff_compress {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {r : X → ℝ}
    {v : X → Fin d → ℝ} {s : Set X} (hr : ContDiffOn ℝ ∞ r s) (hr0 : ∀ x ∈ s, 0 < r x)
    (hv : ContDiffOn ℝ ∞ v s) : ContDiffOn ℝ ∞ (fun x => compress (r x) (v x)) s :=
  (contDiff_radialFactor.comp_contDiffOn
    ((contDiff_squareNorm.comp_contDiffOn hv).div (hr.pow 2)
      fun x hx => (pow_pos (hr0 x hx) 2).ne')).smul hv

theorem contDiffOn_expand {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {r : X → ℝ}
    {w : X → Fin d → ℝ} {s : Set X} (hs : IsOpen s) (hr : ContDiffOn ℝ ∞ r s)
    (hr0 : ∀ x ∈ s, 0 < r x) (hw : ContDiffOn ℝ ∞ w s)
    (hb : ∀ x ∈ s, Real.sqrt (squareNorm (w x)) < r x * profileBound) :
    ContDiffOn ℝ ∞ (fun x => expand (r x) (w x)) s := by
  intro x hx
  have h1 : ContDiffAt ℝ ∞ (fun x => squareNorm (w x) / r x ^ 2) x :=
    (contDiff_squareNorm.contDiffAt.comp x (hw.contDiffAt (hs.mem_nhds hx))).div
      ((hr.contDiffAt (hs.mem_nhds hx)).pow 2) (pow_pos (hr0 x hx) 2).ne'
  have h2 : Real.sqrt (squareNorm (w x) / r x ^ 2) < profileBound := by
    rw [sqrt_squareNorm_div (hr0 x hx),div_lt_iff₀ (hr0 x hx),mul_comm]
    exact hb x hx
  have h3 := (contDiffAt_inverseFactor h2).comp x h1
  exact (h3.smul (hw.contDiffAt (hs.mem_nhds hx))).contDiffWithinAt

end Novikov.StableSmoothing
