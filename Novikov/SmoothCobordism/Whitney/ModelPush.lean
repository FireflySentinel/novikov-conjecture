module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology MeasureTheory
open scoped ContDiff

namespace Novikov.SmoothCobordism.Whitney

def whitneyDisc : Set (ℝ × ℝ) := {u | 0 ≤ u.2 ∧ u.2 ≤ 1 - u.1 ^ 2}

theorem isCompact_whitneyDisc : IsCompact whitneyDisc := by
  have hsub : whitneyDisc ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rintro ⟨x, y⟩ ⟨h0, h1⟩
    dsimp only at h0 h1
    have hx : x ^ 2 ≤ 1 := by linarith
    have := abs_le.mp ((sq_le_one_iff_abs_le_one x).mp hx)
    exact ⟨this, h0, by nlinarith [sq_nonneg x]⟩
  refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ?_ hsub
  exact (isClosed_le continuous_const continuous_snd).inter
    (isClosed_le continuous_snd (by fun_prop))

theorem exists_collar_subset {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hD : whitneyDisc ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ x y : ℝ, |x| ≤ 1 + ε → -ε ≤ y → y ≤ max 0 (1 - x ^ 2) + ε →
      (x, y) ∈ U := by
  obtain ⟨δ, hδ, hsub⟩ := isCompact_whitneyDisc.exists_cthickening_subset_open hU hD
  refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    fun x y hx hy0 hy1 => hsub ?_⟩
  set ε := min δ (1 / 2) with hε
  have hε0 : 0 < ε := lt_min hδ (by norm_num)
  set x' := max (-1) (min x 1) with hx'
  have hx'1 : -1 ≤ x' := le_max_left _ _
  have hx'2 : x' ≤ 1 := max_le (by norm_num) (min_le_right _ _)
  have hxx' : |x - x'| ≤ ε := by
    have h := abs_le.mp hx
    rcases le_total x (-1) with h1 | h1
    · have : x' = -1 := by
        rw [hx', min_eq_left (h1.trans (by norm_num)), max_eq_left h1]
      rw [this, abs_le]
      constructor <;> linarith
    rcases le_total x 1 with h2 | h2
    · have : x' = x := by rw [hx', min_eq_left h2, max_eq_right h1]
      rw [this, sub_self, abs_zero]
      exact hε0.le
    · have : x' = 1 := by rw [hx', min_eq_right h2, max_eq_right (by norm_num)]
      rw [this, abs_le]
      constructor <;> linarith
  have htop : max 0 (1 - x ^ 2) ≤ 1 - x' ^ 2 := by
    have h1 : 0 ≤ 1 - x' ^ 2 := by nlinarith
    refine max_le h1 ?_
    rcases le_total x (-1) with h2 | h2
    · have : x' = -1 := by
        rw [hx', min_eq_left (h2.trans (by norm_num)), max_eq_left h2]
      rw [this]
      nlinarith
    rcases le_total x 1 with h3 | h3
    · have : x' = x := by rw [hx', min_eq_left h3, max_eq_right h2]
      rw [this]
    · have : x' = 1 := by rw [hx', min_eq_right h3, max_eq_right (by norm_num)]
      rw [this]
      nlinarith
  set y' := max 0 (min y (1 - x' ^ 2)) with hy'
  have htop0 : 0 ≤ 1 - x' ^ 2 := by nlinarith
  have hyy' : |y - y'| ≤ ε := by
    rcases le_total y 0 with h1 | h1
    · have : y' = 0 := by rw [hy', min_eq_left (h1.trans htop0), max_eq_left h1]
      rw [this, abs_le]
      constructor <;> linarith
    rcases le_total y (1 - x' ^ 2) with h2 | h2
    · have : y' = y := by rw [hy', min_eq_left h2, max_eq_right h1]
      rw [this, sub_self, abs_zero]
      exact hε0.le
    · have : y' = 1 - x' ^ 2 := by rw [hy', min_eq_right h2, max_eq_right htop0]
      rw [this, abs_le]
      constructor <;> linarith
  refine mem_cthickening_of_dist_le (x, y) (x', y') δ whitneyDisc
    ⟨le_max_left _ _, max_le htop0 (min_le_right _ _)⟩ ?_
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le (hxx'.trans (min_le_left _ _)) (hyy'.trans (min_le_left _ _))

section Profile

variable (μ : ℝ)

def rawSlope (s : ℝ) : ℝ := Real.smoothTransition (s / μ) * Real.smoothTransition ((1 - s) / μ)

theorem contDiff_rawSlope : ContDiff ℝ ∞ (rawSlope μ) :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.div_const μ)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const μ))

theorem rawSlope_nonneg (s : ℝ) : 0 ≤ rawSlope μ s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem rawSlope_le_one (s : ℝ) : rawSlope μ s ≤ 1 :=
  (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
    (Real.smoothTransition.le_one _)

variable {μ}

theorem rawSlope_of_nonpos (hμ : 0 < μ) {s : ℝ} (hs : s ≤ 0) : rawSlope μ s = 0 := by
  rw [rawSlope, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs hμ.le),
    zero_mul]

theorem rawSlope_of_one_le (hμ : 0 < μ) {s : ℝ} (hs : 1 ≤ s) : rawSlope μ s = 0 := by
  rw [rawSlope, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith : 1 - s ≤ 0) hμ.le), mul_zero]

theorem le_integral_rawSlope (hμ : 0 < μ) (hμ2 : μ < 1 / 2) :
    1 - 2 * μ ≤ ∫ s in (0 : ℝ)..1, rawSlope μ s := by
  have hc : Continuous (rawSlope μ) := (contDiff_rawSlope μ).continuous
  have hsplit : (∫ s in (0 : ℝ)..1, rawSlope μ s) =
      (∫ s in (0 : ℝ)..μ, rawSlope μ s) + (∫ s in μ..(1 - μ), rawSlope μ s) +
        ∫ s in (1 - μ)..1, rawSlope μ s := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h1 : 0 ≤ ∫ s in (0 : ℝ)..μ, rawSlope μ s :=
    intervalIntegral.integral_nonneg hμ.le fun s _ => rawSlope_nonneg μ s
  have h3 : 0 ≤ ∫ s in (1 - μ)..1, rawSlope μ s :=
    intervalIntegral.integral_nonneg (by linarith) fun s _ => rawSlope_nonneg μ s
  have h2 : (∫ s in μ..(1 - μ), rawSlope μ s) = 1 - 2 * μ := by
    have he : EqOn (rawSlope μ) (fun _ => (1 : ℝ)) (uIcc μ (1 - μ)) := by
      intro s hs
      rw [uIcc_of_le (by linarith)] at hs
      rw [rawSlope, Real.smoothTransition.one_of_one_le ((one_le_div hμ).mpr hs.1),
        Real.smoothTransition.one_of_one_le ((one_le_div hμ).mpr (by linarith [hs.2])), one_mul]
    rw [intervalIntegral.integral_congr he, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  rw [hsplit, h2]
  linarith

variable (μ)

def slopeMass : ℝ := ∫ s in (0 : ℝ)..1, rawSlope μ s

def downStep (s : ℝ) : ℝ := 1 - (∫ u in (0 : ℝ)..s, rawSlope μ u) / slopeMass μ

theorem hasDerivAt_downStep (s : ℝ) :
    HasDerivAt (downStep μ) (-(rawSlope μ s / slopeMass μ)) s :=
  (((contDiff_rawSlope μ).continuous.integral_hasStrictDerivAt 0 s).hasDerivAt.div_const
    (slopeMass μ)).const_sub 1

theorem contDiff_downStep : ContDiff ℝ ∞ (downStep μ) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun s => (hasDerivAt_downStep μ s).differentiableAt, ?_⟩
  have : deriv (downStep μ) = fun s => -(rawSlope μ s / slopeMass μ) :=
    funext fun s => (hasDerivAt_downStep μ s).deriv
  rw [this]
  exact ((contDiff_rawSlope μ).div_const _).neg

variable {μ}

theorem slopeMass_pos (hμ : 0 < μ) (hμ2 : μ < 1 / 2) : 0 < slopeMass μ :=
  lt_of_lt_of_le (by linarith) (le_integral_rawSlope hμ hμ2)

theorem antitone_downStep (hμ : 0 < μ) (hμ2 : μ < 1 / 2) : Antitone (downStep μ) := by
  refine antitone_of_hasDerivAt_nonpos (fun s => hasDerivAt_downStep μ s) fun s => ?_
  exact neg_nonpos.mpr (div_nonneg (rawSlope_nonneg μ s) (slopeMass_pos hμ hμ2).le)

theorem downStep_of_nonpos (hμ : 0 < μ) {s : ℝ} (hs : s ≤ 0) : downStep μ s = 1 := by
  have he : EqOn (rawSlope μ) (fun _ => (0 : ℝ)) (uIcc 0 s) := by
    intro u hu
    rw [uIcc_of_ge hs] at hu
    exact rawSlope_of_nonpos hμ hu.2
  rw [downStep, intervalIntegral.integral_congr he, intervalIntegral.integral_zero, zero_div,
    sub_zero]

theorem downStep_of_one_le (hμ : 0 < μ) (hμ2 : μ < 1 / 2) {s : ℝ} (hs : 1 ≤ s) :
    downStep μ s = 0 := by
  have hc : Continuous (rawSlope μ) := (contDiff_rawSlope μ).continuous
  have he : EqOn (rawSlope μ) (fun _ => (0 : ℝ)) (uIcc 1 s) := by
    intro u hu
    rw [uIcc_of_le hs] at hu
    exact rawSlope_of_one_le hμ hu.1
  rw [downStep, ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 1)
    (hc.intervalIntegrable 1 s), intervalIntegral.integral_congr he,
    intervalIntegral.integral_zero, add_zero]
  change 1 - slopeMass μ / slopeMass μ = 0
  rw [div_self (slopeMass_pos hμ hμ2).ne', sub_self]

theorem downStep_mem_Icc (hμ : 0 < μ) (hμ2 : μ < 1 / 2) (s : ℝ) : downStep μ s ∈ Icc (0 : ℝ) 1 := by
  constructor
  · rw [← downStep_of_one_le hμ hμ2 (le_max_right s 1)]
    exact antitone_downStep hμ hμ2 (le_max_left _ _)
  · rw [← downStep_of_nonpos hμ (min_le_right s 0)]
    exact antitone_downStep hμ hμ2 (min_le_left _ _)

theorem neg_le_deriv_downStep (hμ : 0 < μ) (hμ2 : μ < 1 / 2) (s : ℝ) :
    -(1 / (1 - 2 * μ)) ≤ -(rawSlope μ s / slopeMass μ) := by
  refine neg_le_neg ?_
  exact div_le_div₀ zero_le_one (rawSlope_le_one μ s) (by linarith) (le_integral_rawSlope hμ hμ2)

end Profile

def pushProfile (a μ s : ℝ) : ℝ := Real.smoothTransition ((s + a) / a) * downStep μ s

theorem contDiff_pushProfile (a μ : ℝ) : ContDiff ℝ ∞ (pushProfile a μ) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const a)).mul
    (contDiff_downStep μ)

section Profile

variable {a μ : ℝ}

theorem pushProfile_zero (ha : 0 < a) (hμ : 0 < μ) : pushProfile a μ 0 = 1 := by
  rw [pushProfile, zero_add, div_self ha.ne', Real.smoothTransition.one, one_mul,
    downStep_of_nonpos hμ le_rfl]

theorem pushProfile_of_le (ha : 0 < a) {s : ℝ} (hs : s ≤ -a) : pushProfile a μ s = 0 := by
  rw [pushProfile, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le), zero_mul]

theorem pushProfile_of_one_le (hμ : 0 < μ) (hμ2 : μ < 1 / 2) {s : ℝ} (hs : 1 ≤ s) :
    pushProfile a μ s = 0 := by
  rw [pushProfile, downStep_of_one_le hμ hμ2 hs, mul_zero]

theorem neg_le_deriv_pushProfile (ha : 0 < a) (hμ : 0 < μ) (hμ2 : μ < 1 / 2) (s : ℝ) :
    -(1 / (1 - 2 * μ)) ≤ deriv (pushProfile a μ) s := by
  have hl : DifferentiableAt ℝ (fun s => Real.smoothTransition ((s + a) / a)) s :=
    ((Real.smoothTransition.contDiff (n := 1)).comp
      ((contDiff_id.add contDiff_const).div_const a)).differentiable one_ne_zero s
  have hmono : Monotone fun s => Real.smoothTransition ((s + a) / a) := by
    intro s t hst
    exact Real.smoothTransition.monotone (by gcongr)
  have hr := hasDerivAt_downStep μ s
  have h : HasDerivAt (pushProfile a μ)
      (deriv (fun s => Real.smoothTransition ((s + a) / a)) s * downStep μ s +
        Real.smoothTransition ((s + a) / a) * -(rawSlope μ s / slopeMass μ)) s :=
    hl.hasDerivAt.mul hr
  rw [h.deriv]
  have h1 : 0 ≤ deriv (fun s => Real.smoothTransition ((s + a) / a)) s * downStep μ s :=
    mul_nonneg hmono.deriv_nonneg (downStep_mem_Icc hμ hμ2 s).1
  have h2 : -(rawSlope μ s / slopeMass μ) ≤
      Real.smoothTransition ((s + a) / a) * -(rawSlope μ s / slopeMass μ) := by
    have hn : -(rawSlope μ s / slopeMass μ) ≤ 0 :=
      neg_nonpos.mpr (div_nonneg (rawSlope_nonneg μ s) (slopeMass_pos hμ hμ2).le)
    calc -(rawSlope μ s / slopeMass μ) = 1 * -(rawSlope μ s / slopeMass μ) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonpos_right (Real.smoothTransition.le_one _) hn
  have h3 := neg_le_deriv_downStep hμ hμ2 s
  linarith

end Profile

theorem exists_contDiff_inverse_of_deriv_ne_zero {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] {f : P × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hd : ∀ p y, 0 < deriv (fun y => f (p, y)) y)
    (hs : ∀ p, Surjective fun y => f (p, y)) :
    ∃ g : P × ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ p y, g (p, f (p, y)) = y) ∧
      ∀ p w, f (p, g (p, w)) = w := by
  have : CompleteSpace P := FiniteDimensional.complete ℝ P
  set F : P × ℝ → P × ℝ := fun q => (q.1, f q) with hF
  have hFc : ContDiff ℝ ∞ F := contDiff_fst.prodMk hf
  have hdiff : ∀ p, Differentiable ℝ fun y => f (p, y) := fun p =>
    (hf.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hmono : ∀ p, StrictMono fun y => f (p, y) := fun p => strictMono_of_deriv_pos (hd p)
  have hbij : Bijective F := by
    constructor
    · rintro ⟨p, y⟩ ⟨p', y'⟩ h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      dsimp only at h1 h2
      subst h1
      exact Prod.ext rfl ((hmono p).injective h2)
    · rintro ⟨p, w⟩
      obtain ⟨y, hy⟩ := hs p w
      exact ⟨(p, y), Prod.ext rfl hy⟩
  have hder : ∀ q, ∃ e : (P × ℝ) ≃L[ℝ] (P × ℝ), HasFDerivAt F (e : P × ℝ →L[ℝ] P × ℝ) q := by
    intro q
    have hfq : HasFDerivAt f (fderiv ℝ f q) q :=
      (hf.differentiable (by simp) q).hasFDerivAt
    set L : P × ℝ →L[ℝ] P × ℝ := (ContinuousLinearMap.fst ℝ P ℝ).prod (fderiv ℝ f q) with hL
    have hFq : HasFDerivAt F L q := (hasFDerivAt_fst).prodMk hfq
    have hy : deriv (fun y => f (q.1, y)) q.2 = fderiv ℝ f q (0, 1) := by
      have h1 : HasDerivAt (fun y : ℝ => ((q.1, y) : P × ℝ)) (0, 1) q.2 :=
        (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
      exact (hfq.comp_hasDerivAt q.2 h1).deriv
    have hinj : Injective L := by
      refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
      obtain ⟨h1, h2⟩ := Prod.mk.inj hv
      change v.1 = 0 at h1
      have hv' : v = v.2 • ((0, 1) : P × ℝ) := by
        ext <;> simp [h1]
      have h3 : v.2 * fderiv ℝ f q (0, 1) = 0 := by
        rw [← smul_eq_mul, ← map_smul, ← hv']
        exact h2
      have h4 : v.2 = 0 := (mul_eq_zero.mp h3).resolve_right (hy ▸ (hd q.1 q.2).ne')
      rw [hv', h4, zero_smul]
    refine ⟨(LinearEquiv.ofInjectiveEndo (L : P × ℝ →ₗ[ℝ] P × ℝ) hinj).toContinuousLinearEquiv,
      ?_⟩
    have he : ((LinearEquiv.ofInjectiveEndo (L : P × ℝ →ₗ[ℝ] P × ℝ)
        hinj).toContinuousLinearEquiv : P × ℝ →L[ℝ] P × ℝ) = L :=
      ContinuousLinearMap.ext fun _ => rfl
    rw [he]
    exact hFq
  have hopen : IsOpenMap F := by
    refine isOpenMap_iff_nhds_le.mpr fun q => ?_
    obtain ⟨e, he⟩ := hder q
    exact ((hFc.contDiffAt.hasStrictFDerivAt' he (by simp)).map_nhds_eq_of_equiv).ge
  set Φ : (P × ℝ) ≃ₜ (P × ℝ) :=
    (Equiv.ofBijective F hbij).toHomeomorphOfContinuousOpen hFc.continuous hopen with hΦ
  have hsymm : ContDiff ℝ ∞ Φ.symm := by
    refine contDiff_iff_contDiffAt.mpr fun w => ?_
    obtain ⟨e, he⟩ := hder (Φ.symm w)
    exact Φ.toOpenPartialHomeomorph.contDiffAt_symm (mem_univ w) he hFc.contDiffAt
  have hright : ∀ w, F (Φ.symm w) = w := Φ.apply_symm_apply
  refine ⟨fun w => (Φ.symm w).2, contDiff_snd.comp hsymm, fun p y => ?_, fun p w => ?_⟩
  · have h : Φ.symm (F (p, y)) = (p, y) := Φ.symm_apply_apply (p, y)
    exact congrArg Prod.snd h
  · have h := hright (p, w)
    have h1 : (Φ.symm (p, w)).1 = p := congrArg Prod.fst h
    have h2 : f (Φ.symm (p, w)) = w := congrArg Prod.snd h
    rwa [show Φ.symm (p, w) = (p, (Φ.symm (p, w)).2) from Prod.ext h1 rfl] at h2

structure ModelPush (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (U : Set (ℝ × ℝ)) where
  push : ℝ → (ℝ × ℝ) × Z → (ℝ × ℝ) × Z
  pull : ℝ → (ℝ × ℝ) × Z → (ℝ × ℝ) × Z
  contDiff_push : ContDiff ℝ ∞ (uncurry push)
  contDiff_pull : ContDiff ℝ ∞ (uncurry pull)
  pull_push : ∀ t q, pull t (push t q) = q
  push_pull : ∀ t q, push t (pull t q) = q
  push_zero : push 0 = id
  support : Set ((ℝ × ℝ) × Z)
  isCompact_support : IsCompact support
  support_subset : ∀ q ∈ support, q.1 ∈ U
  push_of_notMem : ∀ t q, q ∉ support → push t q = q
  snd_push : ∀ t q, (push t q).2 = q.2
  fst_fst_push : ∀ t q, (push t q).1.1 = q.1.1
  push_one_ne : ∀ x : ℝ, (push 1 ((x, 0), 0)).1.2 ≠ 1 - x ^ 2

theorem nonempty_modelPush (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hD : whitneyDisc ⊆ U) :
    Nonempty (ModelPush Z U) := by
  obtain ⟨ε, hε, hε1, hcollar⟩ := exists_collar_subset hU hD
  set η : ℝ := ε / 4 with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 := by linarith
  set top : ℝ := 1 + 3 * η with htop
  have htop0 : 0 < top := by positivity
  set μ : ℝ := η / (4 * (top + η)) with hμdef
  have hμ : 0 < μ := by positivity
  have hμ2 : μ < 1 / 2 := by
    rw [hμdef, div_lt_iff₀ (by positivity)]
    linarith
  set a : ℝ := η / (top + η) with hadef
  have ha : 0 < a := by positivity
  let β : ContDiffBump (0 : ℝ) := ⟨1, 1 + η, one_pos, by linarith⟩
  set h : ℝ → ℝ := fun x => β x * (1 - x ^ 2 + 3 * η) with hh
  have hhc : ContDiff ℝ ∞ h := β.contDiff.mul (by fun_prop)
  have hβsupp : ∀ x : ℝ, β x ≠ 0 → |x| < 1 + η := by
    intro x hx
    have : x ∈ support β := hx
    rw [β.support_eq, mem_ball_zero_iff, Real.norm_eq_abs] at this
    exact this
  have hfactor : ∀ x : ℝ, |x| < 1 + η → 0 < 1 - x ^ 2 + 3 * η := by
    intro x hx
    have h1 : x ^ 2 < (1 + η) ^ 2 := by
      rw [← sq_abs]
      exact pow_lt_pow_left₀ hx (abs_nonneg x) two_ne_zero
    nlinarith
  have hh0 : ∀ x, 0 ≤ h x := by
    intro x
    by_cases hx : β x = 0
    · simp [hh, hx]
    · exact mul_nonneg β.nonneg (hfactor x (hβsupp x hx)).le
  have hhle : ∀ x, h x ≤ max 0 (1 - x ^ 2) + 3 * η := by
    intro x
    by_cases hx : β x = 0
    · have : h x = 0 := by simp [hh, hx]
      rw [this]
      positivity
    · calc h x ≤ 1 * (1 - x ^ 2 + 3 * η) :=
            mul_le_mul_of_nonneg_right β.le_one (hfactor x (hβsupp x hx)).le
        _ ≤ max 0 (1 - x ^ 2) + 3 * η := by
          rw [one_mul]
          exact add_le_add (le_max_right _ _) le_rfl
  have hhtop : ∀ x, h x ≤ top := by
    intro x
    refine (hhle x).trans ?_
    have : max 0 (1 - x ^ 2) ≤ 1 := max_le zero_le_one (by nlinarith [sq_nonneg x])
    linarith
  let ρ : ContDiffBump (0 : Z) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  set κ := pushProfile a μ with hκ
  have hκc : ContDiff ℝ ∞ κ := contDiff_pushProfile a μ
  set w : ℝ → ℝ := fun x => h x + η with hw
  have hw0 : ∀ x, 0 < w x := fun x => add_pos_of_nonneg_of_pos (hh0 x) hη0
  have hwc : ContDiff ℝ ∞ w := hhc.add contDiff_const
  set f : (ℝ × ℝ × Z) × ℝ → ℝ := fun q =>
    q.2 + Real.smoothTransition q.1.1 * ρ q.1.2.2 * h q.1.2.1 * κ (q.2 / w q.1.2.1) with hf
  have hfc : ContDiff ℝ ∞ f := by
    have hx : ContDiff ℝ ∞ fun q : (ℝ × ℝ × Z) × ℝ => q.1.2.1 := by fun_prop
    refine contDiff_snd.add ((((Real.smoothTransition.contDiff.comp
      (contDiff_fst.comp contDiff_fst)).mul
      (ρ.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun q : (ℝ × ℝ × Z) × ℝ => q.1.2.2))).mul
      (hhc.comp hx)).mul (hκc.comp (contDiff_snd.div (hwc.comp hx) fun q => (hw0 _).ne')))
  have hτ : ∀ s z x, Real.smoothTransition s * ρ z * h x ∈ Icc 0 (h x) := by
    intro s z x
    have h1 : Real.smoothTransition s * ρ z ≤ 1 :=
      (mul_le_of_le_one_left ρ.nonneg (Real.smoothTransition.le_one _)).trans ρ.le_one
    exact ⟨mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) ρ.nonneg) (hh0 x),
      mul_le_of_le_one_left (hh0 x) h1⟩
  have hfd : ∀ p y, 0 < deriv (fun y => f (p, y)) y := by
    rintro ⟨s, x, z⟩ y
    set c := Real.smoothTransition s * ρ z * h x with hc
    have hcI := hτ s z x
    have hd : HasDerivAt (fun y => f ((s, x, z), y))
        (1 + c * (deriv κ (y / w x) * (1 / w x))) y := by
      have h1 : HasDerivAt κ (deriv κ (y / w x)) (y / w x) :=
        (hκc.differentiable (by simp) _).hasDerivAt
      have h3 : HasDerivAt (fun y : ℝ => y / w x) (1 / w x) y := (hasDerivAt_id y).div_const (w x)
      have h2 : HasDerivAt (κ ∘ fun y : ℝ => y / w x) (deriv κ (y / w x) * (1 / w x)) y :=
        HasDerivAt.comp y h1 h3
      exact (hasDerivAt_id y).add (h2.const_mul c)
    rw [hd.deriv]
    have hk := neg_le_deriv_pushProfile ha hμ hμ2 (y / w x)
    have hfrac : c / w x ≤ top / (top + η) := by
      rw [div_le_div_iff₀ (hw0 x) (by positivity)]
      have h1 : c ≤ h x := hcI.2
      have h2 := hhtop x
      have h3 := hcI.1
      simp only [hw]
      nlinarith
    have hlt : top / (top + η) * (1 / (1 - 2 * μ)) < 1 := by
      have h1 : top / (top + η) < 1 - 2 * μ := by
        rw [hμdef, div_lt_iff₀ (by positivity)]
        have : (1 - 2 * (η / (4 * (top + η)))) * (top + η) = top + η / 2 := by
          field_simp
          ring
        rw [this]
        linarith
      rw [mul_one_div, div_lt_one (by linarith)]
      exact h1
    have h0 : 0 ≤ c / w x := div_nonneg hcI.1 (hw0 x).le
    have hmu : (0 : ℝ) ≤ 1 / (1 - 2 * μ) := one_div_nonneg.mpr (by linarith)
    have hstep : -(top / (top + η) * (1 / (1 - 2 * μ))) ≤ c / w x * deriv κ (y / w x) := by
      calc -(top / (top + η) * (1 / (1 - 2 * μ)))
          ≤ -(c / w x * (1 / (1 - 2 * μ))) :=
            neg_le_neg (mul_le_mul_of_nonneg_right hfrac hmu)
        _ = c / w x * -(1 / (1 - 2 * μ)) := by ring
        _ ≤ c / w x * deriv κ (y / w x) := mul_le_mul_of_nonneg_left hk h0
    have he : c * (deriv κ (y / w x) * (1 / w x)) = c / w x * deriv κ (y / w x) := by ring
    rw [he]
    linarith
  have hfs : ∀ p, Surjective fun y => f (p, y) := by
    rintro ⟨s, x, z⟩
    have hfar : ∀ y, w x ≤ |y| → f ((s, x, z), y) = y := by
      intro y hy
      have : h x * κ (y / w x) = 0 := by
        rcases le_total 0 y with h0 | h0
        · rw [abs_of_nonneg h0] at hy
          rw [hκ, pushProfile_of_one_le hμ hμ2 ((one_le_div (hw0 x)).mpr hy), mul_zero]
        · rw [abs_of_nonpos h0] at hy
          have h1 : y / w x ≤ -1 := by
            rw [div_le_iff₀ (hw0 x)]
            linarith
          have h2 : a ≤ 1 := by
            rw [hadef, div_le_one (by positivity)]
            linarith
          rw [hκ, pushProfile_of_le ha (by linarith), mul_zero]
      change y + Real.smoothTransition s * ρ z * h x * κ (y / w x) = y
      rw [mul_assoc (Real.smoothTransition s * ρ z), this, mul_zero, add_zero]
    have hcont : Continuous fun y => f ((s, x, z), y) :=
      hfc.continuous.comp (by fun_prop)
    refine hcont.surjective ?_ ?_
    · refine tendsto_id.congr' ?_
      filter_upwards [eventually_ge_atTop (w x)] with y hy
      exact (hfar y (hy.trans (le_abs_self y))).symm
    · refine tendsto_id.congr' ?_
      filter_upwards [eventually_le_atBot (-(w x))] with y hy
      exact (hfar y (le_trans (by linarith) (neg_le_abs y))).symm
  obtain ⟨g, hgc, hgf, hfg⟩ := exists_contDiff_inverse_of_deriv_ne_zero hfc hfd hfs
  set S : Set ((ℝ × ℝ) × Z) :=
    (Icc (-(1 + η)) (1 + η) ×ˢ Icc (-(a * (top + η))) (top + η)) ×ˢ closedBall 0 1 ∩
      {q | q.1.2 ≤ h q.1.1 + η} with hS
  have hSc : IsCompact S := by
    refine ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall 0 1)).inter_right ?_
    exact isClosed_le (by fun_prop) ((hhc.continuous.comp (by fun_prop)).add continuous_const)
  have haH : a * (top + η) = η := by
    rw [hadef]
    exact div_mul_cancel₀ η (by positivity)
  have hfix : ∀ t : ℝ, ∀ q : (ℝ × ℝ) × Z, q ∉ S → f ((t, q.1.1, q.2), q.1.2) = q.1.2 := by
    rintro t ⟨⟨x, y⟩, z⟩ hq
    change y + Real.smoothTransition t * ρ z * h x * κ (y / w x) = y
    suffices ρ z * h x * κ (y / w x) = 0 by
      have h0 : Real.smoothTransition t * ρ z * h x * κ (y / w x) =
          Real.smoothTransition t * (ρ z * h x * κ (y / w x)) := by ring
      rw [h0, this, mul_zero, add_zero]
    by_contra hne
    obtain ⟨h12, hκne⟩ := mul_ne_zero_iff.mp hne
    obtain ⟨hρne, hhne⟩ := mul_ne_zero_iff.mp h12
    have hz : ‖z‖ ≤ 1 := by
      have : z ∈ support ρ := hρne
      rw [ρ.support_eq, mem_ball_zero_iff] at this
      exact this.le
    have hx : |x| < 1 + η := hβsupp x fun hβ => hhne (by simp [hh, hβ])
    have hy1 : y ≤ w x := by
      by_contra hlt
      exact hκne (pushProfile_of_one_le hμ hμ2 ((one_le_div (hw0 x)).mpr (le_of_not_ge hlt)))
    have hy0 : -(a * w x) ≤ y := by
      by_contra hlt
      refine hκne (pushProfile_of_le ha ?_)
      rw [div_le_iff₀ (hw0 x)]
      linarith [lt_of_not_ge hlt]
    have hwle : w x ≤ top + η := add_le_add (hhtop x) le_rfl
    refine hq ⟨⟨⟨abs_le.mp hx.le, ?_, hy1.trans hwle⟩, mem_closedBall_zero_iff.mpr hz⟩, hy1⟩
    exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_left hwle ha.le)) hy0
  refine ⟨{
    push := fun t q => ((q.1.1, f ((t, q.1.1, q.2), q.1.2)), q.2)
    pull := fun t q => ((q.1.1, g ((t, q.1.1, q.2), q.1.2)), q.2)
    contDiff_push := ?_
    contDiff_pull := ?_
    pull_push := fun t q => by
      refine Prod.ext (Prod.ext rfl ?_) rfl
      exact hgf _ _
    push_pull := fun t q => by
      refine Prod.ext (Prod.ext rfl ?_) rfl
      exact hfg _ _
    push_zero := by
      funext q
      refine Prod.ext (Prod.ext rfl ?_) rfl
      change q.1.2 + Real.smoothTransition 0 * ρ q.2 * h q.1.1 * κ (q.1.2 / w q.1.1) = q.1.2
      rw [Real.smoothTransition.zero]
      ring
    support := S
    isCompact_support := hSc
    support_subset := ?_
    push_of_notMem := fun t q hq => Prod.ext (Prod.ext rfl (hfix t q hq)) rfl
    snd_push := fun _ _ => rfl
    fst_fst_push := fun _ _ => rfl
    push_one_ne := ?_ }⟩
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) × Z => ((p.1, p.2.1.1, p.2.2), p.2.1.2) := by
      fun_prop
    exact ((contDiff_fst.comp (contDiff_fst.comp contDiff_snd)).prodMk (hfc.comp h1)).prodMk
      (contDiff_snd.comp contDiff_snd)
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) × Z => ((p.1, p.2.1.1, p.2.2), p.2.1.2) := by
      fun_prop
    exact ((contDiff_fst.comp (contDiff_fst.comp contDiff_snd)).prodMk (hgc.comp h1)).prodMk
      (contDiff_snd.comp contDiff_snd)
  · rintro ⟨⟨x, y⟩, z⟩ ⟨⟨⟨hx, hy⟩, -⟩, hyh⟩
    change y ≤ h x + η at hyh
    refine hcollar x y ?_ ?_ ?_
    · exact (abs_le.mpr hx).trans (by linarith)
    · have h1 := hy.1
      rw [haH] at h1
      linarith
    · have h1 := hhle x
      linarith
  · intro x
    change (0 : ℝ) + Real.smoothTransition 1 * ρ 0 * h x * κ (0 / w x) ≠ 1 - x ^ 2
    have hρ0 : ρ (0 : Z) = 1 :=
      ρ.one_of_mem_closedBall (mem_closedBall_self (show (0 : ℝ) ≤ 1 / 2 by norm_num))
    rw [Real.smoothTransition.one, hρ0, zero_div, hκ, pushProfile_zero ha hμ, zero_add, one_mul,
      one_mul, mul_one]
    intro heq
    rcases le_or_gt |x| 1 with hx | hx
    · have hβ1 : β x = 1 := β.one_of_mem_closedBall (by
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
        exact hx)
      rw [hh] at heq
      dsimp only at heq
      rw [hβ1, one_mul] at heq
      linarith
    · have h1 : 1 < x ^ 2 := by
        rw [← sq_abs]
        exact one_lt_pow₀ hx two_ne_zero
      have := hh0 x
      linarith

end Novikov.SmoothCobordism.Whitney
