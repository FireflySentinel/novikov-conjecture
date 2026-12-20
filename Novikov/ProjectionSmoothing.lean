module

public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

noncomputable section

open Set Function Filter Module Finset
open scoped ContDiff Topology Manifold NNReal

namespace Novikov

section InverseRoot

variable (𝔸 : Type*) [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

def inverseRootCoefficient (n : ℕ) : ℝ := Ring.choose (-(1 / 2) : ℝ) n

def inverseRoot (X : 𝔸) : 𝔸 := (binomialSeries 𝔸 (-(1 / 2) : ℝ)).sum X

theorem summable_inverseRootCoefficient {r : ℝ≥0} (hr : r < 1) :
    Summable fun n => ‖inverseRootCoefficient n‖ * (r : ℝ) ^ n := by
  have h : (r : ENNReal) < (binomialSeries ℝ (-(1 / 2) : ℝ)).radius :=
    lt_of_lt_of_le (by exact_mod_cast hr) binomialSeries_radius_ge_one
  refine ((binomialSeries ℝ (-(1 / 2) : ℝ)).summable_norm_mul_pow h).congr fun n => ?_
  rw [binomialSeries, FormalMultilinearSeries.ofScalars, norm_smul,
    ContinuousMultilinearMap.norm_mkPiAlgebraFin, mul_one]
  rfl

omit [CompleteSpace 𝔸] in
theorem summable_norm_inverseRoot (X : 𝔸) (hX : ‖X‖ < 1) :
    Summable fun n => ‖inverseRootCoefficient n • X ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_inverseRootCoefficient (r := ‖X‖₊) hX).mul_left (max 1 ‖(1 : 𝔸)‖))
  have h : ‖X ^ n‖ ≤ max 1 ‖(1 : 𝔸)‖ * ‖X‖ ^ n := by
    cases n with
    | zero => simp
    | succ m =>
      exact (norm_pow_le' X m.succ_pos).trans
        (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
  rw [norm_smul, coe_nnnorm, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

omit [CompleteSpace 𝔸] in
theorem one_le_radius_inverseRoot : 1 ≤ (binomialSeries 𝔸 (-(1 / 2) : ℝ)).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
  have hr' : r < 1 := by exact_mod_cast hr
  refine (binomialSeries 𝔸 (-(1 / 2) : ℝ)).le_radius_of_bound
    (max 1 ‖(1 : 𝔸)‖ * ∑' n, ‖inverseRootCoefficient n‖ * (r : ℝ) ^ n) fun n => ?_
  have h₁ : ‖binomialSeries 𝔸 (-(1 / 2) : ℝ) n‖ ≤ ‖inverseRootCoefficient n‖ * max 1 ‖(1 : 𝔸)‖ := by
    have h : binomialSeries 𝔸 (-(1 / 2) : ℝ) n =
        inverseRootCoefficient n • ContinuousMultilinearMap.mkPiAlgebraFin ℝ n 𝔸 := rfl
    rw [h]
    refine (ContinuousMultilinearMap.opNorm_smul_le (inverseRootCoefficient n)
      (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n 𝔸)).trans ?_
    exact mul_le_mul_of_nonneg_left ContinuousMultilinearMap.norm_mkPiAlgebraFin_le
      (norm_nonneg (inverseRootCoefficient n))
  refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans ?_
  rw [mul_comm ‖inverseRootCoefficient n‖, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((summable_inverseRootCoefficient hr').le_tsum n
    fun _ _ => by positivity) (by positivity)

theorem contDiffOn_inverseRoot : ContDiffOn ℝ ∞ (inverseRoot 𝔸) (Metric.ball 0 1) := by
  have h := (binomialSeries 𝔸 (-(1 / 2) : ℝ)).hasFPowerSeriesOnBall
    (lt_of_lt_of_le one_pos (one_le_radius_inverseRoot 𝔸))
  refine (h.analyticOnNhd.contDiffOn_of_completeSpace).mono fun x hx => ?_
  refine Metric.eball_subset_eball (one_le_radius_inverseRoot 𝔸) ?_
  rwa [← ENNReal.ofReal_one, Metric.eball_ofReal]

variable {𝔸}

omit [CompleteSpace 𝔸] in
theorem inverseRoot_eq_tsum (X : 𝔸) : inverseRoot 𝔸 X = ∑' n, inverseRootCoefficient n • X ^ n := by
  refine tsum_congr fun n => ?_
  rw [binomialSeries_apply, List.ofFn_const, List.prod_replicate]
  rfl

omit [CompleteSpace 𝔸] in
theorem inverseRoot_zero : inverseRoot 𝔸 0 = 1 := by
  rw [inverseRoot_eq_tsum, tsum_eq_single 0 fun n hn => by rw [zero_pow hn, smul_zero]]
  simp [inverseRootCoefficient]

omit [CompleteSpace 𝔸] in
theorem commute_inverseRoot {B X : 𝔸} (h : Commute B X) : Commute B (inverseRoot 𝔸 X) := by
  rw [inverseRoot_eq_tsum]
  exact Commute.tsum_right B fun n => (h.pow_right n).smul_right _

theorem inverseRoot_sq_mul {X : 𝔸} (hX : ‖X‖ < 1) :
    inverseRoot 𝔸 X * inverseRoot 𝔸 X * (1 + X) = 1 := by
  have hs := summable_norm_inverseRoot 𝔸 X hX
  have h : inverseRoot 𝔸 X * inverseRoot 𝔸 X = ∑' n, (-X) ^ n := by
    rw [inverseRoot_eq_tsum, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs hs]
    refine tsum_congr fun n => ?_
    have hc : ∑ ij ∈ antidiagonal n, inverseRootCoefficient ij.1 * inverseRootCoefficient ij.2 =
        (-1 : ℝ) ^ n := by
      unfold inverseRootCoefficient
      rw [← Ring.add_choose_eq n (Commute.all _ _),
        show (-(1 / 2) : ℝ) + -(1 / 2) = -1 by norm_num, Ring.choose_neg,
        add_sub_cancel_left, Ring.choose_natCast, Nat.choose_self, Nat.cast_one]
      simp [Units.smul_def, Int.negOnePow_def]
    rw [show (-X) ^ n = (-1 : ℝ) ^ n • X ^ n by rw [← neg_one_smul ℝ X, smul_pow], ← hc,
      Finset.sum_smul]
    refine sum_congr rfl fun ij hij => ?_
    rw [smul_mul_smul_comm, ← pow_add, mem_antidiagonal.mp hij]
  have h₂ := geom_series_mul_neg (-X) (by rwa [norm_neg])
  rwa [sub_neg_eq_add, ← h] at h₂

end InverseRoot

section Idempotize

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

def reflectionDefect (A : 𝔸) : 𝔸 := ((2 : ℝ) • A - 1) * ((2 : ℝ) • A - 1) - 1

def idempotize (A : 𝔸) : 𝔸 :=
  (1 / 2 : ℝ) • (1 + ((2 : ℝ) • A - 1) * inverseRoot 𝔸 (reflectionDefect A))

omit [CompleteSpace 𝔸] in
theorem contDiff_reflectionDefect : ContDiff ℝ ∞ (reflectionDefect : 𝔸 → 𝔸) := by
  have h : ContDiff ℝ ∞ fun A : 𝔸 => (2 : ℝ) • A - 1 :=
    (contDiff_id.const_smul (2 : ℝ)).sub contDiff_const
  exact (h.mul h).sub contDiff_const

omit [CompleteSpace 𝔸] in
theorem isOpen_reflectionDefect : IsOpen {A : 𝔸 | ‖reflectionDefect A‖ < 1} :=
  isOpen_lt contDiff_reflectionDefect.continuous.norm continuous_const

theorem contDiffOn_idempotize :
    ContDiffOn ℝ ∞ (idempotize : 𝔸 → 𝔸) {A | ‖reflectionDefect A‖ < 1} := by
  have h : ContDiff ℝ ∞ fun A : 𝔸 => (2 : ℝ) • A - 1 :=
    (contDiff_id.const_smul (2 : ℝ)).sub contDiff_const
  have hS : ContDiffOn ℝ ∞ (fun A : 𝔸 => inverseRoot 𝔸 (reflectionDefect A))
      {A | ‖reflectionDefect A‖ < 1} :=
    (contDiffOn_inverseRoot 𝔸).comp contDiff_reflectionDefect.contDiffOn
      fun A hA => mem_ball_zero_iff.mpr hA
  exact (contDiffOn_const.add (h.contDiffOn.mul hS)).const_smul _

theorem idempotize_mul_self {A : 𝔸} (hA : ‖reflectionDefect A‖ < 1) :
    idempotize A * idempotize A = idempotize A := by
  let B : 𝔸 := (2 : ℝ) • A - 1
  let X := reflectionDefect A
  let S := inverseRoot 𝔸 X
  have hX : B * B = 1 + X := by
    change B * B = 1 + (B * B - 1)
    abel
  have hBX : Commute B X := by
    change Commute B (B * B - 1)
    exact ((Commute.refl B).mul_right (Commute.refl B)).sub_right (Commute.one_right B)
  have hBS : Commute B S := commute_inverseRoot hBX
  have hXS : Commute (1 + X) S :=
    (commute_inverseRoot ((Commute.one_left X).add_left (Commute.refl X)))
  have h₁ : B * S * (B * S) = 1 := by
    rw [hBS.symm.mul_mul_mul_comm, hX, (hXS.mul_right hXS).eq]
    exact inverseRoot_sq_mul hA
  change (1 / 2 : ℝ) • (1 + B * S) * (1 / 2 : ℝ) • (1 + B * S) = (1 / 2 : ℝ) • (1 + B * S)
  rw [smul_mul_smul_comm, add_mul, one_mul, mul_add, mul_one, h₁,
    show 1 + B * S + (B * S + 1) = (2 : ℝ) • (1 + B * S) by rw [two_smul]; abel, smul_smul]
  norm_num

omit [CompleteSpace 𝔸] in
theorem reflectionDefect_of_idem {P : 𝔸} (hP : P * P = P) : reflectionDefect P = 0 := by
  unfold reflectionDefect
  rw [sub_mul, mul_sub, mul_sub, smul_mul_smul_comm, hP, one_mul, mul_one, mul_one,
    show (2 : ℝ) * 2 = 2 + 2 by norm_num, add_smul]
  abel

omit [CompleteSpace 𝔸] in
theorem idempotize_of_idem {P : 𝔸} (hP : P * P = P) : idempotize P = P := by
  rw [idempotize, reflectionDefect_of_idem hP, inverseRoot_zero, mul_one, add_sub_cancel,
    smul_smul]
  norm_num

theorem exists_idempotize_margin [FiniteDimensional ℝ 𝔸] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ P A : 𝔸, P * P = P → ‖P‖ ≤ 1 → ‖A - P‖ < δ →
      ‖reflectionDefect A‖ < 1 ∧ ‖idempotize A - P‖ < ε := by
  let K : Set 𝔸 := {P | P * P = P ∧ ‖P‖ ≤ 1}
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_eq (continuous_id.mul continuous_id) continuous_id).inter
        (isClosed_le continuous_norm continuous_const)
    · exact (Metric.isBounded_closedBall (x := (0 : 𝔸)) (r := 1)).subset
        fun P hP => mem_closedBall_zero_iff.mpr hP.2
  let Ω : Set (𝔸 × 𝔸) :=
    (Prod.fst ⁻¹' {A | ‖reflectionDefect A‖ < 1}) ∩ (fun p => ‖idempotize p.1 - p.2‖) ⁻¹' Iio ε
  have hΩ : IsOpen Ω := by
    have hc : ContinuousOn (fun p : 𝔸 × 𝔸 => ‖idempotize p.1 - p.2‖)
        (Prod.fst ⁻¹' {A | ‖reflectionDefect A‖ < 1}) :=
      ((contDiffOn_idempotize.continuousOn.comp continuous_fst.continuousOn
        (mapsTo_preimage _ _)).sub continuous_snd.continuousOn).norm
    exact hc.isOpen_inter_preimage (isOpen_reflectionDefect.preimage continuous_fst) isOpen_Iio
  have hdiag : (fun P => (P, P)) '' K ⊆ Ω := by
    rintro _ ⟨P, hP, rfl⟩
    refine ⟨?_, ?_⟩
    · change ‖reflectionDefect P‖ < 1
      rw [reflectionDefect_of_idem hP.1, norm_zero]
      exact one_pos
    · change ‖idempotize P - P‖ < ε
      rw [idempotize_of_idem hP.1, sub_self, norm_zero]
      exact hε
  obtain ⟨δ, hδ, h⟩ := (hK.image (continuous_id.prodMk continuous_id)).exists_thickening_subset_open
    hΩ hdiag
  refine ⟨δ, hδ, fun P A hP hP' hA => ?_⟩
  refine h (show (A, P) ∈ Metric.thickening δ ((fun P => (P, P)) '' K) from
    Metric.mem_thickening_iff.mpr ⟨(P, P), ⟨P, ⟨hP, hP'⟩, rfl⟩, ?_⟩)
  rw [Prod.dist_eq]
  exact max_lt (by rwa [dist_eq_norm]) (by rw [dist_self]; exact hδ)

end Idempotize

section Smoothing

variable {E V F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_contDiffOn_mem_convex (U : Set E) (hU : IsOpen U) (t : E → Set F)
    (ht : ∀ x, Convex ℝ (t x))
    (hloc : ∀ x ∈ U, ∃ W ∈ 𝓝 x, ∃ g : E → F, ContDiffOn ℝ ∞ g W ∧ ∀ y ∈ W, y ∈ U → g y ∈ t y) :
    ∃ f : E → F, ContDiffOn ℝ ∞ f U ∧ ∀ x ∈ U, f x ∈ t x := by
  classical
  let Uo : TopologicalSpace.Opens E := ⟨U, hU⟩
  have : LocallyCompactSpace Uo := hU.locallyCompactSpace
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (M := Uo) (n := (⊤ : ℕ∞)) 𝓘(ℝ, E)
    (t := fun x : Uo => t x.1) (fun x => ht x.1) (fun x => by
      obtain ⟨W, hW, g, hg, hgt⟩ := hloc x.1 x.2
      obtain ⟨W', hW', hWo, hxW⟩ := mem_nhds_iff.mp hW
      refine ⟨Subtype.val ⁻¹' W', (hWo.preimage continuous_subtype_val).mem_nhds hxW,
        fun y => g y.1, fun y hy => ?_, fun y hy => hgt y.1 (hW' hy) y.2⟩
      exact (contMDiffAt_subtype_iff.mpr
        ((hg.mono hW').contDiffAt (hWo.mem_nhds hy)).contMDiffAt).contMDiffWithinAt)
  refine ⟨fun x => if h : x ∈ U then g ⟨x, h⟩ else 0, fun x hx => ?_, fun x hx => ?_⟩
  · have h : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (fun y => if h : y ∈ U then g ⟨y, h⟩ else 0) x := by
      refine (contMDiffAt_subtype_iff (U := Uo) (x := ⟨x, hx⟩)).mp ?_
      refine g.contMDiff.contMDiffAt.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      exact dite_eq_left y.2
    exact (contMDiffAt_iff_contDiffAt.mp h).contDiffWithinAt
  · change (if h : x ∈ U then g ⟨x, h⟩ else 0) ∈ t x
    rw [dite_eq_left hx]
    exact hg ⟨x, hx⟩

theorem finrank_range_le_of_norm_sub_lt_one {P Q : V →L[ℝ] V} (hP : P * P = P)
    (h : ‖P - Q‖ < 1) :
    finrank ℝ (LinearMap.range (P : V →ₗ[ℝ] V)) ≤ finrank ℝ (LinearMap.range (Q : V →ₗ[ℝ] V)) := by
  let f : LinearMap.range (P : V →ₗ[ℝ] V) →ₗ[ℝ] LinearMap.range (Q : V →ₗ[ℝ] V) :=
    (Q : V →ₗ[ℝ] V).rangeRestrict.comp (LinearMap.range (P : V →ₗ[ℝ] V)).subtype
  refine LinearMap.finrank_le_finrank_of_injective (f := f) ((injective_iff_map_eq_zero f).mpr ?_)
  rintro ⟨u, w, rfl⟩ hu
  have hu' : Q (P w) = 0 := congrArg Subtype.val hu
  have hPP : P (P w) = P w := DFunLike.congr_fun hP w
  have h₁ : (P - Q) (P w) = P w := by
    change P (P w) - Q (P w) = P w
    rw [hPP, hu', sub_zero]
  have h₂ : ‖P w‖ ≤ ‖P - Q‖ * ‖P w‖ := by
    conv_lhs => rw [← h₁]
    exact (P - Q).le_opNorm _
  have h₃ : ‖P w‖ = 0 := by
    by_contra h0
    have h₄ := mul_lt_mul_of_pos_right h (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
    rw [one_mul] at h₄
    exact absurd (h₂.trans_lt h₄) (lt_irrefl _)
  exact Subtype.ext (norm_eq_zero.mp h₃)

theorem exists_smooth_projectionSection (U : Set E) (hU : IsOpen U) (P : E → V →L[ℝ] V) (v : E → V)
    (hP : ContinuousOn P U) (hv : ContinuousOn v U) (hPP : ∀ x ∈ U, P x * P x = P x)
    (hPn : ∀ x ∈ U, ‖P x‖ ≤ 1) (hPv : ∀ x ∈ U, P x (v x) = v x) (hvn : ∀ x ∈ U, ‖v x‖ ≤ 1)
    (C W : Set E) (hC : IsClosed C) (hW : IsOpen W) (hCW : C ⊆ W)
    (hPW : ContDiffOn ℝ ∞ P (W ∩ U)) (hvW : ContDiffOn ℝ ∞ v (W ∩ U))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (P' : E → V →L[ℝ] V) (v' : E → V), ContDiffOn ℝ ∞ P' U ∧ ContDiffOn ℝ ∞ v' U ∧
      (∀ x ∈ U, P' x * P' x = P' x) ∧ (∀ x ∈ U, P' x (v' x) = v' x) ∧
      (∀ x ∈ U, ‖P' x - P x‖ < ε) ∧ (∀ x ∈ U, ‖v' x - v x‖ < ε) ∧
      (∀ x ∈ U, finrank ℝ (LinearMap.range (P' x : V →ₗ[ℝ] V)) =
        finrank ℝ (LinearMap.range (P x : V →ₗ[ℝ] V))) ∧
      EqOn P' P (C ∩ U) ∧ EqOn v' v (C ∩ U) := by
  classical
  obtain ⟨δ, hδ, hmargin⟩ := exists_idempotize_margin (𝔸 := V →L[ℝ] V) (half_pos hε)
  have key : ∀ {G : Type _} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : E → G),
      ContinuousOn f U → ContDiffOn ℝ ∞ f (W ∩ U) → ∀ r > 0, ∃ g : E → G, ContDiffOn ℝ ∞ g U ∧
        (∀ x ∈ U, ‖g x - f x‖ < r) ∧ EqOn g f (C ∩ U) := by
    intro G _ _ f hf hfW r hr
    obtain ⟨g, hg, hgt⟩ := exists_contDiffOn_mem_convex U hU
      (fun x => if x ∈ C then {f x} else Metric.ball (f x) r)
      (fun x => by
        split
        · exact convex_singleton _
        · exact convex_ball _ _)
      (fun x hx => by
        by_cases hxW : x ∈ W
        · refine ⟨W ∩ U, (hW.inter hU).mem_nhds ⟨hxW, hx⟩, f, hfW, fun y _ _ => ?_⟩
          split
          · rfl
          · exact Metric.mem_ball_self hr
        · have hxC : x ∉ C := fun h => hxW (hCW h)
          have h₁ : ∀ᶠ y in 𝓝 x, f y ∈ Metric.ball (f x) r :=
            (hf.continuousAt (hU.mem_nhds hx)).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
          refine ⟨_, inter_mem h₁ (hC.isOpen_compl.mem_nhds hxC), fun _ => f x,
            contDiffOn_const, fun y hy _ => ?_⟩
          rw [ite_eq_right hy.2, Metric.mem_ball, dist_comm]
          exact hy.1)
    refine ⟨g, hg, fun x hx => ?_, fun x hx => ?_⟩
    · have h := hgt x hx
      split at h
      · rw [mem_singleton_iff.mp h, sub_self, norm_zero]
        exact hr
      · rwa [Metric.mem_ball, dist_eq_norm] at h
    · have h := hgt x hx.2
      rw [ite_eq_left hx.1] at h
      exact mem_singleton_iff.mp h
  obtain ⟨A, hA, hAP, hAC⟩ := key P hP hPW δ hδ
  obtain ⟨w, hw, hwv, hwC⟩ := key v hv hvW (ε / 4) (by positivity)
  have hm (x) (hx : x ∈ U) := hmargin (P x) (A x) (hPP x hx) (hPn x hx) (hAP x hx)
  have hP' : ContDiffOn ℝ ∞ (fun x => idempotize (A x)) U :=
    contDiffOn_idempotize.comp hA fun x hx => (hm x hx).1
  have hclose (x) (hx : x ∈ U) : ‖idempotize (A x) - P x‖ < ε :=
    (hm x hx).2.trans (half_lt_self hε)
  have hidem (x) (hx : x ∈ U) : idempotize (A x) * idempotize (A x) = idempotize (A x) :=
    idempotize_mul_self (hm x hx).1
  refine ⟨fun x => idempotize (A x), fun x => idempotize (A x) (w x), hP', hP'.clm_apply hw,
    hidem, fun x hx => DFunLike.congr_fun (hidem x hx) (w x), hclose, fun x hx => ?_,
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have h₁ : idempotize (A x) (w x) - v x =
        idempotize (A x) (w x - v x) + (idempotize (A x) - P x) (v x) := by
      rw [map_sub]
      change _ = _ + (idempotize (A x) (v x) - P x (v x))
      rw [hPv x hx]
      abel
    have h₂ : ‖idempotize (A x)‖ ≤ 2 := by
      have h := norm_le_norm_add_norm_sub' (idempotize (A x)) (P x)
      linarith [hPn x hx, hclose x hx]
    have h₃ : ‖idempotize (A x) (w x - v x)‖ ≤ 2 * ‖w x - v x‖ :=
      ((idempotize (A x)).le_opNorm _).trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
    have h₄ : ‖(idempotize (A x) - P x) (v x)‖ ≤ ‖idempotize (A x) - P x‖ :=
      ((idempotize (A x) - P x).le_opNorm _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (hvn x hx))
    rw [h₁]
    refine (norm_add_le _ _).trans_lt ?_
    linarith [(hm x hx).2, hwv x hx]
  · have h : ‖P x - idempotize (A x)‖ < 1 := by
      rw [norm_sub_rev]
      exact (hclose x hx).trans_le hε1
    exact le_antisymm
      (finrank_range_le_of_norm_sub_lt_one (hidem x hx) (by rw [norm_sub_rev]; exact h))
      (finrank_range_le_of_norm_sub_lt_one (hPP x hx) h)
  · change idempotize (A x) = P x
    rw [hAC hx]
    exact idempotize_of_idem (hPP x hx.2)
  · change idempotize (A x) (w x) = v x
    rw [hAC hx, idempotize_of_idem (hPP x hx.2), hwC hx]
    exact hPv x hx.2

end Smoothing

end Novikov
