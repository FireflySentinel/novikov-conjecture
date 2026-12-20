module

public import NovikovDefinitions.Correction

public import Mathlib
public import Novikov.Domination
public import Novikov.Ell1

@[expose] public section

open scoped BigOperators Matrix Topology

noncomputable section

namespace Novikov

@[simp] theorem tc_zero : tc 0 = 0 := rfl

theorem tc_succ_le (n : ℕ) : tc (n + 1) ≤ 4 ^ n := by
  rw [tc, Nat.choose_symm_half]; exact Nat.choose_middle_le_pow n

theorem tc_le (n : ℕ) : tc n ≤ 4 ^ n := by
  cases n with
  | zero => simp
  | succ n => exact (tc_succ_le n).trans (Nat.pow_le_pow_right (by norm_num) n.le_succ)

theorem two_mul_tc_succ (n : ℕ) : 2 * tc (n + 1) = (n + 1).centralBinom := by
  rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (n + 1) = (2 * n + 1) + 1 by ring,
    Nat.choose_succ_succ', ← Nat.choose_symm_half, tc, two_mul]

def ec : ℕ → ℕ
  | 0 => 0
  | n + 1 => 4 ^ n

open PowerSeries in
theorem tc_conv (n : ℕ) : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, tc x.1 * tc x.2 + tc n = ec n := by
  let B : ℚ⟦X⟧ := PowerSeries.mk fun n => (n.centralBinom : ℚ)
  let T : ℚ⟦X⟧ := PowerSeries.mk fun n => (tc n : ℚ)
  let E : ℚ⟦X⟧ := PowerSeries.mk fun n => (ec n : ℚ)
  have hBT : B = 1 + 2 * T := by
    ext n
    have h2 : (2 : ℚ⟦X⟧) = C (2 : ℚ) := rfl
    rw [map_add, h2, coeff_C_mul, coeff_mk, coeff_mk, coeff_one]
    cases n with
    | zero => simp
    | succ n => rw [← two_mul_tc_succ]; simp
  have h4 : (4 : ℚ⟦X⟧) = C (4 : ℚ) := rfl
  have h2 : (2 : ℚ⟦X⟧) = C (2 : ℚ) := rfl
  have hode : (1 - 4 * X) * d⁄dX B = 2 * B := by
    ext n
    rw [sub_mul, one_mul, map_sub, mul_assoc, h4, h2, coeff_C_mul, coeff_C_mul, coeff_derivative]
    cases n with
    | zero => simp [B, Nat.centralBinom]
    | succ n =>
      rw [coeff_succ_X_mul, coeff_derivative, coeff_mk, coeff_mk]
      have := congrArg (Nat.cast (R := ℚ)) (Nat.succ_mul_centralBinom_succ (n + 1))
      push_cast at this ⊢
      linarith
  have hB : (1 - 4 * X) * B ^ 2 = 1 := by
    apply PowerSeries.derivative.ext (R := ℚ)
    · have h1 : d⁄dX ((1 - 4 * X) * B ^ 2) = (1 - 4 * X) * (2 * B * d⁄dX B) - 4 * B ^ 2 := by
        rw [Derivation.leibniz, Derivation.leibniz_pow, map_sub, Derivation.leibniz, h4]
        simp [PowerSeries.derivative_C]
        ring
      rw [h1, show (1 - 4 * X) * (2 * B * d⁄dX B) = 2 * B * ((1 - 4 * X) * d⁄dX B) by ring,
        hode]
      simp
      ring
    · simp [B]
  have hE : (1 - 4 * X) * E = X := by
    ext n
    rw [sub_mul, one_mul, map_sub, mul_assoc, h4, coeff_C_mul, coeff_X]
    cases n with
    | zero => simp [E, ec]
    | succ n =>
      rw [coeff_succ_X_mul, coeff_mk, coeff_mk]
      cases n with
      | zero => simp [ec]
      | succ n => simp [ec]; ring
  have hne : (1 - 4 * X : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg (constantCoeff (R := ℚ)) h
    simp at this
  have hT : T * T + T = E := by
    have h40 : (4 : ℚ⟦X⟧) ≠ 0 := by
      rw [h4]; intro h
      have := congrArg (constantCoeff (R := ℚ)) h
      simp at this
    apply mul_left_cancel₀ hne
    apply mul_left_cancel₀ h40
    rw [hE]
    rw [hBT] at hB
    linear_combination hB
  have := congrArg (coeff (R := ℚ) n) hT
  rw [map_add, coeff_mul, coeff_mk, coeff_mk] at this
  simp only [coeff_mk, T] at this
  exact_mod_cast this

section Fix
variable {A : Type*} [NormedRing A]

theorem idemFix_eq (a : A) :
    idemFix a = a + (a * hT (a - a * a) + a * hT (a - a * a) - hT (a - a * a)) := by
  simp only [idemFix]; noncomm_ring

theorem norm_tc_term_le (y : A) (n : ℕ) : ‖tc n • y ^ n‖ ≤ (4 * ‖y‖) ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    refine (norm_nsmul_le).trans ?_
    rw [mul_pow]
    refine mul_le_mul ?_ (norm_pow_le' y n.succ_pos) (norm_nonneg _) (by positivity)
    exact_mod_cast tc_le (n + 1)

theorem norm_tc_term_succ_le (y : A) (n : ℕ) :
    ‖tc (n + 1) • y ^ (n + 1)‖ ≤ (4 * ‖y‖) ^ n * ‖y‖ := by
  refine (norm_nsmul_le).trans ?_
  calc (tc (n + 1) : ℝ) * ‖y ^ (n + 1)‖ ≤ 4 ^ n * ‖y‖ ^ (n + 1) := by
        refine mul_le_mul ?_ (norm_pow_le' y n.succ_pos) (norm_nonneg _) (by positivity)
        exact_mod_cast tc_succ_le n
    _ = (4 * ‖y‖) ^ n * ‖y‖ := by rw [mul_pow]; ring

theorem summable_norm_tc {y : A} (h : 4 * ‖y‖ < 1) : Summable fun n => ‖tc n • y ^ n‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_tc_term_le y)
    (summable_geometric_of_lt_one (by positivity) h)

theorem norm_hT_le {y : A} (h : 4 * ‖y‖ < 1) : ‖hT y‖ ≤ ‖y‖ / (1 - 4 * ‖y‖) := by
  have hs := summable_norm_tc h
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  rw [hs.tsum_eq_zero_add]
  have hg := summable_geometric_of_lt_one (by positivity) h
  simp only [tc_zero, zero_smul, norm_zero, zero_add]
  refine (((summable_nat_add_iff 1).2 hs).tsum_le_tsum (norm_tc_term_succ_le y)
    (hg.mul_right _)).trans ?_
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by positivity) h, div_eq_inv_mul]

@[simp] theorem hT_zero : hT (0 : A) = 0 := by
  unfold hT
  rw [← tsum_zero (α := A) (β := ℕ)]
  congr 1
  funext n
  cases n with
  | zero => simp
  | succ n => simp

theorem idemFix_of_idem {a : A} (h : a * a = a) : idemFix a = a := by simp [idemFix, h]

theorem norm_idemFix_sub_le {a : A} (h : 4 * ‖a - a * a‖ < 1) :
    ‖idemFix a - a‖ ≤ (2 * ‖a‖ + 1) * (‖a - a * a‖ / (1 - 4 * ‖a - a * a‖)) := by
  have h1 : idemFix a - a = (a + a) * hT (a - a * a) - hT (a - a * a) := by
    simp only [idemFix]; noncomm_ring
  have h2 := norm_hT_le h
  rw [h1]
  calc _ ≤ ‖a + a‖ * ‖hT (a - a * a)‖ + ‖hT (a - a * a)‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_mul_le _ _) _)
    _ ≤ (2 * ‖a‖) * ‖hT (a - a * a)‖ + ‖hT (a - a * a)‖ := by
        gcongr; rw [two_mul]; exact norm_add_le _ _
    _ = (2 * ‖a‖ + 1) * ‖hT (a - a * a)‖ := by ring
    _ ≤ _ := by gcongr

theorem norm_idemFix_sub_le' {a : A} (h : 8 * ‖a - a * a‖ ≤ 1) :
    ‖idemFix a - a‖ ≤ (2 * ‖a‖ + 1) * (2 * ‖a - a * a‖) := by
  refine (norm_idemFix_sub_le (by linarith [norm_nonneg (a - a * a)])).trans ?_
  gcongr
  rw [div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg (a - a * a)]

theorem continuousAt_hT [CompleteSpace A] {y : A} (h : 4 * ‖y‖ < 1) : ContinuousAt (hT (A := A)) y := by
  obtain ⟨r, hr1, hr2⟩ := exists_between (show ‖y‖ < 1 / 4 by linarith)
  have hr0 : 0 ≤ r := (norm_nonneg y).trans hr1.le
  have hc : ContinuousOn (hT (A := A)) (Metric.closedBall 0 r) := by
    refine continuousOn_tsum (u := fun n => (4 * r) ^ n) (fun n => by fun_prop)
      (summable_geometric_of_lt_one (by positivity) (by linarith)) fun n x hx => ?_
    refine (norm_tc_term_le x n).trans (pow_le_pow_left₀ (by positivity) ?_ n)
    have : ‖x‖ ≤ r := by simpa using hx
    linarith
  refine hc.continuousAt (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds ?_)
    Metric.ball_subset_closedBall)
  simpa using hr1

theorem continuousAt_idemFix [CompleteSpace A] {a : A} (h : 4 * ‖a - a * a‖ < 1) :
    ContinuousAt (idemFix (A := A)) a := by
  have h1 : ContinuousAt (fun a : A => hT (a - a * a)) a :=
    ContinuousAt.comp (f := fun a : A => a - a * a) (continuousAt_hT h) (by fun_prop)
  unfold idemFix
  exact continuousAt_id.add (((continuousAt_id.add continuousAt_id).sub continuousAt_const).mul h1)

theorem continuous_idemFix_comp [CompleteSpace A] {Z : Type*} [TopologicalSpace Z] {f : Z → A}
    (hf : Continuous f) (h : ∀ z, 4 * ‖f z - f z * f z‖ < 1) :
    Continuous fun z => idemFix (f z) :=
  continuous_iff_continuousAt.2 fun z => (continuousAt_idemFix (h z)).comp hf.continuousAt

theorem hT_mul_self_of_summable [CompleteSpace A] {y : A}
    (hs : Summable fun n => ‖tc n • y ^ n‖) (hgeo : Summable fun n : ℕ => (4 • y) ^ n) :
    (1 - 4 • y) * (hT y * hT y + hT y) = y := by
  have hcoef : ∀ n, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, (tc x.1 • y ^ x.1) * (tc x.2 • y ^ x.2) =
      (∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, tc x.1 * tc x.2) • y ^ n := by
    intro n
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [smul_mul_smul_comm, ← pow_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
  have h1 : hT y * hT y = ∑' n, (∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, tc x.1 * tc x.2) • y ^ n := by
    unfold hT
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs hs]
    exact tsum_congr hcoef
  have hs1 : Summable fun n => (∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, tc x.1 * tc x.2) • y ^ n := by
    have := (summable_norm_sum_mul_antidiagonal_of_summable_norm hs hs).of_norm
    exact this.congr hcoef
  have h2 : hT y * hT y + hT y = ∑' n, ec n • y ^ n := by
    rw [h1, hT, ← hs1.tsum_add hs.of_norm]
    refine tsum_congr fun n => ?_
    rw [← add_smul, tc_conv]
  have h3 : ∑' n, ec n • y ^ n = y * ∑' n : ℕ, (4 • y) ^ n := by
    have hterm : ∀ n, ec (n + 1) • y ^ (n + 1) = y * (4 • y) ^ n := by
      intro n; rw [ec, smul_pow, mul_smul_comm, pow_succ']
    have hs3 : Summable fun n => ec n • y ^ n := by
      rw [← summable_nat_add_iff 1]
      exact (hgeo.mul_left y).congr fun n => (hterm n).symm
    rw [hs3.tsum_eq_zero_add, tsum_congr hterm, hgeo.tsum_mul_left]
    simp [ec]
  rw [h2, h3]
  have h4 : (1 - 4 • y) * (y * ∑' n : ℕ, (4 • y) ^ n) = y * ((1 - 4 • y) * ∑' n : ℕ, (4 • y) ^ n) := by
    noncomm_ring
  rw [h4, hgeo.one_sub_mul_tsum_pow, mul_one]

theorem hT_mul_self [CompleteSpace A] {y : A} (h : 4 * ‖y‖ < 1) :
    (1 - 4 • y) * (hT y * hT y + hT y) = y :=
  hT_mul_self_of_summable (summable_norm_tc h)
    (summable_geometric_of_norm_lt_one ((norm_nsmul_le).trans_lt (by simpa using h)))

theorem commute_hT {a y : A} (h : Commute a y) : Commute a (hT y) :=
  Commute.tsum_right a fun n => (h.pow_right n).smul_right (tc n)

theorem idemFix_mul_self_of_summable [CompleteSpace A] {a : A}
    (hs : Summable fun n => ‖tc n • (a - a * a) ^ n‖)
    (hgeo : Summable fun n : ℕ => (4 • (a - a * a)) ^ n) :
    idemFix a * idemFix a = idemFix a := by
  have hc : Commute a (hT (a - a * a)) :=
    commute_hT ((Commute.refl a).sub_right ((Commute.refl a).mul_right (Commute.refl a)))
  have hk := hT_mul_self_of_summable hs hgeo
  unfold idemFix
  set T := hT (a - a * a) with hTdef
  have hTa : T * a = a * T := hc.eq.symm
  have hTa' : ∀ x, T * (a * x) = a * (T * x) := fun x => by rw [← mul_assoc, hTa, mul_assoc]
  have key : (a + (a + a - 1) * T) * (a + (a + a - 1) * T) - (a + (a + a - 1) * T) =
      (1 - 4 • (a - a * a)) * (T * T + T) - (a - a * a) := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, hTa, hTa', one_mul,
      smul_sub, smul_mul_assoc]
    noncomm_ring
  rw [hk, sub_self] at key
  exact sub_eq_zero.1 key

theorem idemFix_mul_self [CompleteSpace A] {a : A} (h : 4 * ‖a - a * a‖ < 1) :
    idemFix a * idemFix a = idemFix a :=
  idemFix_mul_self_of_summable (summable_norm_tc h)
    (summable_geometric_of_norm_lt_one ((norm_nsmul_le).trans_lt (by simpa using h)))

theorem idemFix_mem {S : Subring A} (hS : IsClosed (S : Set A)) {a : A} (ha : a ∈ S) :
    idemFix a ∈ S := by
  refine S.add_mem ha (S.mul_mem (S.sub_mem (S.add_mem ha ha) S.one_mem) ?_)
  exact tsum_mem hS fun n => S.nsmul_mem (S.pow_mem (S.sub_mem ha (S.mul_mem ha ha)) n) _

theorem idemFix_compl (a : A) : idemFix (1 - a) = 1 - idemFix a := by
  have h : 1 - a - (1 - a) * (1 - a) = a - a * a := by noncomm_ring
  unfold idemFix
  rw [h]
  noncomm_ring

theorem commute_idemFix {a b : A} (h : Commute a b) : Commute a (idemFix b) :=
  h.add_right (((h.add_right h).sub_right (Commute.one_right _)).mul_right
    (commute_hT (h.sub_right (h.mul_right h))))

def idemTrunc (k : ℕ) (a : A) : A :=
  a + (a + a - 1) * ∑ i ∈ Finset.range (k + 1), tc i • (a - a * a) ^ i

theorem commute_idemTrunc {a b : A} (h : Commute a b) (k : ℕ) :
    Commute a (idemTrunc k b) :=
  h.add_right (((h.add_right h).sub_right (Commute.one_right _)).mul_right
    (Commute.sum_right _ _ _ fun i _ => ((h.sub_right (h.mul_right h)).pow_right i).smul_right _))

section Adjoint

variable [StarRing A] {a J : A}

theorem star_pow_intertwine (ha : star a * J = J * a) (k : ℕ) :
    star (a ^ k) * J = J * a ^ k := by
  rw [star_pow]
  exact ((show SemiconjBy J a (star a) from ha.symm).pow_right k).symm

theorem star_poly_intertwine (ha : star a * J = J * a) (S : Finset ℕ) :
    star (∑ i ∈ S, tc i • (a - a * a) ^ i) * J =
      J * ∑ i ∈ S, tc i • (a - a * a) ^ i := by
  have h : star (a - a * a) * J = J * (a - a * a) := by
    rw [star_sub, star_mul, sub_mul, mul_sub, mul_assoc, ha, ← mul_assoc, ha, mul_assoc]
  rw [star_sum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [star_nsmul, smul_mul_assoc, star_pow_intertwine h, mul_smul_comm]

theorem star_combination_intertwine {b : A} (ha : star a * J = J * a)
    (hb : star b * J = J * b) (hc : Commute a b) :
    star (a + (a + a - 1) * b) * J = J * (a + (a + a - 1) * b) := by
  have hf : star (a + a - 1) * J = J * (a + a - 1) := by
    simp only [star_sub, star_add, star_one, sub_mul, add_mul, mul_add, mul_sub,
      one_mul, mul_one, ha]
  have hcomm := ((hc.add_left hc).sub_left (Commute.one_left _)).eq
  rw [star_add, star_mul, add_mul, ha, mul_assoc, hf, ← mul_assoc, hb, mul_assoc,
    ← hcomm, ← mul_add]

theorem star_idemTrunc_intertwine (ha : star a * J = J * a) (k : ℕ) :
    star (idemTrunc k a) * J = J * idemTrunc k a :=
  star_combination_intertwine ha (star_poly_intertwine ha _)
    (Commute.sum_right _ _ _ fun i _ =>
      (((Commute.refl a).sub_right ((Commute.refl a).mul_right
        (Commute.refl a))).pow_right i).smul_right _)

theorem star_idemFix_intertwine [ContinuousStar A] (ha : star a * J = J * a) :
    star (idemFix a) * J = J * idemFix a := by
  refine star_combination_intertwine ha ?_
    (commute_hT ((Commute.refl a).sub_right ((Commute.refl a).mul_right (Commute.refl a))))
  by_cases h : Summable fun n => tc n • (a - a * a) ^ n
  · have hc : IsClosed {b : A | star b * J = J * b} :=
      isClosed_eq (continuous_star.mul continuous_const) (continuous_const.mul continuous_id)
    exact hc.mem_of_tendsto h.hasSum (Filter.Eventually.of_forall (star_poly_intertwine ha))
  · rw [hT, tsum_eq_zero_of_not_summable h]; simp

end Adjoint

end Fix

section Paired

open scoped Matrix.Norms.Operator

variable {X B : Type*} [Fintype X] [NormedRing B]

theorem summable_norm_of_domNorm {f : ℕ → Matrix (X × X) (X × X) B}
    (h : Summable fun n => domNorm (f n)) : Summable fun n => ‖f n‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => opNorm_le_card_domNorm (f n))
    (h.mul_left _)

theorem domNorm_tsum_le [CompleteSpace B] [DecidableEq X] {f : ℕ → Matrix (X × X) (X × X) B}
    (h : Summable fun n => domNorm (f n)) : domNorm (∑' n, f n) ≤ ∑' n, domNorm (f n) := by
  have hf := (summable_norm_of_domNorm h).of_norm
  exact le_of_tendsto_of_tendsto
    (continuous_domNorm.continuousAt.tendsto.comp hf.hasSum) h.hasSum
    (Filter.Eventually.of_forall fun s => domNorm_sum_le s f)

variable [DecidableEq X]

theorem domNorm_tc_term_succ_le (y : Matrix (X × X) (X × X) B) (n : ℕ) :
    domNorm (tc (n + 1) • y ^ (n + 1)) ≤ (4 * domNorm y) ^ n * domNorm y := by
  refine (domNorm_nsmul_le _ _).trans ?_
  rw [mul_pow, mul_assoc, ← pow_succ]
  exact mul_le_mul (by exact_mod_cast tc_succ_le n) (domNorm_pow_le y n.succ_pos)
    (domNorm_nonneg _) (by positivity)

theorem summable_domNorm_tc {y : Matrix (X × X) (X × X) B} (h : 4 * domNorm y < 1) :
    Summable fun n => domNorm (tc n • y ^ n) := by
  rw [← summable_nat_add_iff 1]
  exact Summable.of_nonneg_of_le (fun _ => domNorm_nonneg _) (domNorm_tc_term_succ_le _)
    ((summable_geometric_of_lt_one (mul_nonneg (by norm_num) (domNorm_nonneg _)) h).mul_right _)

theorem summable_four_domNorm {y : Matrix (X × X) (X × X) B} (h : 4 * domNorm y < 1) :
    Summable fun n : ℕ => domNorm ((4 • y) ^ n) := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ => domNorm_nonneg _) (fun n => ?_)
    ((summable_nat_add_iff 1).mpr
      (summable_geometric_of_lt_one (mul_nonneg (by norm_num) (domNorm_nonneg _)) h))
  refine (domNorm_pow_le _ n.succ_pos).trans (pow_le_pow_left₀ (domNorm_nonneg _) ?_ _)
  simpa using domNorm_nsmul_le 4 y

variable [CompleteSpace B]

theorem idemFix_mul_self_of_domNorm {a : Matrix (X × X) (X × X) B}
    (h : 4 * domNorm (a - a * a) < 1) : idemFix a * idemFix a = idemFix a :=
  idemFix_mul_self_of_summable (summable_norm_of_domNorm (summable_domNorm_tc h))
    (summable_norm_of_domNorm (summable_four_domNorm h)).of_norm

end Paired

end Novikov
