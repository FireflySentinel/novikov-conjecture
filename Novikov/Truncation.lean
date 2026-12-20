module

public import Novikov.Correction

@[expose] public section

noncomputable section

namespace Novikov

open scoped Matrix.Norms.Operator

variable {X B : Type*} [Fintype X] [DecidableEq X] [NormedRing B] [CompleteSpace B]

local notation "D" => Matrix (X × X) (X × X) B

theorem domNorm_hT_tail {y : D} (h : 4 * domNorm y < 1) (k : ℕ) :
    domNorm (hT y - ∑ i ∈ Finset.range (k + 1), tc i • y ^ i) ≤
      (4 * domNorm y) ^ k * (domNorm y / (1 - 4 * domNorm y)) := by
  let f (i : ℕ) := tc i • y ^ i
  have hs := summable_domNorm_tc h
  have hf : Summable f := (summable_norm_of_domNorm hs).of_norm
  have hc := (summable_nat_add_iff (k+1)).mpr hs
  have hd : 0 ≤ domNorm y := domNorm_nonneg _
  have hg := summable_geometric_of_lt_one (by positivity) h
  have hsum : hT y - ∑ i ∈ Finset.range (k + 1), tc i • y ^ i = ∑' n, f (n + (k+1)) := by
    rw [sub_eq_iff_eq_add', hf.sum_add_tsum_nat_add (k+1)]
    rfl
  rw [hsum]
  refine (domNorm_tsum_le (f := fun n => f (n + (k+1))) hc).trans ?_
  have he (n : ℕ) : domNorm (f (n + (k+1))) ≤
      (4 * domNorm y) ^ k * ((4 * domNorm y) ^ n * domNorm y) := by
    rw [Nat.add_comm n, Nat.add_right_comm k 1 n, ← mul_assoc, ← pow_add]
    exact domNorm_tc_term_succ_le _ _
  refine (hc.tsum_le_tsum he ((hg.mul_right _).mul_left _)).trans_eq ?_
  rw [tsum_mul_left, tsum_mul_right, tsum_geometric_of_lt_one (by positivity) h, div_eq_inv_mul]

omit [CompleteSpace B] in
theorem domNorm_linear_factor (a b : D) :
    domNorm ((a + a - 1) * b) ≤ (2 * domNorm a + 1) * domNorm b := by
  rw [sub_mul, one_mul, add_mul (2 * domNorm a) 1, one_mul, two_mul]
  exact (domNorm_sub_le _ _).trans (add_le_add
    ((domNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (domNorm_add_le _ _)
      (domNorm_nonneg _))) (le_refl _))

theorem domNorm_idemFix_sub_trunc {a : D} (h : 4 * domNorm (a - a * a) < 1) (k : ℕ) :
    domNorm (idemFix a - idemTrunc k a) ≤
      (2 * domNorm a + 1) * ((4 * domNorm (a - a * a)) ^ k *
        (domNorm (a - a * a) / (1 - 4 * domNorm (a - a * a)))) := by
  rw [idemFix, idemTrunc, add_sub_add_left_eq_sub, ← mul_sub]
  exact (domNorm_linear_factor _ _).trans
    (mul_le_mul_of_nonneg_left (domNorm_hT_tail h _) (by linarith [domNorm_nonneg a]))

theorem domNorm_idemFix_sub {a : D} (h : 4 * domNorm (a - a * a) < 1) :
    domNorm (idemFix a - a) ≤
      (2 * domNorm a + 1) * (domNorm (a - a * a) / (1 - 4 * domNorm (a - a * a))) := by
  simpa [idemTrunc] using domNorm_idemFix_sub_trunc h 0

theorem domNorm_idemFix_sub_small {a : D} (h : 8 * domNorm (a - a * a) ≤ 1) :
    domNorm (idemFix a - a) ≤ (2 * domNorm a + 1) * (2 * domNorm (a - a * a)) := by
  have hd := domNorm_nonneg (a - a * a)
  have h4 : 4 * domNorm (a - a * a) < 1 := by linarith
  refine (domNorm_idemFix_sub h4).trans
    (mul_le_mul_of_nonneg_left ?_ (by linarith [domNorm_nonneg a]))
  rw [div_le_iff₀ (by linarith)]
  nlinarith

omit [CompleteSpace B] [DecidableEq X] in
theorem domNorm_sub_rev (a b : D) : domNorm (a - b) = domNorm (b - a) := by
  rw [← domNorm_neg, neg_sub]

omit [CompleteSpace B] [DecidableEq X] in
theorem domNorm_defect_near {p : D} (hp : p * p = p) (a : D) :
    domNorm (a - a * a) ≤ (domNorm a + domNorm p + 1) * domNorm (a - p) := by
  have he : a - a * a = (a - p) - ((a - p) * a + p * (a - p)) := by
    rw [mul_sub, sub_mul, hp]
    abel
  rw [he]
  refine (domNorm_sub_le _ _).trans ?_
  refine (add_le_add (le_refl _) ((domNorm_add_le _ _).trans
    (add_le_add (domNorm_mul_le _ _) (domNorm_mul_le _ _)))).trans_eq ?_
  ring

omit [CompleteSpace B] [DecidableEq X] in
theorem domNorm_commuting_idempotents {p q : D} (hp : p * p = p) (hq : q * q = q)
    (hc : Commute p q) (hd : domNorm (p - q) < 1) : p = q := by
  classical
  have hpq := hc.eq
  have he : (p - q) ^ 3 = p - q := by
    have hqp : q * p = p * q := hpq.symm
    have hh : p * (p * q) = p * q := by rw [← mul_assoc, hp]
    simp only [pow_succ, pow_zero, one_mul, mul_sub, sub_mul, hp, hq, hqp, mul_assoc, hh]
    noncomm_ring
  have h := domNorm_pow_le (p - q) (by decide : 0 < 3)
  rw [he] at h
  by_contra hn
  have hn' : 0 < domNorm (p - q) := lt_of_le_of_ne (domNorm_nonneg _) (fun h =>
    hn (sub_eq_zero.mp (domNorm_eq_zero_iff.mp h.symm)))
  have h2 : domNorm (p - q) ^ 2 < domNorm (p - q) := by nlinarith
  have h3 := mul_lt_mul_of_pos_right h2 hn'
  rw [pow_succ] at h
  exact (not_lt_of_ge h) (h3.trans_le (by nlinarith))

omit [CompleteSpace B] [DecidableEq X] in
theorem domNorm_triangle (a b c : D) :
    domNorm (a - c) ≤ domNorm (a - b) + domNorm (b - c) := by
  simpa only [sub_add_sub_cancel] using domNorm_add_le (a - b) (b - c)

omit [CompleteSpace B] [DecidableEq X] in
theorem domNorm_via (a b : D) : domNorm a ≤ domNorm (a - b) + domNorm b := by
  simpa only [sub_add_cancel] using domNorm_add_le (a - b) b

theorem domNorm_trunc_bounds {a : D} {R : ℝ} (hR : 1 ≤ R) (ha : domNorm a ≤ R)
    (hs : 2048 * R ^ 3 * domNorm (a - a * a) ≤ 1) (k : ℕ) :
    domNorm (idemTrunc k a) ≤ 3 * R ∧
    domNorm (idemTrunc k a - idemTrunc k a * idemTrunc k a) ≤
      36 * R ^ 2 * domNorm (a - a * a) * (4 * domNorm (a - a * a)) ^ k ∧
    idemFix (idemTrunc k a) = idemFix a := by
  let d := domNorm (a - a * a)
  let w := idemTrunc k a
  let p := idemFix a
  let t := (4 * d) ^ k
  have hd : 0 ≤ d := domNorm_nonneg _
  have hR0 : 0 ≤ R := by linarith
  have h1 : 1 ≤ R ^ 3 := one_le_pow₀ hR
  have h2 : R ≤ R ^ 3 := le_self_pow₀ hR (by decide)
  have h3 : R ^ 2 ≤ R ^ 3 := pow_le_pow_right₀ hR (by decide)
  have hsmall : 2048 * R ^ 3 * d ≤ 1 := hs
  have hd8 : 8 * d ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right h1 hd]
  have hd4 : 4 * d < 1 := by linarith
  have ht : t ≤ 1 := pow_le_one₀ (by positivity) hd4.le
  have ht0 : 0 ≤ t := by unfold t; positivity
  have hr : 6 * R * d ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right h2 hd]
  have hh : domNorm (p - a) ≤ 6 * R * d := by
    refine (domNorm_idemFix_sub_small hd8).trans ?_
    change (2 * domNorm a + 1) * (2 * d) ≤ _
    nlinarith [mul_le_mul_of_nonneg_right ha hd]
  have hp : domNorm p ≤ 2 * R := (domNorm_via p a).trans (by linarith)
  have htail : domNorm (w - p) ≤ 6 * R * d * t := by
    rw [domNorm_sub_rev]
    refine (domNorm_idemFix_sub_trunc hd4 k).trans ?_
    change (2 * domNorm a + 1) * (t * (d / (1 - 4 * d))) ≤ _
    have hm : d / (1 - 4 * d) ≤ 2 * d := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have ha0 := domNorm_nonneg a
    calc
      _ ≤ (3 * R) * (t * (2 * d)) := by gcongr; linarith
      _ = _ := by ring
  have htail' : domNorm (w - p) ≤ 6 * R * d :=
    htail.trans (mul_le_of_le_one_right (by positivity) ht)
  have hw : domNorm w ≤ 3 * R := (domNorm_via w p).trans (by linarith)
  have hpp : p * p = p := idemFix_mul_self_of_domNorm hd4
  have he : domNorm (w - w * w) ≤ 36 * R ^ 2 * d * t := by
    refine (domNorm_defect_near hpp w).trans ?_
    calc
      _ ≤ (6 * R) * (6 * R * d * t) := by
        apply mul_le_mul _ htail (domNorm_nonneg _) (by positivity)
        linarith
      _ = _ := by ring
  refine ⟨hw, he, ?_⟩
  have he' : domNorm (w - w * w) ≤ 36 * R ^ 2 * d :=
    he.trans (mul_le_of_le_one_right (by positivity) ht)
  have hw8 : 8 * domNorm (w - w * w) ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right h3 hd, domNorm_nonneg (w - w * w)]
  have hww : idemFix w * idemFix w = idemFix w :=
    idemFix_mul_self_of_domNorm (by linarith)
  have hc : Commute (idemFix w) p :=
    (commute_idemFix (commute_idemTrunc (commute_idemFix (Commute.refl a)).symm k)).symm
  refine domNorm_commuting_idempotents hww hpp hc ?_
  have hq : domNorm (idemFix w - w) ≤ 504 * R ^ 3 * d := by
    refine (domNorm_idemFix_sub_small hw8).trans ?_
    calc
      _ ≤ (7 * R) * (2 * (36 * R ^ 2 * d)) := by
        apply mul_le_mul _ (mul_le_mul_of_nonneg_left he' (by norm_num))
          (mul_nonneg (by norm_num) (domNorm_nonneg _)) (by positivity)
        linarith
      _ = _ := by ring
  refine (domNorm_triangle (idemFix w) w p).trans_lt ?_
  nlinarith [mul_le_mul_of_nonneg_right h2 hd, domNorm_nonneg (w - p)]

end Novikov
