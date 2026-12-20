module

public import Novikov.BottPairNorm
public import Novikov.CorrectionPath

@[expose] public section

noncomputable section

open Filter Topology

namespace Novikov.Cut

variable {R : Type*} [NormedRing R] [CompleteSpace R] (q : RingSeminorm R)

omit [CompleteSpace R] in
theorem seminorm_nsmul_le (k : ℕ) (a : R) : q (k • a) ≤ k*q a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul,Nat.cast_succ,add_mul,one_mul]
    exact (map_add_le_add q _ _).trans (add_le_add ih le_rfl)

omit [CompleteSpace R] in
theorem seminorm_tc_succ_le (y : R) (n : ℕ) :
    q (tc (n+1) • y^(n+1)) ≤ (4*q y)^n*q y := by
  refine (seminorm_nsmul_le q _ _).trans ?_
  rw [mul_pow,mul_assoc,← pow_succ]
  exact mul_le_mul (by exact_mod_cast tc_succ_le n) (map_pow_le_pow q y (Nat.succ_ne_zero n))
    (apply_nonneg _ _) (by positivity)

omit [CompleteSpace R] in
theorem summable_seminorm_tc {y : R} (hy : 4*q y < 1) :
    Summable fun n => q (tc n • y^n) := by
  rw [← summable_nat_add_iff 1]
  exact Summable.of_nonneg_of_le (fun _ => apply_nonneg _ _) (seminorm_tc_succ_le q y)
    ((summable_geometric_of_lt_one (mul_nonneg (by norm_num) (apply_nonneg q y)) hy).mul_right _)

omit [CompleteSpace R] in
theorem summable_four_seminorm {y : R} (hy : 4*q y < 1) :
    Summable fun n : ℕ => q ((4 • y)^n) := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ => apply_nonneg _ _) (fun n => ?_)
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one
      (mul_nonneg (by norm_num) (apply_nonneg q y)) hy))
  refine (map_pow_le_pow q _ (Nat.succ_ne_zero n)).trans (pow_le_pow_left₀ (apply_nonneg _ _) ?_ _)
  simpa using seminorm_nsmul_le q 4 y

omit [CompleteSpace R] in
theorem seminorm_norm_summable {C : ℝ} (hC : ∀ y : R, ‖y‖ ≤ C*q y)
    {f : ℕ → R} (hf : Summable fun n => q (f n)) : Summable fun n => ‖f n‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hC (f n)) (hf.mul_left C)

theorem idemFix_mul_self_seminorm {C : ℝ} (hC : ∀ y : R, ‖y‖ ≤ C*q y)
    {a : R} (h : 4*q (a-a*a) < 1) : idemFix a * idemFix a = idemFix a :=
  idemFix_mul_self_of_summable (seminorm_norm_summable q hC (summable_seminorm_tc q h))
    (seminorm_norm_summable q hC (summable_four_seminorm q h)).of_norm

theorem continuousAt_hT_seminorm {C : ℝ} (hC : 0 ≤ C) (hC' : ∀ y : R, ‖y‖ ≤ C*q y)
    (hq : Continuous q) {y : R} (hy : 4*q y < 1) : ContinuousAt hT y := by
  obtain ⟨r,hr,hr'⟩ := exists_between (show q y < 1/4 by linarith)
  have hr0 : 0 ≤ r := (apply_nonneg q y).trans hr.le
  have hc : ContinuousOn hT {z : R | q z < r} := by
    refine continuousOn_tsum (u := fun n => C*(4*r)^n) (fun n => by fun_prop)
      ((summable_geometric_of_lt_one (by positivity) (by linarith : 4*r < 1)).mul_left _) ?_
    intro n z hz
    apply (hC' _).trans
    apply mul_le_mul_of_nonneg_left _ hC
    cases n with
    | zero => simp
    | succ n =>
      refine (seminorm_tc_succ_le q z n).trans ?_
      rw [pow_succ]
      change q z < r at hz
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith : 4*q z ≤ 4*r) _)
        (by linarith : q z ≤ 4*r) (apply_nonneg _ _) (by positivity)
  exact hc.continuousAt ((isOpen_lt hq continuous_const).mem_nhds hr)

theorem continuousAt_idemFix_seminorm {C : ℝ} (hC : 0 ≤ C) (hC' : ∀ y : R, ‖y‖ ≤ C*q y)
    (hq : Continuous q) {a : R} (h : 4*q (a-a*a) < 1) : ContinuousAt idemFix a := by
  have h1 : ContinuousAt (fun a : R => hT (a-a*a)) a := ContinuousAt.comp (f := fun a : R => a-a*a)
    (continuousAt_hT_seminorm q hC hC' hq h) (by fun_prop)
  unfold idemFix
  exact continuousAt_id.add (((continuousAt_id.add continuousAt_id).sub continuousAt_const).mul h1)

theorem continuous_idemFix_seminorm {C : ℝ} (hC : 0 ≤ C) (hC' : ∀ y : R, ‖y‖ ≤ C*q y)
    (hq : Continuous q) {Y : Type*} [TopologicalSpace Y] {f : Y → R} (hf : Continuous f)
    (h : ∀ y, 4*q (f y-f y*f y) < 1) : Continuous fun y => idemFix (f y) :=
  continuous_iff_continuousAt.mpr fun y => (continuousAt_idemFix_seminorm q hC hC' hq (h y)).comp hf.continuousAt


theorem seminorm_tsum_le {C : ℝ} (hC : ∀ y : R, ‖y‖ ≤ C*q y) (hq : Continuous q)
    {f : ℕ→R} (hf : Summable fun n=>q (f n)) : q (∑' n, f n) ≤ ∑' n, q (f n) := by
  have hs := (seminorm_norm_summable q hC hf).of_norm
  exact le_of_tendsto_of_tendsto (hq.continuousAt.tendsto.comp hs.hasSum) hf.hasSum
    (Filter.Eventually.of_forall fun s => seminorm_sum_le q s f)

theorem seminorm_hT_le {C : ℝ} (hC : ∀ y : R, ‖y‖ ≤ C*q y) (hq : Continuous q)
    {y : R} (hy : 4*q y < 1) :
    q (hT y) ≤ q y/(1-4*q y) := by
  have hs := summable_seminorm_tc q hy
  refine (seminorm_tsum_le q hC hq hs).trans ?_
  rw [hs.tsum_eq_zero_add]
  have hg := summable_geometric_of_lt_one (by positivity : 0 ≤ 4*q y) hy
  simp only [tc_zero,zero_smul,map_zero,zero_add]
  refine (((summable_nat_add_iff 1).2 hs).tsum_le_tsum (seminorm_tc_succ_le q y)
    (hg.mul_right _)).trans ?_
  rw [tsum_mul_right,tsum_geometric_of_lt_one (by positivity) hy,div_eq_inv_mul]

theorem seminorm_idemFix_sub_le {C : ℝ} (hC : ∀ y : R, ‖y‖ ≤ C*q y) (hq : Continuous q)
    {v : R} (h : 4*q (v-v*v) < 1) :
    q (idemFix v - v) ≤ (2*q v+q 1)*(q (v-v*v)/(1-4*q (v-v*v))) := by
  have hdef : idemFix v-v=(v+v-1)*hT (v-v*v) := by unfold idemFix; noncomm_ring
  rw [hdef]
  have hA : q (v+v-1) ≤ 2*q v+q 1 := by
    rw [sub_eq_add_neg,two_mul]
    exact (map_add_le_add q _ _).trans (add_le_add (map_add_le_add q _ _) (by rw [map_neg_eq_map]))
  exact (map_mul_le_mul q _ _).trans (mul_le_mul hA (seminorm_hT_le q hC hq h)
    (apply_nonneg q _) (by positivity))

theorem seminorm_idemFix_sub_le' {C : ℝ} (hC : ∀ y : R, ‖y‖ ≤ C*q y) (hq : Continuous q)
    {v : R} (h : 8*q (v-v*v) ≤ 1) :
    q (idemFix v-v) ≤ (2*q v+q 1)*(2*q (v-v*v)) := by
  refine (seminorm_idemFix_sub_le q hC hq (by linarith [apply_nonneg q (v-v*v)])).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_iff₀ (by linarith [apply_nonneg q (v-v*v)])]
  nlinarith [apply_nonneg q (v-v*v)]

end Novikov.Cut
