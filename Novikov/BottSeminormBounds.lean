module

public import Novikov.BottNorm

@[expose] public section

noncomputable section

open scoped Classical Matrix
open Matrix

namespace Novikov.Cut

variable {D : Type*} [Ring D] [Algebra ℝ D]
variable (q : RingSeminorm D) (hq : ∀ (c : ℝ) (a : D), q (c•a) ≤ ‖c‖*q a)

local notation "M" => D
local notation "N" => q

include hq

theorem semi_half_mul_le (a b : M) {m e : ℝ}
    (hm : 0 ≤ m) (_he : 0 ≤ e) (ha : N a ≤ m) (hb : N b ≤ e) :
    N ((1/2:ℝ) • (a*b)) ≤ (1/2)*m*e := by
  calc
    _ ≤ ‖(1/2:ℝ)‖ * N (a*b) := hq _ _
    _ ≤ (1/2)*m*e := by
      rw [Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ)),mul_assoc]
      gcongr
      exact (map_mul_le_mul q _ _).trans (mul_le_mul ha hb (apply_nonneg q _) hm)

theorem semi_column_le (a d : M) {m e : ℝ}
    (hm : 1 ≤ m) (he : 0 ≤ e) (he' : e ≤ 1)
    (ha : N a ≤ m) (_hd : N d ≤ m) (hr : N (1-d*a) ≤ e)
    (s : Fin 3) : N (Column.col a d s) ≤ 2*m := by
  let r : M := 1-d*a
  have hhalf : N ((1/2:ℝ) • (a*r)) ≤ (1/2)*m*e :=
    semi_half_mul_le q hq _ _ (by linarith) he ha hr
  have hhalf' : N ((1/2:ℝ) • (a*r)) ≤ m := by
    nlinarith [mul_le_mul_of_nonneg_left he' (show 0 ≤ m by linarith)]
  fin_cases s
  · exact hr.trans (by linarith)
  · exact hhalf'.trans (by linarith)
  · exact (map_add_le_add q _ _).trans (by linarith [ha,hhalf'])

theorem semi_row_le (a d : M) {m e : ℝ}
    (hm : 1 ≤ m) (he : 0 ≤ e) (he' : e ≤ 1)
    (_ha : N a ≤ m) (hd : N d ≤ m) (hr : N (1-d*a) ≤ e)
    (s : Fin 3) : N (Column.row a d s) ≤ 2*m := by
  let r : M := 1-d*a
  have hhalf : N ((1/2:ℝ) • (r*d)) ≤ (1/2)*e*m :=
    semi_half_mul_le q hq _ _ he (by linarith) hr hd
  have hhalf' : N ((1/2:ℝ) • (r*d)) ≤ m := by
    nlinarith [mul_le_mul_of_nonneg_right he' (show 0 ≤ m by linarith)]
  fin_cases s
  · exact hr.trans (by linarith)
  · change N (-((1/2:ℝ) • (r*d))) ≤ 2*m
    rw [map_neg_eq_map q]
    exact hhalf'.trans (by linarith)
  · exact (map_add_le_add q _ _).trans (by linarith [hd,hhalf'])

theorem semi_column_defect (a d : M) {m e : ℝ}
    (hm : 1 ≤ m) (he : 0 ≤ e)
    (ha : N a ≤ m) (hr : N (1-d*a) ≤ e)
    (s : Fin 3) (hs : s ≠ 2) : N (Column.col a d s) ≤ m*e := by
  let r : M := 1-d*a
  have hhalf := semi_half_mul_le q hq a r (show 0 ≤ m by linarith) he ha hr
  have hp : 0 ≤ m*e := mul_nonneg (by linarith) he
  fin_cases s
  · exact hr.trans (by nlinarith)
  · exact hhalf.trans (by linarith)
  · contradiction

theorem semi_row_defect (a d : M) {m e : ℝ}
    (hm : 1 ≤ m) (he : 0 ≤ e)
    (hd : N d ≤ m) (hr : N (1-d*a) ≤ e)
    (s : Fin 3) (hs : s ≠ 2) : N (Column.row a d s) ≤ m*e := by
  let r : M := 1-d*a
  have hhalf := semi_half_mul_le q hq r d he (show 0 ≤ m by linarith) hr hd
  have hp : 0 ≤ m*e := mul_nonneg (by linarith) he
  fin_cases s
  · exact hr.trans (by nlinarith)
  · change N (-((1/2:ℝ) • (r*d))) ≤ m*e
    rw [map_neg_eq_map q]
    exact hhalf.trans (by nlinarith)
  · contradiction

omit hq in theorem semi_columnProj_last_difference (a d : M) :
    Column.proj a d 2 2 - 1 =
      -(1-a*d) + a*(1-d*a)*d + (1/4:ℝ) • (a*(1-d*a)*(1-d*a)*d) := by
  change (a + (1/2:ℝ) • (a*(1-d*a))) * (d + (1/2:ℝ) • ((1-d*a)*d)) - 1 = _
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,mul_assoc]
  norm_num
  module

theorem semi_columnProj_difference (a d : M) {m e : ℝ}
    (hm : 1 ≤ m) (he : 0 ≤ e) (he' : e ≤ 1)
    (ha : N a ≤ m) (hd : N d ≤ m) (hr : N (1-d*a) ≤ e) (hs : N (1-a*d) ≤ e)
    (i j : Fin 3) :
    N (Column.proj a d i j - Column.third M i j) ≤ 3*m*m*e := by
  by_cases hij : i=2 ∧ j=2
  · obtain ⟨rfl,rfl⟩ := hij
    rw [show Column.third M 2 2 = 1 from rfl,semi_columnProj_last_difference]
    have hprod : N (a*(1-d*a)) ≤ m*e :=
      (map_mul_le_mul q _ _).trans (mul_le_mul ha hr (apply_nonneg q _) (by linarith))
    have hprod' : N (a*(1-d*a)*d) ≤ m*e*m := (map_mul_le_mul q _ _).trans
      (mul_le_mul hprod hd (apply_nonneg q _) (by positivity))
    have hprod2 : N (a*(1-d*a)*(1-d*a)) ≤ m*e*e := (map_mul_le_mul q _ _).trans
      (mul_le_mul hprod hr (apply_nonneg q _) (by positivity))
    have hprod2' : N (a*(1-d*a)*(1-d*a)*d) ≤ m*e*e*m := (map_mul_le_mul q _ _).trans
      (mul_le_mul hprod2 hd (apply_nonneg q _) (by positivity))
    have hh : N ((1/4:ℝ) • (a*(1-d*a)*(1-d*a)*d)) ≤ (1/4)*(m*e*e*m) := by
      refine (hq _ _).trans ?_
      rw [Real.norm_of_nonneg (by norm_num : 0 ≤ (1/4:ℝ))]
      gcongr
    have hadd1 := map_add_le_add q (-(1-a*d)) (a*(1-d*a)*d)
    have hadd2 := map_add_le_add q (-(1-a*d)+a*(1-d*a)*d)
      ((1/4:ℝ) • (a*(1-d*a)*(1-d*a)*d))
    calc
      _ ≤ N (-(1-a*d)) + N (a*(1-d*a)*d) +
          N ((1/4:ℝ) • (a*(1-d*a)*(1-d*a)*d)) :=
        hadd2.trans (add_le_add hadd1 le_rfl)
      _ ≤ e + m*e*m + (1/4)*(m*e*e*m) := by rw [map_neg_eq_map q]; gcongr
      _ ≤ 3*m*m*e := by
        have h1 : e ≤ m*m*e := by nlinarith [mul_nonneg (show 0 ≤ m*m-1 by nlinarith) he]
        have h2 : m*e*e*m ≤ m*m*e := by
          nlinarith [mul_le_mul_of_nonneg_right he' (show 0 ≤ m*m*e by positivity)]
        nlinarith
  · have hthird : Column.third M i j = 0 := by
      rw [Column.third,Matrix.single_apply,ite_eq_right (fun he => hij ⟨he.1.symm,he.2.symm⟩)]
    rw [hthird,sub_zero]
    change N (Column.col a d i * Column.row a d j) ≤ _
    rcases not_and_or.mp hij with hi | hj
    · have hcol := semi_column_defect q hq a d hm he ha hr i hi
      have hrow := semi_row_le q hq a d hm he he' ha hd hr j
      exact (map_mul_le_mul q _ _).trans ((mul_le_mul hcol hrow (apply_nonneg q _) (by positivity)).trans (by nlinarith [show 0 ≤ m*m*e by positivity]))
    · have hcol := semi_column_le q hq a d hm he he' ha hd hr i
      have hrow := semi_row_defect q hq a d hm he hd hr j hj
      exact (map_mul_le_mul q _ _).trans ((mul_le_mul hcol hrow (apply_nonneg q _) (by positivity)).trans (by nlinarith [show 0 ≤ m*m*e by positivity]))


end Novikov.Cut
