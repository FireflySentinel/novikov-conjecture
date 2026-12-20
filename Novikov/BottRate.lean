module

public import Novikov.BottIteration

@[expose] public section

noncomputable section

open Filter Asymptotics Topology

namespace Novikov.Cut

def ExpControlled (f : ℕ → ℝ) : Prop :=
  ∃ a : ℝ, 0 ≤ a ∧ ∀ᶠ n in atTop, 0 ≤ f n ∧ f n ≤ Real.exp (a*n)

theorem expControlled_const (c : ℝ) (hc : 0 ≤ c) : ExpControlled (fun _=>c) := by
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  refine ⟨hc,?_⟩
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h := Real.add_one_le_exp (c*n)
  exact (by nlinarith : c ≤ c*n+1).trans h

theorem expControlled_mul {f g : ℕ→ℝ} (hf : ExpControlled f) (hg : ExpControlled g) :
    ExpControlled fun n=>f n*g n := by
  obtain ⟨a,ha,hfa⟩:=hf
  obtain ⟨b,hb,hgb⟩:=hg
  refine ⟨a+b,by linarith,?_⟩
  filter_upwards [hfa,hgb] with n hn hgn
  refine ⟨mul_nonneg hn.1 hgn.1,(mul_le_mul hn.2 hgn.2 hgn.1 (Real.exp_nonneg _)).trans_eq ?_⟩
  rw [← Real.exp_add]
  congr 1
  ring

theorem expControlled_add {f g : ℕ→ℝ} (hf : ExpControlled f) (hg : ExpControlled g) :
    ExpControlled fun n=>f n+g n := by
  obtain ⟨a,ha,hfa⟩:=hf
  obtain ⟨b,hb,hgb⟩:=hg
  refine ⟨a+b+1,by linarith,?_⟩
  filter_upwards [hfa,hgb,eventually_ge_atTop (1:ℕ)] with n hfn hgn hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have haf : Real.exp (a*n) ≤ Real.exp ((a+b)*n) := Real.exp_le_exp.mpr (by nlinarith)
  have hbg : Real.exp (b*n) ≤ Real.exp ((a+b)*n) := Real.exp_le_exp.mpr (by nlinarith)
  have htwo : (2:ℝ) ≤ Real.exp n := (by linarith : 2 ≤ (n:ℝ)+1).trans (Real.add_one_le_exp _)
  refine ⟨add_nonneg hfn.1 hgn.1,?_⟩
  calc
    _ ≤ Real.exp (a*n)+Real.exp (b*n) := add_le_add hfn.2 hgn.2
    _ ≤ 2*Real.exp ((a+b)*n) := by linarith
    _ ≤ Real.exp n * Real.exp ((a+b)*n) :=
      mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem expControlled_pow {f : ℕ→ℝ} (hf : ExpControlled f) (k : ℕ) :
    ExpControlled fun n=>f n^k := by
  induction k with
  | zero => simpa only [pow_zero] using expControlled_const 1 zero_le_one
  | succ k ih =>
    simpa only [pow_succ] using expControlled_mul ih hf

theorem argumentBound_controlled {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C) {V : ℕ→ℝ}
    (hV : ExpControlled V) : ExpControlled fun n=>argumentBound L C (V n) := by
  unfold argumentBound
  exact expControlled_mul (expControlled_const _ (by positivity))
    (expControlled_add (expControlled_const 1 (by norm_num)) (expControlled_mul (expControlled_const 2 (by norm_num)) hV))

theorem stepBound_controlled {L : ℝ} (hL : 0 ≤ L) {M : ℕ→ℝ}
    (hM : ExpControlled M) : ExpControlled fun n=>stepBound L (M n) := by
  unfold stepBound
  exact expControlled_add (expControlled_const _ hL)
    (expControlled_mul (expControlled_const _ (by positivity))
      (expControlled_add (expControlled_mul (expControlled_const 36 (by norm_num)) (expControlled_pow hM 6))
        (expControlled_const L hL)))

theorem stepErrorFactor_controlled {L : ℝ} (hL : 0 ≤ L) {M : ℕ→ℝ}
    (hM : ExpControlled M) : ExpControlled fun n=>stepErrorFactor L (M n) := by
  unfold stepErrorFactor
  exact expControlled_mul (expControlled_mul (expControlled_const _ (by positivity)) (expControlled_pow hM 2))
    (expControlled_add (expControlled_add (stepBound_controlled hL hM)
      (expControlled_mul (expControlled_const 36 (by norm_num)) (expControlled_pow hM 6)))
      (expControlled_const 1 (by norm_num)))

theorem normGrowth_controlled {C : ℝ} (hC : 0 ≤ C) {V : ℕ→ℝ} (hV : ExpControlled V) :
    ∀ k, ExpControlled fun n=>normGrowth C (V n) k := by
  intro k
  induction k with
  | zero => exact hV
  | succ k ih =>
    exact stepBound_controlled (by positivity) (argumentBound_controlled (by positivity) hC ih)

theorem errorMultiplier_controlled {C : ℝ} (hC : 0 ≤ C) {V : ℕ→ℝ} (hV : ExpControlled V) :
    ∀ k, ExpControlled fun n=>errorMultiplier C (V n) k := by
  intro k
  induction k with
  | zero => exact expControlled_const 1 zero_le_one
  | succ k ih =>
    exact expControlled_mul (stepErrorFactor_controlled (by positivity)
      (argumentBound_controlled (by positivity) hC (normGrowth_controlled hC hV k))) ih

theorem littleO_mul_expControlled {f g : ℕ→ℝ} (hg : ExpControlled g)
    (hf : ∀ c : ℝ, 0 < c → f =o[atTop] fun n=>Real.exp (-c*n)) :
    ∀ c : ℝ, 0 < c → (fun n=>g n*f n) =o[atTop] fun n=>Real.exp (-c*n) := by
  intro c hc
  obtain ⟨a,ha,hg⟩:=hg
  have hg' : g =O[atTop] fun n=>Real.exp (a*n) := IsBigO.of_bound' (by
    filter_upwards [hg] with n hn
    rw [Real.norm_of_nonneg hn.1,Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact hn.2)
  have h := hg'.mul_isLittleO (hf (c+a) (by linarith))
  have he : (fun n : ℕ=>Real.exp (a*n)*Real.exp (-(c+a)*n)) =
      (fun n : ℕ=>Real.exp (-c*n)) := by
    funext n
    rw [← Real.exp_add]
    congr 1
    ring
  simpa only [he] using h

theorem errorMultiplier_eventually_strict {C : ℝ} (hC : 0 ≤ C) {V E : ℕ→ℝ}
    (hV : ExpControlled V) (hE : ∀ c : ℝ, 0 < c → E =o[atTop] fun n=>Real.exp (-c*n)) (m : ℕ) :
    ∀ᶠ n in atTop, ∀ k ≤ m, 4*(errorMultiplier C (V n) k*E n) < 1 := by
  have hsmall (k : Fin (m+1)) : ∀ᶠ n in atTop, 4*(errorMultiplier C (V n) k.val*E n) < 1 := by
    have h := littleO_mul_expControlled (errorMultiplier_controlled hC hV k.val) hE 1 zero_lt_one
    have hb := h.bound (show (0:ℝ) < 1 by norm_num)
    filter_upwards [hb,eventually_ge_atTop (5:ℕ)] with n hn hn'
    have hn'' : (5:ℝ) ≤ n := by exact_mod_cast hn'
    have hprod : errorMultiplier C (V n) k.val*E n ≤ Real.exp (-(n:ℝ)) := by
      refine (le_abs_self _).trans ?_
      simpa [Real.norm_eq_abs,Real.norm_of_nonneg (Real.exp_nonneg _)] using hn
    have hExp : 4*Real.exp (-(n:ℝ)) < 1 := by
      rw [Real.exp_neg]
      have hp : 0 < Real.exp (n:ℝ) := Real.exp_pos _
      rw [← div_eq_mul_inv,div_lt_iff₀ hp,one_mul]
      exact (by linarith : (4:ℝ) < n+1).trans_le (Real.add_one_le_exp _)
    exact (mul_le_mul_of_nonneg_left hprod (by norm_num)).trans_lt hExp
  have hAll : ∀ᶠ n in atTop, ∀ k : Fin (m+1), 4*(errorMultiplier C (V n) k.val*E n) < 1 :=
    eventually_all.mpr hsmall
  exact hAll.mono fun n hn k hk=>hn ⟨k,by omega⟩

end Novikov.Cut
