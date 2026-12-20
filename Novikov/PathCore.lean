module

public import NovikovDefinitions.OperatorWords

public import NovikovDefinitions.ChartOperations

public import NovikovDefinitions.Charts

public import NovikovDefinitions.Orders

public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.List.Lemmas
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.Real.Pi.Bounds

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot

@[expose] public section

noncomputable section
open scoped NNReal

namespace Novikov.PathCalculus

variable {G : Type*}

@[ext] theorem Path.ext {x y : Path G} (h : x.value = y.value) : x = y := by
  cases x; cases y; cases h; rfl

namespace Path

variable [Group G]

@[simp] theorem translate_one (p : Path G) : p.translate 1 = p := by
  ext t; simp [translate]

@[simp] theorem translate_translate (g h : G) (p : Path G) :
    (p.translate h).translate g = p.translate (g * h) := by
  ext t; simp [translate, mul_assoc]

@[simp] theorem translate_append (p : Path G) (a b : G) (u : ℝ≥0) :
    (p.append b u).translate a = (p.translate a).append (a * b) u := by
  ext t
  simp only [translate, append]
  split_ifs <;> rfl

omit [Group G] in
@[simp] theorem append_zero (p : Path G) (g : G) : p.append g 0 = p := by
  ext t
  simp only [append, NNReal.coe_zero, add_zero, t.property.2, ↓reduceDIte]

end Path

namespace Path

variable [Group G]

@[simp] theorem translate_appendOn (p : Path G) (s t : Side) (a b : G) (u : ℝ≥0) :
    (p.appendOn s t b u).translate a = (p.translate a).appendOn s t (a * b) u := by
  unfold appendOn; split_ifs <;> simp

omit [Group G] in
@[simp] theorem concatenate_nil (s : Side) (p : Path G) : concatenate s p [] = p := rfl

omit [Group G] in
@[simp] theorem concatenate_cons (s : Side) (p : Path G) (i : LabelledInterval G)
    (l : List (LabelledInterval G)) :
    concatenate s p (i :: l) = concatenate s (p.appendOn s i.side i.label i.length) l := rfl

omit [Group G] in
@[simp] theorem concatenate_append (s : Side) (p : Path G) (l l' : List (LabelledInterval G)) :
    concatenate s p (l ++ l') = concatenate s (concatenate s p l) l' := by
  simp [concatenate]

def relabel (a : G) (i : LabelledInterval G) : LabelledInterval G :=
  ⟨i.side, i.length, a * i.label⟩

@[simp] theorem translate_concatenate (s : Side) (p : Path G) (l : List (LabelledInterval G))
    (a : G) :
    (concatenate s p l).translate a = concatenate s (p.translate a) (l.map (relabel a)) := by
  induction l generalizing p with
  | nil => rfl
  | cons i l ih => simp only [concatenate_cons, ih, translate_appendOn, List.map_cons, relabel]

def sideTime (s : Side) : List (LabelledInterval G) → ℝ
  | [] => 0
  | i :: l => (if s = i.side then (i.length : ℝ) else 0) + sideTime s l

omit [Group G] in
theorem sideTime_nonneg (s : Side) (l : List (LabelledInterval G)) : 0 ≤ sideTime s l := by
  induction l with
  | nil => simp [sideTime]
  | cons i l ih => unfold sideTime; split_ifs <;> positivity

omit [Group G] in
theorem concatenate_value_initial (s : Side) (p : Path G) (l : List (LabelledInterval G))
    (t : UnitTime) (h : (t : ℝ) + sideTime s l < 0) :
    (concatenate s p l).value t =
      p.value ⟨(t : ℝ) + sideTime s l, t.property.1.trans
        (le_add_of_nonneg_right (sideTime_nonneg s l)), h⟩ := by
  induction l generalizing p with
  | nil => simp [sideTime]
  | cons i l ih =>
    by_cases hs : s = i.side
    · subst s
      have hh : sideTime i.side (i :: l) = i.length + sideTime i.side l := by simp [sideTime]
      have ht : (t : ℝ) + sideTime i.side l < 0 := by
        rw [hh] at h
        linarith [i.length.property]
      rw [concatenate_cons, ih _ ht]
      simp only [appendOn, ite_true, append]
      have hshift : (t : ℝ) + sideTime i.side l + i.length < 0 := by
        rw [hh] at h
        linarith
      rw [dite_eq_left hshift]
      congr 1
      apply Subtype.ext
      simp only [hh]
      ring
    · have hh : sideTime s (i :: l) = sideTime s l := by simp [sideTime, hs]
      have ht : (t : ℝ) + sideTime s l < 0 := hh ▸ h
      rw [concatenate_cons, appendOn, ite_eq_right hs, ih _ ht]
      congr 1
      apply Subtype.ext
      simp [hh]

omit [Group G] in
theorem concatenate_value_independent (s : Side) (p q : Path G) (l : List (LabelledInterval G))
    (t : UnitTime) (h : 0 ≤ (t : ℝ) + sideTime s l) :
    (concatenate s p l).value t = (concatenate s q l).value t := by
  induction l generalizing p q with
  | nil => simp [sideTime] at h; exact (not_le_of_gt t.property.2 h).elim
  | cons i l ih =>
    simp only [concatenate_cons]
    by_cases ht : 0 ≤ (t : ℝ) + sideTime s l
    · exact ih _ _ ht
    · push Not at ht
      rw [concatenate_value_initial s _ l t ht, concatenate_value_initial s _ l t ht]
      by_cases hs : s = i.side
      · subst s
        have hshift : ¬ ((t : ℝ) + sideTime i.side l + i.length < 0) := by
          simp only [sideTime, ite_true] at h
          linarith
        simp [appendOn, append, hshift]
      · simp only [sideTime, hs, ite_false, zero_add] at h
        exact (not_le_of_gt ht h).elim

omit [Group G] in
theorem concatenate_independent (s : Side) (l : List (LabelledInterval G))
    (h : 1 ≤ sideTime s l) (p q : Path G) : concatenate s p l = concatenate s q l := by
  ext t
  apply concatenate_value_independent
  linarith [t.property.1]

end Path

variable [Group G]

@[simp] theorem prefixes_mul (a b : G) (l : List (Interval G)) :
    prefixes (a * b) l = (prefixes b l).map (Path.relabel a) := by
  induction l generalizing b with
  | nil => rfl
  | cons i l ih => simp [prefixes, Path.relabel, mul_assoc, ih]

@[simp] theorem total_mul (a b : G) (l : List (Interval G)) :
    total (a * b) l = a * total b l := by
  induction l generalizing b with
  | nil => rfl
  | cons i l ih => simp [total, mul_assoc, ih]

namespace Chart

variable {n : ℕ}



theorem card_filter_snoc (v : Fin n → ℝ) (x t : ℝ) :
    (Finset.univ.filter fun i => Fin.snoc (α := fun _ => ℝ) v x i ≤ t).card =
      (Finset.univ.filter fun i => v i ≤ t).card + (if x ≤ t then 1 else 0) := by
  classical
  rw [Fin.univ_succAbove n (Fin.last n), Finset.cons_eq_insert]
  rw [Finset.filter_insert, Finset.filter_map]
  by_cases hx : x ≤ t
  · simp only [Fin.snoc_last, hx, ite_true]
    rw [Finset.card_insert_of_notMem]
    · simp [Fin.succAbove_last]
    · simp [Fin.succAbove_last]
  · simp [hx, Fin.succAbove_last]

omit [Group G] in
theorem append_path (c : Chart G n) (g : G) (u : ℝ≥0) :
    (c.append g u).path = c.path.append g u := by
  ext t
  change Fin.snoc (α := fun _ => G) c.labels g (cutIndex (Fin.snoc (α := fun _ => ℝ) (fun i => c.cuts i - u) (-u)) t) =
    if h : (t : ℝ) + u < 0 then c.labels (cutIndex c.cuts ((t : ℝ) + u)) else g
  by_cases h : (t : ℝ) + u < 0
  · rw [dite_eq_left h]
    have hh : cutIndex (Fin.snoc (α := fun _ => ℝ) (fun i => c.cuts i - u) (-u)) t = (cutIndex c.cuts ((t : ℝ) + u)).castSucc := by
      apply Fin.ext
      change (Finset.univ.filter fun i => Fin.snoc (α := fun _ => ℝ) (fun i => c.cuts i - u) (-u) i ≤ (t : ℝ)).card =
        (Finset.univ.filter fun i => c.cuts i ≤ (t : ℝ) + u).card
      rw [card_filter_snoc]
      simp only [show ¬ -(u : ℝ) ≤ t by linarith, ite_false, add_zero, sub_le_iff_le_add]
    rw [hh, Fin.snoc_castSucc]
  · rw [dite_eq_right h]
    have hh : cutIndex (Fin.snoc (α := fun _ => ℝ) (fun i => c.cuts i - u) (-u)) (t : ℝ) = Fin.last (n+1) := by
      apply Fin.ext
      change (Finset.univ.filter fun i => Fin.snoc (α := fun _ => ℝ) (fun i => c.cuts i - u) (-u) i ≤ (t : ℝ)).card = n+1
      rw [Finset.filter_true_of_mem]
      · simp
      · intro i _
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simp [Fin.snoc_last]; linarith
        · simp only [Fin.snoc_castSucc]
          linarith [c.nonpos i']
    rw [hh, Fin.snoc_last]



@[simp] theorem translate_path (g : G) (c : Chart G n) : (c.translate g).path = c.path.translate g := by
  ext t
  rfl

omit [Group G] in
private theorem path_constant_cutIndex (p : Path G) (cuts : Finset ℝ)
    (H : ∀ s t : UnitTime, (s : ℝ) ≤ t → (∀ c ∈ cuts, ¬ ((s : ℝ) < c ∧ c ≤ t)) → p.value s = p.value t)
    (v : Fin n → ℝ) (hv : ∀ c ∈ cuts, -1 < c → c < 0 → ∃ i, v i = c)
    (s t : UnitTime) (he : cutIndex v s = cutIndex v t) : p.value s = p.value t := by
  wlog hst : (s : ℝ) ≤ t generalizing s t
  · symm; exact this t s he.symm (le_of_not_ge hst)
  refine H s t hst ?_
  intro c hc hct
  obtain ⟨i, hi⟩ := hv c hc (lt_of_le_of_lt s.property.1 hct.1) (lt_of_le_of_lt hct.2 t.property.2)
  have hsubset : Finset.univ.filter (fun i => v i ≤ (s : ℝ)) ⊆ Finset.univ.filter (fun i => v i ≤ (t : ℝ)) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.trans hst
  have he' : (Finset.univ.filter fun i => v i ≤ (s : ℝ)).card = (Finset.univ.filter fun i => v i ≤ (t : ℝ)).card := congrArg Fin.val he
  have hEq := Finset.eq_of_subset_of_card_le hsubset he'.ge
  have hit : i ∈ Finset.univ.filter (fun i => v i ≤ (t : ℝ)) := by simp [hi, hct.2]
  rw [← hEq] at hit
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi] at hit
  exact (not_le_of_gt hct.1) hit

theorem exists_chart (p : Path G) : ∃ n, ∃ c : Chart G n, c.path = p := by
  classical
  obtain ⟨cuts,H⟩ := p.step
  let T := cuts.filter fun c => -1 < c ∧ c < 0
  let v : Fin T.card → ℝ := T.orderEmbOfFin rfl
  have hv : ∀ c ∈ cuts, -1 < c → c < 0 → ∃ i, v i = c := by
    intro c hc h₁ h₂
    have hc' : c ∈ T := by simp [T, hc, h₁, h₂]
    have h := T.range_orderEmbOfFin rfl
    change c ∈ Set.range v
    rw [show Set.range v = ↑T from h]
    exact hc'
  let b : Fin (T.card+1) → G := fun j => if h : ∃ t : UnitTime, cutIndex v t = j then p.value h.choose else 1
  let C : Chart G T.card := ⟨b,v,(T.orderEmbOfFin rfl).monotone, fun i => by
    have h := T.orderEmbOfFin_mem rfl i
    exact (Finset.mem_filter.mp h).2.2.le⟩
  refine ⟨T.card, C, ?_⟩
  ext t
  change b (cutIndex v t) = p.value t
  have h : ∃ s : UnitTime, cutIndex v s = cutIndex v t := ⟨t,rfl⟩
  simp only [b, dite_eq_left h]
  exact path_constant_cutIndex p cuts H v hv _ _ h.choose_spec

end Chart

private theorem factorial_lower (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * n) := by
    rw [← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    nlinarith [Real.pi_gt_three, mul_nonneg (sub_nonneg.mpr hn') (show 0 ≤ Real.pi by positivity)]
  exact (le_mul_of_one_le_left (by positivity) h).trans (Stirling.le_factorial_stirling n)

private theorem summable_majorant_core (B : ℝ) (hB : 0 ≤ B) :
    Summable fun n : ℕ => B ^ n * (1 + (n : ℝ)) ^ ((3 / 4 : ℝ) * n) / n.factorial := by
  refine Summable.of_norm_bounded_eventually_nat (g := fun n : ℕ => (1 / 2 : ℝ) ^ n)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) ?_
  obtain ⟨N, hN⟩ := exists_nat_gt ((4 * B * Real.exp 1) ^ 4)
  filter_upwards [Filter.eventually_ge_atTop (max 1 N)] with n hn
  have hn₁ : 1 ≤ n := (le_max_left _ _).trans hn
  have hn₁' : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
  have hn₀ : (0 : ℝ) < n := by linarith
  have hN' : (N : ℝ) ≤ n := by exact_mod_cast (le_max_right 1 N).trans hn
  have hlarge : (4 * B * Real.exp 1) ^ 4 ≤ (n : ℝ) := hN.le.trans hN'
  have hpow : 4 * B * Real.exp 1 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h := Real.rpow_le_rpow (pow_nonneg (by positivity : 0 ≤ 4 * B * Real.exp 1) 4)
      hlarge (by norm_num : 0 ≤ (1 / 4 : ℝ))
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 4 * B * Real.exp 1),
      show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at h
  have hsplit : (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = n := by
    rw [← Real.rpow_add hn₀, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]
  have htop : (1 + (n : ℝ)) ^ (3 / 4 : ℝ) ≤ 2 * (n : ℝ) ^ (3 / 4 : ℝ) := by
    calc
      (1 + (n : ℝ)) ^ (3 / 4 : ℝ) ≤ (2 * (n : ℝ)) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = (2 : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := Real.mul_rpow (by norm_num) hn₀.le
      _ ≤ 2 * (n : ℝ) ^ (3 / 4 : ℝ) := by
        gcongr
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (3 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2)
  have hratio : B * (1 + (n : ℝ)) ^ (3 / 4 : ℝ) / ((n : ℝ) / Real.exp 1) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity), ← mul_div_assoc, le_div_iff₀ (Real.exp_pos 1)]
    calc
      B * (1 + (n : ℝ)) ^ (3 / 4 : ℝ) * Real.exp 1
        ≤ B * (2 * (n : ℝ) ^ (3 / 4 : ℝ)) * Real.exp 1 := by gcongr
      _ = (4 * B * Real.exp 1) * (n : ℝ) ^ (3 / 4 : ℝ) * (1 / 2) := by ring
      _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) * (1 / 2) := by gcongr
      _ = 1 / 2 * (n : ℝ) := by rw [mul_comm ((n : ℝ) ^ (1 / 4 : ℝ)), hsplit]; ring
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_mul_natCast (by positivity)]
  calc
    B ^ n * ((1 + (n : ℝ)) ^ (3 / 4 : ℝ)) ^ n / (n.factorial : ℝ)
      ≤ B ^ n * ((1 + (n : ℝ)) ^ (3 / 4 : ℝ)) ^ n / ((n : ℝ) / Real.exp 1) ^ n := by
        gcongr; exact factorial_lower n hn₁
    _ = (B * (1 + (n : ℝ)) ^ (3 / 4 : ℝ) / ((n : ℝ) / Real.exp 1)) ^ n := by
      simp [div_pow, mul_pow]
    _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hratio n

theorem summable_fixedn_majorant (C T : ℝ) (hC : 0 ≤ C) (hT : 0 ≤ T) (d c : ℕ) :
    Summable fun m : ℕ => C ^ (d + m + 1) * (1 + (d : ℝ) + m) ^ c *
      (1 + (m : ℝ)) ^ ((3 / 4 : ℝ) * m) * T ^ m / m.factorial := by
  have hbase : ∀ m : ℕ, (1 : ℝ) + d + m ≤ (1 + (d : ℝ)) * 2 ^ m := by
    intro m
    have h₁ : (1 : ℝ) + m ≤ 2 ^ m := by
      convert one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) m using 1 <;> norm_num
    calc
      (1 : ℝ) + d + m ≤ (1 + (d : ℝ)) * (1 + (m : ℝ)) := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg (α := ℝ) m)]
      _ ≤ _ := by gcongr
  have h := (summable_majorant_core (C * (2 : ℝ)^c * T) (by positivity)).mul_left
    (C ^ (d + 1) * (1 + (d : ℝ)) ^ c)
  refine Summable.of_norm_bounded h fun m => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    C ^ (d + m + 1) * (1 + (d : ℝ) + m) ^ c * (1 + (m : ℝ)) ^ ((3 / 4 : ℝ) * m) * T ^ m / m.factorial
      ≤ C ^ (d + m + 1) * ((1 + (d : ℝ)) * 2 ^ m) ^ c * (1 + (m : ℝ)) ^ ((3 / 4 : ℝ) * m) * T ^ m / m.factorial := by
        gcongr; exact hbase m
    _ = _ := by
      rw [show d + m + 1 = (d + 1) + m by omega, pow_add, mul_pow, ← pow_mul, mul_comm m c, pow_mul]
      simp only [mul_pow]
      ring





















@[simp] theorem wordWeight_append (w v : OperatorWord) :
    wordWeight (w ++ v) = wordWeight w + wordWeight v := by simp [wordWeight]

@[simp] theorem wordExceptions_append (w v : OperatorWord) :
    wordExceptions (w ++ v) = wordExceptions w + wordExceptions v := by simp [wordExceptions]

@[simp] theorem wordIntervals_append (w v : OperatorWord) :
    wordIntervals (w ++ v) = wordIntervals w + wordIntervals v := by simp [wordIntervals]



theorem syntaxBound_append {c d : ℕ} {w v : OperatorWord}
    (hw : SyntaxBound c w) (hv : SyntaxBound d v) : SyntaxBound (c + d) (w ++ v) := by
  simp only [SyntaxBound] at *
  simp only [wordWeight_append, wordExceptions_append, wordIntervals_append]
  constructor <;> omega

theorem wordLength_le (w : OperatorWord) : w.length ≤ wordIntervals w + wordWeight w := by
  induction w with
  | nil => simp [wordIntervals, wordWeight]
  | cons i w ih =>
    have hh : 1 ≤ i.kind.intervalCount + i.kind.weight := by cases i.kind <;> decide
    simp only [wordIntervals, wordWeight, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

theorem syntaxBound_length {c : ℕ} {w : OperatorWord} (h : SyntaxBound c w) :
    w.length ≤ 2 * wordIntervals w + c := by
  have := wordLength_le w
  unfold SyntaxBound at h
  omega



@[simp] theorem Side.other_other (s : Side) : s.other.other = s := by cases s <;> rfl









@[simp] theorem TimedOperator.other_other (a : TimedOperator) : a.other.other = a := by cases a <;> simp [TimedOperator.other]

@[simp] theorem TimedOperator.time_other (a : TimedOperator) (s : Side) :
    a.other.time s = a.time s.other := by
  cases a with
  | interval k r u => cases s <;> cases r <;> rfl
  | differential r => rfl
  | curvature r => rfl





@[simp] theorem wordTime_append (w v : TimedWord) (s : Side) :
    wordTime (w ++ v) s = wordTime w s + wordTime v s := by simp [wordTime]

@[simp] theorem wordOther_other (w : TimedWord) : wordOther (wordOther w) = w := by
  simp [wordOther, List.map_reverse, List.map_map, Function.comp_def]

@[simp] theorem wordOther_append (w v : TimedWord) : wordOther (w ++ v) = wordOther v ++ wordOther w := by
  simp [wordOther]

@[simp] theorem wordTime_other (w : TimedWord) (s : Side) :
    wordTime (wordOther w) s = wordTime w s.other := by
  simp [wordTime, wordOther, List.map_map, Function.comp_def]

def HasTimeSupport (S : Set TimedWord) (s : Side) (t : ℝ≥0) : Prop :=
  ∀ w ∈ S, t ≤ wordTime w s

def wordProduct (S T : Set TimedWord) : Set TimedWord :=
  {w | ∃ a ∈ S, ∃ b ∈ T, w = a ++ b}

theorem timeSupport_product_left {S T : Set TimedWord} {s : Side} {t : ℝ≥0}
    (h : HasTimeSupport S s t) : HasTimeSupport (wordProduct S T) s t := by
  rintro _ ⟨a, ha, b, hb, rfl⟩
  rw [wordTime_append]
  exact (h a ha).trans (le_add_of_nonneg_right (show 0 ≤ wordTime b s from zero_le))

theorem timeSupport_product_right {S T : Set TimedWord} {s : Side} {t : ℝ≥0}
    (h : HasTimeSupport T s t) : HasTimeSupport (wordProduct S T) s t := by
  rintro _ ⟨a, ha, b, hb, rfl⟩
  rw [wordTime_append]
  exact (h b hb).trans (le_add_of_nonneg_left (show 0 ≤ wordTime a s from zero_le))

theorem timeSupport_other {S : Set TimedWord} {s : Side} {t : ℝ≥0}
    (h : HasTimeSupport S s t) : HasTimeSupport (wordOther '' S) s.other t := by
  rintro _ ⟨w, hw, rfl⟩
  simpa using h w hw

theorem timeSupport_products {S T : Set TimedWord}
    (hS : HasTimeSupport S .x 2) (hT : HasTimeSupport T .y 2) :
    HasTimeSupport (wordProduct S T ∪ wordProduct T S) .x 2 ∧
    HasTimeSupport (wordProduct S T ∪ wordProduct T S) .y 2 := by
  constructor
  · rintro w (hw | hw)
    · exact timeSupport_product_left hS w hw
    · exact timeSupport_product_right hS w hw
  · rintro w (hw | hw)
    · exact timeSupport_product_right hT w hw
    · exact timeSupport_product_left hT w hw

structure Atom where
  op : TimedOperator
  deriv : ℕ
  deriving DecidableEq

namespace Atom

def D (s : Side) : Atom := ⟨.differential s, 0⟩
def O (s : Side) : Atom := ⟨.curvature s, 0⟩
def interval (k : IntervalKind) (s : Side) (u : ℝ≥0) (j : ℕ) : Atom := ⟨.interval k s u, j⟩

def rank (a : Atom) : ℕ :=
  match a.op with
  | .differential .x => 0
  | .differential .y => 2
  | _ => 1

def odd (a : Atom) : Bool :=
  match a.op with
  | .differential _ | .interval .H _ _ | .interval .L _ _ => true
  | _ => false

def sign (a : Atom) : ℤ := if a.odd then -1 else 1

def dCount (a : Atom) : ℕ := if a.rank = 1 then 0 else 1

def bracket (s : Side) (a : Atom) : List (ℤ × List Atom) :=
  match a.op with
  | .interval k t u =>
    if s = t then
      match k with
      | .H => [(1, [Atom.interval .K t u (a.deriv + 1)]), (1, [Atom.interval .Y t u a.deriv])]
      | .Y => [(1, [O t, Atom.interval .H t u a.deriv]),
                (-1, [Atom.interval .H t u a.deriv, O t]),
                ((if s = .x then 1 else -1), [Atom.interval .L t u (a.deriv + 1)])]
      | .K => [((if s = .x then -1 else 1), [Atom.interval .L t u a.deriv])]
      | .L => [((if s = .x then -1 else 1), [O t, Atom.interval .K t u a.deriv]),
                ((if s = .x then 1 else -1), [Atom.interval .K t u a.deriv, O t])]
    else []
  | _ => []

end Atom

abbrev AtomWord := List Atom

def dCount (w : AtomWord) : ℕ := (w.map Atom.dCount).sum

def inversions : AtomWord → ℕ
  | [] => 0
  | a :: w => w.countP (fun b => b.rank < a.rank) + inversions w

def atomTime (w : AtomWord) (s : Side) : ℝ≥0 := wordTime (w.map (·.op)) s

def IsNormal (w : AtomWord) : Prop := w.Pairwise fun a b => a.rank ≤ b.rank

@[simp] theorem dCount_append (w v : AtomWord) : dCount (w ++ v) = dCount w + dCount v := by simp [dCount]
@[simp] theorem atomTime_append (w v : AtomWord) (s : Side) : atomTime (w ++ v) s = atomTime w s + atomTime v s := by
  simp [atomTime]

theorem inversion_exists (w : AtomWord) (h : ¬ IsNormal w) :
    ∃ p a b q, w = p ++ a :: b :: q ∧ b.rank < a.rank := by
  induction w with
  | nil => simp [IsNormal] at h
  | cons a w ih =>
    by_cases hw : IsNormal w
    · cases w with
      | nil => simp [IsNormal] at h
      | cons b q =>
        have hab : b.rank < a.rank := by
          by_contra! hab
          apply h
          rw [IsNormal, List.pairwise_cons]
          constructor
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hc
            · exact hab
            · exact hab.trans ((List.pairwise_cons.mp hw).1 _ hc)
          · exact hw
        exact ⟨[], a, b, q, rfl, hab⟩
    · obtain ⟨p, b, c, q, hq, hbc⟩ := ih hw
      exact ⟨a :: p, b, c, q, by simp [hq], hbc⟩

theorem inversions_swap (p q : AtomWord) (a b : Atom) (h : b.rank < a.rank) :
    inversions (p ++ b :: a :: q) < inversions (p ++ a :: b :: q) := by
  induction p with
  | nil =>
    simp only [List.nil_append, inversions, List.countP_cons]
    simp [h, not_lt_of_ge h.le]
    omega
  | cons c p ih =>
    simp only [List.cons_append, inversions, List.countP_append, List.countP_cons]
    omega

def pairReduction (a b : Atom) : List (ℤ × AtomWord) :=
  if b.rank = 0 then
    (a.sign, [b,a]) :: (Atom.bracket .x a).map (fun p => (-a.sign * p.1, p.2))
  else (b.sign, [b,a]) :: Atom.bracket .y b

theorem bracket_dCount (s : Side) (a : Atom) (r : ℤ × AtomWord)
    (h : r ∈ Atom.bracket s a) : dCount r.2 = 0 := by
  rcases a with ⟨op, k⟩
  cases op with
  | differential t => simp [Atom.bracket] at h
  | curvature t => simp [Atom.bracket] at h
  | interval i t u =>
    cases s <;> cases t <;> cases i <;>
      simp [Atom.bracket, Atom.interval, Atom.O] at h <;>
      rcases h with rfl | rfl | rfl <;> rfl

private theorem bracket_time (s : Side) (a : Atom) (r : ℤ × AtomWord)
    (h : r ∈ Atom.bracket s a) (t : Side) : atomTime r.2 t = a.op.time t := by
  rcases a with ⟨op, k⟩
  cases op with
  | differential v => simp [Atom.bracket] at h
  | curvature v => simp [Atom.bracket] at h
  | interval i v u =>
    cases s <;> cases v <;> cases i <;>
      simp [Atom.bracket, Atom.interval, Atom.O] at h <;>
      rcases h with rfl | rfl | rfl <;> simp [atomTime, wordTime, TimedOperator.time]

private theorem rank_classification (a : Atom) : a.rank = 0 ∨ a.rank = 1 ∨ a.rank = 2 := by
  rcases a with ⟨a, j⟩; cases a with
  | interval k s u => exact Or.inr (Or.inl rfl)
  | differential s => cases s; exact Or.inl rfl; exact Or.inr (Or.inr rfl)
  | curvature s => exact Or.inr (Or.inl rfl)

private theorem rank_time (a : Atom) (h : a.rank ≠ 1) (s : Side) : a.op.time s = 0 := by
  rcases a with ⟨a, j⟩; cases a <;> simp [Atom.rank, TimedOperator.time] at h ⊢

theorem pairReduction_spec (a b : Atom) (h : b.rank < a.rank)
    (r : ℤ × AtomWord) (hr : r ∈ pairReduction a b) :
    (r.2 = [b,a] ∨ dCount r.2 < dCount [a,b]) ∧
    (∀ s, atomTime r.2 s = atomTime [a,b] s) := by
  unfold pairReduction at hr
  by_cases hb : b.rank = 0
  · simp only [hb, ite_true, List.mem_cons, List.mem_map] at hr
    rcases hr with rfl | ⟨z, hz, rfl⟩
    · exact ⟨Or.inl rfl, fun s => by simp [atomTime, wordTime, add_comm]⟩
    · have hd := bracket_dCount _ _ _ hz
      refine ⟨Or.inr ?_, fun s => ?_⟩
      · change dCount z.2 < dCount [a,b]
        rw [hd]
        simp [dCount, Atom.dCount, hb]
      · change atomTime z.2 s = atomTime [a,b] s
        rw [bracket_time _ _ _ hz]
        simp [atomTime, wordTime, rank_time b (by omega : b.rank ≠ 1)]
  · simp only [hb, ite_false, List.mem_cons] at hr
    rcases hr with rfl | hz
    · exact ⟨Or.inl rfl, fun s => by simp [atomTime, wordTime, add_comm]⟩
    · have ha : a.rank = 2 := by rcases rank_classification a with ha | ha | ha <;> omega
      have hd := bracket_dCount _ _ _ hz
      refine ⟨Or.inr ?_, fun s => ?_⟩
      · rw [hd]
        simp [dCount, Atom.dCount, ha]
      · rw [bracket_time _ _ _ hz]
        simp [atomTime, wordTime, rank_time a (by omega : a.rank ≠ 1)]

def evaluateWord {R : Type*} [Monoid R] (f : Atom → R) (w : AtomWord) : R := (w.map f).prod

def evaluateTerms {R : Type*} [Ring R] (f : Atom → R) (l : List (ℤ × AtomWord)) : R :=
  (l.map fun a => a.1 • evaluateWord f a.2).sum

@[simp] theorem evaluateWord_append {R : Type*} [Monoid R] (f : Atom → R) (w v : AtomWord) :
    evaluateWord f (w ++ v) = evaluateWord f w * evaluateWord f v := by simp [evaluateWord]

@[simp] theorem evaluateWord_nil {R : Type*} [Monoid R] (f : Atom → R) : evaluateWord f [] = 1 := rfl

@[simp] theorem evaluateWord_cons {R : Type*} [Monoid R] (f : Atom → R) (a : Atom) (w : AtomWord) :
    evaluateWord f (a :: w) = f a * evaluateWord f w := rfl

theorem evaluateTerms_context {R : Type*} [Ring R] (f : Atom → R) (p q : AtomWord)
    (l : List (ℤ × AtomWord)) :
    evaluateWord f p * evaluateTerms f l * evaluateWord f q =
    evaluateTerms f (l.map fun r => (r.1, p ++ r.2 ++ q)) := by
  induction l with
  | nil => simp [evaluateTerms]
  | cons a l ih =>
    change evaluateWord f p * (a.1 • evaluateWord f a.2 + evaluateTerms f l) * evaluateWord f q =
      a.1 • evaluateWord f (p ++ a.2 ++ q) + evaluateTerms f (l.map fun r => (r.1, p ++ r.2 ++ q))
    rw [mul_add, add_mul, ih, evaluateWord_append, evaluateWord_append]
    congr 1
    simp only [zsmul_eq_mul]
    rw [← mul_assoc, ← (Int.cast_commute a.1 (evaluateWord f p)).eq]
    simp [mul_assoc]

inductive WordRelations : FreeAlgebra ℝ Atom → FreeAlgebra ℝ Atom → Prop where
  | pair (a b : Atom) (h : b.rank < a.rank) :
    WordRelations (evaluateWord (FreeAlgebra.ι ℝ) [a,b])
      (evaluateTerms (FreeAlgebra.ι ℝ) (pairReduction a b))

abbrev WordAlgebra := RingQuot WordRelations

def atomValue (a : Atom) : WordAlgebra := (RingQuot.mkAlgHom ℝ WordRelations) (FreeAlgebra.ι ℝ a)

theorem map_evaluateWord {R S : Type*} [Ring R] [Ring S] (h : R →+* S) (f : Atom → R)
    (w : AtomWord) : h (evaluateWord f w) = evaluateWord (h ∘ f) w := by
  induction w <;> simp_all

theorem map_evaluateTerms {R S : Type*} [Ring R] [Ring S] (h : R →+* S) (f : Atom → R)
    (l : List (ℤ × AtomWord)) : h (evaluateTerms f l) = evaluateTerms (h ∘ f) l := by
  induction l with
  | nil => simp [evaluateTerms]
  | cons a l ih =>
    change h (a.1 • evaluateWord f a.2 + evaluateTerms f l) =
      a.1 • evaluateWord (h ∘ f) a.2 + evaluateTerms (h ∘ f) l
    rw [map_add, map_zsmul, map_evaluateWord, ih]

theorem pairReduction_eval (a b : Atom) (h : b.rank < a.rank) :
    evaluateWord atomValue [a,b] = evaluateTerms atomValue (pairReduction a b) := by
  have hh := RingQuot.mkAlgHom_rel ℝ (WordRelations.pair a b h)
  change (RingQuot.mkAlgHom ℝ WordRelations : FreeAlgebra ℝ Atom →+* WordAlgebra)
      (evaluateWord (FreeAlgebra.ι ℝ) [a,b]) =
    (RingQuot.mkAlgHom ℝ WordRelations : FreeAlgebra ℝ Atom →+* WordAlgebra)
      (evaluateTerms (FreeAlgebra.ι ℝ) (pairReduction a b)) at hh
  rw [map_evaluateWord, map_evaluateTerms] at hh
  exact hh

theorem pairReduction_context (p q : AtomWord) (a b : Atom) (h : b.rank < a.rank) :
    evaluateWord atomValue (p ++ a :: b :: q) =
    evaluateTerms atomValue ((pairReduction a b).map fun r => (r.1, p ++ r.2 ++ q)) := by
  rw [← evaluateTerms_context, ← pairReduction_eval a b h]
  simp
  noncomm_ring

def normalSpan (tx ty : ℝ≥0) : AddSubgroup WordAlgebra := AddSubgroup.closure
  {r | ∃ w : AtomWord, IsNormal w ∧ atomTime w .x = tx ∧ atomTime w .y = ty ∧ evaluateWord atomValue w = r}

theorem evaluateTerms_mem {R : Type*} [Ring R] (S : AddSubgroup R) (f : Atom → R)
    (l : List (ℤ × AtomWord)) (h : ∀ r ∈ l, evaluateWord f r.2 ∈ S) : evaluateTerms f l ∈ S := by
  induction l with
  | nil => simp [evaluateTerms]
  | cons a l ih =>
    change a.1 • evaluateWord f a.2 + evaluateTerms f l ∈ S
    exact S.add_mem (S.zsmul_mem (h _ (List.mem_cons_self ..)) _) (ih fun r hr => h r (List.mem_cons_of_mem _ hr))

theorem finite_normal_form (w : AtomWord) :
    evaluateWord atomValue w ∈ normalSpan (atomTime w .x) (atomTime w .y) := by
  suffices H : ∀ n : ℕ, ∀ w : AtomWord, dCount w = n →
      evaluateWord atomValue w ∈ normalSpan (atomTime w .x) (atomTime w .y) by
    exact H _ _ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    suffices K : ∀ j : ℕ, ∀ w : AtomWord, dCount w = n → inversions w = j →
        evaluateWord atomValue w ∈ normalSpan (atomTime w .x) (atomTime w .y) by
      exact fun w hw => K _ w hw rfl
    intro j
    induction j using Nat.strong_induction_on with
    | h j ij =>
      intro w hd hi
      by_cases hn : IsNormal w
      · exact AddSubgroup.subset_closure ⟨w, hn, rfl, rfl, rfl⟩
      · obtain ⟨p,a,b,q,rfl,hab⟩ := inversion_exists w hn
        rw [pairReduction_context p q a b hab]
        apply evaluateTerms_mem
        intro r hr
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
        obtain ⟨hz',ht⟩ := pairReduction_spec a b hab z hz
        have htx : atomTime (p ++ z.2 ++ q) .x = atomTime (p ++ a :: b :: q) .x := by
          rw [show p ++ a :: b :: q = p ++ [a,b] ++ q by simp]
          rw [atomTime_append, atomTime_append, ht]
          simp only [atomTime_append]
        have hty : atomTime (p ++ z.2 ++ q) .y = atomTime (p ++ a :: b :: q) .y := by
          rw [show p ++ a :: b :: q = p ++ [a,b] ++ q by simp]
          rw [atomTime_append, atomTime_append, ht]
          simp only [atomTime_append]
        rw [← htx, ← hty]
        rcases hz' with hz' | hz'
        · rw [hz']
          apply ij (inversions (p ++ [b,a] ++ q))
          · rw [← hi]; simpa using inversions_swap p q a b hab
          · rw [← hd, show p ++ a :: b :: q = p ++ [a,b] ++ q by simp]
            simp [dCount, List.map_append, add_comm, add_left_comm, add_assoc]
          · rfl
        · apply ih (dCount (p ++ z.2 ++ q))
          · rw [← hd, show p ++ a :: b :: q = p ++ [a,b] ++ q by simp]
            simp only [dCount_append]
            omega
          · rfl

end Novikov.PathCalculus
