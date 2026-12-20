module

public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace Novikov

open Matrix

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

def nonsingular (n : Type*) [Fintype n] [DecidableEq n] : Set (Matrix n n ℝ) :=
  {A | A.det ≠ 0}

theorem joinedIn_nonsingular_of_path {A B : Matrix n n ℝ} (γ : unitInterval → Matrix n n ℝ)
    (hγ : Continuous γ) (h0 : γ 0 = A) (h1 : γ 1 = B) (h : ∀ t, (γ t).det ≠ 0) :
    JoinedIn (nonsingular n) A B :=
  ⟨⟨⟨γ, hγ⟩, h0, h1⟩, h⟩

theorem joinedIn_nonsingular_mul {A B C D : Matrix n n ℝ}
    (h : JoinedIn (nonsingular n) A B) (h' : JoinedIn (nonsingular n) C D) :
    JoinedIn (nonsingular n) (A * C) (B * D) := by
  obtain ⟨γ, hγ⟩ := h
  obtain ⟨δ, hδ⟩ := h'
  refine joinedIn_nonsingular_of_path (fun t => γ t * δ t) (γ.continuous.mul δ.continuous)
    (by simp) (by simp) fun t => ?_
  rw [det_mul]
  exact mul_ne_zero (hγ t) (hδ t)

theorem joinedIn_one_transvection (i j : n) (hij : i ≠ j) (c : ℝ) :
    JoinedIn (nonsingular n) 1 (transvection i j c) := by
  refine joinedIn_nonsingular_of_path (fun t => transvection i j ((t : ℝ) * c)) ?_
    (by simp) (by simp) fun t => ?_
  · have h : (fun t : unitInterval => transvection i j ((t : ℝ) * c)) =
        fun t : unitInterval => 1 + (t : ℝ) • single i j c := by
      funext t
      rw [transvection, smul_single, smul_eq_mul]
    rw [h]
    fun_prop
  · rw [det_transvection_of_ne i j hij]
    exact one_ne_zero

theorem joinedIn_one_rotation (i j : n) (hij : i ≠ j) :
    JoinedIn (nonsingular n) 1
      (diagonal (Function.update (Function.update (1 : n → ℝ) i (-1)) j (-1))) := by
  have hneg (a b : n) : single a b (-1 : ℝ) = -single a b 1 := by
    ext r s
    simp only [Matrix.neg_apply, single_apply]
    split_ifs <;> simp
  let W : Matrix n n ℝ := transvection i j (-1) * transvection j i 1 * transvection i j (-1)
  have hW : W = 1 - single i i 1 - single j j 1 + single j i 1 - single i j 1 := by
    simp only [W, transvection, hneg, mul_add, add_mul, mul_neg, neg_mul, one_mul, mul_one,
      single_mul_single_same, single_mul_single_of_ne _ _ _ _ hij.symm, neg_zero, add_zero]
    abel
  have hW2 : W * W = 1 - single i i 1 - single i i 1 - single j j 1 - single j j 1 := by
    rw [hW]
    simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one,
      single_mul_single_same, single_mul_single_of_ne _ _ _ _ hij,
      single_mul_single_of_ne _ _ _ _ hij.symm, add_zero, sub_zero]
    abel
  have hd : W * W = diagonal (Function.update (Function.update (1 : n → ℝ) i (-1)) j (-1)) := by
    rw [hW2]
    ext r s
    simp only [Matrix.sub_apply, one_apply, single_apply, diagonal_apply, Function.update_apply,
      Pi.one_apply]
    by_cases hrs : r = s
    · subst s
      by_cases hri : r = i
      · subst r
        simp [hij, hij.symm]
      · by_cases hrj : r = j
        · subst r
          simp [hij]
        · simp [hri, hrj, Ne.symm hri, Ne.symm hrj]
    · have h1 : ¬(i = r ∧ i = s) := fun h => hrs (h.1.symm.trans h.2)
      have h2 : ¬(j = r ∧ j = s) := fun h => hrs (h.1.symm.trans h.2)
      simp [hrs, h1, h2]
  have h : JoinedIn (nonsingular n) 1 W := by
    have := joinedIn_nonsingular_mul (joinedIn_nonsingular_mul
      (joinedIn_one_transvection i j hij (-1)) (joinedIn_one_transvection j i hij.symm 1))
      (joinedIn_one_transvection i j hij (-1))
    simpa only [mul_one] using this
  rw [← hd]
  simpa only [mul_one] using joinedIn_nonsingular_mul h h

def signDiagonal (i₀ : n) (x : ℝ) : Matrix n n ℝ :=
  diagonal (Function.update (1 : n → ℝ) i₀ x)

theorem signDiagonal_mul (i₀ : n) (x y : ℝ) :
    signDiagonal i₀ x * signDiagonal i₀ y = signDiagonal i₀ (x * y) := by
  rw [signDiagonal, signDiagonal, signDiagonal, diagonal_mul_diagonal]
  congr 1
  funext k
  by_cases h : k = i₀
  · subst k
    simp
  · simp [h]

omit [Fintype n] in
theorem signDiagonal_one (i₀ : n) : signDiagonal i₀ 1 = 1 := by
  rw [signDiagonal, show Function.update (1 : n → ℝ) i₀ 1 = 1 by
    funext k
    by_cases h : k = i₀ <;> simp [h]]
  exact diagonal_one

theorem joinedIn_signDiagonal_single (i₀ a : n) {x : ℝ} (hx : x = 1 ∨ x = -1) :
    JoinedIn (nonsingular n) (signDiagonal i₀ x) (diagonal (Function.update (1 : n → ℝ) a x)) := by
  have hrefl : ∀ y : ℝ, y = 1 ∨ y = -1 → signDiagonal i₀ y ∈ nonsingular n := by
    intro y hy
    change (signDiagonal i₀ y).det ≠ 0
    rw [signDiagonal, det_diagonal]
    refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
    by_cases h : k = i₀
    · subst k
      rcases hy with rfl | rfl <;> simp
    · simp [h]
  by_cases ha : a = i₀
  · subst a
    exact JoinedIn.refl (hrefl x hx)
  rcases hx with rfl | rfl
  · rw [signDiagonal_one, show Function.update (1 : n → ℝ) a 1 = 1 by
      funext k
      by_cases h : k = a <;> simp [h], show diagonal (1 : n → ℝ) = 1 from diagonal_one]
    exact JoinedIn.refl (by change (1 : Matrix n n ℝ).det ≠ 0; simp)
  have h : diagonal (Function.update (1 : n → ℝ) a (-1)) =
      signDiagonal i₀ (-1) * diagonal (Function.update (Function.update (1 : n → ℝ) i₀ (-1)) a (-1)) := by
    rw [signDiagonal, diagonal_mul_diagonal]
    congr 1
    funext k
    by_cases hk : k = i₀
    · subst k
      simp [Ne.symm ha]
    · by_cases hka : k = a
      · subst k
        simp [ha]
      · simp [hk, hka]
  rw [h]
  simpa only [mul_one] using joinedIn_nonsingular_mul (JoinedIn.refl (hrefl (-1) (Or.inr rfl)))
    (joinedIn_one_rotation i₀ a (Ne.symm ha))

theorem joinedIn_signDiagonal_signs (i₀ : n) (ε : n → ℝ) (hε : ∀ k, ε k = 1 ∨ ε k = -1) :
    JoinedIn (nonsingular n) (signDiagonal i₀ (∏ k, ε k)) (diagonal ε) := by
  have h (s : Finset n) : (∏ k ∈ s, ε k = 1 ∨ ∏ k ∈ s, ε k = -1) ∧
      JoinedIn (nonsingular n) (signDiagonal i₀ (∏ k ∈ s, ε k))
        (diagonal fun k => if k ∈ s then ε k else 1) := by
    induction s using Finset.induction_on with
    | empty =>
        refine ⟨Or.inl (by simp), ?_⟩
        have h1 : (diagonal fun k => if k ∈ (∅ : Finset n) then ε k else (1 : ℝ)) = 1 := by
          rw [← diagonal_one]
          simp
        rw [h1, Finset.prod_empty, signDiagonal_one]
        exact JoinedIn.refl (by change (1 : Matrix n n ℝ).det ≠ 0; simp)
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        refine ⟨?_, ?_⟩
        · rcases hε a with h1 | h1 <;> rcases ih.1 with h2 | h2 <;> simp [h1, h2]
        have h1 : (diagonal fun k => if k ∈ insert a s then ε k else 1) =
            diagonal (Function.update (1 : n → ℝ) a (ε a)) *
              diagonal (fun k => if k ∈ s then ε k else 1) := by
          rw [diagonal_mul_diagonal]
          congr 1
          funext k
          by_cases hk : k = a
          · subst k
            simp [ha]
          · simp [hk]
        rw [h1, ← signDiagonal_mul]
        exact joinedIn_nonsingular_mul (joinedIn_signDiagonal_single i₀ a (hε a)) ih.2
  simpa using (h Finset.univ).2

theorem joinedIn_signDiagonal_diagonal (i₀ : n) (D : n → ℝ) (hD : (diagonal D).det ≠ 0) :
    JoinedIn (nonsingular n) (signDiagonal i₀ (if 0 < (diagonal D).det then 1 else -1))
      (diagonal D) := by
  have h0 : ∀ k, D k ≠ 0 := by
    intro k
    rw [det_diagonal] at hD
    exact Finset.prod_ne_zero_iff.mp hD k (Finset.mem_univ k)
  let ε : n → ℝ := fun k => if 0 < D k then 1 else -1
  have hε : ∀ k, ε k = 1 ∨ ε k = -1 := fun k => by
    dsimp only [ε]
    split_ifs <;> simp
  have hpos : ∀ k, 0 < ε k * D k := by
    intro k
    dsimp only [ε]
    split_ifs with h
    · simpa using h
    · simpa using lt_of_le_of_ne (le_of_not_gt h) (h0 k)
  have hsq : ∀ k, ε k * ε k = 1 := fun k => by
    rcases hε k with h | h <;> simp [h]
  have hpath : JoinedIn (nonsingular n) (diagonal ε) (diagonal D) := by
    refine joinedIn_nonsingular_of_path
      (fun t => diagonal fun k => (1 - (t : ℝ)) * ε k + (t : ℝ) * D k)
      (Continuous.matrix_diagonal (by fun_prop)) (by simp) (by simp) fun t => ?_
    rw [det_diagonal]
    refine Finset.prod_ne_zero_iff.mpr fun k _ h => ?_
    have h1 : 0 < ε k * ((1 - (t : ℝ)) * ε k + (t : ℝ) * D k) := by
      have h2 : ε k * ((1 - (t : ℝ)) * ε k + (t : ℝ) * D k) =
          (1 - (t : ℝ)) + (t : ℝ) * (ε k * D k) := by
        linear_combination (1 - (t : ℝ)) * hsq k
      rw [h2]
      rcases eq_or_lt_of_le t.2.1 with ht | ht
      · simp [← ht]
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.2.2) (mul_pos ht (hpos k))
    rw [h, mul_zero] at h1
    exact lt_irrefl 0 h1
  have hsign : (if 0 < (diagonal D).det then (1 : ℝ) else -1) = ∏ k, ε k := by
    have h1 : (∏ k, ε k = 1) ∨ ∏ k, ε k = -1 :=
      Finset.prod_induction ε (fun x => x = 1 ∨ x = -1)
        (fun a b ha hb => by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp)
        (Or.inl rfl) fun k _ => hε k
    have h2 : 0 < (∏ k, ε k) * (diagonal D).det := by
      rw [det_diagonal, ← Finset.prod_mul_distrib]
      exact Finset.prod_pos fun k _ => hpos k
    rcases h1 with h1 | h1
    · rw [h1, one_mul] at h2
      rw [h1, ite_eq_left h2]
    · rw [h1, neg_one_mul, neg_pos] at h2
      rw [h1, ite_eq_right (not_lt_of_gt h2)]
  rw [hsign]
  exact (joinedIn_signDiagonal_signs i₀ ε hε).trans hpath

theorem joinedIn_one_of_det_pos (A : Matrix n n ℝ) (hA : 0 < A.det) :
    JoinedIn (nonsingular n) 1 A := by
  cases isEmpty_or_nonempty n with
  | inl h =>
      rw [Subsingleton.elim A 1]
      exact JoinedIn.refl (by change (1 : Matrix n n ℝ).det ≠ 0; simp)
  | inr h =>
      let i₀ : n := Classical.arbitrary n
      have key : A.det ≠ 0 →
          JoinedIn (nonsingular n) (signDiagonal i₀ (if 0 < A.det then 1 else -1)) A := by
        refine diagonal_transvection_induction
          (fun N : Matrix n n ℝ => N.det ≠ 0 →
            JoinedIn (nonsingular n) (signDiagonal i₀ (if 0 < N.det then 1 else -1)) N)
          A (fun D _ => joinedIn_signDiagonal_diagonal i₀ D) (fun t _ => ?_) fun B C hB hC h => ?_
        · have h1 : t.toMatrix.det = 1 := TransvectionStruct.det t
          rw [h1, ite_eq_left (zero_lt_one' ℝ), signDiagonal_one]
          exact joinedIn_one_transvection t.i t.j t.hij t.c
        · rw [det_mul] at h
          obtain ⟨hB0, hC0⟩ := mul_ne_zero_iff.mp h
          have hs : (if 0 < (B * C).det then (1 : ℝ) else -1) =
              (if 0 < B.det then 1 else -1) * (if 0 < C.det then 1 else -1) := by
            rw [det_mul]
            rcases lt_or_gt_of_ne hB0 with hb | hb <;> rcases lt_or_gt_of_ne hC0 with hc | hc
            · simp [not_lt_of_gt hb, not_lt_of_gt hc, mul_pos_of_neg_of_neg hb hc]
            · simp [hc, not_lt_of_gt hb, not_lt_of_gt (mul_neg_of_neg_of_pos hb hc)]
            · simp [hb, not_lt_of_gt hc, not_lt_of_gt (mul_neg_of_pos_of_neg hb hc)]
            · simp [hb, hc, mul_pos hb hc]
          rw [hs, ← signDiagonal_mul]
          exact joinedIn_nonsingular_mul (hB hB0) (hC hC0)
      have h := key hA.ne'
      rwa [ite_eq_left hA, signDiagonal_one] at h

end

end Novikov
