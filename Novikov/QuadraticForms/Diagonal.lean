module

public import Novikov.QuadraticForms.Hilbert
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace Novikov.QuadraticForms

open Matrix

variable {K : Type*} [Field K] {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

def Isotropic (a : ι → K) : Prop := ∃ x : ι → K, x ≠ 0 ∧ ∑ i, a i * x i ^ 2 = 0

def Represents (a : ι → K) (c : K) : Prop := ∃ x : ι → K, ∑ i, a i * x i ^ 2 = c

def Congr [DecidableEq κ] (a : ι → K) (b : κ → K) : Prop :=
  ∃ P : κ → ι → K, ∀ i j, ∑ k, a k * P i k * P j k = if i = j then b i else 0

theorem Congr.sum_eq [DecidableEq κ] {a : ι → K} {b : κ → K} {P : κ → ι → K}
    (h : ∀ i j, ∑ k, a k * P i k * P j k = if i = j then b i else 0) (x : κ → K) :
    ∑ k, a k * (∑ i, x i * P i k) ^ 2 = ∑ i, b i * x i ^ 2 := by
  have e : ∀ k, a k * (∑ i, x i * P i k) ^ 2 = ∑ i, ∑ j, x i * x j * (a k * P i k * P j k) := by
    intro k
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, h, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

theorem Congr.injective [DecidableEq κ] {a : ι → K} {b : κ → K} {P : κ → ι → K}
    (h : ∀ i j, ∑ k, a k * P i k * P j k = if i = j then b i else 0) (hb : ∀ i, b i ≠ 0)
    {x : κ → K} (hx : ∀ k, ∑ i, x i * P i k = 0) : x = 0 := by
  funext j
  have e : ∑ k, a k * (∑ i, x i * P i k) * P j k = x j * b j := by
    have e' : ∀ k, a k * (∑ i, x i * P i k) * P j k = ∑ i, x i * (a k * P i k * P j k) := by
      intro k
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [e']
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, h, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  simp only [hx, mul_zero, zero_mul, Finset.sum_const_zero] at e
  exact (mul_eq_zero.1 e.symm).resolve_right (hb j)

theorem Congr.isotropic [DecidableEq κ] {a : ι → K} {b : κ → K} (h : Congr a b)
    (hb : ∀ i, b i ≠ 0) (hi : Isotropic b) : Isotropic a := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨x, hx0, hx⟩ := hi
  refine ⟨fun k => ∑ i, x i * P i k, fun hc => hx0 ?_, (Congr.sum_eq hP x).trans hx⟩
  exact Congr.injective hP hb fun k => congrFun hc k

theorem Congr.refl [DecidableEq ι] (a : ι → K) : Congr a a := by
  refine ⟨fun i k => if i = k then 1 else 0, fun i j => ?_⟩
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

omit [Fintype μ] in
theorem Congr.trans [DecidableEq κ] [DecidableEq μ] {a : ι → K} {b : κ → K} {c : μ → K}
    (h₁ : Congr a b) (h₂ : Congr b c) : Congr a c := by
  obtain ⟨P, hP⟩ := h₁
  obtain ⟨Q, hQ⟩ := h₂
  refine ⟨fun i k => ∑ l, Q i l * P l k, fun i j => ?_⟩
  have e : ∑ k, a k * (∑ l, Q i l * P l k) * (∑ l, Q j l * P l k) =
      ∑ l, b l * Q i l * Q j l := by
    have e₁ : ∀ k, a k * (∑ l, Q i l * P l k) * (∑ l, Q j l * P l k) =
        ∑ l, ∑ m, Q i l * Q j m * (a k * P l k * P m k) := by
      intro k
      rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    simp only [e₁]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hP, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    ring
  rw [e, hQ]

omit [Fintype κ] in
theorem Congr.of_equiv [DecidableEq κ] (e : κ ≃ ι) (a : ι → K) : Congr a (a ∘ e) := by
  classical
  refine ⟨fun i k => if k = e i then 1 else 0, fun i j => ?_⟩
  by_cases h : i = j
  · subst h
    simp
  · simp [h, e.injective.eq_iff]
    exact fun h' => (h h'.symm).elim

theorem Congr.mul_sq [DecidableEq ι] (a : ι → K) (s : ι → K) :
    Congr a (fun i => a i * s i ^ 2) := by
  refine ⟨fun i k => if i = k then s i else 0, fun i j => ?_⟩
  by_cases h : i = j
  · subst h
    simp
    ring
  · simp [h]

theorem Congr.det {n : ℕ} {a b : Fin n → K} (h : Congr a b) (hb : ∀ i, b i ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ ∏ i, b i = t ^ 2 * ∏ i, a i := by
  obtain ⟨P, hP⟩ := h
  have e : Matrix.of P * diagonal a * (Matrix.of P)ᵀ = diagonal b := by
    refine Matrix.ext fun i j => ?_
    rw [mul_apply, diagonal_apply, ← hP]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_diagonal, transpose_apply, of_apply, of_apply, mul_comm (P i k)]
  have d := congrArg Matrix.det e
  rw [det_mul, det_mul, det_transpose, det_diagonal, det_diagonal] at d
  refine ⟨(Matrix.of P).det, fun h0 => ?_, by rw [← d]; ring⟩
  rw [h0, zero_mul, zero_mul] at d
  exact Finset.prod_ne_zero_iff.2 (fun i _ => hb i) d.symm

omit [Fintype ι] [Fintype κ] in
theorem Congr.symm {n : ℕ} {a b : Fin n → K} (h : Congr a b)
    (hb : ∀ i, b i ≠ 0) : Congr b a := by
  obtain ⟨t, ht, -⟩ := h.det hb
  obtain ⟨P, hP⟩ := h
  have e : Matrix.of P * diagonal a * (Matrix.of P)ᵀ = diagonal b := by
    refine Matrix.ext fun i j => ?_
    rw [mul_apply, diagonal_apply, ← hP]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_diagonal, transpose_apply, of_apply, of_apply, mul_comm (P i k)]
  have hdet : IsUnit (Matrix.of P).det := by
    refine isUnit_iff_ne_zero.2 fun h0 => ?_
    have d := congrArg Matrix.det e
    rw [det_mul, det_mul, det_transpose, det_diagonal, det_diagonal, h0, zero_mul,
      zero_mul] at d
    exact Finset.prod_ne_zero_iff.2 (fun i _ => hb i) d.symm
  set Q := (Matrix.of P)⁻¹ with hQ
  have e' : Q * diagonal b * Qᵀ = diagonal a := by
    rw [← e, hQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.one_mul,
      Matrix.mul_assoc, ← transpose_mul, nonsing_inv_mul _ hdet, transpose_one, Matrix.mul_one]
  refine ⟨fun i k => Q i k, fun i j => ?_⟩
  have := congrFun (congrFun e' i) j
  rw [mul_apply, diagonal_apply] at this
  rw [← this]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_diagonal, transpose_apply, mul_comm (Q i k)]

theorem Congr.cons {m n : ℕ} {a : Fin m → K} {b : Fin n → K} (h : Congr a b) (x : K) :
    Congr (Fin.cons x a : Fin (m + 1) → K) (Fin.cons x b) := by
  obtain ⟨P, hP⟩ := h
  refine ⟨Fin.cons (Fin.cons 1 0) fun i => Fin.cons 0 (P i), fun i j => ?_⟩
  rw [Fin.sum_univ_succ]
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simp
    | succ j => simp [(Fin.succ_ne_zero j).symm]
  | succ i =>
    induction j using Fin.cases with
    | zero => simp [Fin.succ_ne_zero]
    | succ j => simpa using hP i j

theorem Congr.of_cons (h2 : (2 : K) ≠ 0) {m n : ℕ} {a : Fin m → K} {b : Fin n → K} {x : K}
    (h : Congr (Fin.cons x a : Fin (m + 1) → K) (Fin.cons x b)) : Congr a b := by
  obtain ⟨P, hP⟩ := h
  set t₀ := P 0 0 with ht₀
  obtain ⟨ε, hε, hu⟩ : ∃ ε : K, ε ^ 2 = 1 ∧ t₀ + ε ≠ 0 := by
    by_cases h : t₀ + 1 = 0
    · refine ⟨-1, by ring, fun h' => h2 ?_⟩
      linear_combination h - h'
    · exact ⟨1, one_pow 2, h⟩
  set u := (t₀ + ε)⁻¹ with hudef
  have huv : u * (t₀ + ε) = 1 := inv_mul_cancel₀ hu
  have split : ∀ p q : Fin (n + 1), x * P p 0 * P q 0 + ∑ k, a k * P p k.succ * P q k.succ =
      if p = q then (Fin.cons x b : Fin (n + 1) → K) p else 0 := by
    intro p q
    rw [← hP p q, Fin.sum_univ_succ]
    simp
  have h00 : ∑ k, a k * P 0 k.succ * P 0 k.succ = x * (1 - t₀ ^ 2) := by
    have := split 0 0
    rw [ite_eq_left rfl, Fin.cons_zero, ← ht₀] at this
    linear_combination this
  have h0 : ∀ j : Fin n, ∑ k, a k * P 0 k.succ * P j.succ k.succ = -(x * t₀ * P j.succ 0) := by
    intro j
    have := split 0 j.succ
    rw [ite_eq_right (Fin.succ_ne_zero j).symm, ← ht₀] at this
    linear_combination this
  refine ⟨fun i k => P i.succ k.succ - u * P i.succ 0 * P 0 k.succ, fun i j => ?_⟩
  have e : ∑ k, a k * (P i.succ k.succ - u * P i.succ 0 * P 0 k.succ) *
      (P j.succ k.succ - u * P j.succ 0 * P 0 k.succ) =
      (∑ k, a k * P i.succ k.succ * P j.succ k.succ) -
        u * P j.succ 0 * (∑ k, a k * P 0 k.succ * P i.succ k.succ) -
        u * P i.succ 0 * (∑ k, a k * P 0 k.succ * P j.succ k.succ) +
        u ^ 2 * P i.succ 0 * P j.succ 0 * ∑ k, a k * P 0 k.succ * P 0 k.succ := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hij := split i.succ j.succ
  simp only [Fin.succ_inj, Fin.cons_succ] at hij
  rw [e, h00, h0, h0, eq_sub_of_add_eq' hij]
  have key : 2 * u * t₀ + u ^ 2 * (1 - t₀ ^ 2) = 1 := by
    linear_combination (1 + u * ε - u * t₀) * huv - u ^ 2 * hε
  linear_combination (x * P i.succ 0 * P j.succ 0) * key

theorem isotropic_represents (h2 : (2 : K) ≠ 0) [DecidableEq ι] {a : ι → K}
    (ha : ∀ i, a i ≠ 0) (h : Isotropic a) (c : K) : Represents a c := by
  obtain ⟨x, hx0, hx⟩ := h
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 hx0
  exact exists_sum_eq_of_isotropic h2 hx (ha i₀) hi c

theorem isotropic_snoc_iff (h2 : (2 : K) ≠ 0) {n : ℕ} {a : Fin n → K} (ha : ∀ i, a i ≠ 0)
    {c : K} :
    Isotropic (Fin.cons (-c) a : Fin (n + 1) → K) ↔ Represents a c := by
  constructor
  · rintro ⟨x, hx0, hx⟩
    rw [Fin.sum_univ_succ] at hx
    simp only [Fin.cons_zero, Fin.cons_succ] at hx
    by_cases h0 : x 0 = 0
    · rw [h0, zero_pow two_ne_zero, mul_zero, zero_add] at hx
      refine isotropic_represents h2 ha ⟨fun i => x i.succ, fun h => hx0 ?_, hx⟩ c
      funext i
      induction i using Fin.cases with
      | zero => exact h0
      | succ i => exact congrFun h i
    · refine ⟨fun i => x i.succ / x 0, ?_⟩
      have e : ∑ i, a i * (x i.succ / x 0) ^ 2 = (∑ i, a i * x i.succ ^ 2) / x 0 ^ 2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by rw [div_pow, mul_div_assoc]
      rw [e, div_eq_iff (pow_ne_zero 2 h0)]
      linear_combination hx
  · rintro ⟨y, hy⟩
    refine ⟨Fin.cons 1 y, fun h => one_ne_zero (congrFun h 0), ?_⟩
    rw [Fin.sum_univ_succ]
    simp [hy]

section Hasse

noncomputable def hasseList : List K → ℤˣ
  | [] => hilbert (-1 : K) (-1)
  | x :: l => hasseList l * hilbert (-l.prod) x

noncomputable def hasse {n : ℕ} (a : Fin n → K) : ℤˣ := hasseList (List.ofFn a)

theorem hasse_cons {n : ℕ} (x : K) (a : Fin n → K) :
    hasse (Fin.cons x a : Fin (n + 1) → K) = hasse a * hilbert (-∏ i, a i) x := by
  rw [hasse, hasse, List.ofFn_cons, hasseList, List.prod_ofFn]

theorem hasse_zero (a : Fin 0 → K) : hasse a = hilbert (-1 : K) (-1) := rfl

variable [BilinearHilbert K]

theorem hilbert_mul_left {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    hilbert (a * b) c = hilbert a c * hilbert b c := by
  rw [hilbert_comm, BilinearHilbert.hilbert_mul hc ha hb, hilbert_comm c, hilbert_comm c]

theorem hilbert_mul_right {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    hilbert a (b * c) = hilbert a b * hilbert a c :=
  BilinearHilbert.hilbert_mul ha hb hc

theorem hilbert_neg {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    hilbert (-a) b = hilbert (-1) b * hilbert a b := by
  rw [← neg_one_mul, hilbert_mul_left (neg_ne_zero.2 one_ne_zero) ha hb]

theorem hasseList_perm {l l' : List K} (h : l.Perm l') (hl : ∀ x ∈ l, x ≠ 0) :
    hasseList l = hasseList l' := by
  induction h with
  | nil => rfl
  | cons x h ih =>
    rw [hasseList, hasseList, ih fun y hy => hl y (List.mem_cons_of_mem _ hy), h.prod_eq]
  | swap x y l =>
    have hx : x ≠ 0 := hl x (by simp)
    have hy : y ≠ 0 := hl y (by simp)
    have hP : l.prod ≠ 0 := List.prod_ne_zero fun h => hl 0 (by simp [h]) rfl
    have hN : -l.prod ≠ 0 := neg_ne_zero.2 hP
    simp only [hasseList, List.prod_cons]
    rw [← mul_neg, ← mul_neg, hilbert_mul_left hx hN hy, hilbert_mul_left hy hN hx,
      hilbert_comm x y]
    generalize hilbert (-l.prod) x = A
    generalize hilbert (-l.prod) y = B
    generalize hilbert y x = C
    generalize hasseList l = D
    revert A B C D
    decide
  | trans h₁ _ ih₁ ih₂ =>
    exact (ih₁ hl).trans (ih₂ fun x hx => hl x (h₁.mem_iff.2 hx))

theorem hasse_perm {n : ℕ} {a : Fin n → K} (ha : ∀ i, a i ≠ 0) (σ : Equiv.Perm (Fin n)) :
    hasse (a ∘ σ) = hasse a := by
  refine hasseList_perm (Equiv.Perm.ofFn_comp_perm σ a) fun x hx => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  exact ha _

structure Same {n : ℕ} (a b : Fin n → K) : Prop where
  congr : Congr a b
  hasse_eq : hasse a = hasse b
  det : ∃ t : K, t ≠ 0 ∧ ∏ i, b i = t ^ 2 * ∏ i, a i

omit [BilinearHilbert K] in
theorem Same.trans {n : ℕ} {a b c : Fin n → K} (h₁ : Same a b) (h₂ : Same b c) : Same a c := by
  obtain ⟨s, hs, es⟩ := h₁.det
  obtain ⟨t, ht, et⟩ := h₂.det
  exact ⟨h₁.congr.trans h₂.congr, h₁.hasse_eq.trans h₂.hasse_eq,
    t * s, mul_ne_zero ht hs, by rw [et, es]; ring⟩

omit [BilinearHilbert K] in
theorem Same.cons {n : ℕ} {a b : Fin n → K} (h : Same a b) (ha : ∀ i, a i ≠ 0) (x : K) :
    Same (Fin.cons x a : Fin (n + 1) → K) (Fin.cons x b) := by
  obtain ⟨t, ht, et⟩ := h.det
  have hP : ∏ i, a i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => ha i
  refine ⟨h.congr.cons x, ?_, t, ht, ?_⟩
  · rw [hasse_cons, hasse_cons, h.hasse_eq, et]
    have e : hilbert (-(t ^ 2 * ∏ i, a i)) x = hilbert (-∏ i, a i) x := by
      have := hilbert_mul_sq (-∏ i, a i) x ht one_ne_zero
      rwa [one_pow, mul_one, neg_mul, mul_comm] at this
    rw [e]
  · rw [Fin.prod_cons, Fin.prod_cons, et]
    ring

theorem Same.of_perm {n : ℕ} {a : Fin n → K} (ha : ∀ i, a i ≠ 0) (σ : Equiv.Perm (Fin n)) :
    Same a (a ∘ σ) :=
  ⟨Congr.of_equiv σ a, (hasse_perm ha σ).symm, 1, one_ne_zero, by
    rw [one_pow, one_mul]
    exact Equiv.prod_comp σ a⟩

theorem Same.binary {n : ℕ} {a : Fin n → K} (ha : ∀ i, a i ≠ 0) {x y s t β : K} (hx : x ≠ 0)
    (hy : y ≠ 0) (hβ : β ≠ 0) (e : x * s ^ 2 + y * t ^ 2 = β) :
    Same (Fin.cons x (Fin.cons y a) : Fin (n + 2) → K)
      (Fin.cons β (Fin.cons (β * x * y) a)) := by
  have hP : ∏ i, a i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => ha i
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have h2 : (2 : K) ≠ 0 := BilinearHilbert.two_ne_zero'
  refine ⟨?_, ?_, β, hβ, ?_⟩
  · refine ⟨Fin.cons (Fin.cons s (Fin.cons t 0))
      (Fin.cons (Fin.cons (-(y * t)) (Fin.cons (x * s) 0))
        fun i => Fin.cons 0 (Fin.cons 0 fun k => if i = k then 1 else 0)), fun i j => ?_⟩
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simp [← e, sq, mul_assoc]
      | succ j =>
        induction j using Fin.cases with
        | zero =>
          simp
          ring
        | succ j => simp [(Fin.succ_ne_zero _).symm, Fin.ext_iff]
    | succ i =>
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero =>
          simp
          ring
        | succ j =>
          induction j using Fin.cases with
          | zero =>
            simp [← e]
            ring
          | succ j => simp [Fin.ext_iff]
      | succ i =>
        induction j using Fin.cases with
        | zero => simp [Fin.ext_iff]
        | succ j =>
          induction j using Fin.cases with
          | zero => simp [Fin.ext_iff]
          | succ j =>
            simp
            split_ifs with h
            · rw [h]
            · rfl
  · simp only [hasse_cons, Fin.prod_cons, mul_assoc]
    congr 1
    have hN : -∏ i, a i ≠ 0 := neg_ne_zero.2 hP
    have hβxy : β * (x * y) ≠ 0 := mul_ne_zero hβ hxy
    have e₁ : -(y * ∏ i, a i) = y * -∏ i, a i := by ring
    have e₂ : -(β * (x * (y * ∏ i, a i))) = β * (x * y) * -∏ i, a i := by ring
    have J : hilbert β (-(x * y)) = hilbert x (-(x * y)) := by
      have hz : -(x * y) ≠ 0 := neg_ne_zero.2 hxy
      have hsol : hilbert (x * β) (-(x * y)) = 1 := by
        refine hilbert_eq_one_iff.2 ?_
        by_cases hs : s = 0
        · have : x * β = x * y * t ^ 2 := by rw [← e, hs]; ring
          have ht : t ≠ 0 := fun ht => hβ (by rw [← e, hs, ht]; ring)
          rw [this]
          have h := hilbert_neg_self h2 hxy
          have h' := hilbert_mul_sq (x * y) (-(x * y)) ht one_ne_zero
          rw [one_pow, mul_one] at h'
          exact hilbert_eq_one_iff.1 (h'.trans h)
        · refine ⟨(x * s)⁻¹, t * (x * s)⁻¹, ?_⟩
          rw [← e]
          field_simp
          ring
      rw [hilbert_mul_left hx hβ hz] at hsol
      rw [eq_inv_of_mul_eq_one_right hsol, Int.units_inv_eq_self]
    have F : ∀ u v : K, u ≠ 0 → v ≠ 0 → hilbert u v = hilbert u (-(u * v)) := fun u v hu hv => by
      have : -(u * v) = -u * v := by ring
      rw [this, hilbert_mul_right hu (neg_ne_zero.2 hu) hv, hilbert_neg_self h2 hu, one_mul]
    have G : hilbert x y = hilbert (β * (x * y)) β := by
      rw [F x y hx hy, hilbert_comm _ β, F β _ hβ hβxy]
      have : -(β * (β * (x * y))) = -(x * y) * β ^ 2 := by ring
      rw [this]
      have h' := hilbert_mul_sq β (-(x * y)) one_ne_zero hβ
      rw [one_pow, mul_one] at h'
      rw [h', J]
    rw [e₁, e₂, hilbert_mul_left hy hN hx, hilbert_mul_left hβxy hN hβ, ← G, hilbert_comm y x,
      hilbert_mul_right hN hβ hxy, hilbert_mul_right hN hx hy]
    generalize hilbert (-∏ i, a i) x = A
    generalize hilbert (-∏ i, a i) y = B
    generalize hilbert (-∏ i, a i) β = C
    generalize hilbert x y = D
    revert A B C D
    decide
  · simp only [Fin.prod_cons]
    ring

omit [BilinearHilbert K] in
theorem Same.refl {n : ℕ} (a : Fin n → K) : Same a a :=
  ⟨Congr.refl a, rfl, 1, one_ne_zero, by ring⟩

theorem exists_same_cons {n : ℕ} {a : Fin (n + 1) → K} (ha : ∀ i, a i ≠ 0) {ρ : Fin (n + 1) → K}
    {β : K} (hβ : β ≠ 0) (e : ∑ i, a i * ρ i ^ 2 = β) (h0 : ∀ k : ℕ, k ≠ 0 → (k : K) ≠ 0) :
    ∃ a' : Fin n → K, (∀ i, a' i ≠ 0) ∧ Same a (Fin.cons β a') := by
  induction n generalizing β with
  | zero =>
    rw [Fin.sum_univ_one] at e
    have hρ : ρ 0 ≠ 0 := by
      intro h
      exact hβ (by rw [← e, h, zero_pow two_ne_zero, mul_zero])
    refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
    have eb : (Fin.cons β Fin.elim0 : Fin 1 → K) = fun i => a i * (fun _ => ρ 0) i ^ 2 := by
      funext i
      obtain rfl : i = 0 := Fin.eq_zero i
      rw [Fin.cons_zero, e]
    have ea : a = Fin.cons (a 0) Fin.elim0 := by
      funext i
      obtain rfl : i = 0 := Fin.eq_zero i
      rfl
    refine ⟨?_, ?_, ρ 0, hρ, ?_⟩
    · rw [eb]
      exact Congr.mul_sq _ _
    · conv_lhs => rw [ea]
      rw [hasse_cons, hasse_cons]
      have hs := hilbert_mul_sq (-1 : K) (a 0) one_ne_zero hρ
      rw [one_pow, mul_one, e] at hs
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      rw [hs]
    · rw [Fin.prod_cons, Fin.prod_univ_one, Fin.prod_univ_zero, mul_one, ← e, mul_comm]
  | succ n ih =>
    have perm : ∀ σ : Equiv.Perm (Fin (n + 2)),
        (∃ a' : Fin (n + 1) → K, (∀ i, a' i ≠ 0) ∧ Same (a ∘ σ) (Fin.cons β a')) →
        ∃ a' : Fin (n + 1) → K, (∀ i, a' i ≠ 0) ∧ Same a (Fin.cons β a') :=
      fun σ ⟨a', h', s⟩ => ⟨a', h', (Same.of_perm ha σ).trans s⟩
    have sum_perm : ∀ σ : Equiv.Perm (Fin (n + 2)),
        a (σ 0) * ρ (σ 0) ^ 2 + ∑ i : Fin (n + 1), a (σ i.succ) * ρ (σ i.succ) ^ 2 = β := by
      intro σ
      rw [← e, ← Equiv.sum_comp σ fun i => a i * ρ i ^ 2,
        Fin.sum_univ_succ fun i => a (σ i) * ρ (σ i) ^ 2]
    have split : ∀ σ : Equiv.Perm (Fin (n + 2)),
        a ∘ σ = Fin.cons (a (σ 0)) (fun i => a (σ i.succ)) :=
      fun σ => (Fin.cons_self_tail (a ∘ σ)).symm
    by_cases hz : ∃ i, ρ i = 0
    · obtain ⟨i, hi⟩ := hz
      refine perm (Equiv.swap 0 i) ?_
      set σ : Equiv.Perm (Fin (n + 2)) := Equiv.swap 0 i with hσ
      have h0i : ρ (σ 0) = 0 := by rw [hσ, Equiv.swap_apply_left, hi]
      have sum := sum_perm σ
      rw [h0i, zero_pow two_ne_zero, mul_zero, zero_add] at sum
      obtain ⟨a'', h'', s⟩ := ih (a := fun i => a (σ i.succ)) (ρ := fun i => ρ (σ i.succ))
        (fun i => ha _) hβ sum
      refine ⟨Fin.cons (a (σ 0)) a'', fun j => ?_, ?_⟩
      · induction j using Fin.cases with
        | zero => exact ha _
        | succ j => exact h'' j
      have s' := s.cons (fun i => ha _) (a (σ 0))
      rw [← split] at s'
      have hc : ∀ j, (Fin.cons (a (σ 0)) (Fin.cons β a'') : Fin (n + 2) → K) j ≠ 0 := by
        intro j
        induction j using Fin.cases with
        | zero => exact ha _
        | succ j =>
          induction j using Fin.cases with
          | zero => exact hβ
          | succ j => exact h'' j
      have sw := Same.of_perm hc (Equiv.swap 0 1)
      have e' : (Fin.cons (a (σ 0)) (Fin.cons β a'') : Fin (n + 2) → K) ∘ ⇑(Equiv.swap
          (0 : Fin (n + 2)) 1) = Fin.cons β (Fin.cons (a (σ 0)) a'') := by
        funext j
        induction j using Fin.cases with
        | zero => simp
        | succ j =>
          induction j using Fin.cases with
          | zero => simp
          | succ j =>
            rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by
              rw [← Fin.succ_zero_eq_one, Ne, Fin.succ_inj]
              exact Fin.succ_ne_zero _)]
            rfl
      rw [e'] at sw
      exact s'.trans sw
    · simp only [not_exists] at hz
      obtain ⟨i, hi⟩ : ∃ i, β - a i * ρ i ^ 2 ≠ 0 := by
        by_contra! hc
        have h1 : ∀ i, a i * ρ i ^ 2 = β := fun i => (sub_eq_zero.1 (hc i)).symm
        simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at e
        have : ((n + 1 : ℕ) : K) * β = 0 := by
          push_cast at e ⊢
          linear_combination e
        exact (mul_eq_zero.1 this).elim (h0 _ (Nat.succ_ne_zero n)) hβ
      refine perm (Equiv.swap 0 i) ?_
      set σ : Equiv.Perm (Fin (n + 2)) := Equiv.swap 0 i with hσ
      have h0i : σ 0 = i := by rw [hσ, Equiv.swap_apply_left]
      have sum := sum_perm σ
      set γ := ∑ i : Fin (n + 1), a (σ i.succ) * ρ (σ i.succ) ^ 2 with hγ
      have hγ0 : γ ≠ 0 := by
        rw [h0i] at sum
        intro h
        exact hi (by rw [← sum, h]; ring)
      obtain ⟨a'', h'', s⟩ := ih (a := fun i => a (σ i.succ)) (ρ := fun i => ρ (σ i.succ))
        (fun i => ha _) hγ0 hγ.symm
      have s' := s.cons (fun i => ha _) (a (σ 0))
      rw [← split] at s'
      have b := Same.binary (a := a'') h'' (x := a (σ 0)) (y := γ) (s := ρ (σ 0)) (t := 1) (β := β)
        (ha _) hγ0 hβ (by rw [one_pow, mul_one]; exact sum)
      refine ⟨Fin.cons (β * a (σ 0) * γ) a'', fun j => ?_, s'.trans b⟩
      induction j using Fin.cases with
      | zero => exact mul_ne_zero (mul_ne_zero hβ (ha _)) hγ0
      | succ j => exact h'' j

theorem Congr.same (h0 : ∀ k : ℕ, k ≠ 0 → (k : K) ≠ 0) {n : ℕ} {a b : Fin n → K}
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0) (h : Congr a b) : Same a b := by
  induction n with
  | zero =>
    have : a = b := funext fun i => i.elim0
    exact this ▸ Same.refl a
  | succ n ih =>
    obtain ⟨P, hP⟩ := h
    have e : ∑ k, a k * P 0 k ^ 2 = b 0 := by
      have h := hP 0 0
      simp only [ite_true] at h
      rw [← h]
      exact Finset.sum_congr rfl fun k _ => by ring
    obtain ⟨a', ha', s⟩ := exists_same_cons ha (hb 0) e h0
    have eb : Fin.cons (b 0) (Fin.tail b) = b := Fin.cons_self_tail b
    have hc : ∀ i, (Fin.cons (b 0) a' : Fin (n + 1) → K) i ≠ 0 := by
      intro i
      induction i using Fin.cases with
      | zero => exact hb 0
      | succ i => exact ha' i
    have c : Congr (Fin.cons (b 0) a' : Fin (n + 1) → K) (Fin.cons (b 0) (Fin.tail b)) := by
      rw [eb]
      exact (s.congr.symm hc).trans ⟨P, hP⟩
    have t := ih ha' (fun i => hb _) (c.of_cons BilinearHilbert.two_ne_zero')
    have t' := t.cons ha' (b 0)
    have eb' : (Fin.cons (b 0) fun i => b i.succ : Fin (n + 1) → K) = b := eb
    rw [eb'] at t'
    exact s.trans t'

end Hasse

end Novikov.QuadraticForms
