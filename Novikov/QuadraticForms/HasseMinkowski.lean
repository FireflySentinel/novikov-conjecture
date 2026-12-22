module

public import Novikov.QuadraticForms.Local
public import Novikov.QuadraticForms.Reduction
public import Mathlib.Data.Nat.Squarefree

@[expose] public section

namespace Novikov.QuadraticForms

open Matrix Module

theorem criterion (p : ℕ) [Fact p.Prime] {a : Fin 4 → ℚ_[p]} (ha : ∀ i, a i ≠ 0) :
    Criterion a := by
  have hpp : (p : ℚ_[p]) ≠ 0 := natCast_prime_ne_zero
  have nz : ∀ (u : Fin 4 → ℤ_[p]ˣ) (e : Fin 4 → ℕ) (i),
      (p : ℚ_[p]) ^ e i * ((u i : ℤ_[p]) : ℚ_[p]) ≠ 0 := fun u e i =>
    mul_ne_zero (pow_ne_zero _ hpp) (coe_unit_ne_zero _)
  have small : ∀ (u : Fin 4 → ℤ_[p]ˣ) (e : Fin 4 → ℕ), (∀ i, e i ≤ 1) → ∑ i, e i ≤ 2 →
      Criterion fun i => (p : ℚ_[p]) ^ e i * ((u i : ℤ_[p]) : ℚ_[p]) := by
    intro u e he hs
    set σ := Tuple.sort e with hσ
    have mono : Monotone (e ∘ σ) := Tuple.monotone_sort e
    have hs' : ∑ i, e (σ i) ≤ 2 := by rwa [Equiv.sum_comp σ e]
    rw [Fin.sum_univ_four] at hs'
    have m12 : e (σ 1) ≤ e (σ 2) := mono (by decide)
    have m23 : e (σ 2) ≤ e (σ 3) := mono (by decide)
    have m01 : e (σ 0) ≤ e (σ 1) := mono (by decide)
    have h1 : e (σ 1) = 0 := by omega
    have h0 : e (σ 0) = 0 := by omega
    have s := Same.of_perm (nz u e) σ
    rw [s.criterion_iff (nz u e) fun i => nz u e (σ i)]
    have eq : (fun i => (p : ℚ_[p]) ^ e i * ((u i : ℤ_[p]) : ℚ_[p])) ∘ ⇑σ =
        ![((u (σ 0) : ℤ_[p]) : ℚ_[p]), ((u (σ 1) : ℤ_[p]) : ℚ_[p]),
          (p : ℚ_[p]) ^ e (σ 2) * ((u (σ 2) : ℤ_[p]) : ℚ_[p]),
          (p : ℚ_[p]) ^ e (σ 3) * ((u (σ 3) : ℤ_[p]) : ℚ_[p])] := by
      funext i
      fin_cases i
      · change (p : ℚ_[p]) ^ e (σ 0) * _ = _
        rw [h0, pow_zero, one_mul]
        rfl
      · change (p : ℚ_[p]) ^ e (σ 1) * _ = _
        rw [h1, pow_zero, one_mul]
        rfl
      · rfl
      · rfl
    rw [eq]
    by_cases hp : p = 2
    · subst hp
      exact criterion_two_adic (fun i => u (σ i)) _ _ m23 (he _)
    · exact criterion_odd hp (fun i => u (σ i)) _ _ m23 (he _)
  have all : ∀ (u : Fin 4 → ℤ_[p]ˣ) (e : Fin 4 → ℕ), (∀ i, e i ≤ 1) →
      Criterion fun i => (p : ℚ_[p]) ^ e i * ((u i : ℤ_[p]) : ℚ_[p]) := by
    intro u e he
    by_cases hs : ∑ i, e i ≤ 2
    · exact small u e he hs
    have hs' : ∑ i, (1 - e i) ≤ 2 := by
      have : ∑ i, (1 - e i) + ∑ i, e i = 4 := by
        rw [← Finset.sum_add_distrib]
        rw [Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (he i)]
        rfl
      omega
    have h := small u (fun i => 1 - e i) (fun i => Nat.sub_le 1 _) hs'
    rw [← criterion_smul_iff hpp (nz u e)]
    have s := same_mul_sq (nz u fun i => 1 - e i) (s := fun i => (p : ℚ_[p]) ^ e i)
      fun i => pow_ne_zero _ hpp
    have eq : (fun i => (p : ℚ_[p]) ^ (1 - e i) * ((u i : ℤ_[p]) : ℚ_[p]) *
        ((p : ℚ_[p]) ^ e i) ^ 2) =
        fun i => (p : ℚ_[p]) * ((p : ℚ_[p]) ^ e i * ((u i : ℤ_[p]) : ℚ_[p])) := by
      funext i
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (he i) with h | h <;> rw [h] <;> ring
    rw [eq] at s
    exact (s.criterion_iff (nz u _) fun i => mul_ne_zero hpp (nz u e i)).1 h
  have h := all (fun i => unitPart (a i)) (fun i => ((a i).valuation % 2).toNat)
    fun i => by omega
  have eq : ∀ i, (p : ℚ_[p]) ^ ((a i).valuation % 2).toNat *
      ((unitPart (a i) : ℤ_[p]) : ℚ_[p]) * ((p : ℚ_[p]) ^ ((a i).valuation / 2)) ^ 2 = a i := by
    intro i
    conv_rhs => rw [coe_eq_unit_mul_sq (ha i)]
    push_cast
    rfl
  have s := same_mul_sq (nz (fun i => unitPart (a i)) fun i => ((a i).valuation % 2).toNat)
    (s := fun i => (p : ℚ_[p]) ^ ((a i).valuation / 2)) fun i => zpow_ne_zero _ hpp
  rw [funext eq] at s
  exact (s.criterion_iff (nz _ _) ha).1 h

section Casts

variable {n : ℕ}

theorem isotropic_mul_sq {K : Type*} [Field K] {a s : Fin n → K} (hs : ∀ i, s i ≠ 0) :
    Isotropic (fun i => a i * s i ^ 2) ↔ Isotropic a := by
  constructor
  · rintro ⟨x, hx, h⟩
    refine ⟨fun i => s i * x i, fun h0 => hx (funext fun i => ?_), ?_⟩
    · exact (mul_eq_zero.1 (congrFun h0 i)).resolve_left (hs i)
    · rw [← h]
      exact Finset.sum_congr rfl fun i _ => by ring
  · rintro ⟨x, hx, h⟩
    refine ⟨fun i => x i / s i, fun h0 => hx (funext fun i => ?_), ?_⟩
    · exact (div_eq_zero_iff.1 (congrFun h0 i)).resolve_right (hs i)
    · rw [← h]
      exact Finset.sum_congr rfl fun i _ => by
        have := hs i
        field_simp

theorem isotropic_cast_of_eq (K : Type*) [Field K] [CharZero K] {a b s : Fin n → ℚ} {c : ℚ}
    (hc : c ≠ 0) (hs : ∀ i, s i ≠ 0) (h : ∀ i, b i = c * a i * s i ^ 2) :
    (Isotropic fun i => (b i : K)) ↔ Isotropic fun i => (a i : K) := by
  have e : (fun i => (b i : K)) = fun i => (c : K) * ((a i : K) * (s i : K) ^ 2) := by
    funext i
    rw [h i]
    push_cast
    ring
  rw [e, isotropic_smul (Rat.cast_ne_zero.2 hc),
    isotropic_mul_sq fun i => Rat.cast_ne_zero.2 (hs i)]

theorem iso_diagonal (K : Type*) [Field K] [CharZero K] (b : Fin n → ℤ) :
    Iso K (diagonal b) ↔ Isotropic fun i => (((b i : ℚ)) : K) := by
  have e : (diagonal b).map (Int.castRingHom K) = diagonal fun i => (((b i : ℚ)) : K) := by
    rw [diagonal_map (map_zero _)]
    exact congrArg diagonal (funext fun i => (Rat.cast_intCast (b i)).symm)
  rw [Iso, e, miso_diagonal]

theorem exists_normalized (a : Fin n → ℚ) (ha : ∀ i, a i ≠ 0) :
    ∃ (b : Fin n → ℤ) (c : ℚ) (s : Fin n → ℚ), (∀ i, Squarefree (b i)) ∧
      (∀ p : ℕ, p.Prime → 2 * (Finset.univ.filter fun i => (p : ℤ) ∣ b i).card ≤ n) ∧
      c ≠ 0 ∧ (∀ i, s i ≠ 0) ∧ ∀ i, (b i : ℚ) = c * a i * s i ^ 2 := by
  have int : ∀ (N : ℕ) (m : Fin n → ℤ), (∀ i, m i ≠ 0) → ∏ i, (m i).natAbs = N →
      ∃ (b : Fin n → ℤ) (c : ℚ) (s : Fin n → ℚ), (∀ i, Squarefree (b i)) ∧
        (∀ p : ℕ, p.Prime → 2 * (Finset.univ.filter fun i => (p : ℤ) ∣ b i).card ≤ n) ∧
        c ≠ 0 ∧ (∀ i, s i ≠ 0) ∧ ∀ i, (b i : ℚ) = c * (m i : ℚ) * s i ^ 2 := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro m hm hN
      have step : ∀ (m' : Fin n → ℤ) (c : ℚ) (s : Fin n → ℚ), (∀ i, m' i ≠ 0) → c ≠ 0 →
          (∀ i, s i ≠ 0) → (∀ i, (m' i : ℚ) = c * (m i : ℚ) * s i ^ 2) →
          ∏ i, (m' i).natAbs < N →
          ∃ (b : Fin n → ℤ) (c : ℚ) (s : Fin n → ℚ), (∀ i, Squarefree (b i)) ∧
            (∀ p : ℕ, p.Prime → 2 * (Finset.univ.filter fun i => (p : ℤ) ∣ b i).card ≤ n) ∧
            c ≠ 0 ∧ (∀ i, s i ≠ 0) ∧ ∀ i, (b i : ℚ) = c * (m i : ℚ) * s i ^ 2 := by
        intro m' c s hm' hc hs he hlt
        obtain ⟨b, c', s', h1, h2, h3, h4, h5⟩ := ih _ hlt m' hm' rfl
        refine ⟨b, c' * c, fun i => s' i * s i, h1, h2, mul_ne_zero h3 hc,
          fun i => mul_ne_zero (h4 i) (hs i), fun i => ?_⟩
        rw [h5, he]
        ring
      by_cases hsq : ∀ i, Squarefree (m i)
      · by_cases hsh : ∀ p : ℕ, p.Prime →
            2 * (Finset.univ.filter fun i => (p : ℤ) ∣ m i).card ≤ n
        · exact ⟨m, 1, fun _ => 1, hsq, hsh, one_ne_zero, fun _ => one_ne_zero,
            fun i => by ring⟩
        simp only [not_forall, not_le] at hsh
        obtain ⟨p, hp, hk⟩ := hsh
        have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hp.ne_zero
        have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
        set J := Finset.univ.filter fun i => (p : ℤ) ∣ m i with hJ
        set m' : Fin n → ℤ := fun i => if (p : ℤ) ∣ m i then m i / p else p * m i with hm'
        have hm'0 : ∀ i, m' i ≠ 0 := by
          intro i
          simp only [hm']
          split_ifs with h
          · intro h0
            have := Int.ediv_mul_cancel h
            rw [h0, zero_mul] at this
            exact hm i this.symm
          · exact mul_ne_zero hp0 (hm i)
        refine step m' p (fun i => if (p : ℤ) ∣ m i then (p : ℚ)⁻¹ else 1) hm'0 hpq
          (fun i => by split_ifs; exacts [inv_ne_zero hpq, one_ne_zero]) (fun i => ?_) ?_
        · simp only [hm']
          split_ifs with h
          · have e : ((m i / p : ℤ) : ℚ) * p = m i := by
              exact_mod_cast Int.ediv_mul_cancel h
            rw [← e]
            field_simp
          · push_cast
            ring
        have key : (∏ i, (m' i).natAbs) * p ^ J.card = N * p ^ (n - J.card) := by
          have one : ∀ i, (m' i).natAbs * (if (p : ℤ) ∣ m i then p else 1) =
              (m i).natAbs * (if (p : ℤ) ∣ m i then 1 else p) := by
            intro i
            simp only [hm']
            split_ifs with h
            · have := congrArg Int.natAbs (Int.ediv_mul_cancel h)
              rw [Int.natAbs_mul, Int.natAbs_natCast] at this
              rw [this, mul_one]
            · rw [Int.natAbs_mul, Int.natAbs_natCast, mul_one, mul_comm]
          have h := Finset.prod_congr (rfl : (Finset.univ : Finset (Fin n)) = _)
            fun i _ => one i
          have c1 : ∏ i, (if (p : ℤ) ∣ m i then p else 1) = p ^ J.card := by
            rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, ← hJ]
          have c2 : ∏ i, (if (p : ℤ) ∣ m i then 1 else p) = p ^ (n - J.card) := by
            rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const,
              Finset.filter_not, ← hJ, Finset.card_univ_sdiff, Fintype.card_fin]
          rwa [Finset.prod_mul_distrib, Finset.prod_mul_distrib, c1, c2, hN] at h
        have hJn : J.card ≤ n := by
          have := Finset.card_le_univ J
          rwa [Fintype.card_fin] at this
        have hlt : p ^ (n - J.card) < p ^ J.card := Nat.pow_lt_pow_right hp.one_lt (by omega)
        have hN0 : 0 < N := by
          rw [← hN]
          exact Finset.prod_pos fun i _ => Int.natAbs_pos.2 (hm i)
        refine Nat.lt_of_mul_lt_mul_right (a := p ^ J.card) ?_
        rw [key]
        exact Nat.mul_lt_mul_of_pos_left hlt hN0
      · simp only [not_forall] at hsq
        obtain ⟨j, hj⟩ := hsq
        obtain ⟨x, hx, hux⟩ : ∃ x : ℤ, x * x ∣ m j ∧ ¬IsUnit x := by
          by_contra! h
          exact hj h
        obtain ⟨y, hy⟩ := hx
        have hx0 : x ≠ 0 := fun h => hm j (by rw [hy, h, zero_mul, zero_mul])
        have hy0 : y ≠ 0 := fun h => hm j (by rw [hy, h, mul_zero])
        have hx2 : 2 ≤ x.natAbs := by
          have h1 : x.natAbs ≠ 1 := fun h => hux (Int.isUnit_iff_natAbs_eq.2 h)
          have h0 : x.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hx0
          omega
        set m' := Function.update m j y with hm'
        have hm'0 : ∀ i, m' i ≠ 0 := by
          intro i
          by_cases h : i = j
          · rw [hm', h, Function.update_self]
            exact hy0
          · rw [hm', Function.update_of_ne h]
            exact hm i
        have hxq : (x : ℚ) ≠ 0 := Int.cast_ne_zero.2 hx0
        refine step m' 1 (Function.update (fun _ => 1) j (x : ℚ)⁻¹) hm'0 one_ne_zero
          (fun i => ?_) (fun i => ?_) ?_
        · by_cases h : i = j
          · rw [h, Function.update_self]
            exact inv_ne_zero hxq
          · rw [Function.update_of_ne h]
            exact one_ne_zero
        · by_cases h : i = j
          · rw [hm', h, Function.update_self, Function.update_self, hy]
            push_cast
            field_simp
          · rw [hm', Function.update_of_ne h, Function.update_of_ne h]
            ring
        have e : (∏ i, (m' i).natAbs) * (x.natAbs * x.natAbs) = N := by
          have rest : ∏ i ∈ Finset.univ.erase j, (m' i).natAbs =
              ∏ i ∈ Finset.univ.erase j, (m i).natAbs :=
            Finset.prod_congr rfl fun i hi => by
              rw [hm', Function.update_of_ne (Finset.mem_erase.1 hi).1]
          rw [← hN, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase Finset.univ (fun i => (m i).natAbs) (Finset.mem_univ j), rest,
            hm', Function.update_self, hy, Int.natAbs_mul, Int.natAbs_mul]
          ring
        have pos : 0 < ∏ i, (m' i).natAbs :=
          Finset.prod_pos fun i _ => Int.natAbs_pos.2 (hm'0 i)
        calc ∏ i, (m' i).natAbs = (∏ i, (m' i).natAbs) * 1 := (mul_one _).symm
          _ < (∏ i, (m' i).natAbs) * (x.natAbs * x.natAbs) :=
              Nat.mul_lt_mul_of_pos_left (by nlinarith) pos
          _ = N := e
  set m : Fin n → ℤ := fun i => (a i).num * (a i).den with hm
  have hmq : ∀ i, (m i : ℚ) = a i * ((a i).den : ℚ) ^ 2 := fun i => by
    simp only [hm]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  have hm0 : ∀ i, m i ≠ 0 := fun i =>
    mul_ne_zero (Rat.num_ne_zero.2 (ha i)) (Int.natCast_ne_zero.2 (a i).den_nz)
  obtain ⟨b, c, s, h1, h2, h3, h4, h5⟩ := int _ m hm0 rfl
  refine ⟨b, c, fun i => s i * (a i).den, h1, h2, h3,
    fun i => mul_ne_zero (h4 i) (Nat.cast_ne_zero.2 (a i).den_nz), fun i => ?_⟩
  rw [h5, hmq]
  ring

end Casts

def LocallyIsotropic {n : ℕ} (a : Fin n → ℚ) : Prop :=
  (∀ p : Nat.Primes, Isotropic fun i => (a i : ℚ_[p.1])) ∧ Isotropic fun i => (a i : ℝ)

theorem eq_zero_of_sq_add_sq {p : ℕ} [Fact p.Prime] {u v x y : ZMod p} (hv : v ≠ 0)
    (hns : ¬IsSquare (-(u * v))) (h : u * x ^ 2 + v * y ^ 2 = 0) : x = 0 ∧ y = 0 := by
  by_cases hx : x = 0
  · rw [hx, zero_pow two_ne_zero, mul_zero, zero_add] at h
    exact ⟨hx, pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h).resolve_left hv)⟩
  · refine absurd ⟨v * y / x, ?_⟩ hns
    field_simp
    linear_combination -h

theorem exists_sq_add_eq_zero {p : ℕ} [Fact p.Prime] {u v : ZMod p} (hu : u ≠ 0)
    (h : IsSquare (-(u * v))) : ∃ r : ZMod p, u * r ^ 2 + v = 0 := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t / u, ?_⟩
  field_simp
  linear_combination -ht

theorem int_dvd_iff_zmod {p : ℕ} (k : ℤ) : (p : ℤ) ∣ k ↔ (k : ZMod p) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd k p).symm

theorem exists_primitive_of_iso {p : ℕ} [Fact p.Prime] {n k : ℕ} {H : Matrix (Fin n) (Fin n) ℤ}
    (hoff : ∀ i j, i ≠ j → (p : ℤ) ^ k ∣ H i j) (h : Iso ℚ_[p] H) :
    ∃ x : Fin n → ℤ_[p], (∃ i, IsUnit (x i)) ∧
      (p : ℤ_[p]) ^ k ∣ ∑ i, (H i i : ℤ_[p]) * x i ^ 2 := by
  obtain ⟨x, hx0, hx⟩ := h
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx0
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun i => ‖x i‖) ⟨j, Finset.mem_univ j⟩
  have hm0 : x m ≠ 0 := by
    intro h0
    have := hm j (Finset.mem_univ j)
    rw [h0, norm_zero] at this
    exact hj (norm_le_zero_iff.1 this)
  have le : ∀ i, ‖x i / x m‖ ≤ 1 := fun i => by
    rw [norm_div]
    exact div_le_one_of_le₀ (hm i (Finset.mem_univ i)) (norm_nonneg _)
  obtain ⟨y, hy⟩ : ∃ y : Fin n → ℤ_[p], ∀ i, (y i : ℚ_[p]) = x i / x m :=
    ⟨fun i => ⟨x i / x m, le i⟩, fun _ => rfl⟩
  have zero : ∑ i, ∑ l, y i * (H i l : ℤ_[p]) * y l = 0 := by
    refine PadicInt.coe_eq_zero.1 ?_
    have e : ((∑ i, ∑ l, y i * (H i l : ℤ_[p]) * y l : ℤ_[p]) : ℚ_[p]) =
        (x ⬝ᵥ H.map (Int.castRingHom ℚ_[p]) *ᵥ x) / x m ^ 2 := by
      change PadicInt.Coe.ringHom (∑ i, ∑ l, y i * (H i l : ℤ_[p]) * y l) = _
      rw [map_sum, dotProduct, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, mulVec, dotProduct, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, map_mul, map_intCast]
      change (y i : ℚ_[p]) * (H i l : ℚ_[p]) * (y l : ℚ_[p]) =
        x i * ((H i l : ℚ_[p]) * x l) / x m ^ 2
      rw [hy, hy]
      field_simp
    rw [e, hx, zero_div]
  refine ⟨y, ⟨m, ?_⟩, ?_⟩
  · rw [PadicInt.isUnit_iff, PadicInt.norm_def, hy, div_self hm0, norm_one]
  have split : ∑ i, ∑ l, y i * (H i l : ℤ_[p]) * y l =
      ∑ i, (H i i : ℤ_[p]) * y i ^ 2 +
        ∑ i, ∑ l ∈ Finset.univ.erase i, y i * (H i l : ℤ_[p]) * y l := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    ring
  rw [split] at zero
  rw [eq_neg_of_add_eq_zero_left zero, dvd_neg]
  refine Finset.dvd_sum fun i _ => Finset.dvd_sum fun l hl => ?_
  refine Dvd.dvd.mul_right (Dvd.dvd.mul_left ?_ _) _
  have := map_dvd (Int.castRingHom ℤ_[p]) (hoff i l (Finset.mem_erase.1 hl).1.symm)
  simpa using this

theorem prime_sq_dvd_sq_mul {p : ℕ} [Fact p.Prime] {x y : ℤ_[p]} (hx : PadicInt.toZMod x = 0) :
    (p : ℤ_[p]) ^ 2 ∣ y * x ^ 2 :=
  Dvd.dvd.mul_left (pow_dvd_pow_of_dvd (dvd_of_toZMod_eq_zero hx) 2) _

theorem toZMod_int {p : ℕ} [Fact p.Prime] (k : ℤ) :
    PadicInt.toZMod (k : ℤ_[p]) = (k : ZMod p) := map_intCast _ _

theorem toZMod_eq_zero_of_dvd {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} (h : (p : ℤ_[p]) ∣ x) :
    PadicInt.toZMod x = 0 := by
  obtain ⟨y, rfl⟩ := h
  rw [map_mul, toZMod_prime, zero_mul]

theorem det_eq_prod_of_diagonal_mod {n m : ℕ} {H : Matrix (Fin n) (Fin n) ℤ}
    (h : ∀ i j, i ≠ j → (m : ℤ) ∣ H i j) : (m : ℤ) ∣ H.det - ∏ i, H i i := by
  rw [int_dvd_iff_zmod, Int.cast_sub, sub_eq_zero]
  have e : H.map (Int.castRingHom (ZMod m)) = diagonal fun i => (H i i : ZMod m) := by
    refine Matrix.ext fun i j => ?_
    rw [map_apply, diagonal_apply]
    split_ifs with hij
    · rw [hij]
      rfl
    · exact (int_dvd_iff_zmod _).1 (h i j hij)
  have d := RingHom.map_det (Int.castRingHom (ZMod m)) H
  rw [RingHom.mapMatrix_apply, e, det_diagonal] at d
  rw [Int.cast_prod]
  exact d

theorem unimodular_transform {n : ℕ} {G U : Matrix (Fin n) (Fin n) ℤ} (hG : G.IsSymm)
    (hU : IsUnit U.det) :
    (U * G * Uᵀ).IsSymm ∧ (U * G * Uᵀ).det = G.det ∧ Sim G (U * G * Uᵀ) := by
  have hd : U.det * U.det = 1 := Int.isUnit_mul_self hU
  refine ⟨isSymm_conj U hG, ?_, toQ U, 1, ?_, one_ne_zero, ?_⟩
  · rw [det_mul, det_mul, det_transpose, mul_right_comm, hd, one_mul]
  · rw [det_toQ]
    exact Int.cast_ne_zero.2 hU.ne_zero
  · rw [one_smul]
    change (U * G * Uᵀ).map (Int.castRingHom ℚ) = _
    rw [Matrix.map_mul, Matrix.map_mul, transpose_map]
    rfl

theorem prime_dvd_prod_of_det {p k : ℕ} {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ}
    (hoff : ∀ i j, i ≠ j → (p : ℤ) ^ k ∣ H i j) (j : ℕ) (hj : j ≤ k) :
    (p : ℤ) ^ j ∣ H.det ↔ (p : ℤ) ^ j ∣ ∏ i, H i i := by
  have h := det_eq_prod_of_diagonal_mod (m := p ^ k) (H := H) (by exact_mod_cast hoff)
  push_cast at h
  have h' := (pow_dvd_pow (p : ℤ) hj).trans h
  exact ⟨fun d => by simpa using dvd_sub d h', fun d => by simpa using dvd_add h' d⟩

theorem iso_rat_three {G : Matrix (Fin 3) (Fin 3) ℤ} (hG : G.IsSymm) (hsq : Squarefree G.det)
    (hp : ∀ p : Nat.Primes, Iso ℚ_[p.1] G) (hR : Iso ℝ G) : Iso ℚ G := by
  induction hN : G.det.natAbs using Nat.strong_induction_on generalizing G with
  | _ N ih =>
    have hd0 : G.det ≠ 0 := hsq.ne_zero
    by_cases hodd : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ (p : ℤ) ∣ G.det
    · obtain ⟨p, pp, p2, hpd⟩ := hodd
      have : Fact p.Prime := ⟨pp⟩
      have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 pp
      have hp0 : (p : ℤ) ≠ 0 := hpz.ne_zero
      obtain ⟨U, hU, hoff⟩ := exists_diagonal_mod p p2 2 hG
      obtain ⟨hHs, hHd, hHsim⟩ := unimodular_transform hG hU
      set H := U * G * Uᵀ with hH
      have dvd_iff := prime_dvd_prod_of_det (p := p) hoff
      have sqf : ¬(p : ℤ) ^ 2 ∣ H.det := by
        rw [hHd, sq]
        exact fun h => hpz.not_isUnit (hsq _ h)
      obtain ⟨j, hj⟩ : ∃ j, (p : ℤ) ∣ H j j := by
        have := (dvd_iff 1 one_le_two).1 (by rw [pow_one, hHd]; exact hpd)
        rw [pow_one] at this
        obtain ⟨j, -, hj⟩ := hpz.exists_mem_finset_dvd this
        exact ⟨j, hj⟩
      have others : ∀ i, i ≠ j → ¬(p : ℤ) ∣ H i i := by
        intro i hij hi
        refine sqf ((dvd_iff 2 le_rfl).2 ?_)
        rw [sq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        exact mul_dvd_mul hj (hi.trans
          (Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩)))
      obtain ⟨l, m, hlm, hlj, hmj, huniv⟩ : ∃ l m : Fin 3, l ≠ m ∧ l ≠ j ∧ m ≠ j ∧
          (Finset.univ : Finset (Fin 3)) = {j, l, m} := by
        revert j
        intro j _ _
        fin_cases j
        exacts [⟨1, 2, by decide⟩, ⟨0, 2, by decide⟩, ⟨0, 1, by decide⟩]
      have nl : (H l l : ZMod p) ≠ 0 := fun h => others l hlj ((int_dvd_iff_zmod _).2 h)
      have nm : (H m m : ZMod p) ≠ 0 := fun h => others m hmj ((int_dvd_iff_zmod _).2 h)
      have hHp : Iso ℚ_[p] H := (hHsim.iso_iff _).2 (hp ⟨p, pp⟩)
      have square : IsSquare (-((H l l : ZMod p) * (H m m : ZMod p))) := by
        by_contra hns
        obtain ⟨x, ⟨i, hi⟩, hsum⟩ := exists_primitive_of_iso hoff hHp
        rw [huniv, Finset.sum_insert (by simp [Ne.symm hlj, Ne.symm hmj]),
          Finset.sum_pair hlm] at hsum
        have h1 := toZMod_eq_zero_of_dvd ((dvd_pow_self (p : ℤ_[p]) two_ne_zero).trans hsum)
        rw [map_add, map_add, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, toZMod_int,
          toZMod_int, toZMod_int, (int_dvd_iff_zmod _).1 hj, zero_mul, zero_add] at h1
        obtain ⟨xl, xm⟩ := eq_zero_of_sq_add_sq nm hns h1
        have rest : (p : ℤ_[p]) ^ 2 ∣ (H j j : ℤ_[p]) * x j ^ 2 := by
          have h2 := dvd_sub hsum (dvd_add (prime_sq_dvd_sq_mul (y := (H l l : ℤ_[p])) xl)
            (prime_sq_dvd_sq_mul (y := (H m m : ℤ_[p])) xm))
          rwa [add_sub_cancel_right] at h2
        obtain ⟨c, hc⟩ := hj
        have hcp : (c : ZMod p) ≠ 0 := by
          intro h
          obtain ⟨d, hd⟩ := (int_dvd_iff_zmod _).2 h
          refine sqf ((dvd_iff 2 le_rfl).2 ?_)
          refine Dvd.dvd.trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
          exact ⟨d, by rw [hc, hd]; ring⟩
        have xj : PadicInt.toZMod (x j) = 0 := by
          rw [hc, Int.cast_mul, Int.cast_natCast, sq (p : ℤ_[p]), mul_assoc,
            mul_dvd_mul_iff_left prime_cast_ne_zero'] at rest
          have h3 := toZMod_eq_zero_of_dvd rest
          rw [map_mul, map_pow, toZMod_int] at h3
          exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h3).resolve_left hcp)
        have hi' : i ∈ ({j, l, m} : Finset (Fin 3)) := huniv ▸ Finset.mem_univ i
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hi'
        refine (isUnit_iff_toZMod_ne_zero _).1 hi ?_
        rcases hi' with rfl | rfl | rfl
        exacts [xj, xl, xm]
      obtain ⟨r, hr⟩ := exists_sq_add_eq_zero nl square
      set w : Fin 3 → ℤ := fun i => if i = l then (r.val : ℤ) else if i = m then 1 else 0 with hw
      have wl : w l = r.val := ite_eq_left rfl
      have wm : w m = 1 := by rw [hw]; exact (ite_eq_right hlm.symm).trans (ite_eq_left rfl)
      have wj : w j = 0 := by
        rw [hw]
        exact (ite_eq_right hlj.symm).trans (ite_eq_right hmj.symm)
      have hsum : (p : ℤ) ∣ ∑ i, H i i * w i ^ 2 := by
        rw [huniv, Finset.sum_insert (by simp [Ne.symm hlj, Ne.symm hmj]), Finset.sum_pair hlm,
          wj, wl, wm, int_dvd_iff_zmod]
        push_cast
        rw [ZMod.natCast_zmod_val]
        linear_combination hr
      have mem : ∀ i, i ∉ ({l, m} : Finset (Fin 3)) → i = j := fun i hi => by
        have hi' : i ∈ ({j, l, m} : Finset (Fin 3)) := huniv ▸ Finset.mem_univ i
        rw [Finset.mem_insert] at hi'
        exact hi'.resolve_right hi
      obtain ⟨B, hBs, hBsim, hBd⟩ := exists_scaled_unit_block hHs hp0
        (fun i k h => (dvd_pow_self (p : ℤ) two_ne_zero).trans (hoff i k h)) {l, m} w
        (m := m) (by simp) wm (fun i hi => by rw [mem i hi, wj]) hsum
        (fun i hi => by rw [mem i hi]; exact hj)
      rw [Finset.card_pair hlm] at hBd
      have hBH : B.det * p = G.det := by
        refine mul_right_cancel₀ (pow_ne_zero 2 hp0) ?_
        rw [← hHd]
        linear_combination hBd
      have hBsq : Squarefree B.det := hsq.squarefree_of_dvd ⟨p, hBH.symm⟩
      have lt : B.det.natAbs < N := by
        rw [← hN, ← hBH, Int.natAbs_mul, Int.natAbs_natCast]
        exact lt_mul_of_one_lt_right (Int.natAbs_pos.2 hBsq.ne_zero) pp.one_lt
      have hBG : ∀ (K : Type) [Field K] [CharZero K], Iso K B ↔ Iso K G := fun K _ _ =>
        (hBsim.iso_iff K).trans (hHsim.iso_iff K)
      exact (hBG ℚ).1 (ih _ lt hBs hBsq (fun q => (hBG _).2 (hp q)) ((hBG _).2 hR) rfl)
    · refine iso_rat_of_small_det hG (by norm_num) ?_ hR
      have h2 : ∀ q : ℕ, q.Prime → q ∣ G.det.natAbs → q = 2 := by
        intro q hq hd
        by_contra h
        exact hodd ⟨q, hq, h, Int.natCast_dvd.2 hd⟩
      have hsqn : Squarefree G.det.natAbs := Int.squarefree_natAbs.2 hsq
      have hdiv : G.det.natAbs ∣ 2 := by
        rw [← Nat.prod_primeFactors_of_squarefree hsqn]
        have sub : G.det.natAbs.primeFactors ⊆ {2} := fun q hq => by
          rw [Nat.mem_primeFactors] at hq
          exact Finset.mem_singleton.2 (h2 q hq.1 hq.2.1)
        exact (Finset.prod_dvd_prod_of_subset _ _ _ sub).trans (by simp)
      rcases (Nat.dvd_prime Nat.prime_two).1 hdiv with h | h
      exacts [Or.inl h, Or.inr ⟨rfl, h⟩]

theorem hasse_minkowski_three {a : Fin 3 → ℚ} (ha : ∀ i, a i ≠ 0) (h : LocallyIsotropic a) :
    Isotropic a := by
  obtain ⟨b, c, s, hsf, hsh, hc, hs, he⟩ := exists_normalized a ha
  have trans : ∀ (K : Type) [Field K] [CharZero K],
      Iso K (diagonal b) ↔ Isotropic fun i => (a i : K) := fun K _ _ =>
    (iso_diagonal K b).trans (isotropic_cast_of_eq K hc hs he)
  have hdsq : Squarefree (diagonal b).det := by
    rw [det_diagonal]
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun i _ j _ hij => ?_) fun i _ => hsf i
    change IsRelPrime (b i) (b j)
    rw [isRelPrime_iff_isCoprime, Int.isCoprime_iff_nat_coprime]
    refine Nat.coprime_of_dvd fun p pp hi hj => ?_
    have two : ({i, j} : Finset (Fin 3)) ⊆
        Finset.univ.filter fun k => (p : ℤ) ∣ b k := by
      intro k hk
      rw [Finset.mem_insert, Finset.mem_singleton] at hk
      rw [Finset.mem_filter]
      rcases hk with rfl | rfl
      exacts [⟨Finset.mem_univ _, Int.natCast_dvd.2 hi⟩,
        ⟨Finset.mem_univ _, Int.natCast_dvd.2 hj⟩]
    have := Finset.card_le_card two
    rw [Finset.card_pair hij] at this
    have := hsh p pp
    omega
  have := iso_rat_three (isSymm_diagonal b) hdsq (fun p => (trans _).2 (h.1 p)) ((trans _).2 h.2)
  exact (trans ℚ).1 this

noncomputable def kInv {K : Type*} [Field K] (a : Fin 5 → K) : ℤˣ :=
  hasse a * hilbert (∏ i, a i) (-1)

theorem kInv_smul {K : Type*} [Field K] [BilinearHilbert K] {ω : K} (hω : ω ≠ 0) {a : Fin 5 → K}
    (ha : ∀ i, a i ≠ 0) : kInv (fun i => ω * a i) = kInv a := by
  have m1 : (-1 : K) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hP : ∏ i, a i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => ha i
  have e1 : (-1 : K) ^ ((5 + 1) / 2) = -1 := by norm_num
  have prod : ∏ i, ω * a i = ω * (∏ i, a i) * (ω ^ 2) ^ 2 := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  have sq := hilbert_mul_sq (ω * ∏ i, a i) (-1 : K) (pow_ne_zero 2 hω) one_ne_zero
  rw [one_pow, mul_one] at sq
  unfold kInv
  rw [hasse_smul hω ha, ite_eq_right (by decide : ¬Even 5), mul_one, e1, prod, sq,
    hilbert_mul_left hω hP m1]
  generalize hasse a = A
  generalize hilbert ω (-1) = B
  generalize hilbert (∏ i, a i) (-1) = C
  revert A B C
  decide

theorem kInv_congr {K : Type*} [Field K] [BilinearHilbert K] [CharZero K] {a b : Fin 5 → K}
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0) (h : Congr a b) : kInv a = kInv b := by
  have s := h.same (fun k hk => Nat.cast_ne_zero.2 hk) ha hb
  obtain ⟨t, ht, e⟩ := s.det
  unfold kInv
  have sq := hilbert_mul_sq (∏ i, a i) (-1 : K) ht one_ne_zero
  rw [one_pow, mul_one, mul_comm] at sq
  rw [s.hasse_eq, e, sq]

def KOne (G : Matrix (Fin 5) (Fin 5) ℤ) : Prop :=
  ∀ (p : Nat.Primes) (a : Fin 5 → ℚ_[p.1]), (∀ i, a i ≠ 0) →
    MCongr a (G.map (Int.castRingHom ℚ_[p.1])) → kInv a = 1

theorem KOne.sim {G B : Matrix (Fin 5) (Fin 5) ℤ} (h : KOne G) (s : Sim G B) : KOne B := by
  intro p a ha hm
  obtain ⟨T, c, hT, hc, e⟩ := s
  set f := Rat.castHom ℚ_[p.1] with hf
  have hT' : (T.map f).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero _).2 hT
  have hc' : (c : ℚ_[p.1]) ≠ 0 := Rat.cast_ne_zero.2 hc
  have e' : B.map (Int.castRingHom ℚ_[p.1]) =
      (c : ℚ_[p.1]) • (T.map f * G.map (Int.castRingHom ℚ_[p.1]) * (T.map f)ᵀ) := by
    rw [← map_toQ ℚ_[p.1] B, ← map_toQ ℚ_[p.1] G, e]
    refine Matrix.ext fun i j => ?_
    simp only [map_apply, Matrix.smul_apply, mul_apply, transpose_apply, smul_eq_mul, hf,
      Rat.coe_castHom, Rat.cast_mul, Rat.cast_sum]
  rw [e'] at hm
  have hu : IsUnit (T.map f).det := isUnit_iff_ne_zero.2 hT'
  have inv : ((T.map f)⁻¹).det ≠ 0 := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hT'
  have h1 := (hm.smul (c : ℚ_[p.1])⁻¹).conj inv
  have h2 : (T.map f)⁻¹ * ((c : ℚ_[p.1])⁻¹ • (c : ℚ_[p.1]) •
      (T.map f * G.map (Int.castRingHom ℚ_[p.1]) * (T.map f)ᵀ)) * ((T.map f)⁻¹)ᵀ =
      G.map (Int.castRingHom ℚ_[p.1]) := by
    have hT2 : IsUnit (T.map f)ᵀ.det := by rwa [det_transpose]
    have assoc : (T.map f)⁻¹ * (T.map f * G.map (Int.castRingHom ℚ_[p.1]) * (T.map f)ᵀ) *
        ((T.map f)ᵀ)⁻¹ = ((T.map f)⁻¹ * T.map f) * G.map (Int.castRingHom ℚ_[p.1]) *
          ((T.map f)ᵀ * ((T.map f)ᵀ)⁻¹) := by
      simp only [Matrix.mul_assoc]
    rw [smul_smul, inv_mul_cancel₀ hc', one_smul, transpose_nonsing_inv, assoc,
      nonsing_inv_mul _ hu, mul_nonsing_inv _ hT2, Matrix.one_mul, Matrix.mul_one]
  rw [h2] at h1
  have := h p _ (fun i => mul_ne_zero (inv_ne_zero hc') (ha i)) h1
  rwa [kInv_smul (inv_ne_zero hc') ha] at this

theorem exists_mcongr_of_near_diagonal {p : ℕ} [Fact p.Prime] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℚ_[p]} (hA : A.IsSymm)
    (hd : ∀ i, (p : ℝ) ^ (-1 : ℤ) ≤ ‖A i i‖) (ho : ∀ i j, i ≠ j → ‖A i j‖ ≤ (p : ℝ) ^ (-3 : ℤ)) :
    ∃ c : Fin n → ℚ_[p], (∀ i, c i ≠ 0) ∧ MCongr c A ∧ ∀ i, IsSquare (c i / A i i) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (p : ℝ) ≠ 0 := (zero_lt_one.trans hp1).ne'
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, ⟨1, by simp, Matrix.ext fun i => i.elim0⟩,
      fun i => i.elim0⟩
  | succ n ih =>
    have nz : ∀ i, A i i ≠ 0 := fun i h => by
      have := hd i
      rw [h, norm_zero] at this
      exact not_lt.2 this (zpow_pos (zero_lt_one.trans hp1) _)
    set t : Fin n → Fin n → ℚ_[p] := fun i j => A i.succ 0 * A 0 j.succ / A 0 0 with ht
    have small : ∀ i j, ‖t i j‖ ≤ (p : ℝ) ^ (-5 : ℤ) := by
      intro i j
      have h1 := ho i.succ 0 (Fin.succ_ne_zero i)
      have h2 := ho 0 j.succ (Fin.succ_ne_zero j).symm
      have h3 : ‖A 0 0‖⁻¹ ≤ (p : ℝ) ^ (1 : ℤ) := by
        have := inv_anti₀ (zpow_pos (zero_lt_one.trans hp1) _) (hd 0)
        rwa [← _root_.zpow_neg, neg_neg] at this
      simp only [ht]
      rw [norm_div, norm_mul, div_eq_mul_inv]
      calc ‖A i.succ 0‖ * ‖A 0 j.succ‖ * ‖A 0 0‖⁻¹
          ≤ (p : ℝ) ^ (-3 : ℤ) * (p : ℝ) ^ (-3 : ℤ) * (p : ℝ) ^ (1 : ℤ) := by
            gcongr
        _ = (p : ℝ) ^ (-5 : ℤ) := by
            rw [← zpow_add₀ hp0, ← zpow_add₀ hp0]
            rfl
    set A' : Matrix (Fin n) (Fin n) ℚ_[p] := Matrix.of fun i j => A i.succ j.succ - t i j with hA'
    have sym : ∀ i j, A j i = A i j := fun i j => by
      have := congrFun (congrFun hA.eq i) j
      rwa [transpose_apply] at this
    have hA's : A'.IsSymm := Matrix.IsSymm.ext fun i j => by
      simp only [hA', of_apply, ht]
      rw [sym i.succ j.succ, sym 0 i.succ, sym 0 j.succ, mul_comm]
    have lt5 : ∀ i : Fin n, (p : ℝ) ^ (-5 : ℤ) < ‖A i.succ i.succ‖ := fun i =>
      lt_of_lt_of_le (zpow_lt_zpow_right₀ hp1 (by norm_num)) (hd i.succ)
    have diagn : ∀ i, ‖A' i i‖ = ‖A i.succ i.succ‖ := by
      intro i
      have h := (small i i).trans_lt (lt5 i)
      have e : A' i i = A i.succ i.succ + -t i i := by rw [hA', of_apply, sub_eq_add_neg]
      rw [e, Padic.add_eq_max_of_ne (by rw [norm_neg]; exact h.ne'), norm_neg, max_eq_left h.le]
    obtain ⟨c, hc0, hc, hsq⟩ := ih (A := A') hA's (fun i => (diagn i).symm ▸ hd i.succ)
      (fun i j hij => by
        have e : A' i j = A i.succ j.succ + -t i j := by rw [hA', of_apply, sub_eq_add_neg]
        rw [e]
        refine (Padic.nonarchimedean _ _).trans (max_le
          (ho _ _ fun h => hij (Fin.succ_injective _ h)) ?_)
        rw [norm_neg]
        exact (small i j).trans (zpow_le_zpow_right₀ hp1.le (by norm_num)))
    have ratio : ∀ i, IsSquare (A' i i / A i.succ i.succ) := by
      intro i
      refine isSquare_of_norm_sub_one ?_
      have e : A' i i / A i.succ i.succ - 1 = -(t i i / A i.succ i.succ) := by
        rw [hA', of_apply]
        have := nz i.succ
        field_simp
        ring
      rw [e, norm_neg, norm_div, div_le_iff₀ (norm_pos_iff.2 (nz i.succ))]
      refine (small i i).trans (le_trans ?_
        (mul_le_mul_of_nonneg_left (hd i.succ) (zpow_nonneg (Nat.cast_nonneg p) _)))
      rw [← zpow_add₀ hp0]
      exact zpow_le_zpow_right₀ hp1.le (by norm_num)
    have A'nz : ∀ i, A' i i ≠ 0 := fun i h => by
      have := diagn i
      rw [h, norm_zero] at this
      exact nz i.succ (norm_eq_zero.1 this.symm)
    obtain ⟨P, hP, hPA⟩ := hc
    set L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p] := Matrix.of (Fin.cons (Fin.cons 1 0)
      fun i => Fin.cons (A i.succ 0 / A 0 0) (Pi.single i 1)) with hL
    set D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p] := Matrix.of (Fin.cons (Fin.cons 1 0)
      fun i => Fin.cons 0 (P i)) with hD
    have L00 : L 0 0 = 1 := rfl
    have L0s : ∀ j : Fin n, L 0 j.succ = 0 := fun _ => rfl
    have Ls0 : ∀ i : Fin n, L i.succ 0 = A i.succ 0 / A 0 0 := fun _ => rfl
    have Lss : ∀ i j : Fin n, L i.succ j.succ = if i = j then 1 else 0 := fun i j => by
      change (Pi.single i 1 : Fin n → ℚ_[p]) j = _
      rw [Pi.single_apply]
      simp only [eq_comm]
    have D00 : D 0 0 = 1 := rfl
    have D0s : ∀ j : Fin n, D 0 j.succ = 0 := fun _ => rfl
    have Ds0 : ∀ i : Fin n, D i.succ 0 = 0 := fun _ => rfl
    have Dss : ∀ i j : Fin n, D i.succ j.succ = P i j := fun _ _ => rfl
    have hDdet : D.det = P.det := by
      rw [det_succ_row_zero, Fin.sum_univ_succ]
      have e : D.submatrix Fin.succ Fin.succ = P := Matrix.ext fun i j => Dss i j
      simp [D00, D0s, e]
    have hLdet : L.det = 1 := by
      rw [det_succ_row_zero, Fin.sum_univ_succ]
      have e : L.submatrix Fin.succ Fin.succ = 1 := Matrix.ext fun i j => by
        rw [submatrix_apply, Lss, one_apply]
      simp [L00, L0s, e]
    set c' : Fin (n + 1) → ℚ_[p] := Fin.cons (A 0 0) c with hc'
    set E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p] := Matrix.of (Fin.cons (Fin.cons (A 0 0) 0)
      fun i => Fin.cons 0 (A' i)) with hE
    have block : D * diagonal c' * Dᵀ = E := by
      have entry : ∀ i j, (D * diagonal c' * Dᵀ) i j = ∑ k, D i k * c' k * D j k := by
        intro i j
        rw [mul_apply]
        exact Finset.sum_congr rfl fun k _ => by rw [mul_diagonal, transpose_apply]
      refine Matrix.ext fun i j => ?_
      rw [entry, Fin.sum_univ_succ]
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => simp [D00, D0s, hc', hE]
        | succ j => simp [D0s, Ds0, hc', hE]
      | succ i =>
        induction j using Fin.cases with
        | zero => simp [D0s, Ds0, hc', hE]
        | succ j =>
          have e : ∑ k, P i k * c k * P j k = A' i j := by
            rw [← hPA, mul_apply]
            exact Finset.sum_congr rfl fun k _ => by rw [mul_diagonal, transpose_apply]
          simp only [Ds0, zero_mul, zero_add, Dss, hc', Fin.cons_succ, e]
          rfl
    have shear : L * E * Lᵀ = A := by
      have left : ∀ (i : Fin n) l, (L * E) i.succ l =
          A i.succ 0 / A 0 0 * E 0 l + E i.succ l := by
        intro i l
        rw [mul_apply, Fin.sum_univ_succ]
        simp [Ls0, Lss]
      have left0 : ∀ l, (L * E) 0 l = E 0 l := by
        intro l
        rw [mul_apply, Fin.sum_univ_succ]
        simp [L00, L0s]
      have E00 : E 0 0 = A 0 0 := rfl
      have E0s : ∀ j : Fin n, E 0 j.succ = 0 := fun _ => rfl
      have Es0 : ∀ i : Fin n, E i.succ 0 = 0 := fun _ => rfl
      have Ess : ∀ i j : Fin n, E i.succ j.succ = A' i j := fun _ _ => rfl
      have a0 := nz 0
      refine Matrix.ext fun i j => ?_
      rw [mul_apply, Fin.sum_univ_succ]
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => simp [left0, E00, E0s, L00, L0s]
        | succ j =>
          simp only [left0, transpose_apply, Ls0, E00, E0s, zero_mul, Finset.sum_const_zero,
            add_zero]
          rw [← sym 0 j.succ]
          field_simp
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          simp only [left, transpose_apply, L00, L0s, mul_one, mul_zero, Finset.sum_const_zero,
            add_zero, E00, Es0]
          field_simp
        | succ j =>
          simp only [left, transpose_apply, Ls0, Lss, E00, E0s, Es0, Ess, mul_zero, zero_add,
            add_zero, mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          simp only [hA', of_apply, ht]
          rw [← sym 0 j.succ]
          field_simp
          ring
    refine ⟨c', fun i => ?_, ⟨L * D, ?_, ?_⟩, fun i => ?_⟩
    · induction i using Fin.cases with
      | zero => exact nz 0
      | succ i => exact hc0 i
    · rw [det_mul, hLdet, one_mul, hDdet]
      exact hP
    · have : L * D * diagonal c' * (L * D)ᵀ = L * (D * diagonal c' * Dᵀ) * Lᵀ := by
        rw [transpose_mul]
        simp only [Matrix.mul_assoc]
      rw [this, block, shear]
    · induction i using Fin.cases with
      | zero =>
        rw [hc', Fin.cons_zero, div_self (nz 0)]
        exact IsSquare.one
      | succ i =>
        have e : c' i.succ / A i.succ i.succ = c i / A' i i * (A' i i / A i.succ i.succ) := by
          rw [hc', Fin.cons_succ, div_mul_div_cancel₀ (A'nz i)]
        rw [e]
        exact (hsq i).mul (ratio i)

theorem kInv_two_primes {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (v w : ℤ_[p]ˣ) (u : Fin 3 → ℤ_[p]ˣ) :
    kInv (Fin.cons ((p : ℚ_[p]) * ((v : ℤ_[p]) : ℚ_[p])) (Fin.cons
      ((p : ℚ_[p]) * ((w : ℤ_[p]) : ℚ_[p])) fun i => ((u i : ℤ_[p]) : ℚ_[p]))) =
      hilbert (p : ℚ_[p]) (-(((v : ℤ_[p]) : ℚ_[p]) * ((w : ℤ_[p]) : ℚ_[p]))) := by
  have hpp : (p : ℚ_[p]) ≠ 0 := natCast_prime_ne_zero
  have units : ∀ x y : ℤ_[p]ˣ, hilbert ((x : ℤ_[p]) : ℚ_[p]) ((y : ℤ_[p]) : ℚ_[p]) = 1 :=
    fun x y => hilbert_eq_one_of_valuation hp (coe_unit_ne_zero _) (coe_unit_ne_zero _)
      (valuation_coe_unit _) (valuation_coe_unit _)
  have m1 : (-1 : ℚ_[p]) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have neg1 : (-1 : ℚ_[p]) = (((-1 : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) := by simp
  set B : ℤ_[p]ˣ := u 0 * u 1 * u 2 with hB
  have prod : ∏ i, ((u i : ℤ_[p]) : ℚ_[p]) = ((B : ℤ_[p]) : ℚ_[p]) := by
    rw [Fin.prod_univ_three, hB, Units.val_mul, Units.val_mul, PadicInt.coe_mul,
      PadicInt.coe_mul]
  have base : hasse (fun i => ((u i : ℤ_[p]) : ℚ_[p])) = 1 := by
    have hu : ∀ i, ((u i : ℤ_[p]) : ℚ_[p]) ≠ 0 := fun i => coe_unit_ne_zero _
    have e : (fun i => ((u i : ℤ_[p]) : ℚ_[p])) = ![((u 0 : ℤ_[p]) : ℚ_[p]),
        ((u 1 : ℤ_[p]) : ℚ_[p]), ((u 2 : ℤ_[p]) : ℚ_[p])] := by
      funext i
      fin_cases i <;> rfl
    have negmul : ∀ x y : ℤ_[p]ˣ, -(((x : ℤ_[p]) : ℚ_[p]) * ((y : ℤ_[p]) : ℚ_[p])) =
        (((-(x * y) : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) := fun x y => by simp
    rw [e, hasse_three (hu 0) (hu 1) (hu 2), negmul, negmul, units]
  have hbB : ((B : ℤ_[p]) : ℚ_[p]) ≠ 0 := coe_unit_ne_zero _
  have hv : ((v : ℤ_[p]) : ℚ_[p]) ≠ 0 := coe_unit_ne_zero _
  have hw : ((w : ℤ_[p]) : ℚ_[p]) ≠ 0 := coe_unit_ne_zero _
  set P : ℚ_[p] := (p : ℚ_[p]) with hP
  set V : ℚ_[p] := ((v : ℤ_[p]) : ℚ_[p]) with hV
  set W : ℚ_[p] := ((w : ℤ_[p]) : ℚ_[p]) with hW
  set U : ℚ_[p] := ((B : ℤ_[p]) : ℚ_[p]) with hU
  have neg : ∀ x : ℤ_[p]ˣ, (-((x : ℤ_[p]) : ℚ_[p])) = (((-x : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) :=
    fun x => by simp
  have um : ∀ x : ℤ_[p]ˣ, hilbert (-1) ((x : ℤ_[p]) : ℚ_[p]) = 1 := fun x => by
    rw [neg1]
    exact units _ _
  have mm : hilbert (-1 : ℚ_[p]) (-1) = 1 := by
    conv_lhs => arg 2; rw [neg1]
    exact um _
  have uu : hilbert U (-1) = 1 := by
    rw [hilbert_comm]
    exact um B
  have UW : hilbert U W = 1 := units B w
  have UV : hilbert U V = 1 := units B v
  have WV : hilbert W V = 1 := units w v
  have mV : hilbert (-1) V = 1 := um v
  have mW : hilbert (-1) W = 1 := um w
  have PP : hilbert P P = hilbert P (-1) := hilbert_self hpp
  have hPU : ∀ x : ℚ_[p], x ≠ 0 → hilbert (-x) P = hilbert P (-1) * hilbert P x := by
    intro x hx
    rw [hilbert_comm, ← neg_one_mul, hilbert_mul_right hpp m1 hx]
  unfold kInv
  rw [hasse_cons, hasse_cons, base]
  simp only [Fin.prod_cons, prod, one_mul]
  have e1 : (-U : ℚ_[p]) = -1 * U := by ring
  have e2 : -(P * W * U) = -1 * P * W * U := by ring
  have e3 : P * V * (P * W * U) = V * W * U * P ^ 2 := by ring
  have sq := hilbert_mul_sq (V * W * U) (-1 : ℚ_[p]) hpp one_ne_zero
  rw [one_pow, mul_one] at sq
  have rhs : -(V * W) = -1 * V * W := by ring
  have product : ∏ i : Fin 3, ((u i : ℤ_[p]) : ℚ_[p]) = U := prod
  rw [e3, sq, e1, e2, rhs]
  simp only [hilbert_mul_left, hilbert_mul_right, ne_eq, mul_eq_zero, not_or, not_false_eq_true,
    and_self, m1, hpp, hbB, hv, hw]
  rw [hilbert_comm (-1) P, hilbert_comm W P, hilbert_comm U P, hilbert_comm V (-1),
    hilbert_comm W (-1), hilbert_comm U (-1), PP]
  have mU : hilbert (-1) U = 1 := um B
  have Vm : hilbert V (-1) = 1 := by rw [hilbert_comm]; exact mV
  have Wm : hilbert W (-1) = 1 := by rw [hilbert_comm]; exact mW
  simp only [mU, mV, mW, UW, UV, WV, mul_one, one_mul]
  generalize hilbert P (-1) = x
  generalize hilbert P U = y
  generalize hilbert P W = z
  generalize hilbert P V = t
  revert x y z t
  decide

theorem exists_lower_pair {p : ℕ} [Fact p.Prime] {H : Matrix (Fin 5) (Fin 5) ℤ} (hH : H.IsSymm)
    (hoff : ∀ i j, i ≠ j → (p : ℤ) ^ 2 ∣ H i j) {i j : Fin 5} (hij : i ≠ j) {bi bj : ℤ}
    (hi : H i i = p * bi) (hj : H j j = p * bj) (hbi : (bi : ZMod p) ≠ 0)
    (hsq : IsSquare (-((bi : ZMod p) * (bj : ZMod p)))) :
    ∃ B : Matrix (Fin 5) (Fin 5) ℤ, B.IsSymm ∧ Sim H B ∧ B.det * (p : ℤ) ^ 2 = H.det := by
  have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨r, hr⟩ := exists_sq_add_eq_zero hbi hsq
  set w : Fin 5 → ℤ := fun k => if k = i then (r.val : ℤ) else if k = j then 1 else 0 with hw
  have wi : w i = r.val := ite_eq_left rfl
  have wj : w j = 1 := by rw [hw]; exact (ite_eq_right hij.symm).trans (ite_eq_left rfl)
  have wo : ∀ k, k ≠ i → k ≠ j → w k = 0 := fun k h1 h2 => by
    rw [hw]
    exact (ite_eq_right h1).trans (ite_eq_right h2)
  refine exists_lowered hH hp0 hoff w (m := j) wj (fun k hk => ?_) ?_
  · by_cases h1 : k = i
    · rw [h1, hi]
      exact dvd_mul_right _ _
    by_cases h2 : k = j
    · rw [h2, hj]
      exact dvd_mul_right _ _
    exact (hk (wo k h1 h2)).elim
  have sum : ∑ k, H k k * w k ^ 2 = H i i * w i ^ 2 + H j j * w j ^ 2 := by
    rw [← Finset.sum_pair (f := fun k => H k k * w k ^ 2) hij]
    refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [wo k hk.1 hk.2, zero_pow two_ne_zero, mul_zero]
  rw [sum, wi, wj, hi, hj, sq (p : ℤ), one_pow, mul_one, mul_assoc, ← mul_add]
  refine mul_dvd_mul_left _ ((int_dvd_iff_zmod _).2 ?_)
  push_cast
  rw [ZMod.natCast_zmod_val]
  exact hr

theorem exists_descent_two {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {G : Matrix (Fin 5) (Fin 5) ℤ}
    (hG : G.IsSymm) (hk : KOne G) (h2 : (p : ℤ) ^ 2 ∣ G.det) (h3 : ¬(p : ℤ) ^ 3 ∣ G.det) :
    ∃ B : Matrix (Fin 5) (Fin 5) ℤ, B.IsSymm ∧ Sim G B ∧ B.det * (p : ℤ) ^ 2 = G.det := by
  have pp : p.Prime := Fact.out
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 pp
  have hp0 : (p : ℤ) ≠ 0 := hpz.ne_zero
  obtain ⟨U, hU, hoff⟩ := exists_diagonal_mod p hp 3 hG
  obtain ⟨hHs, hHd, hHsim⟩ := unimodular_transform hG hU
  set H := U * G * Uᵀ with hH
  have dvd_iff := prime_dvd_prod_of_det (p := p) hoff
  have off2 : ∀ i j, i ≠ j → (p : ℤ) ^ 2 ∣ H i j := fun i j h =>
    (pow_dvd_pow (p : ℤ) (by norm_num : 2 ≤ 3)).trans (hoff i j h)
  suffices ∃ B : Matrix (Fin 5) (Fin 5) ℤ, B.IsSymm ∧ Sim H B ∧ B.det * (p : ℤ) ^ 2 = H.det by
    obtain ⟨B, hB, hs, hd⟩ := this
    refine ⟨B, hB, ?_, hd.trans hHd⟩
    obtain ⟨T, c, hT, hc, e⟩ := hHsim
    obtain ⟨T', c', hT', hc', e'⟩ := hs
    refine ⟨T' * T, c' * c, by rw [det_mul]; exact mul_ne_zero hT' hT, mul_ne_zero hc' hc, ?_⟩
    rw [e', e, transpose_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    simp only [Matrix.mul_assoc]
  have p3 : ¬(p : ℤ) ^ 3 ∣ ∏ i, H i i := fun h => h3 (hHd ▸ (dvd_iff 3 le_rfl).2 h)
  have p2 : (p : ℤ) ^ 2 ∣ ∏ i, H i i := (dvd_iff 2 (by norm_num)).1 (hHd ▸ h2)
  by_cases hbig : ∃ j, (p : ℤ) ^ 2 ∣ H j j
  · obtain ⟨j, hj⟩ := hbig
    refine exists_lowered hHs hp0 off2 (Pi.single j 1) (m := j) (Pi.single_eq_same j 1)
      (fun i hi => ?_) ?_
    · have : i = j := by
        by_contra h
        exact hi (Pi.single_eq_of_ne h 1)
      rw [this]
      exact (dvd_pow_self _ two_ne_zero).trans hj
    · have e : ∑ i, H i i * (Pi.single j 1 : Fin 5 → ℤ) i ^ 2 = H j j := by
        rw [Finset.sum_eq_single j]
        · rw [Pi.single_eq_same, one_pow, mul_one]
        · exact fun i _ h => by rw [Pi.single_eq_of_ne h, zero_pow two_ne_zero, mul_zero]
        · exact fun h => (h (Finset.mem_univ _)).elim
      rw [e]
      exact hj
  simp only [not_exists] at hbig
  set J := Finset.univ.filter fun i => (p : ℤ) ∣ H i i with hJ
  have mem : ∀ i, i ∈ J ↔ (p : ℤ) ∣ H i i := fun i => by simp [hJ]
  have card : J.card = 2 := by
    have le : J.card ≤ 2 := by
      by_contra h
      have h1 : (p : ℤ) ^ J.card ∣ ∏ i, H i i := by
        rw [← Finset.prod_const]
        exact (Finset.prod_dvd_prod_of_dvd _ _ fun i hi => (mem i).1 hi).trans
          (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _))
      exact p3 ((pow_dvd_pow (p : ℤ) (by omega)).trans h1)
    have ge : 2 ≤ J.card := by
      by_contra h
      rcases Nat.lt_or_ge J.card 1 with h0 | h1
      · have : J = ∅ := Finset.card_eq_zero.1 (by omega)
        obtain ⟨i, -, hi⟩ := hpz.exists_mem_finset_dvd ((dvd_pow_self _ two_ne_zero).trans p2)
        have := (mem i).2 hi
        simp [‹J = ∅›] at this
      · obtain ⟨j, hj⟩ := Finset.card_eq_one.1 (show J.card = 1 by omega)
        have rest : ¬(p : ℤ) ∣ ∏ i ∈ Finset.univ.erase j, H i i := fun h => by
          obtain ⟨i, hi, hd⟩ := hpz.exists_mem_finset_dvd h
          have := (mem i).2 hd
          rw [hj, Finset.mem_singleton] at this
          exact (Finset.mem_erase.1 hi).1 this
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), mul_comm] at p2
        exact hbig j (hpz.pow_dvd_of_dvd_mul_left 2 rest p2)
    omega
  obtain ⟨i, j, hij, e⟩ := Finset.card_eq_two.1 card
  obtain ⟨bi, hi⟩ := (mem i).1 (by rw [e]; simp)
  obtain ⟨bj, hj⟩ := (mem j).1 (by rw [e]; simp)
  have nb : ∀ k (b : ℤ), H k k = p * b → (b : ZMod p) ≠ 0 := by
    intro k b h h0
    obtain ⟨d, hd⟩ := (int_dvd_iff_zmod _).2 h0
    exact hbig k ⟨d, by rw [h, hd]; ring⟩
  refine exists_lower_pair hHs off2 hij hi hj (nb i bi hi) ?_
  set f : Fin 5 → ℕ := fun k => if (p : ℤ) ∣ H k k then 0 else 1 with hf
  set σ := Tuple.sort f with hσ
  have mono : Monotone (f ∘ σ) := Tuple.monotone_sort f
  have f01 : ∀ k, f k = 0 ↔ k = i ∨ k = j := by
    intro k
    have h := mem k
    rw [e, Finset.mem_insert, Finset.mem_singleton] at h
    rw [h, hf]
    dsimp only
    split_ifs with hk
    · exact iff_of_true rfl hk
    · exact iff_of_false not_false hk
  have sumf : ∑ k, f (σ k) = 3 := by
    rw [Equiv.sum_comp σ f]
    have : ∑ k, f k = (Finset.univ.filter fun k => ¬(p : ℤ) ∣ H k k).card := by
      rw [Finset.card_filter]
      exact Finset.sum_congr rfl fun k _ => by
        simp only [hf]
        split_ifs <;> rfl
    rw [this, Finset.filter_not, ← hJ, Finset.card_univ_sdiff, card, Fintype.card_fin]
  have le1 : ∀ k, f k ≤ 1 := fun k => by
    simp only [hf]
    split_ifs <;> omega
  rw [Fin.sum_univ_five] at sumf
  have m01 : f (σ 0) ≤ f (σ 1) := mono (by decide)
  have m12 : f (σ 1) ≤ f (σ 2) := mono (by decide)
  have m23 : f (σ 2) ≤ f (σ 3) := mono (by decide)
  have m34 : f (σ 3) ≤ f (σ 4) := mono (by decide)
  have l0 := le1 (σ 0)
  have l1 := le1 (σ 1)
  have l2 := le1 (σ 2)
  have l3 := le1 (σ 3)
  have l4 := le1 (σ 4)
  have z0 : f (σ 0) = 0 := by omega
  have z1 : f (σ 1) = 0 := by omega
  have o2 : f (σ 2) = 1 := by omega
  have o3 : f (σ 3) = 1 := by omega
  have o4 : f (σ 4) = 1 := by omega
  have unit : ∀ k, f k = 1 → ¬(p : ℤ) ∣ H k k := fun k h hd => by
    simp only [hf, ite_eq_left hd] at h
    exact zero_ne_one h
  have hk3 : ∀ k : Fin 3, ¬(p : ℤ) ∣ H (σ k.succ.succ) (σ k.succ.succ) := fun k => by
    refine unit _ ?_
    fin_cases k
    exacts [o2, o3, o4]
  have hu : ∀ k : Fin 3, IsUnit ((H (σ k.succ.succ) (σ k.succ.succ) : ℤ) : ℤ_[p]) := fun k =>
    isUnit_intCast_of_not_dvd (hk3 k)
  have ub : ∀ (k) (b : ℤ), H k k = p * b → IsUnit (b : ℤ_[p]) := fun k b h =>
    isUnit_intCast_of_not_dvd fun hd => nb k b h ((int_dvd_iff_zmod _).1 hd)
  set A : Matrix (Fin 5) (Fin 5) ℚ_[p] := H.map (Int.castRingHom ℚ_[p]) with hA
  have hpr : (1 : ℝ) < p := by exact_mod_cast pp.one_lt
  have normp : ‖((p : ℤ) : ℚ_[p])‖ = (p : ℝ) ^ (-1 : ℤ) := by
    rw [Int.cast_natCast, Padic.norm_p, _root_.zpow_neg_one]
  have norm_unit : ∀ b : ℤ, IsUnit (b : ℤ_[p]) → ‖((b : ℤ) : ℚ_[p])‖ = 1 := fun b h => by
    have := PadicInt.isUnit_iff.1 h
    rwa [PadicInt.norm_def, PadicInt.coe_intCast] at this
  have diag : ∀ k, (p : ℝ) ^ (-1 : ℤ) ≤ ‖A k k‖ := by
    intro k
    change (p : ℝ) ^ (-1 : ℤ) ≤ ‖((H k k : ℤ) : ℚ_[p])‖
    by_cases h : (p : ℤ) ∣ H k k
    · obtain ⟨b, hb⟩ := h
      have hbu : IsUnit (b : ℤ_[p]) := ub k b hb
      rw [hb, Int.cast_mul, norm_mul, normp, norm_unit b hbu, mul_one]
    · rw [norm_unit _ (isUnit_intCast_of_not_dvd h)]
      exact (zpow_lt_one_of_neg₀ hpr (by norm_num)).le
  have off : ∀ k l, k ≠ l → ‖A k l‖ ≤ (p : ℝ) ^ (-3 : ℤ) := fun k l h => by
    change ‖((H k l : ℤ) : ℚ_[p])‖ ≤ _
    exact (Padic.norm_int_le_pow_iff_dvd _ 3).2 (by exact_mod_cast hoff k l h)
  obtain ⟨c, hc0, hc, hsq⟩ := exists_mcongr_of_near_diagonal (hHs.map _ : A.IsSymm) diag off
  have one := (hk.sim hHsim) ⟨p, pp⟩ c hc0 hc
  have Ad : ∀ k, A k k ≠ 0 := fun k h => by
    have := diag k
    rw [h, norm_zero] at this
    exact not_lt.2 this (zpow_pos (zero_lt_one.trans hpr) _)
  have cA : Congr (fun k => A k k) c := by
    have s : ∀ k, ∃ s : ℚ_[p], s ≠ 0 ∧ c k = A k k * s ^ 2 := fun k => by
      obtain ⟨s, hs⟩ := hsq k
      refine ⟨s, fun h0 => ?_, ?_⟩
      · rw [h0, mul_zero, div_eq_zero_iff] at hs
        exact hs.elim (hc0 k) (Ad k)
      · rw [sq, ← hs, mul_div_cancel₀ _ (Ad k)]
    choose s hs0 hs using s
    have := Congr.mul_sq (fun k => A k k) s
    rwa [← funext hs] at this
  have one' : kInv (fun k => A k k) = 1 := (kInv_congr Ad hc0 cA).trans one
  have perm : Congr (fun k => A k k) (fun k => A (σ k) (σ k)) := Congr.of_equiv σ _
  have one'' : kInv (fun k => A (σ k) (σ k)) = 1 :=
    (kInv_congr (fun k => Ad _) Ad (perm.symm fun k => Ad _)).trans one'
  have ij : ∀ k, f (σ k) = 0 → σ k = i ∨ σ k = j := fun k h => (f01 _).1 h
  have ne01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have pair : (bi : ZMod p) * bj =
      (((H (σ 0) (σ 0) / p : ℤ)) : ZMod p) * ((H (σ 1) (σ 1) / p : ℤ) : ZMod p) := by
    have di : H i i / p = bi := by rw [hi, Int.mul_ediv_cancel_left _ hp0]
    have dj : H j j / p = bj := by rw [hj, Int.mul_ediv_cancel_left _ hp0]
    rcases ij 0 z0 with h0 | h0 <;> rcases ij 1 z1 with h1 | h1
    · exact (ne01 (h0.trans h1.symm)).elim
    · rw [h0, h1, di, dj]
    · rw [h0, h1, di, dj, mul_comm]
    · exact (ne01 (h0.trans h1.symm)).elim
  have dvd0 : ∀ k, f (σ k) = 0 → ∃ b : ℤ, H (σ k) (σ k) = p * b ∧ H (σ k) (σ k) / p = b := by
    intro k h
    have hd : (p : ℤ) ∣ H (σ k) (σ k) := by
      rcases ij k h with h' | h'
      · rw [h', hi]
        exact dvd_mul_right _ _
      · rw [h', hj]
        exact dvd_mul_right _ _
    exact ⟨_, (Int.mul_ediv_cancel' hd).symm, rfl⟩
  obtain ⟨b0, hb0, e0⟩ := dvd0 0 z0
  obtain ⟨b1, hb1, e1⟩ := dvd0 1 z1
  rw [pair, e0, e1]
  set v := (ub _ b0 hb0).unit with hv
  set w := (ub _ b1 hb1).unit with hw
  have form : (fun k => A (σ k) (σ k)) =
      Fin.cons ((p : ℚ_[p]) * ((v : ℤ_[p]) : ℚ_[p])) (Fin.cons
        ((p : ℚ_[p]) * ((w : ℤ_[p]) : ℚ_[p])) fun k : Fin 3 =>
          (((hu k).unit : ℤ_[p]) : ℚ_[p])) := by
    funext k
    induction k using Fin.cases with
    | zero =>
      change ((H (σ 0) (σ 0) : ℤ) : ℚ_[p]) = (p : ℚ_[p]) * ((v : ℤ_[p]) : ℚ_[p])
      rw [hb0, hv, IsUnit.unit_spec, Int.cast_mul, Int.cast_natCast, PadicInt.coe_intCast]
    | succ k =>
      induction k using Fin.cases with
      | zero =>
        change ((H (σ 1) (σ 1) : ℤ) : ℚ_[p]) = (p : ℚ_[p]) * ((w : ℤ_[p]) : ℚ_[p])
        rw [hb1, hw, IsUnit.unit_spec, Int.cast_mul, Int.cast_natCast, PadicInt.coe_intCast]
      | succ k =>
        rw [Fin.cons_succ, Fin.cons_succ, IsUnit.unit_spec, PadicInt.coe_intCast]
        rfl
  rw [form, kInv_two_primes hp] at one''
  have neg : -(((v : ℤ_[p]) : ℚ_[p]) * ((w : ℤ_[p]) : ℚ_[p])) =
      (((-(v * w) : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) := by simp
  have sol := solvable_prime_unit hp 1 (-(v * w))
  rw [Units.val_one, mul_one, PadicInt.coe_natCast, ← neg, ← hilbert_eq_one_iff] at sol
  have sq := sol.1 one''
  have r : (res (-(v * w)) : ZMod p) = -((b0 : ZMod p) * (b1 : ZMod p)) := by
    rw [coe_res, Units.val_neg, Units.val_mul, map_neg, map_mul, hv, hw, IsUnit.unit_spec,
      IsUnit.unit_spec, toZMod_int, toZMod_int]
  rwa [r] at sq

theorem iso_rat_five_of_kOne {G : Matrix (Fin 5) (Fin 5) ℤ} (hG : G.IsSymm) (hodd : Odd G.det)
    (hcube : ∀ p : ℕ, p.Prime → ¬(p : ℤ) ^ 3 ∣ G.det) (hk : KOne G) (hR : Iso ℝ G) :
    Iso ℚ G := by
  induction hN : G.det.natAbs using Nat.strong_induction_on generalizing G with
  | _ N ih =>
    have hd0 : G.det ≠ 0 := fun h => by
      rw [h] at hodd
      exact Int.not_odd_zero hodd
    by_cases h1 : G.det.natAbs = 1
    · exact iso_rat_of_small_det hG le_rfl (Or.inl h1) hR
    obtain ⟨p, pp, hpn⟩ := Nat.exists_prime_and_dvd h1
    have hpd : (p : ℤ) ∣ G.det := Int.natCast_dvd.2 hpn
    have p2 : p ≠ 2 := by
      rintro rfl
      exact Int.not_even_iff_odd.2 hodd (even_iff_two_dvd.2 (by exact_mod_cast hpd))
    have : Fact p.Prime := ⟨pp⟩
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 pp
    have hp0 : (p : ℤ) ≠ 0 := hpz.ne_zero
    have finish : ∀ (C : Matrix (Fin 5) (Fin 5) ℤ), C.IsSymm → Sim G C → ∀ m : ℤ, m ≠ 1 →
        m ≠ -1 → m ≠ 0 → C.det * m = G.det → Iso ℚ G := by
      intro C hC s m m1 m2 m0 hd
      have hCd : C.det ∣ G.det := ⟨m, hd.symm⟩
      have hC0 : C.det ≠ 0 := fun h => hd0 (by rw [← hd, h, zero_mul])
      have codd : Odd C.det := by
        rw [← hd] at hodd
        exact (Int.odd_mul.1 hodd).1
      have lt : C.det.natAbs < N := by
        rw [← hN, ← hd, Int.natAbs_mul]
        refine lt_mul_of_one_lt_right (Int.natAbs_pos.2 hC0) ?_
        have h0 := Int.natAbs_ne_zero.2 m0
        have h1' : m.natAbs ≠ 1 := fun h => by
          rcases Int.natAbs_eq_iff.1 h with h | h
          exacts [m1 h, m2 h]
        omega
      refine (s.iso_iff ℚ).1 (ih _ lt hC codd (fun q hq h => hcube q hq (h.trans hCd))
        (hk.sim s) ((s.iso_iff ℝ).2 hR) rfl)
    have trans : ∀ {A B C : Matrix (Fin 5) (Fin 5) ℤ}, Sim A B → Sim B C → Sim A C := by
      intro A B C ⟨T, c, hT, hc, e⟩ ⟨T', c', hT', hc', e'⟩
      refine ⟨T' * T, c' * c, by rw [det_mul]; exact mul_ne_zero hT' hT, mul_ne_zero hc' hc, ?_⟩
      rw [e', e, transpose_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      simp only [Matrix.mul_assoc]
    have hp1 : (p : ℤ) ≠ 1 := fun h => pp.one_lt.ne' (by exact_mod_cast h)
    have hpm : (p : ℤ) ≠ -1 := fun h => by
      have : (0 : ℤ) ≤ p := Int.natCast_nonneg p
      omega
    have sq1 : (p : ℤ) ^ 2 ≠ 1 := fun h => by
      have h4 : (1 : ℤ) < (p : ℤ) ^ 2 := one_lt_pow₀ (by exact_mod_cast pp.one_lt) two_ne_zero
      omega
    have sqm : (p : ℤ) ^ 2 ≠ -1 := fun h => by
      have := sq_nonneg (p : ℤ)
      omega
    by_cases h2 : (p : ℤ) ^ 2 ∣ G.det
    · obtain ⟨B, hB, s, hd⟩ := exists_descent_two p2 hG hk h2 (hcube p pp)
      exact finish B hB s _ sq1 sqm (pow_ne_zero 2 hp0) hd
    obtain ⟨U, hU, hoff⟩ := exists_diagonal_mod p p2 2 hG
    obtain ⟨hHs, hHd, hHsim⟩ := unimodular_transform hG hU
    set H := U * G * Uᵀ with hH
    have dvd_iff := prime_dvd_prod_of_det (p := p) hoff
    obtain ⟨j, hj⟩ : ∃ j, (p : ℤ) ∣ H j j := by
      have := (dvd_iff 1 one_le_two).1 (by rw [pow_one, hHd]; exact hpd)
      rw [pow_one] at this
      obtain ⟨j, -, hj⟩ := hpz.exists_mem_finset_dvd this
      exact ⟨j, hj⟩
    have others : ∀ i, i ≠ j → ¬(p : ℤ) ∣ H i i := by
      intro i hij hi
      refine h2 (hHd ▸ (dvd_iff 2 le_rfl).2 ?_)
      rw [sq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      exact mul_dvd_mul hj (hi.trans
        (Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩)))
    obtain ⟨k, l, m, hkl, hkm, hlm, hkj, hlj, hmj⟩ : ∃ k l m : Fin 5, k ≠ l ∧ k ≠ m ∧ l ≠ m ∧
        k ≠ j ∧ l ≠ j ∧ m ≠ j := by
      revert j
      intro j _ _
      fin_cases j
      exacts [⟨1, 2, 3, by decide⟩, ⟨0, 2, 3, by decide⟩, ⟨0, 1, 3, by decide⟩,
        ⟨0, 1, 2, by decide⟩, ⟨0, 1, 2, by decide⟩]
    have nz : ∀ i, i ≠ j → (H i i : ZMod p) ≠ 0 := fun i hi h =>
      others i hi ((int_dvd_iff_zmod _).2 h)
    obtain ⟨x, y, hxy⟩ : ∃ x y : ZMod p,
        (H k k : ZMod p) * x ^ 2 + (H l l : ZMod p) * y ^ 2 + (H m m : ZMod p) = 0 := by
      have hcard : Fintype.card (ZMod p) % 2 = 1 := by
        rw [ZMod.card]
        exact pp.eq_two_or_odd.resolve_left p2
      obtain ⟨x, y, h⟩ := FiniteField.exists_root_sum_quadratic
        (f := Polynomial.C (H k k : ZMod p) * Polynomial.X ^ 2)
        (g := Polynomial.C (H l l : ZMod p) * Polynomial.X ^ 2 + Polynomial.C (H m m : ZMod p))
        (Polynomial.degree_C_mul_X_pow 2 (nz k hkj))
        (by
          rw [Polynomial.degree_add_eq_left_of_degree_lt]
          · exact Polynomial.degree_C_mul_X_pow 2 (nz l hlj)
          · rw [Polynomial.degree_C_mul_X_pow 2 (nz l hlj)]
            exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)) hcard
      refine ⟨x, y, ?_⟩
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_add] at h
      linear_combination h
    set w : Fin 5 → ℤ := fun i => if i = k then (x.val : ℤ) else if i = l then (y.val : ℤ)
      else if i = m then 1 else 0 with hw
    have wk : w k = x.val := ite_eq_left rfl
    have wl : w l = y.val := by rw [hw]; exact (ite_eq_right hkl.symm).trans (ite_eq_left rfl)
    have wm : w m = 1 := by
      rw [hw]
      exact (ite_eq_right hkm.symm).trans ((ite_eq_right hlm.symm).trans (ite_eq_left rfl))
    have wo : ∀ i, i ≠ k → i ≠ l → i ≠ m → w i = 0 := fun i a b c => by
      rw [hw]
      exact (ite_eq_right a).trans ((ite_eq_right b).trans (ite_eq_right c))
    set I := Finset.univ.erase j with hI
    have notI : ∀ i, i ∉ I → i = j := fun i hi => by
      by_contra h
      exact hi (Finset.mem_erase.2 ⟨h, Finset.mem_univ i⟩)
    have hsum : (p : ℤ) ∣ ∑ i, H i i * w i ^ 2 := by
      have three : ∑ i, H i i * w i ^ 2 = ∑ i ∈ ({k, l, m} : Finset (Fin 5)), H i i * w i ^ 2 := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rw [wo i hi.1 hi.2.1 hi.2.2, zero_pow two_ne_zero, mul_zero]
      rw [three, Finset.sum_insert (by simp [hkl, hkm]), Finset.sum_pair hlm, wk, wl, wm,
        int_dvd_iff_zmod]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      linear_combination hxy
    obtain ⟨B, hBs, hBsim, hBd⟩ := exists_scaled_unit_block hHs hp0
      (fun i t h => (dvd_pow_self (p : ℤ) two_ne_zero).trans (hoff i t h)) I w (m := m)
      (Finset.mem_erase.2 ⟨hmj, Finset.mem_univ m⟩) wm
      (fun i hi => by rw [notI i hi]; exact wo j hkj.symm hlj.symm hmj.symm) hsum
      (fun i hi => by rw [notI i hi]; exact hj)
    have card : I.card = 4 := by
      rw [hI, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    rw [card] at hBd
    have hBG : B.det = p * G.det := by
      refine mul_right_cancel₀ (pow_ne_zero 5 hp0) ?_
      rw [← hHd]
      linear_combination hBd
    have sGB : Sim G B := trans hHsim hBsim
    have B2 : (p : ℤ) ^ 2 ∣ B.det := by
      rw [hBG, sq]
      exact mul_dvd_mul_left _ hpd
    have B3 : ¬(p : ℤ) ^ 3 ∣ B.det := by
      rw [hBG, pow_succ', mul_dvd_mul_iff_left hp0]
      exact h2
    obtain ⟨C, hC, s, hd⟩ := exists_descent_two p2 hBs (hk.sim sGB) B2 B3
    refine finish C hC (trans sGB s) p hp1 hpm hp0 ?_
    refine mul_right_cancel₀ hp0 ?_
    rw [mul_assoc, ← sq, hd, hBG, mul_comm]

theorem cube_free_of_normalized {n : ℕ} {b : Fin n → ℤ} (hsf : ∀ i, Squarefree (b i)) {p : ℕ}
    (hp : p.Prime) (hsh : (Finset.univ.filter fun i => (p : ℤ) ∣ b i).card ≤ 2) :
    ¬(p : ℤ) ^ 3 ∣ ∏ i, b i := by
  intro h
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  set J := Finset.univ.filter fun i => (p : ℤ) ∣ b i with hJ
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => (p : ℤ) ∣ b i), ← hJ] at h
  have rest : ¬(p : ℤ) ∣ ∏ i ∈ Finset.univ.filter (fun i => ¬(p : ℤ) ∣ b i), b i := fun h => by
    obtain ⟨i, hi, hd⟩ := hpz.exists_mem_finset_dvd h
    exact (Finset.mem_filter.1 hi).2 hd
  rw [mul_comm] at h
  have h3 := hpz.pow_dvd_of_dvd_mul_left 3 rest h
  have each : ∀ i ∈ J, ∃ c, b i = p * c ∧ ¬(p : ℤ) ∣ c := fun i hi => by
    obtain ⟨c, hc⟩ := (Finset.mem_filter.1 hi).2
    refine ⟨c, hc, fun ⟨d, hd⟩ => hpz.not_isUnit (hsf i _ ⟨d, by rw [hc, hd]; ring⟩)⟩
  choose! c hc hcp using each
  rw [Finset.prod_congr rfl hc, Finset.prod_mul_distrib, Finset.prod_const] at h3
  have split : (p : ℤ) ^ 3 = p ^ J.card * p ^ (3 - J.card) := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  rw [split, mul_dvd_mul_iff_left (pow_ne_zero _ hpz.ne_zero)] at h3
  have := (dvd_pow_self (p : ℤ) (by omega : 3 - J.card ≠ 0)).trans h3
  obtain ⟨i, hi, hd⟩ := hpz.exists_mem_finset_dvd this
  exact hcp i hi hd

def RatKOne (a : Fin 5 → ℚ) : Prop := ∀ p : Nat.Primes, kInv (fun i => (a i : ℚ_[p.1])) = 1

theorem kOne_of_mcongr {a : Fin 5 → ℚ} (ha : ∀ i, a i ≠ 0) (hk : RatKOne a)
    {G : Matrix (Fin 5) (Fin 5) ℤ} (h : MCongr a (toQ G)) : KOne G := by
  intro p b hb hm
  have ha' : ∀ i, (a i : ℚ_[p.1]) ≠ 0 := fun i => Rat.cast_ne_zero.2 (ha i)
  have h' := h.map (Rat.castHom ℚ_[p.1])
  rw [map_toQ] at h'
  simp only [Rat.coe_castHom] at h'
  exact (kInv_congr hb ha' (hm.congr h' ha')).trans (hk p)

theorem isotropic_five_of_kOne {a : Fin 5 → ℚ} (ha : ∀ i, a i ≠ 0) (hk : RatKOne a)
    (hR : Isotropic fun i => (a i : ℝ)) : Isotropic a := by
  obtain ⟨b, c, s, hsf, hsh, hc, hs, he⟩ := exists_normalized a ha
  have hb0 : ∀ i, (b i : ℚ) ≠ 0 := fun i => Int.cast_ne_zero.2 (hsf i).ne_zero
  have hbk : RatKOne fun i => (b i : ℚ) := by
    intro p
    have ha' : ∀ i, (a i : ℚ_[p.1]) ≠ 0 := fun i => Rat.cast_ne_zero.2 (ha i)
    have hs' : ∀ i, (s i : ℚ_[p.1]) ≠ 0 := fun i => Rat.cast_ne_zero.2 (hs i)
    have hc' : (c : ℚ_[p.1]) ≠ 0 := Rat.cast_ne_zero.2 hc
    have e : (fun i => (((b i : ℚ)) : ℚ_[p.1])) =
        fun i => (c : ℚ_[p.1]) * ((a i : ℚ_[p.1]) * (s i : ℚ_[p.1]) ^ 2) := by
      funext i
      rw [he i]
      push_cast
      ring
    have h1 : ∀ i, (a i : ℚ_[p.1]) * (s i : ℚ_[p.1]) ^ 2 ≠ 0 := fun i =>
      mul_ne_zero (ha' i) (pow_ne_zero 2 (hs' i))
    rw [e, kInv_smul hc' h1,
      ← kInv_congr ha' h1 (Congr.mul_sq (fun i => (a i : ℚ_[p.1])) fun i => (s i : ℚ_[p.1]))]
    exact hk p
  have hbR : Isotropic fun i => (((b i : ℚ)) : ℝ) := (isotropic_cast_of_eq ℝ hc hs he).2 hR
  suffices Isotropic fun i => (b i : ℚ) by
    have h := (isotropic_cast_of_eq ℚ hc hs he).1 (by simpa only [Rat.cast_id] using this)
    simpa only [Rat.cast_id] using h
  have share : ∀ p : ℕ, p.Prime → (Finset.univ.filter fun i => (p : ℤ) ∣ b i).card ≤ 2 :=
    fun p pp => by
      have := hsh p pp
      omega
  have cube : ∀ p : ℕ, p.Prime → ¬(p : ℤ) ^ 3 ∣ (diagonal b).det := fun p pp => by
    rw [det_diagonal]
    exact cube_free_of_normalized hsf pp (share p pp)
  have hD : MCongr (fun i => (b i : ℚ)) (toQ (diagonal b)) := by
    have e : toQ (diagonal b) = diagonal fun i => (b i : ℚ) := diagonal_map (map_zero _)
    rw [e, mcongr_diagonal_iff hb0]
    exact Congr.refl _
  have hDs : (diagonal b).IsSymm := isSymm_diagonal b
  have use : ∀ (B : Matrix (Fin 5) (Fin 5) ℤ), B.IsSymm → Sim (diagonal b) B → Odd B.det →
      (∃ m : ℤ, B.det * m = (diagonal b).det) → Isotropic fun i => (b i : ℚ) := by
    intro B hB sim hodd ⟨m, hm⟩
    have hBk : KOne B := (kOne_of_mcongr hb0 hbk hD).sim sim
    have hBR : Iso ℝ B := (sim.iso_iff ℝ).2 ((iso_diagonal ℝ b).2 hbR)
    have := iso_rat_five_of_kOne hB hodd (fun p pp h => cube p pp (h.trans ⟨m, hm.symm⟩)) hBk hBR
    have h := (iso_diagonal ℚ b).1 ((sim.iso_iff ℚ).1 this)
    simpa only [Rat.cast_id] using h
  set E := Finset.univ.filter fun i => (2 : ℤ) ∣ b i with hE
  have hE2 : E.card ≤ 2 := share 2 Nat.prime_two
  have memE : ∀ i, i ∈ E ↔ (2 : ℤ) ∣ b i := fun i => by simp [hE]
  have oddb : ∀ i, i ∉ E → Odd (b i) := fun i hi => by
    rw [← Int.not_even_iff_odd, even_iff_two_dvd]
    exact fun h => hi ((memE i).2 h)
  have halves : ∀ i, i ∈ E → ∃ c, b i = 2 * c ∧ Odd c := by
    intro i hi
    obtain ⟨c, hc⟩ := (memE i).1 hi
    refine ⟨c, hc, ?_⟩
    rw [← Int.not_even_iff_odd, even_iff_two_dvd]
    intro ⟨d, hd⟩
    have : (2 : ℤ) * 2 ∣ b i := ⟨d, by rw [hc, hd]; ring⟩
    exact absurd (hsf i _ this) (by decide)
  rcases (by omega : E.card = 0 ∨ E.card = 1 ∨ E.card = 2) with h | h | h
  · have odd : Odd (diagonal b).det := by
      rw [det_diagonal]
      refine Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one fun i _ => oddb i ?_
      rw [Finset.card_eq_zero] at h
      simp [h]
    exact use _ hDs ⟨1, 1, by simp, one_ne_zero, by simp⟩ odd ⟨1, mul_one _⟩
  · obtain ⟨j, hj⟩ := Finset.card_eq_one.1 h
    obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin 5), σ 4 = j :=
      ⟨Equiv.swap 4 j, Equiv.swap_apply_left 4 j⟩
    have od : ∀ k : Fin 5, k ≠ 4 → Odd (b (σ k)) := fun k hk => oddb _ fun hm => by
      rw [hj, Finset.mem_singleton, ← hσ] at hm
      exact hk (σ.injective hm)
    obtain ⟨cj, hcj, ocj⟩ := halves (σ 4) (by rw [hσ, hj]; exact Finset.mem_singleton_self j)
    have o0 := od 0 (by decide)
    have o1 := od 1 (by decide)
    have o2 := od 2 (by decide)
    have o3 := od 3 (by decide)
    set b' : Fin 5 → ℤ := fun i => b (σ i) with hb'
    set T : Matrix (Fin 5) (Fin 5) ℤ :=
      !![2, 0, 0, 0, 0; 1, 1, 0, 0, 0; 0, 0, 2, 0, 0; 0, 0, 1, 1, 0; 0, 0, 0, 0, 1] with hT
    have hTd : T.det = 4 := by
      rw [hT]
      simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    have e01 : (2 : ℤ) ∣ b' 0 + b' 1 := (Odd.add_odd o0 o1).two_dvd
    have e23 : (2 : ℤ) ∣ b' 2 + b' 3 := (Odd.add_odd o2 o3).two_dvd
    have e4 : (2 : ℤ) ∣ b' 4 := ⟨cj, hcj⟩
    have div : ∀ i k, 2 * 1 * 1 ∣ (T * diagonal b' * Tᵀ) i k := by
      intro i k
      rw [mul_one, mul_one]
      have entry : (T * diagonal b' * Tᵀ) i k = ∑ l, T i l * b' l * T k l := by
        rw [mul_apply]
        exact Finset.sum_congr rfl fun l _ => by rw [mul_diagonal, transpose_apply]
      rw [entry, Fin.sum_univ_five]
      fin_cases i <;> fin_cases k <;> simp [hT] <;> omega
    obtain ⟨B, hB, sim, hd⟩ := exists_rescale (isSymm_diagonal b') (by rw [hTd]; norm_num)
      (two_ne_zero' ℤ) (d := fun _ => 1) (fun _ => one_ne_zero) div
    rw [Finset.prod_const_one, one_pow, mul_one, hTd] at hd
    have pd : (diagonal b').det = (diagonal b).det := by
      rw [det_diagonal, det_diagonal]
      exact Equiv.prod_comp σ b
    have det2 : B.det * 2 = (diagonal b).det := by
      rw [← pd]
      refine mul_right_cancel₀ (show (16 : ℤ) ≠ 0 by norm_num) ?_
      linear_combination hd
    have odd : Odd B.det := by
      have e : (diagonal b).det = 2 * (b' 0 * b' 1 * b' 2 * b' 3 * cj) := by
        rw [← pd, det_diagonal, Fin.prod_univ_five]
        have : b' 4 = 2 * cj := hcj
        rw [this]
        ring
      have : B.det = b' 0 * b' 1 * b' 2 * b' 3 * cj := by
        refine mul_right_cancel₀ (two_ne_zero' ℤ) ?_
        rw [det2, e, mul_comm]
      rw [this]
      exact (((o0.mul o1).mul o2).mul o3).mul ocj
    have simP : Sim (diagonal b) (diagonal b') := by
      set P : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of fun i k => if k = σ i then 1 else 0 with hP
      have eq : toQ (diagonal b') = P * toQ (diagonal b) * Pᵀ := by
        have e1 : toQ (diagonal b') = diagonal fun i => (b' i : ℚ) := diagonal_map (map_zero _)
        have e2 : toQ (diagonal b) = diagonal fun i => (b i : ℚ) := diagonal_map (map_zero _)
        rw [e1, e2]
        refine Matrix.ext fun i k => ?_
        rw [mul_apply]
        simp only [mul_diagonal, transpose_apply, hP, of_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, diagonal_apply, mul_ite, mul_one, mul_zero,
          hb', σ.injective.eq_iff]
        by_cases hik : i = k
        · subst hik
          simp
        · simp [hik, Ne.symm hik]
      have hPd : P.det ≠ 0 := by
        intro h0
        have d := congrArg Matrix.det eq
        rw [det_mul, det_mul, det_transpose, h0, zero_mul, zero_mul, det_toQ, pd] at d
        refine absurd (Int.cast_eq_zero.1 d) ?_
        rw [det_diagonal]
        exact Finset.prod_ne_zero_iff.2 fun i _ => (hsf i).ne_zero
      exact ⟨P, 1, hPd, one_ne_zero, by rw [one_smul]; exact eq⟩
    refine use B hB ?_ odd ⟨2, det2⟩
    obtain ⟨T1, c1, hT1, hc1, f1⟩ := simP
    obtain ⟨T2, c2, hT2, hc2, f2⟩ := sim
    refine ⟨T2 * T1, c2 * c1, by rw [det_mul]; exact mul_ne_zero hT2 hT1, mul_ne_zero hc2 hc1, ?_⟩
    rw [f2, f1, transpose_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    simp only [Matrix.mul_assoc]
  · obtain ⟨i, j, hij, hEij⟩ := Finset.card_eq_two.1 h
    obtain ⟨ci, hci, oci⟩ := halves i (by rw [hEij]; simp)
    obtain ⟨cj, hcj, ocj⟩ := halves j (by rw [hEij]; simp)
    set w : Fin 5 → ℤ := fun k => if k = i then 1 else if k = j then 1 else 0 with hw
    have wi : w i = 1 := ite_eq_left rfl
    have wj : w j = 1 := by rw [hw]; exact (ite_eq_right hij.symm).trans (ite_eq_left rfl)
    have wo : ∀ k, k ≠ i → k ≠ j → w k = 0 := fun k h1 h2 => by
      rw [hw]
      exact (ite_eq_right h1).trans (ite_eq_right h2)
    have dd : ∀ k, diagonal b k k = b k := fun k => diagonal_apply_eq _ _
    obtain ⟨B, hB, sim, hd⟩ := exists_lowered hDs (p := 2) two_ne_zero
      (fun k l h => by rw [diagonal_apply_ne _ h]; exact dvd_zero _) w (m := j) wj
      (fun k hk => by
        rw [dd]
        by_cases h1 : k = i
        · rw [h1, hci]
          exact dvd_mul_right _ _
        by_cases h2 : k = j
        · rw [h2, hcj]
          exact dvd_mul_right _ _
        exact (hk (wo k h1 h2)).elim)
      (by
        have sum : ∑ k, diagonal b k k * w k ^ 2 = b i + b j := by
          have two : ∑ k, diagonal b k k * w k ^ 2 =
              ∑ k ∈ ({i, j} : Finset (Fin 5)), diagonal b k k * w k ^ 2 := by
            refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
            rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            rw [wo k hk.1 hk.2, zero_pow two_ne_zero, mul_zero]
          rw [two, Finset.sum_pair hij, dd, dd, wi, wj, one_pow, mul_one, mul_one]
        rw [sum, hci, hcj, ← mul_add, sq]
        exact mul_dvd_mul_left 2 (Odd.add_odd oci ocj).two_dvd)
    have odd : Odd B.det := by
      set R := (Finset.univ.erase i).erase j with hR
      have hjm : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
      have e : (diagonal b).det = 2 ^ 2 * (ci * cj * ∏ k ∈ R, b k) := by
        rw [det_diagonal, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ hjm, ← hR, hci, hcj]
        ring
      have : B.det = ci * cj * ∏ k ∈ R, b k := by
        refine mul_right_cancel₀ (pow_ne_zero 2 (two_ne_zero' ℤ)) ?_
        rw [hd, e, mul_comm]
      rw [this]
      refine (oci.mul ocj).mul (Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
        fun k hk => oddb k fun hm => ?_)
      rw [hR, Finset.mem_erase, Finset.mem_erase] at hk
      rw [hEij, Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.elim hk.2.1 hk.1
    exact use B hB sim odd ⟨2 ^ 2, hd⟩

theorem prod_hasse_eq_one {n : ℕ} {a : Fin n → ℚ} (ha : ∀ i, a i ≠ 0) (S : Finset Nat.Primes)
    (h2 : two ∈ S) (hS : ∀ i (p : Nat.Primes), p ∉ S → ¬p.1 ∣ (a i).num.natAbs * (a i).den) :
    (∏ p ∈ S, hasse fun i => (a i : ℚ_[p.1])) * hasse (fun i => (a i : ℝ)) = 1 := by
  have list : ∀ l : List ℚ, (∀ x ∈ l, x ≠ 0) →
      (∀ x ∈ l, ∀ p : Nat.Primes, p ∉ S → padicValRat p.1 x = 0) →
      (∏ p ∈ S, hasseList (l.map (Rat.castHom ℚ_[p.1]))) *
        hasseList (l.map (Rat.castHom ℝ)) = 1 ∧ (∀ p : Nat.Primes, p ∉ S →
          padicValRat p.1 l.prod = 0) ∧ l.prod ≠ 0 := by
    have val : ∀ (p : Nat.Primes), p ∉ S → ∀ x y : ℚ, x ≠ 0 → y ≠ 0 → padicValRat p.1 x = 0 →
        padicValRat p.1 y = 0 → hilbert (x : ℚ_[p.1]) (y : ℚ_[p.1]) = 1 := by
      intro p hp x y hx hy h1 h3
      refine hilbert_eq_one_of_valuation (fun h => hp ?_) (Rat.cast_ne_zero.2 hx)
        (Rat.cast_ne_zero.2 hy) (by rw [Padic.valuation_ratCast, h1])
        (by rw [Padic.valuation_ratCast, h3])
      have : p = two := Subtype.ext h
      exact this ▸ h2
    have prod : ∀ x y : ℚ, x ≠ 0 → y ≠ 0 → (∀ p : Nat.Primes, p ∉ S → padicValRat p.1 x = 0) →
        (∀ p : Nat.Primes, p ∉ S → padicValRat p.1 y = 0) →
        (∏ p ∈ S, hilbert (x : ℚ_[p.1]) (y : ℚ_[p.1])) * hilbert (x : ℝ) (y : ℝ) = 1 := by
      intro x y hx hy h1 h3
      rw [← hilbertProduct_eq_prod S fun p hp => val p hp x y hx hy (h1 p hp) (h3 p hp)]
      exact hilbertProduct_eq_one hx hy
    intro l
    induction l with
    | nil =>
      intro _ _
      have m1 : (-1 : ℚ) ≠ 0 := neg_ne_zero.2 one_ne_zero
      have v : ∀ p : Nat.Primes, p ∉ S → padicValRat p.1 (-1) = 0 := fun p _ => by
        rw [padicValRat.neg, padicValRat.one]
      have h := prod (-1) (-1) m1 m1 v v
      simp only [Rat.cast_neg, Rat.cast_one] at h
      exact ⟨h, fun p _ => by simp, one_ne_zero⟩
    | cons x l ih =>
      intro h0 hv
      have hx : x ≠ 0 := h0 x (by simp)
      have hxv := hv x (by simp)
      obtain ⟨h1, h3, h4⟩ := ih (fun y hy => h0 y (List.mem_cons_of_mem _ hy))
        fun y hy => hv y (List.mem_cons_of_mem _ hy)
      have neg : -l.prod ≠ 0 := neg_ne_zero.2 h4
      have h := prod (-l.prod) x neg hx (fun p hp => by rw [padicValRat.neg]; exact h3 p hp) hxv
      refine ⟨?_, fun p hp => ?_, by rw [List.prod_cons]; exact mul_ne_zero hx h4⟩
      · have c : ∀ (K : Type) [Field K] [CharZero K],
            hasseList ((x :: l).map (Rat.castHom K)) =
              hasseList (l.map (Rat.castHom K)) * hilbert ((-l.prod : ℚ) : K) (x : K) := by
          intro K _ _
          rw [List.map_cons, hasseList, ← map_list_prod, Rat.cast_neg]
          rfl
        simp only [c, Finset.prod_mul_distrib]
        rw [mul_mul_mul_comm, h1, h, one_mul]
      · have : Fact p.1.Prime := ⟨p.2⟩
        rw [List.prod_cons, padicValRat.mul hx h4, hxv p hp, h3 p hp, add_zero]
  have h := (list (List.ofFn a) (fun x hx => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      exact ha i) fun x hx p hp => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact padicValRat_eq_zero (hS i p hp)).1
  simpa only [hasse, List.map_ofFn, Function.comp_def, Rat.coe_castHom] using h

theorem exists_primes_finset {N : ℕ} (hN : N ≠ 0) :
    ∃ S : Finset Nat.Primes, ∀ p : Nat.Primes, p ∈ S ↔ p.1 ∣ N := by
  refine ⟨(finite_primes_dvd hN).toFinset, fun p => ?_⟩
  rw [Set.Finite.mem_toFinset]
  rfl

theorem hasse_eq_one_of_units {n : ℕ} {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (u : Fin n → ℤ_[p]ˣ) :
    hasse (fun i => ((u i : ℤ_[p]) : ℚ_[p])) = 1 := by
  have units : ∀ x y : ℤ_[p]ˣ, hilbert ((x : ℤ_[p]) : ℚ_[p]) ((y : ℤ_[p]) : ℚ_[p]) = 1 :=
    fun x y => hilbert_eq_one_of_valuation hp (coe_unit_ne_zero _) (coe_unit_ne_zero _)
      (valuation_coe_unit _) (valuation_coe_unit _)
  have neg1 : (-1 : ℚ_[p]) = (((-1 : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) := by simp
  induction n with
  | zero =>
    rw [hasse_zero, neg1]
    exact units _ _
  | succ n ih =>
    have e : (fun i => ((u i : ℤ_[p]) : ℚ_[p])) =
        Fin.cons ((u 0 : ℤ_[p]) : ℚ_[p]) (fun i => ((u i.succ : ℤ_[p]) : ℚ_[p])) :=
      (Fin.cons_self_tail _).symm
    have prod : ∀ {m : ℕ} (v : Fin m → ℤ_[p]ˣ), ∏ i, ((v i : ℤ_[p]) : ℚ_[p]) =
        (((∏ i, v i : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) := fun v => by
      change _ = PadicInt.Coe.ringHom ((Units.coeHom ℤ_[p]) (∏ i, v i))
      rw [map_prod, map_prod]
      rfl
    have neg : -(((∏ i : Fin n, u i.succ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) =
        (((-∏ i : Fin n, u i.succ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) := by simp
    rw [e, hasse_cons, ih, prod, neg, units, one_mul]

theorem hasse_eq_one_of_not_dvd {n : ℕ} {a : Fin n → ℚ} (ha : ∀ i, a i ≠ 0) {p : ℕ}
    [Fact p.Prime] (h : ∀ i, ¬p ∣ (a i).num.natAbs * (a i).den) :
    ∃ u : Fin n → ℤ_[p]ˣ, ∀ i, ((u i : ℤ_[p]) : ℚ_[p]) = (a i : ℚ_[p]) := by
  refine ⟨fun i => unitPart (a i : ℚ_[p]), fun i => ?_⟩
  rw [coe_unitPart (Rat.cast_ne_zero.2 (ha i)), Padic.valuation_ratCast,
    padicValRat_eq_zero (h i), neg_zero, zpow_zero, mul_one]

theorem real_hasse_four {a : Fin 4 → ℝ} (ha : ∀ i, a i ≠ 0) (hi : Isotropic a)
    (hd : 0 < ∏ i, a i) : hasse a = 1 := by
  have mixed : ¬((∀ i, 0 < a i) ∨ ∀ i, a i < 0) := by
    rintro h
    obtain ⟨x, hx0, hx⟩ := hi
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hx0
    rcases h with h | h
    · have := Finset.sum_pos' (fun i (_ : i ∈ Finset.univ) =>
        mul_nonneg (h i).le (sq_nonneg (x i)))
        ⟨j, Finset.mem_univ j, mul_pos (h j) (pow_two_pos_of_ne_zero hj)⟩
      exact this.ne' hx
    · have := Finset.sum_pos' (fun i (_ : i ∈ Finset.univ) =>
        mul_nonneg (neg_nonneg.2 (h i).le) (sq_nonneg (x i)))
        ⟨j, Finset.mem_univ j, mul_pos (neg_pos.2 (h j)) (pow_two_pos_of_ne_zero hj)⟩
      simp only [neg_mul, Finset.sum_neg_distrib, hx, neg_zero, lt_self_iff_false] at this
  have e : a = ![a 0, a 1, a 2, a 3] := by
    funext i
    fin_cases i <;> rfl
  have m1 : (-1 : ℝ) ≠ 0 := neg_ne_zero.2 one_ne_zero
  set s : Fin 4 → Bool := fun i => decide (a i < 0) with hs
  have sym : ∀ x y : ℝ, x ≠ 0 → y ≠ 0 →
      hilbert x y = if (decide (x < 0) && decide (y < 0)) = true then -1 else 1 := by
    intro x y hx hy
    rw [hilbert_real x y hx hy]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
  have pos : ∀ i, 0 < a i ↔ s i = false := fun i => by
    rw [hs]
    simp only [decide_eq_false_iff_not, not_lt]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (ha i).symm⟩
  have neg : ∀ i, a i < 0 ↔ s i = true := fun i => by
    rw [hs, decide_eq_true_eq]
  have sign : 0 < ∏ i, a i → (xor (xor (s 0) (s 1)) (xor (s 2) (s 3))) = false := by
    intro h
    have one : ∀ i, 0 < (if s i = true then -a i else a i) := fun i => by
      split_ifs with hi
      · exact neg_pos.2 ((neg i).2 hi)
      · exact (pos i).2 (by simpa using hi)
    have key : ∏ i, a i = (∏ i, if s i = true then (-1 : ℝ) else 1) *
        ∏ i, if s i = true then -a i else a i := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by split_ifs <;> ring
    rw [key] at h
    have hsign := (mul_pos_iff_of_pos_right (Finset.prod_pos fun i _ => one i)).1 h
    rw [Fin.prod_univ_four] at hsign
    revert hsign
    generalize s 0 = x
    generalize s 1 = y
    generalize s 2 = z
    generalize s 3 = w
    cases x <;> cases y <;> cases z <;> cases w <;> norm_num
  have mixed' : ¬((s 0 = false ∧ s 1 = false ∧ s 2 = false ∧ s 3 = false) ∨
      (s 0 = true ∧ s 1 = true ∧ s 2 = true ∧ s 3 = true)) := by
    rintro (⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩)
    · refine mixed (Or.inl fun i => (pos i).2 ?_)
      fin_cases i <;> assumption
    · refine mixed (Or.inr fun i => (neg i).2 ?_)
      fin_cases i <;> assumption
  have m : decide ((-1 : ℝ) < 0) = true := by norm_num
  rw [e, hasse_four (ha 0) (ha 1) (ha 2) (ha 3), sym _ _ m1 m1, sym _ _ m1 (ha 0),
    sym _ _ m1 (ha 1), sym _ _ m1 (ha 2), sym _ _ m1 (ha 3), sym _ _ (ha 0) (ha 1),
    sym _ _ (ha 0) (ha 2), sym _ _ (ha 0) (ha 3), sym _ _ (ha 1) (ha 2), sym _ _ (ha 1) (ha 3),
    sym _ _ (ha 2) (ha 3)]
  simp only [m]
  change _ = (1 : ℤˣ)
  have h1 := sign hd
  revert h1 mixed'
  simp only [hs]
  generalize decide (a 0 < 0) = x
  generalize decide (a 1 < 0) = y
  generalize decide (a 2 < 0) = z
  generalize decide (a 3 < 0) = w
  revert x y z w
  decide

theorem exists_congr_cons {n : ℕ} {a : Fin (n + 1) → ℚ} (ha : ∀ i, a i ≠ 0)
    {x : Fin (n + 1) → ℚ} {β : ℚ} (hβ : β ≠ 0) (e : ∑ i, a i * x i ^ 2 = β) :
    ∃ h : Fin n → ℚ, (∀ i, h i ≠ 0) ∧ Congr a (Fin.cons β h) := by
  set B : LinearMap.BilinForm ℚ (Fin (n + 1) → ℚ) := Matrix.toBilin' (diagonal a) with hB
  have app : ∀ y z, B y z = ∑ k, a k * y k * z k := fun y z => by
    rw [hB, toBilin'_apply', dotProduct]
    exact Finset.sum_congr rfl fun k _ => by rw [mulVec_diagonal]; ring
  have hsymm : ∀ y z, B z y = B y z := fun y z => by
    rw [app, app]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hx : B x x = β := by
    rw [app, ← e]
    exact Finset.sum_congr rfl fun k _ => by ring
  set φ : (Fin (n + 1) → ℚ) →ₗ[ℚ] ℚ := B x with hφ
  set N := LinearMap.ker φ with hN
  have hsurj : Function.Surjective φ := fun c => ⟨(c / β) • x, by
    rw [map_smul, hφ, hx, smul_eq_mul, div_mul_cancel₀ _ hβ]⟩
  have hrank : finrank ℚ N = n := by
    have h1 := Submodule.finrank_quotient_add_finrank N
    have h2 := (φ.quotKerEquivOfSurjective hsurj).finrank_eq
    rw [finrank_self] at h2
    rw [hN, h2, finrank_fin_fun] at h1
    rw [hN]
    omega
  set B' := B.compl₁₂ N.subtype N.subtype with hB'
  have hB's : LinearMap.IsSymm B' := ⟨fun y z => by
    change B y z = B z y
    exact hsymm _ _⟩
  have : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := B') hB's
  set c := v.reindex (finCongr hrank) with hc
  have orth : ∀ i j, i ≠ j → B (c i) (c j) = 0 := by
    intro i j hij
    rw [hc, Basis.reindex_apply, Basis.reindex_apply]
    exact hv fun h => hij ((finCongr hrank).symm.injective h)
  set h : Fin n → ℚ := fun i => B (c i) (c i) with hh
  have h0 : ∀ i, h i ≠ 0 := by
    intro i hi
    have null : B (c i) = 0 := by
      refine LinearMap.ext fun z => ?_
      set t : ℚ := B x z / β with ht
      have hz : z - t • x ∈ N := by
        rw [hN, LinearMap.mem_ker, map_sub, map_smul, hφ, hx, smul_eq_mul, ht,
          div_mul_cancel₀ _ hβ, sub_self]
      have cx : B (c i) x = 0 := by
        rw [hsymm]
        exact (c i).2
      have cw : ∀ w : N, B (c i) w = 0 := by
        intro w
        conv_lhs => rw [← c.sum_repr w]
        rw [Submodule.coe_sum, map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Submodule.coe_smul, map_smul]
        by_cases hij : i = j
        · rw [← hij]
          change _ • h i = 0
          rw [hi, smul_zero]
        · rw [orth i j hij, smul_zero]
      have := cw ⟨_, hz⟩
      rwa [map_sub, map_smul, cx, smul_zero, sub_zero] at this
    have s : B (c i) (Pi.single 0 1) = 0 := by rw [null, LinearMap.zero_apply]
    have all : ∀ k, (c i : Fin (n + 1) → ℚ) k = 0 := by
      intro k
      have s : B (c i) (Pi.single k 1) = 0 := by rw [null, LinearMap.zero_apply]
      rw [app, Finset.sum_eq_single k] at s
      · rw [Pi.single_eq_same, mul_one] at s
        exact (mul_eq_zero.1 s).resolve_left (ha k)
      · exact fun l _ hl => by rw [Pi.single_eq_of_ne hl, mul_zero]
      · exact fun h => (h (Finset.mem_univ _)).elim
    exact c.ne_zero i (Subtype.ext (funext all))
  refine ⟨h, h0, Fin.cons x fun i => (c i : Fin (n + 1) → ℚ), fun i j => ?_⟩
  rw [← app]
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simpa using hx
    | succ j =>
      rw [Fin.cons_zero, Fin.cons_succ, ite_eq_right (Fin.succ_ne_zero j).symm]
      exact (c j).2
  | succ i =>
    induction j using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, Fin.cons_succ, ite_eq_right (Fin.succ_ne_zero i), hsymm]
      exact (c i).2
    | succ j =>
      rw [Fin.cons_succ, Fin.cons_succ, Fin.cons_succ]
      split_ifs with hij
      · rw [Fin.succ_inj.1 hij]
      · exact orth i j fun h => hij (by rw [h])

theorem Congr.ratCast (K : Type*) [Field K] [CharZero K] {n : ℕ} {a b : Fin n → ℚ}
    (h : Congr a b) : Congr (fun i => (a i : K)) (fun i => (b i : K)) := by
  obtain ⟨P, hP⟩ := h
  refine ⟨fun i k => (P i k : K), fun i j => ?_⟩
  have := congrArg (Rat.castHom K) (hP i j)
  rw [map_sum] at this
  simp only [map_mul, Rat.coe_castHom] at this
  rw [this]
  split_ifs <;> simp

theorem hasse_minkowski_four {a : Fin 4 → ℚ} (ha : ∀ i, a i ≠ 0) (h : LocallyIsotropic a) :
    Isotropic a := by
  set d : ℚ := ∏ i, a i with hd
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => ha i
  have N0 : 2 * (d.num.natAbs * d.den) * ∏ i, (a i).num.natAbs * (a i).den ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero (Int.natAbs_ne_zero.2
      (Rat.num_ne_zero.2 hd0)) d.den_nz)) (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
    exact mul_ne_zero (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 (ha i))) (a i).den_nz
  obtain ⟨S, hS⟩ := exists_primes_finset N0
  have h2 : two ∈ S := (hS two).2 (by
    change 2 ∣ _
    rw [mul_assoc]
    exact dvd_mul_right 2 _)
  have hSd : ∀ p : Nat.Primes, p.1 ∣ d.num.natAbs * d.den → p ∈ S := fun p hp =>
    (hS p).2 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp _) _)
  have hSa : ∀ i (p : Nat.Primes), p ∉ S → ¬p.1 ∣ (a i).num.natAbs * (a i).den := fun i p hp h =>
    hp ((hS p).2 (dvd_mul_of_dvd_right (h.trans
      (Finset.dvd_prod_of_mem (fun i => (a i).num.natAbs * (a i).den) (Finset.mem_univ i))) _))
  have cast : ∀ (K : Type) [Field K] [CharZero K], ∀ i, (a i : K) ≠ 0 := fun K _ _ i =>
    Rat.cast_ne_zero.2 (ha i)
  have dcast : ∀ (K : Type) [Field K] [CharZero K], (d : K) = ∏ i, (a i : K) := fun K _ _ => by
    rw [hd, Rat.cast_prod]
  set c : Nat.Primes → ℤˣ := fun p => hasse fun i => (a i : ℚ_[p.1]) with hc
  set cr : ℤˣ := hasse fun i => (a i : ℝ) with hcr
  have hcS : ∀ p, p ∉ S → c p = 1 := by
    intro p hp
    have p2 : p.1 ≠ 2 := fun h => hp ((show p = two from Subtype.ext h) ▸ h2)
    obtain ⟨u, hu⟩ := hasse_eq_one_of_not_dvd ha fun i => hSa i p hp
    simp only [hc, ← hu]
    exact hasse_eq_one_of_units p2 u
  have hprod : (∏ p ∈ S, c p) * cr = 1 := prod_hasse_eq_one ha S h2 hSa
  have hw : ∀ p : Nat.Primes, ∃ w : ℚ_[p.1], w ≠ 0 ∧ c p = hilbert (d : ℚ_[p.1]) w := by
    intro p
    rcases Int.units_eq_one_or (c p) with h1 | h1
    · exact ⟨1, one_ne_zero, by rw [h1, hilbert_one_right]⟩
    have hns : ¬IsSquare (d : ℚ_[p.1]) := by
      intro hsq
      rw [dcast ℚ_[p.1]] at hsq
      have := (criterion p.1 (cast _)).1 (h.1 p) hsq
      rw [show hasse (fun i => (a i : ℚ_[p.1])) = c p from rfl, h1] at this
      exact absurd this (by decide)
    obtain ⟨w, hw0, hw⟩ := exists_hilbert_eq_neg_one (Rat.cast_ne_zero.2 hd0) hns
    exact ⟨w, hw0, by rw [h1, hilbert_comm, hw]⟩
  choose w hw0 hwc using hw
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, cr = hilbert (d : ℝ) ((σ : ℤ) : ℝ) := by
    have dr : (d : ℝ) ≠ 0 := Rat.cast_ne_zero.2 hd0
    rcases Int.units_eq_one_or cr with h1 | h1
    · exact ⟨1, by rw [h1, Units.val_one, Int.cast_one, hilbert_one_right]⟩
    refine ⟨-1, ?_⟩
    have neg : (d : ℝ) < 0 := by
      refine lt_of_le_of_ne (not_lt.1 fun hpos => ?_) dr
      rw [dcast ℝ] at hpos
      have := real_hasse_four (cast ℝ) h.2 hpos
      rw [show hasse (fun i => (a i : ℝ)) = cr from rfl, h1] at this
      exact absurd this (by decide)
    rw [h1, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      hilbert_real _ _ dr (neg_ne_zero.2 one_ne_zero), ite_eq_left ⟨neg, by norm_num⟩]
  obtain ⟨M, hM, -, hMc, hMr⟩ := exists_int_hilbert S h2 d hd0 hSd c cr hcS hprod w
    (fun p _ => hw0 p) (fun p _ => hwc p) σ hσ
  have M0 : (M : ℚ) ≠ 0 := Int.cast_ne_zero.2 fun h => by simp [h] at hM
  set f : Fin 4 → ℚ := fun i => (M : ℚ) * a i with hf
  have hf0 : ∀ i, f i ≠ 0 := fun i => mul_ne_zero M0 (ha i)
  have one : ∀ (K : Type) [Field K] [CharZero K] [BilinearHilbert K],
      (hasse fun i => (a i : K)) = hilbert (d : K) (M : K) → (hasse fun i => (f i : K)) = 1 := by
    intro K _ _ _ hk
    have MK : (M : K) ≠ 0 := by
      have := Rat.cast_ne_zero (α := K).2 M0
      rwa [Rat.cast_intCast] at this
    have e : (fun i => (f i : K)) = fun i => (M : K) * (a i : K) := by
      funext i
      rw [hf]
      push_cast
      rfl
    have m1 : (-1 : K) ^ ((4 + 1) / 2) = 1 := by norm_num
    rw [e, hasse_smul MK (cast K), ite_eq_left (by decide : Even 4), m1, one_mul, ← dcast K, hk,
      hilbert_comm (M : K), Int.units_mul_self]
  set g : Fin 5 → ℚ := Fin.cons (-1) f with hg
  have hg0 : ∀ i, g i ≠ 0 := fun i => by
    induction i using Fin.cases with
    | zero => exact neg_ne_zero.2 one_ne_zero
    | succ i => exact hf0 i
  have gcast : ∀ (K : Type) [Field K] [CharZero K],
      (fun i => (g i : K)) = Fin.cons (-1) fun i => (f i : K) := fun K _ _ => by
    funext i
    induction i using Fin.cases with
    | zero => simp [hg]
    | succ i => simp [hg]
  have gk : RatKOne g := by
    intro p
    have e1 := one ℚ_[p.1] (hMc p)
    unfold kInv
    rw [gcast, hasse_cons, Fin.prod_cons, e1, one_mul, neg_one_mul, Int.units_mul_self]
  have fR : Isotropic fun i => (f i : ℝ) := by
    have e : (fun i => (f i : ℝ)) = fun i => (M : ℝ) * (a i : ℝ) := by
      funext i
      rw [hf]
      push_cast
      rfl
    have MR : (M : ℝ) ≠ 0 := by exact_mod_cast M0
    rw [e, isotropic_smul MR]
    exact h.2
  have gR : Isotropic fun i => (g i : ℝ) := by
    obtain ⟨x, hx0, hx⟩ := fR
    refine ⟨Fin.cons 0 x, fun h0 => hx0 (funext fun i => ?_), ?_⟩
    · simpa using congrFun h0 i.succ
    · rw [gcast, Fin.sum_univ_succ]
      simp [hx]
  have giso := isotropic_five_of_kOne hg0 gk gR
  have rep : Represents f 1 := (isotropic_snoc_iff two_ne_zero hf0).1 giso
  obtain ⟨x, hx⟩ := rep
  obtain ⟨t, ht0, ct⟩ := exists_congr_cons hf0 one_ne_zero hx
  have local_t : ∀ (K : Type) [Field K] [CharZero K] [BilinearHilbert K],
      (hasse fun i => (f i : K)) = 1 → Isotropic fun i => (t i : K) := by
    intro K _ _ _ h1
    have c := ct.ratCast K
    have e : (fun i => (((Fin.cons 1 t : Fin 4 → ℚ) i : ℚ) : K)) =
        Fin.cons 1 fun i => (t i : K) := by
      funext i
      induction i using Fin.cases with
      | zero => simp
      | succ i => simp
    rw [e] at c
    have hfK : ∀ i, (f i : K) ≠ 0 := fun i => Rat.cast_ne_zero.2 (hf0 i)
    have htK : ∀ i, (t i : K) ≠ 0 := fun i => Rat.cast_ne_zero.2 (ht0 i)
    have hcK : ∀ i, (Fin.cons 1 fun i => (t i : K) : Fin 4 → K) i ≠ 0 := fun i => by
      induction i using Fin.cases with
      | zero => exact one_ne_zero
      | succ i => exact htK i
    have s := c.same (fun k hk => Nat.cast_ne_zero.2 hk) hfK hcK
    have e2 := s.hasse_eq
    rw [h1, hasse_cons, hilbert_one_right, mul_one] at e2
    exact (isotropic_three_iff_hasse htK).2 e2.symm
  have tloc : LocallyIsotropic t :=
    ⟨fun p => local_t _ (one _ (hMc p)), local_t _ (one _ hMr)⟩
  have tiso := hasse_minkowski_three ht0 tloc
  have fiso : Isotropic f := by
    refine ct.isotropic (fun i => ?_) ?_
    · induction i using Fin.cases with
      | zero => exact one_ne_zero
      | succ i => exact ht0 i
    · obtain ⟨y, hy0, hy⟩ := tiso
      refine ⟨Fin.cons 0 y, fun h0 => hy0 (funext fun i => ?_), ?_⟩
      · simpa using congrFun h0 i.succ
      · rw [Fin.sum_univ_succ]
        simp [hy]
  exact (isotropic_smul M0).1 fiso

theorem meyer_five {a : Fin 5 → ℚ} (ha : ∀ i, a i ≠ 0) (hR : Isotropic fun i => (a i : ℝ)) :
    Isotropic a := by
  obtain ⟨b, c, s, hsf, hsh, hc, hs, he⟩ := exists_normalized a ha
  have hbR : Isotropic fun i => (((b i : ℚ)) : ℝ) := (isotropic_cast_of_eq ℝ hc hs he).2 hR
  suffices Isotropic fun i => (b i : ℚ) by
    have h := (isotropic_cast_of_eq ℚ hc hs he).1 (by simpa only [Rat.cast_id] using this)
    simpa only [Rat.cast_id] using h
  have share : ∀ p : ℕ, p.Prime → (Finset.univ.filter fun i => (p : ℤ) ∣ b i).card ≤ 2 :=
    fun p pp => by
      have := hsh p pp
      omega
  have four : ∀ i, ¬(4 : ℤ) ∣ b i := fun i h => by
    have := hsf i 2 (by exact_mod_cast h)
    exact absurd this (by decide)
  obtain ⟨σ, hodd3, hodd4, hmod⟩ : ∃ σ : Equiv.Perm (Fin 5), Odd (b (σ 3)) ∧ Odd (b (σ 4)) ∧
      (4 : ℤ) ∣ b (σ 3) - b (σ 4) := by
    set O := Finset.univ.filter fun i => Odd (b i) with hO
    have hO3 : 2 < O.card := by
      have h2 := share 2 Nat.prime_two
      have e : O = Finset.univ \ Finset.univ.filter fun i => ((2 : ℕ) : ℤ) ∣ b i := by
        ext i
        simp [hO, ← Int.not_even_iff_odd, even_iff_two_dvd]
      rw [e, Finset.card_univ_sdiff, Fintype.card_fin]
      omega
    obtain ⟨i, hi, j, hj, hij, hm⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := O) (t := ({1, 3} : Finset ℤ)) (by rwa [Finset.card_pair (by decide)])
      (f := fun i => b i % 4) (fun i hi => by
        have o : Odd (b i) := (Finset.mem_filter.1 hi).2
        rw [Int.odd_iff] at o
        have : b i % 4 = 1 ∨ b i % 4 = 3 := by omega
        simpa using this)
    obtain ⟨σ, h3, h4⟩ : ∃ σ : Equiv.Perm (Fin 5), σ 3 = i ∧ σ 4 = j := by
      have key : ∀ i j : Fin 5, i ≠ j → ∃ σ : Equiv.Perm (Fin 5), σ 3 = i ∧ σ 4 = j := by
        decide
      exact key i j hij
    refine ⟨σ, h3 ▸ (Finset.mem_filter.1 hi).2, h4 ▸ (Finset.mem_filter.1 hj).2, ?_⟩
    rw [h3, h4]
    have hm' : b i % 4 = b j % 4 := hm
    omega
  set g : Fin 3 → ℤ := fun i => b (σ (Fin.castAdd 2 i)) with hg
  set k : Fin 2 → ℤ := fun i => -b (σ (Fin.natAdd 3 i)) with hk
  have gb : ∀ i, g i ≠ 0 := fun i => (hsf _).ne_zero
  have kb : ∀ i, k i ≠ 0 := fun i => neg_ne_zero.2 (hsf _).ne_zero
  have split : ∀ (K : Type) [Field K] (x : Fin 3 → K) (y : Fin 2 → K) (f : Fin 5 → K),
      ∑ i, f (σ i) * (Fin.append x y i) ^ 2 =
        ∑ i, f (σ (Fin.castAdd 2 i)) * x i ^ 2 + ∑ i, f (σ (Fin.natAdd 3 i)) * y i ^ 2 := by
    intro K _ x y f
    rw [Fin.sum_univ_add (a := 3) (b := 2)]
    simp only [Fin.append_left, Fin.append_right]
  have gq : ∀ i, (g i : ℚ) ≠ 0 := fun i => Int.cast_ne_zero.2 (gb i)
  have kq : ∀ i, (k i : ℚ) ≠ 0 := fun i => Int.cast_ne_zero.2 (kb i)
  have gK : ∀ (K : Type) [Field K] [CharZero K], ∀ i, (g i : K) ≠ 0 := fun K _ _ i =>
    Int.cast_ne_zero.2 (gb i)
  have kK : ∀ (K : Type) [Field K] [CharZero K], ∀ i, (k i : K) ≠ 0 := fun K _ _ i =>
    Int.cast_ne_zero.2 (kb i)
  have kform : ∀ (K : Type) [Field K], (fun i => (k i : K)) = ![(k 0 : K), (k 1 : K)] :=
    fun K _ => by
      funext i
      fin_cases i <;> rfl
  have pk : ∀ p : Nat.Primes, ∃ N : ℚ_[p.1], N ≠ 0 ∧ Represents (fun i => (g i : ℚ_[p.1])) N ∧
      Represents (fun i => (k i : ℚ_[p.1])) N := by
    intro p
    have pp := p.2
    have single : ∀ {m : ℕ} (f : Fin m → ℚ_[p.1]) (j : Fin m), Represents f (f j) := by
      intro m f j
      refine ⟨Pi.single j 1, ?_⟩
      rw [Finset.sum_eq_single j]
      · rw [Pi.single_eq_same, one_pow, mul_one]
      · exact fun i _ h => by rw [Pi.single_eq_of_ne h, zero_pow two_ne_zero, mul_zero]
      · exact fun h => (h (Finset.mem_univ _)).elim
    by_cases p2 : p.1 = 2
    · have hp2 : p = two := Subtype.ext p2
      subst hp2
      change ∃ N : ℚ_[2], N ≠ 0 ∧ Represents (fun i => (g i : ℚ_[2])) N ∧
        Represents (fun i => (k i : ℚ_[2])) N
      have k0 : Odd (k 0) := hodd3.neg
      have k1 : Odd (k 1) := hodd4.neg
      have k01 : (4 : ℤ) ∣ k 0 - k 1 := by
        have e : k 0 - k 1 = -(b (σ 3) - b (σ 4)) := by
          change -b (σ 3) - -b (σ 4) = _
          ring
        rw [e]
        exact hmod.neg_right
      have oddg : ∃ i, Odd (g i) := by
        by_contra hcon
        simp only [not_exists, Int.not_odd_iff_even, even_iff_two_dvd] at hcon
        have sub : ({σ 0, σ 1, σ 2} : Finset (Fin 5)) ⊆
            Finset.univ.filter fun i => ((2 : ℕ) : ℤ) ∣ b i := by
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rcases hi with rfl | rfl | rfl
          exacts [hcon 0, hcon 1, hcon 2]
        have c3 : ({σ 0, σ 1, σ 2} : Finset (Fin 5)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [σ.injective.eq_iff]),
            Finset.card_pair (σ.injective.ne (by decide))]
        have := Finset.card_le_card sub
        have := share 2 Nat.prime_two
        omega
      obtain ⟨z, t, hzt, ht4⟩ : ∃ (z : Fin 3 → ℤ) (t : ℤ), ∑ i, g i * z i ^ 2 = t ∧
          (4 : ℤ) ∣ t - k 0 := by
        have key : ∀ g0 g1 g2 h : ZMod 4, (h = 1 ∨ h = 3) → g0 ≠ 0 → g1 ≠ 0 → g2 ≠ 0 →
            (g0 = 1 ∨ g0 = 3 ∨ g1 = 1 ∨ g1 = 3 ∨ g2 = 1 ∨ g2 = 3) →
            ∃ x ∈ [(0 : ZMod 4), 1], ∃ y ∈ [(0 : ZMod 4), 1], ∃ w ∈ [(0 : ZMod 4), 1],
              g0 * x + g1 * y + g2 * w = h := by decide
        have red : ∀ n : ℤ, Odd n → (n : ZMod 4) = 1 ∨ (n : ZMod 4) = 3 := by
          intro n hn
          rw [Int.odd_iff] at hn
          have h4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
          have e : (n : ZMod 4) = ((n % 4 : ℤ) : ZMod 4) := (ZMod.intCast_mod n 4).symm
          rcases h4 with h | h <;> rw [e, h]
          exacts [Or.inl rfl, Or.inr rfl]
        have ne : ∀ i, (g i : ZMod 4) ≠ 0 := fun i h =>
          four _ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1 h)
        have some : (g 0 : ZMod 4) = 1 ∨ (g 0 : ZMod 4) = 3 ∨ (g 1 : ZMod 4) = 1 ∨
            (g 1 : ZMod 4) = 3 ∨ (g 2 : ZMod 4) = 1 ∨ (g 2 : ZMod 4) = 3 := by
          obtain ⟨i, hi⟩ := oddg
          have h := red _ hi
          fin_cases i
          exacts [h.elim Or.inl fun h => Or.inr (Or.inl h),
            h.elim (fun h => Or.inr (Or.inr (Or.inl h)))
              fun h => Or.inr (Or.inr (Or.inr (Or.inl h))),
            h.elim (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
              fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))]
        obtain ⟨x, hx, y, hy, w, hw, e⟩ := key _ _ _ _ (red _ k0) (ne 0) (ne 1) (ne 2) some
        have lift : ∀ x : ZMod 4, x ∈ [(0 : ZMod 4), 1] → ∃ n : ℤ, ((n ^ 2 : ℤ) : ZMod 4) = x := by
          intro x hx
          rcases List.mem_pair.1 hx with rfl | rfl
          exacts [⟨0, by simp⟩, ⟨1, by simp⟩]
        obtain ⟨x', hx'⟩ := lift x hx
        obtain ⟨y', hy'⟩ := lift y hy
        obtain ⟨w', hw'⟩ := lift w hw
        refine ⟨![x', y', w'], _, rfl, ?_⟩
        refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1 ?_
        rw [Int.cast_sub, sub_eq_zero, Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]
        rw [Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_mul, hx', hy', hw']
        exact e
      have tk1 : (4 : ℤ) ∣ t - k 1 := by
        have e : t - k 1 = (t - k 0) + (k 0 - k 1) := by ring
        rw [e]
        exact dvd_add ht4 k01
      have odd_t : Odd t := by
        rw [Int.odd_iff]
        rw [Int.odd_iff] at k0
        omega
      have t0 : (t : ℚ_[2]) ≠ 0 := Int.cast_ne_zero.2 fun h => by
        rw [h] at odd_t
        exact Int.not_odd_zero odd_t
      refine ⟨t, t0, ⟨fun i => (z i : ℚ_[2]), ?_⟩, ?_⟩
      · rw [← hzt]
        push_cast
        rfl
      have unit : ∀ n : ℤ, Odd n → ∃ u : ℤ_[2]ˣ, (u : ℤ_[2]) = (n : ℤ_[2]) := by
        intro n hn
        have : IsUnit (n : ℤ_[2]) := isUnit_intCast_of_not_dvd (by
          rw [Int.odd_iff] at hn
          omega)
        exact ⟨this.unit, this.unit_spec⟩
      obtain ⟨u0, hu0⟩ := unit _ k0
      obtain ⟨u1, hu1⟩ := unit _ k1
      obtain ⟨ut, hut⟩ := unit _ odd_t
      have ratio : ∀ (u : ℤ_[2]ˣ) (n : ℤ), (u : ℤ_[2]) = (n : ℤ_[2]) → (4 : ℤ) ∣ t - n →
          (res8 (u * ut⁻¹) : ZMod 8) = 1 ∨ (res8 (u * ut⁻¹) : ZMod 8) = 5 := by
        intro u n hu h4
        have e : (res8 (u * ut⁻¹) : ZMod 8) * (t : ZMod 8) = (n : ZMod 8) := by
          have h : ((u * ut⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * (t : ℤ_[2]) = (n : ℤ_[2]) := by
            rw [← hut, ← Units.val_mul, inv_mul_cancel_right, hu]
          have := congrArg red8 h
          rwa [map_mul, ← coe_res8, map_intCast, map_intCast] at this
        have key : ∀ (r : (ZMod 8)ˣ) (x y : ZMod 8), (r : ZMod 8) * x = y →
            (x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7) → (x - y = 0 ∨ x - y = 4) →
            (r : ZMod 8) = 1 ∨ (r : ZMod 8) = 5 := by decide
        have hx : (t : ZMod 8) = 1 ∨ (t : ZMod 8) = 3 ∨ (t : ZMod 8) = 5 ∨ (t : ZMod 8) = 7 := by
          have e : (t : ZMod 8) = ((t % 8 : ℤ) : ZMod 8) := (ZMod.intCast_mod t 8).symm
          have o := Int.odd_iff.1 odd_t
          have : t % 8 = 1 ∨ t % 8 = 3 ∨ t % 8 = 5 ∨ t % 8 = 7 := by omega
          rcases this with h | h | h | h <;> rw [e, h]
          exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
            Or.inr (Or.inr (Or.inr rfl))]
        have hxy : (t : ZMod 8) - (n : ZMod 8) = 0 ∨ (t : ZMod 8) - (n : ZMod 8) = 4 := by
          rw [← Int.cast_sub]
          have e : ((t - n : ℤ) : ZMod 8) = (((t - n) % 8 : ℤ) : ZMod 8) :=
            (ZMod.intCast_mod _ 8).symm
          have : (t - n) % 8 = 0 ∨ (t - n) % 8 = 4 := by omega
          rcases this with h | h <;> rw [e, h]
          exacts [Or.inl rfl, Or.inr rfl]
        exact key _ _ _ e hx hxy
      have r0 := ratio u0 _ hu0 ht4
      have r1 := ratio u1 _ hu1 tk1
      have sol : Solvable (((u0 * ut⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2])
          (((u1 * ut⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) := by
        refine (solvable_two_units _ _).2 fun h => ?_
        have key : ∀ x : ZMod 8, x = 1 ∨ x = 5 → ¬(x = 3 ∨ x = 7) := by decide
        exact key _ r0 h.1
      obtain ⟨x, y, hxy⟩ := sol
      have val : ∀ (u : ℤ_[2]ˣ) (n : ℤ), (u : ℤ_[2]) = (n : ℤ_[2]) →
          (((u * ut⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) * (t : ℚ_[2]) = (n : ℚ_[2]) := by
        intro u n hu
        have h : ((u * ut⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * (t : ℤ_[2]) = (n : ℤ_[2]) := by
          rw [← hut, ← Units.val_mul, inv_mul_cancel_right, hu]
        have := congrArg PadicInt.Coe.ringHom h
        rwa [map_mul, map_intCast, map_intCast] at this
      refine ⟨![x, y], ?_⟩
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [← val u0 _ hu0, ← val u1 _ hu1]
      linear_combination (t : ℚ_[2]) * hxy
    · have nd : ∀ n : ℤ, ¬((p.1 : ℤ)) ∣ n → ∃ u : ℤ_[p.1]ˣ,
          ((u : ℤ_[p.1]) : ℚ_[p.1]) = (n : ℚ_[p.1]) := by
        intro n hn
        have h := isUnit_intCast_of_not_dvd hn
        exact ⟨h.unit, by rw [h.unit_spec, PadicInt.coe_intCast]⟩
      have count : ∀ (I : Finset (Fin 5)), (∀ i ∈ I, ((p.1 : ℤ)) ∣ b i) → I.card ≤ 2 :=
        fun I hI => (Finset.card_le_card fun i hi => Finset.mem_filter.2
          ⟨Finset.mem_univ _, hI i hi⟩).trans (share p.1 pp)
      have universal : (∀ i, ¬((p.1 : ℤ)) ∣ g i) → ∀ N : ℚ_[p.1],
          Represents (fun i => (g i : ℚ_[p.1])) N := by
        intro h N
        choose u hu using fun i => nd _ (h i)
        have e : (fun i => (g i : ℚ_[p.1])) = fun i => ((u i : ℤ_[p.1]) : ℚ_[p.1]) :=
          funext fun i => (hu i).symm
        refine isotropic_represents two_ne_zero (gK _) ?_ N
        have h3 : (fun i => ((u i : ℤ_[p.1]) : ℚ_[p.1])) =
            ![((u 0 : ℤ_[p.1]) : ℚ_[p.1]), ((u 1 : ℤ_[p.1]) : ℚ_[p.1]),
              ((u 2 : ℤ_[p.1]) : ℚ_[p.1])] := by
          funext i
          fin_cases i <;> rfl
        rw [e, h3, isotropic_three two_ne_zero (coe_unit_ne_zero _) (coe_unit_ne_zero _)
          (coe_unit_ne_zero _)]
        have := solvable_units p2 (-(u 0 * u 1)) (-(u 1 * u 2))
        simpa using this
      have binary : (∀ i, ¬((p.1 : ℤ)) ∣ k i) → ∀ j : Fin 3, ¬((p.1 : ℤ)) ∣ g j →
          Represents (fun i => (k i : ℚ_[p.1])) (g j : ℚ_[p.1]) := by
        intro hk' j hj
        choose u hu using fun i => nd _ (hk' i)
        obtain ⟨v, hv⟩ := nd _ hj
        have sol := solvable_units p2 (u 0 * v⁻¹) (u 1 * v⁻¹)
        obtain ⟨x, y, hxy⟩ := sol
        have val : ∀ i, (((u i * v⁻¹ : ℤ_[p.1]ˣ) : ℤ_[p.1]) : ℚ_[p.1]) *
            ((v : ℤ_[p.1]) : ℚ_[p.1]) = ((u i : ℤ_[p.1]) : ℚ_[p.1]) := fun i => by
          rw [← PadicInt.coe_mul, ← Units.val_mul, inv_mul_cancel_right]
        refine ⟨![x, y], ?_⟩
        rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [← hu 0, ← hu 1, ← hv, ← val 0, ← val 1]
        linear_combination ((v : ℤ_[p.1]) : ℚ_[p.1]) * hxy
      have kg : ∀ j : Fin 2, ¬((p.1 : ℤ)) ∣ k j → (∃ j', j' ≠ j ∧ ((p.1 : ℤ)) ∣ k j') →
          Represents (fun i => (g i : ℚ_[p.1])) (k j : ℚ_[p.1]) := by
        intro j hj ⟨j', hj', hd⟩
        by_cases h0 : ∀ i, ¬((p.1 : ℤ)) ∣ g i
        · exact universal h0 _
        simp only [not_forall, not_not] at h0
        obtain ⟨i, hi⟩ := h0
        have only : ∀ i' , i' ≠ i → ¬((p.1 : ℤ)) ∣ g i' := by
          intro i' hi' h
          have ne1 : ∀ x y : Fin 3, x ≠ y → σ (Fin.castAdd 2 x) ≠ σ (Fin.castAdd 2 y) :=
            fun x y hxy => σ.injective.ne fun e => hxy (Fin.castAdd_injective 3 2 e)
          have ne2 : ∀ (x : Fin 3) (y : Fin 2), σ (Fin.castAdd 2 x) ≠ σ (Fin.natAdd 3 y) :=
            fun x y => σ.injective.ne fun e => by
              have := congrArg Fin.val e
              simp at this
              omega
          have := count {σ (Fin.castAdd 2 i), σ (Fin.castAdd 2 i'), σ (Fin.natAdd 3 j')}
            (fun t ht => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with rfl | rfl | rfl
              exacts [hi, h, dvd_neg.1 hd])
          rw [Finset.card_insert_of_notMem, Finset.card_pair (ne2 _ _)] at this
          · omega
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨ne1 _ _ hi'.symm, ne2 _ _⟩
        have form : (fun i => (g i : ℚ_[p.1])) = ![(g 0 : ℚ_[p.1]), (g 1 : ℚ_[p.1]),
            (g 2 : ℚ_[p.1])] := by
          funext i
          fin_cases i <;> rfl
        have hnz : ∀ n : ℤ, n ≠ 0 → (n : ℚ_[p.1]) ≠ 0 := fun n h => Int.cast_ne_zero.2 h
        have N0 : (k j : ℚ_[p.1]) ≠ 0 := kK _ j
        have rep := isotropic_snoc_iff (two_ne_zero' ℚ_[p.1]) (gK ℚ_[p.1])
          (c := (k j : ℚ_[p.1]))
        rw [← rep]
        have crit := criterion p.1 (a := Fin.cons (-(k j : ℚ_[p.1])) fun i => (g i : ℚ_[p.1]))
          (fun t => by
            induction t using Fin.cases with
            | zero => exact neg_ne_zero.2 N0
            | succ t => exact gK _ t)
        refine crit.2 fun hsq => ?_
        refine absurd hsq (not_isSquare_of_odd_valuation (Finset.prod_ne_zero_iff.2 fun t _ => by
          induction t using Fin.cases with
          | zero => exact neg_ne_zero.2 N0
          | succ t => exact gK _ t) ?_)
        obtain ⟨d, hd'⟩ := hi
        have dnd : ¬((p.1 : ℤ)) ∣ d := fun ⟨e, he'⟩ => by
          have hpz : Prime (p.1 : ℤ) := Nat.prime_iff_prime_int.1 pp
          have sq : (p.1 : ℤ) * p.1 ∣ g i := ⟨e, by rw [hd', he']; ring⟩
          exact hpz.not_isUnit ((hsf (σ (Fin.castAdd 2 i))) _ sq)
        have vg : ∀ t, ((g t : ℚ_[p.1])).valuation = if t = i then 1 else 0 := by
          intro t
          split_ifs with h
          · have e : (g t : ℚ_[p.1]) = (p.1 : ℚ_[p.1]) * (d : ℚ_[p.1]) := by
              rw [h, hd', Int.cast_mul, Int.cast_natCast]
            obtain ⟨u, hu⟩ := nd _ dnd
            rw [e, Padic.valuation_mul natCast_prime_ne_zero
              (by rw [← hu]; exact coe_unit_ne_zero _), Padic.valuation_p, ← hu,
              valuation_coe_unit, add_zero]
          · obtain ⟨u, hu⟩ := nd _ (only t h)
            rw [← hu, valuation_coe_unit]
        have vk : (-(k j : ℚ_[p.1])).valuation = 0 := by
          obtain ⟨u, hu⟩ := nd _ (dvd_neg.not.2 hj)
          rw [← Int.cast_neg, ← hu, valuation_coe_unit]
        have vmul : ∀ (f : Fin 3 → ℚ_[p.1]), (∀ t, f t ≠ 0) →
            (∏ t, f t).valuation = ∑ t, (f t).valuation := by
          intro f hf
          rw [Fin.prod_univ_three, Fin.sum_univ_three,
            Padic.valuation_mul (mul_ne_zero (hf 0) (hf 1)) (hf 2),
            Padic.valuation_mul (hf 0) (hf 1)]
        rw [Fin.prod_cons, Padic.valuation_mul (neg_ne_zero.2 N0)
          (Finset.prod_ne_zero_iff.2 fun t _ => gK _ t), vk, vmul _ (gK _), zero_add]
        simp only [vg, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rfl
      by_cases h0 : ((p.1 : ℤ)) ∣ k 0
      · by_cases h1 : ((p.1 : ℤ)) ∣ k 1
        · have ug : ∀ i, ¬((p.1 : ℤ)) ∣ g i := fun i h => by
            have ne : ∀ (x : Fin 3) (y : Fin 2), σ (Fin.castAdd 2 x) ≠ σ (Fin.natAdd 3 y) :=
              fun x y => σ.injective.ne fun e => by
                have := congrArg Fin.val e
                simp at this
                omega
            have := count {σ (Fin.castAdd 2 i), σ (Fin.natAdd 3 (0 : Fin 2)),
              σ (Fin.natAdd 3 (1 : Fin 2))}
              (fun t ht => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl | rfl
                exacts [h, dvd_neg.1 h0, dvd_neg.1 h1])
            rw [Finset.card_insert_of_notMem, Finset.card_pair (σ.injective.ne (by decide))] at this
            · omega
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨ne _ _, ne _ _⟩
          exact ⟨k 0, kK _ 0, universal ug _, single (fun i => (k i : ℚ_[p.1])) 0⟩
        · exact ⟨k 1, kK _ 1, kg 1 h1 ⟨0, by decide, h0⟩, single (fun i => (k i : ℚ_[p.1])) 1⟩
      · by_cases h1 : ((p.1 : ℤ)) ∣ k 1
        · exact ⟨k 0, kK _ 0, kg 0 h0 ⟨1, by decide, h1⟩, single (fun i => (k i : ℚ_[p.1])) 0⟩
        have uk : ∀ i, ¬((p.1 : ℤ)) ∣ k i := fun i => by
          fin_cases i
          exacts [h0, h1]
        obtain ⟨j, hj⟩ : ∃ j, ¬((p.1 : ℤ)) ∣ g j := by
          by_contra! hcon
          have ne : ∀ x y : Fin 3, x ≠ y → σ (Fin.castAdd 2 x) ≠ σ (Fin.castAdd 2 y) :=
            fun x y hxy => σ.injective.ne fun e => hxy (Fin.castAdd_injective 3 2 e)
          have := count {σ (Fin.castAdd 2 0), σ (Fin.castAdd 2 1), σ (Fin.castAdd 2 2)}
            (fun t ht => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with rfl | rfl | rfl
              exacts [hcon 0, hcon 1, hcon 2])
          rw [Finset.card_insert_of_notMem, Finset.card_pair (ne 1 2 (by decide))] at this
          · omega
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨ne 0 1 (by decide), ne 0 2 (by decide)⟩
        exact ⟨g j, gK _ j, single (fun i => (g i : ℚ_[p.1])) j, binary uk j hj⟩
  choose N hN0 hNg hNk using pk
  have indefinite : ∃ τ : ℤˣ, Represents (fun i => (g i : ℝ)) ((τ : ℤ) : ℝ) ∧
      Represents (fun i => (k i : ℝ)) ((τ : ℤ) : ℝ) := by
    have rep : ∀ {m : ℕ} (f : Fin m → ℤ) (j : Fin m) (τ : ℤ), 0 < τ * f j →
        Represents (fun i => (f i : ℝ)) (τ : ℝ) := by
      intro m f j τ h
      have h' : (0 : ℝ) < τ * f j := by exact_mod_cast h
      have fj : (f j : ℝ) ≠ 0 := right_ne_zero_of_mul h'.ne'
      have pos : (0 : ℝ) ≤ τ / f j := by
        have e : (τ : ℝ) / f j = τ * f j / (f j) ^ 2 := by field_simp
        rw [e]
        exact div_nonneg h'.le (sq_nonneg _)
      refine ⟨Pi.single j (√((τ : ℝ) / f j)), ?_⟩
      rw [Finset.sum_eq_single j]
      · rw [Pi.single_eq_same, Real.sq_sqrt pos, mul_div_cancel₀ _ fj]
      · exact fun i _ h => by rw [Pi.single_eq_of_ne h, zero_pow two_ne_zero, mul_zero]
      · exact fun h => (h (Finset.mem_univ _)).elim
    by_cases hpos : (∃ i, 0 < g i) ∧ ∃ i, 0 < k i
    · obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hpos
      exact ⟨1, rep g i _ (by simpa using hi), rep k j _ (by simpa using hj)⟩
    by_cases hneg : (∃ i, g i < 0) ∧ ∃ i, k i < 0
    · obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hneg
      exact ⟨-1, rep g i _ (by simpa using hi), rep k j _ (by simpa using hj)⟩
    exfalso
    have definite : (∀ i, 0 < b (σ i)) ∨ ∀ i, b (σ i) < 0 := by
      have ng : ∀ i, g i ≠ 0 := gb
      have split5 : ∀ (P : Fin 5 → Prop), (∀ i : Fin 3, P (Fin.castAdd 2 i)) →
          (∀ i : Fin 2, P (Fin.natAdd 3 i)) → ∀ i, P i := fun P h1 h2 i =>
        Fin.addCases (m := 3) (n := 2) (motive := P) h1 h2 i
      by_cases gp : ∃ i, 0 < g i
      · have kn : ∀ i, k i < 0 := fun i =>
          lt_of_le_of_ne (not_lt.1 fun h => hpos ⟨gp, i, h⟩) (kb i)
        have gp' : ∀ i, 0 < g i := fun i =>
          lt_of_le_of_ne (not_lt.1 fun h => hneg ⟨⟨i, h⟩, 0, kn 0⟩) (gb i).symm
        refine Or.inl (split5 _ gp' fun i => ?_)
        have := kn i
        simp only [hk] at this
        omega
      · have gn : ∀ i, g i < 0 := fun i =>
          lt_of_le_of_ne (not_lt.1 fun h => gp ⟨i, h⟩) (gb i)
        have kp : ∀ i, 0 < k i := fun i =>
          lt_of_le_of_ne (not_lt.1 fun h => hneg ⟨⟨0, gn 0⟩, i, h⟩) (kb i).symm
        refine Or.inr (split5 _ gn fun i => ?_)
        have := kp i
        simp only [hk] at this
        omega
    obtain ⟨x, hx0, hx⟩ := hbR
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hx0
    have def' : (∀ i, 0 < b i) ∨ ∀ i, b i < 0 := by
      rcases definite with h | h
      · exact Or.inl fun i => by simpa using h (σ.symm i)
      · exact Or.inr fun i => by simpa using h (σ.symm i)
    have contra : ∀ τ : ℝ, (∀ i, 0 < τ * (((b i : ℚ)) : ℝ)) → False := by
      intro τ h
      have := Finset.sum_pos' (fun i (_ : i ∈ Finset.univ) =>
        mul_nonneg (h i).le (sq_nonneg (x i)))
        ⟨j, Finset.mem_univ j, mul_pos (h j) (pow_two_pos_of_ne_zero hj)⟩
      simp only [mul_assoc, ← Finset.mul_sum, hx, mul_zero, lt_self_iff_false] at this
    rcases def' with h | h
    · exact contra 1 fun i => by
        rw [one_mul, Rat.cast_intCast]
        exact_mod_cast h i
    · exact contra (-1) fun i => by
        rw [neg_one_mul, Rat.cast_intCast, Left.neg_pos_iff]
        exact_mod_cast h i
  obtain ⟨τ, τg, τk⟩ := indefinite
  set δ : ℚ := -((k 0 : ℚ) * (k 1 : ℚ)) with hδ
  have δ0 : δ ≠ 0 := neg_ne_zero.2 (mul_ne_zero (kq 0) (kq 1))
  have N0 : 2 * (δ.num.natAbs * δ.den) * ∏ i, (b i).natAbs ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero (Int.natAbs_ne_zero.2
      (Rat.num_ne_zero.2 δ0)) δ.den_nz)) (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
    exact Int.natAbs_ne_zero.2 (hsf i).ne_zero
  obtain ⟨S, hS⟩ := exists_primes_finset N0
  have h2 : two ∈ S := (hS two).2 (by
    change 2 ∣ _
    rw [mul_assoc]
    exact dvd_mul_right 2 _)
  have hSδ : ∀ p : Nat.Primes, p.1 ∣ δ.num.natAbs * δ.den → p ∈ S := fun p hp =>
    (hS p).2 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp _) _)
  have out : ∀ p : Nat.Primes, p ∉ S → ∀ i, ¬((p.1 : ℤ)) ∣ b i := fun p hp i h =>
    hp ((hS p).2 (dvd_mul_of_dvd_right ((Int.natCast_dvd.1 h).trans
      (Finset.dvd_prod_of_mem (fun i => (b i).natAbs) (Finset.mem_univ i))) _))
  have ndk : ∀ p : Nat.Primes, p ∉ S → ∀ i,
      ¬p.1 ∣ ((k i : ℚ)).num.natAbs * ((k i : ℚ)).den := by
    intro p hp i h
    rw [Rat.num_intCast, Rat.den_intCast, mul_one] at h
    exact out p hp _ (dvd_neg.1 (Int.natCast_dvd.2 h))
  set c' : Nat.Primes → ℤˣ := fun p => hasse fun i => (k i : ℚ_[p.1]) with hc'
  set cr : ℤˣ := hasse fun i => (k i : ℝ) with hcr
  have kcast : ∀ (K : Type) [Field K] [CharZero K],
      (fun i => (((k i : ℚ)) : K)) = fun i => (k i : K) := fun K _ _ =>
    funext fun i => Rat.cast_intCast _
  have hcS : ∀ p, p ∉ S → c' p = 1 := by
    intro p hp
    have p2 : p.1 ≠ 2 := fun h => hp ((show p = two from Subtype.ext h) ▸ h2)
    obtain ⟨u, hu⟩ := hasse_eq_one_of_not_dvd kq (ndk p hp)
    have hu' : (fun i => ((u i : ℤ_[p.1]) : ℚ_[p.1])) = fun i => (k i : ℚ_[p.1]) :=
      funext fun i => by rw [hu, Rat.cast_intCast]
    simp only [hc', ← hu']
    exact hasse_eq_one_of_units p2 u
  have hprod : (∏ p ∈ S, c' p) * cr = 1 := by
    have h := prod_hasse_eq_one kq S h2 fun i p hp => ndk p hp i
    simpa only [kcast] using h
  have δcast : ∀ (K : Type) [Field K] [CharZero K], (δ : K) = -((k 0 : K) * (k 1 : K)) :=
    fun K _ _ => by
      rw [hδ]
      push_cast
      rfl
  have crit : ∀ (K : Type) [Field K] [CharZero K] [BilinearHilbert K] (N : K), N ≠ 0 →
      (Represents (fun i => (k i : K)) N ↔
        (hasse fun i => (k i : K)) = hilbert (δ : K) (-N)) := by
    intro K _ _ _ N hN
    rw [δcast, kform]
    exact represents_binary (kK K 0) (kK K 1) hN
  obtain ⟨M', hM', hsq, hMc, hMr⟩ := exists_int_hilbert S h2 δ δ0 hSδ c' cr hcS hprod
    (fun p => -N p) (fun p _ => neg_ne_zero.2 (hN0 p))
    (fun p _ => (crit ℚ_[p.1] (N p) (hN0 p)).1 (hNk p)) (-τ) (by
      have τ0 : (((τ : ℤ)) : ℝ) ≠ 0 := Int.cast_ne_zero.2 τ.ne_zero
      have := (crit ℝ _ τ0).1 τk
      rwa [show ((((-τ : ℤˣ)) : ℤ) : ℝ) = -(((τ : ℤ)) : ℝ) by
        rw [Units.val_neg, Int.cast_neg]])
  set M : ℤ := -M' with hM
  have Mτ : 0 < (τ : ℤ) * M := by
    rw [hM, mul_neg, ← neg_mul, ← Units.val_neg]
    exact hM'
  have M0 : M ≠ 0 := fun h => by rw [h, mul_zero] at Mτ; exact lt_irrefl _ Mτ
  have MQ : (M : ℚ) ≠ 0 := Int.cast_ne_zero.2 M0
  have MK : ∀ (K : Type) [Field K] [CharZero K], (M : K) ≠ 0 := fun K _ _ =>
    Int.cast_ne_zero.2 M0
  have negM : ∀ (K : Type) [Field K], -(M : K) = (M' : K) := fun K _ => by
    rw [hM, Int.cast_neg, neg_neg]
  have kM : ∀ (p : Nat.Primes), Represents (fun i => (k i : ℚ_[p.1])) (M : ℚ_[p.1]) := fun p => by
    rw [crit _ _ (MK _), negM]
    exact hMc p
  have kMr : Represents (fun i => (k i : ℝ)) (M : ℝ) := by
    rw [crit _ _ (MK _), negM]
    exact hMr
  have gM : ∀ (p : Nat.Primes), Represents (fun i => (g i : ℚ_[p.1])) (M : ℚ_[p.1]) := by
    intro p
    by_cases hp : p ∈ S
    · obtain ⟨r, hr⟩ := hsq p hp
      have e : (M : ℚ_[p.1]) = N p * r ^ 2 := by
        have h : (M' : ℚ_[p.1]) = -N p * (r * r) := by
          rw [← hr, mul_div_cancel₀ _ (neg_ne_zero.2 (hN0 p))]
        rw [hM, Int.cast_neg, h]
        ring
      obtain ⟨x, hx⟩ := hNg p
      refine ⟨fun i => r * x i, ?_⟩
      rw [e, ← hx, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    have p2 : p.1 ≠ 2 := fun h => hp ((show p = two from Subtype.ext h) ▸ h2)
    have units : ∀ i, IsUnit (g i : ℤ_[p.1]) := fun i => isUnit_intCast_of_not_dvd (out p hp _)
    have val : ∀ i, (((units i).unit : ℤ_[p.1]) : ℚ_[p.1]) = (g i : ℚ_[p.1]) := fun i => by
      rw [IsUnit.unit_spec, PadicInt.coe_intCast]
    refine isotropic_represents two_ne_zero (gK _) ?_ _
    have h3 : (fun i => (g i : ℚ_[p.1])) = ![(((units 0).unit : ℤ_[p.1]) : ℚ_[p.1]),
        (((units 1).unit : ℤ_[p.1]) : ℚ_[p.1]), (((units 2).unit : ℤ_[p.1]) : ℚ_[p.1])] := by
      funext i
      fin_cases i <;> exact (val _).symm
    rw [h3, isotropic_three two_ne_zero (coe_unit_ne_zero _) (coe_unit_ne_zero _)
      (coe_unit_ne_zero _)]
    have := solvable_units p2 (-((units 0).unit * (units 1).unit))
      (-((units 1).unit * (units 2).unit))
    simpa using this
  have gMr : Represents (fun i => (g i : ℝ)) (M : ℝ) := by
    obtain ⟨x, hx⟩ := τg
    have pos : (0 : ℝ) ≤ M / (τ : ℤ) := by
      have h : (0 : ℝ) < (τ : ℤ) * M := by exact_mod_cast Mτ
      rcases Int.units_eq_one_or τ with h' | h' <;> rw [h'] at h ⊢ <;>
        simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, div_one,
          neg_mul, div_neg] at h ⊢ <;> exact h.le
    have τ0 : (((τ : ℤ)) : ℝ) ≠ 0 := Int.cast_ne_zero.2 τ.ne_zero
    refine ⟨fun i => √(M / (τ : ℤ)) * x i, ?_⟩
    have e : ∑ i, (g i : ℝ) * (√(M / (τ : ℤ)) * x i) ^ 2 =
        √(M / (τ : ℤ)) ^ 2 * ∑ i, (g i : ℝ) * x i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, hx, Real.sq_sqrt pos, div_mul_cancel₀ _ τ0]
  have glue : ∀ {m : ℕ} (f : Fin m → ℤ), (∀ i, (f i : ℚ) ≠ 0) →
      (∀ p : Nat.Primes, Represents (fun i => (f i : ℚ_[p.1])) (M : ℚ_[p.1])) →
      Represents (fun i => (f i : ℝ)) (M : ℝ) →
      LocallyIsotropic (Fin.cons (-(M : ℚ)) fun i => (f i : ℚ)) := by
    intro m f hf h1 h3
    have one : ∀ (K : Type) [Field K] [CharZero K], Represents (fun i => (f i : K)) (M : K) →
        Isotropic fun i => (((Fin.cons (-(M : ℚ)) (fun i => (f i : ℚ)) : Fin (m + 1) → ℚ) i :
          ℚ) : K) := by
      intro K _ _ h
      have e : (fun i => (((Fin.cons (-(M : ℚ)) (fun i => (f i : ℚ)) : Fin (m + 1) → ℚ) i : ℚ) :
          K)) = Fin.cons (-(M : K)) fun i => (f i : K) := by
        funext i
        induction i using Fin.cases with
        | zero => simp
        | succ i => simp
      rw [e]
      have fK : ∀ i, (f i : K) ≠ 0 := fun i => by
        have := Rat.cast_ne_zero (α := K).2 (hf i)
        rwa [Rat.cast_intCast] at this
      exact (isotropic_snoc_iff two_ne_zero fK).2 h
    exact ⟨fun p => one _ (h1 p), one _ h3⟩
  have nz : ∀ {m : ℕ} (f : Fin m → ℤ), (∀ i, (f i : ℚ) ≠ 0) →
      ∀ i, (Fin.cons (-(M : ℚ)) fun i => (f i : ℚ) : Fin (m + 1) → ℚ) i ≠ 0 := by
    intro m f hf i
    induction i using Fin.cases with
    | zero => exact neg_ne_zero.2 MQ
    | succ i => exact hf i
  have gr : Represents (fun i => (g i : ℚ)) (M : ℚ) :=
    (isotropic_snoc_iff two_ne_zero gq).1
      (hasse_minkowski_four (nz g gq) (glue g gq gM gMr))
  have kr : Represents (fun i => (k i : ℚ)) (M : ℚ) :=
    (isotropic_snoc_iff two_ne_zero kq).1
      (hasse_minkowski_three (nz k kq) (glue k kq kM kMr))
  obtain ⟨x, hx⟩ := gr
  obtain ⟨y, hy⟩ := kr
  have iso : Isotropic fun i => (b (σ i) : ℚ) := by
    refine ⟨Fin.append x y, fun h0 => MQ ?_, ?_⟩
    · have : x = 0 := funext fun i => by
        have := congrFun h0 (Fin.castAdd 2 i)
        rwa [Fin.append_left] at this
      rw [← hx, this]
      simp
    · have second : ∑ i, (b (σ (Fin.natAdd 3 i)) : ℚ) * y i ^ 2 = -(M : ℚ) := by
        rw [← hy, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by
          simp only [hk]
          push_cast
          ring
      have first : ∑ i, (b (σ (Fin.castAdd 2 i)) : ℚ) * x i ^ 2 = (M : ℚ) := hx
      rw [split ℚ x y fun i => (b i : ℚ), first, second, add_neg_cancel]
  have perm : Congr (fun i => (b i : ℚ)) (fun i => (b (σ i) : ℚ)) := Congr.of_equiv σ _
  exact perm.isotropic (fun i => Int.cast_ne_zero.2 (hsf _).ne_zero) iso

theorem meyer {n : ℕ} (hn : 5 ≤ n) {a : Fin n → ℚ} (ha : ∀ i, a i ≠ 0)
    (hpos : ∃ i, 0 < a i) (hneg : ∃ i, a i < 0) : Isotropic a := by
  obtain ⟨i, hi⟩ := hpos
  obtain ⟨j, hj⟩ := hneg
  have hij : i ≠ j := fun h => lt_asymm hi (h ▸ hj)
  obtain ⟨I, hsub, -, hcard⟩ := Finset.exists_subsuperset_card_eq
    (s := {i, j}) (t := Finset.univ) (n := 5) (Finset.subset_univ _)
    (by rw [Finset.card_pair hij]; omega) (by rwa [Finset.card_univ, Fintype.card_fin])
  set e := I.equivFinOfCardEq hcard with he
  set ι : Fin 5 → Fin n := fun k => (e.symm k : Fin n) with hι
  have inj : Function.Injective ι := Subtype.val_injective.comp e.symm.injective
  have hit : ∀ t ∈ I, ∃ k, ι k = t := fun t ht => ⟨e ⟨t, ht⟩, by simp [hι]⟩
  obtain ⟨ki, hki⟩ := hit i (hsub (by simp))
  obtain ⟨kj, hkj⟩ := hit j (hsub (by simp))
  have real : Isotropic fun k => (a (ι k) : ℝ) := by
    have hir : (0 : ℝ) < a i := by exact_mod_cast hi
    have hjr : (a j : ℝ) < 0 := by exact_mod_cast hj
    have hk : ki ≠ kj := fun h => hij (by rw [← hki, ← hkj, h])
    refine ⟨fun k => (if k = ki then √(-(a j : ℝ)) else 0) + if k = kj then √(a i : ℝ) else 0,
      fun h0 => ?_, ?_⟩
    · have := congrFun h0 ki
      simp only [ite_true, ite_eq_right hk, add_zero, Pi.zero_apply] at this
      exact (Real.sqrt_pos.2 (neg_pos.2 hjr)).ne' this
    · have each : ∀ k, (a (ι k) : ℝ) * ((if k = ki then √(-(a j : ℝ)) else 0) +
          if k = kj then √(a i : ℝ) else 0) ^ 2 =
          (if k = ki then (a i : ℝ) * -(a j : ℝ) else 0) +
            if k = kj then (a j : ℝ) * (a i : ℝ) else 0 := by
        intro k
        by_cases h1 : k = ki
        · subst h1
          rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hk, ite_eq_right hk, add_zero,
            add_zero, hki, Real.sq_sqrt (neg_nonneg.2 hjr.le)]
        by_cases h2 : k = kj
        · subst h2
          rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left rfl, ite_eq_left rfl, zero_add,
            zero_add, hkj, Real.sq_sqrt hir.le]
        rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, add_zero,
          zero_pow two_ne_zero, mul_zero]
      simp only [each, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
  obtain ⟨x, hx0, hx⟩ := meyer_five (a := fun k => a (ι k)) (fun k => ha _) real
  refine ⟨Function.extend ι x 0, fun h0 => hx0 (funext fun k => ?_), ?_⟩
  · have := congrFun h0 (ι k)
    rwa [inj.extend_apply] at this
  · rw [← hx]
    symm
    refine Fintype.sum_of_injective ι inj _ _ (fun t ht => ?_) fun k => by rw [inj.extend_apply]
    rw [Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => ht ⟨k, hk⟩), Pi.zero_apply,
      zero_pow two_ne_zero, mul_zero]

end Novikov.QuadraticForms
