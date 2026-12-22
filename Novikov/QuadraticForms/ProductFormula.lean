module

public import Novikov.QuadraticForms.Hilbert
public import Mathlib.Data.ZMod.QuotientRing

@[expose] public section

namespace Novikov.QuadraticForms

section Padic

variable {p : ℕ} [Fact p.Prime]

theorem valuation_unit_mul_zpow (u : ℤ_[p]ˣ) (k : ℤ) :
    (((u : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ k).valuation = k := by
  rw [Padic.valuation_mul (coe_unit_ne_zero u) (zpow_ne_zero _ natCast_prime_ne_zero),
    valuation_coe_unit, Padic.valuation_zpow, Padic.valuation_p, zero_add, mul_one]

theorem unitPart_unit_mul_zpow (u : ℤ_[p]ˣ) (k : ℤ) :
    unitPart (((u : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ k) = u := by
  refine Units.ext (PadicInt.ext ?_)
  rw [coe_unitPart (mul_ne_zero (coe_unit_ne_zero u) (zpow_ne_zero _ natCast_prime_ne_zero)),
    valuation_unit_mul_zpow, mul_assoc, ← zpow_add₀ natCast_prime_ne_zero, add_neg_cancel,
    zpow_zero, mul_one]

theorem isUnit_intCast_of_not_dvd {n : ℤ} (h : ¬(p : ℤ) ∣ n) : IsUnit (n : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff]
  exact le_antisymm (PadicInt.norm_le_one _)
    (not_lt.1 fun hc => h ((PadicInt.norm_int_lt_one_iff_dvd _).1 hc))

theorem intCast_data {n : ℤ} (h : ¬(p : ℤ) ∣ n) :
    (n : ℚ_[p]).valuation = 0 ∧ ((unitPart (n : ℚ_[p]) : ℤ_[p]ˣ) : ℤ_[p]) = (n : ℤ_[p]) := by
  obtain ⟨u, hu⟩ := isUnit_intCast_of_not_dvd h
  have e : (n : ℚ_[p]) = ((u : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ (0 : ℤ) := by
    rw [hu, zpow_zero, mul_one, PadicInt.coe_intCast]
  rw [e, valuation_unit_mul_zpow, unitPart_unit_mul_zpow]
  exact ⟨rfl, hu⟩

theorem prime_data :
    (p : ℚ_[p]).valuation = 1 ∧ unitPart (p : ℚ_[p]) = 1 := by
  have e : (p : ℚ_[p]) = (((1 : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ (1 : ℤ) := by
    simp
  constructor
  · exact Padic.valuation_p
  · conv_lhs => rw [e]
    exact unitPart_unit_mul_zpow 1 1

theorem isSquare_of_norm_sub_one {t : ℚ_[p]} (h : ‖t - 1‖ ≤ (p : ℝ) ^ (-3 : ℤ)) :
    IsSquare t := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h1 : ‖t - 1‖ < 1 := h.trans_lt (zpow_lt_one_of_neg₀ hp1 (by norm_num))
  have ht : ‖t‖ ≤ 1 := by
    have := Padic.nonarchimedean (t - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact this.trans (max_le h1.le le_rfl)
  set z : ℤ_[p] := ⟨t, ht⟩ with hz
  have hz1 : ‖z - 1‖ ≤ (p : ℝ) ^ (-(3 : ℕ) : ℤ) := h
  have hmem := (PadicInt.norm_le_pow_iff_mem_span_pow (z - 1) 3).1 hz1
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hmem
  have hsq : IsSquare z := by
    by_cases hp : p = 2
    · subst hp
      exact isSquare_of_toZModPow_three hmem
    · have hu : IsUnit z := by
        rw [PadicInt.isUnit_iff, PadicInt.norm_def]
        change ‖t‖ = 1
        have h2 := Padic.add_eq_max_of_ne (p := p) (q := t - 1) (r := 1)
          (by rw [norm_one]; exact h1.ne)
        rwa [sub_add_cancel, norm_one, max_eq_right h1.le] at h2
      refine isSquare_of_toZMod hp hu ⟨1, ?_⟩
      have : PadicInt.toZMod (z - 1) = 0 := by
        rw [toZMod_eq_zero_iff, PadicInt.not_isUnit_iff, PadicInt.norm_def]
        exact h1
      rw [map_sub, map_one, sub_eq_zero] at this
      rw [this, mul_one]
  obtain ⟨s, hs⟩ := hsq
  exact ⟨(s : ℚ_[p]), by exact_mod_cast congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) hs⟩

theorem hilbert_eq_one_of_valuation (hp : p ≠ 2) {a b : ℚ_[p]} (ha : a ≠ 0) (hb : b ≠ 0)
    (hva : a.valuation = 0) (hvb : b.valuation = 0) : hilbert a b = 1 := by
  rw [hilbert_eq_oddSymbol hp ha hb, hva, hvb]
  simp [oddSymbol]

end Padic

theorem padicValRat_eq_zero {p : ℕ} {a : ℚ}
    (h : ¬p ∣ a.num.natAbs * a.den) : padicValRat p a = 0 := by
  have h₁ : ¬(p : ℤ) ∣ a.num := fun hd => h (dvd_mul_of_dvd_left (Int.natCast_dvd.1 hd) _)
  have h₂ : ¬p ∣ a.den := fun hd => h (dvd_mul_of_dvd_right hd _)
  rw [padicValRat_def, padicValInt.eq_zero_of_not_dvd h₁, padicValNat.eq_zero_of_not_dvd h₂,
    sub_self]

theorem hilbert_rat_eq_one {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (p : Nat.Primes) (hp : p.1 ≠ 2)
    (h₁ : ¬p.1 ∣ a.num.natAbs * a.den) (h₂ : ¬p.1 ∣ b.num.natAbs * b.den) :
    hilbert (a : ℚ_[p.1]) (b : ℚ_[p.1]) = 1 :=
  hilbert_eq_one_of_valuation hp (Rat.cast_ne_zero.2 ha) (Rat.cast_ne_zero.2 hb)
    (by rw [Padic.valuation_ratCast, padicValRat_eq_zero h₁])
    (by rw [Padic.valuation_ratCast, padicValRat_eq_zero h₂])

theorem finite_primes_dvd {n : ℕ} (hn : n ≠ 0) : {p : Nat.Primes | p.1 ∣ n}.Finite := by
  refine Set.Finite.of_finite_image (f := fun p : Nat.Primes => p.1) ?_
    (fun _ _ _ _ h => Subtype.ext h)
  refine (Set.finite_Iic n).subset ?_
  rintro _ ⟨p, hp, rfl⟩
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hp

theorem finite_mulSupport_hilbert {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Function.mulSupport fun p : Nat.Primes => hilbert (a : ℚ_[p.1]) (b : ℚ_[p.1])).Finite := by
  have hn : 2 * (a.num.natAbs * a.den) * (b.num.natAbs * b.den) ≠ 0 := by simp [ha, hb]
  refine (finite_primes_dvd hn).subset fun p hp => ?_
  by_contra hc
  refine hp (hilbert_rat_eq_one ha hb p (fun h2 => hc ?_) (fun h => hc ?_) (fun h => hc ?_))
  · change p.1 ∣ _
    rw [h2, mul_assoc]
    exact dvd_mul_right 2 _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
  · exact dvd_mul_of_dvd_right h _

noncomputable def hilbertProduct (a b : ℚ) : ℤˣ :=
  (∏ᶠ p : Nat.Primes, hilbert (a : ℚ_[p.1]) (b : ℚ_[p.1])) * hilbert (a : ℝ) (b : ℝ)

theorem hilbertProduct_comm (a b : ℚ) : hilbertProduct a b = hilbertProduct b a := by
  unfold hilbertProduct
  rw [hilbert_comm (a : ℝ)]
  congr 1
  exact finprod_congr fun p => hilbert_comm _ _

theorem hilbertProduct_mul {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    hilbertProduct a (b * c) = hilbertProduct a b * hilbertProduct a c := by
  have ha' : ∀ (K : Type) [Field K] [CharZero K], (a : K) ≠ 0 := fun K _ _ => Rat.cast_ne_zero.2 ha
  have hb' : ∀ (K : Type) [Field K] [CharZero K], (b : K) ≠ 0 := fun K _ _ => Rat.cast_ne_zero.2 hb
  have hc' : ∀ (K : Type) [Field K] [CharZero K], (c : K) ≠ 0 := fun K _ _ => Rat.cast_ne_zero.2 hc
  unfold hilbertProduct
  have h : ∀ p : Nat.Primes, hilbert (a : ℚ_[p.1]) ((b * c : ℚ) : ℚ_[p.1]) =
      hilbert (a : ℚ_[p.1]) (b : ℚ_[p.1]) * hilbert (a : ℚ_[p.1]) (c : ℚ_[p.1]) := fun p => by
    rw [Rat.cast_mul]
    exact BilinearHilbert.hilbert_mul (ha' _) (hb' _) (hc' _)
  rw [finprod_congr h, finprod_mul_distrib (finite_mulSupport_hilbert ha hb)
    (finite_mulSupport_hilbert ha hc), Rat.cast_mul,
    BilinearHilbert.hilbert_mul (ha' ℝ) (hb' ℝ) (hc' ℝ), mul_mul_mul_comm]

theorem hilbertProduct_eq_prod {a b : ℚ} (S : Finset Nat.Primes)
    (h : ∀ p : Nat.Primes, p ∉ S → hilbert (a : ℚ_[p.1]) (b : ℚ_[p.1]) = 1) :
    hilbertProduct a b =
      (∏ p ∈ S, hilbert (a : ℚ_[p.1]) (b : ℚ_[p.1])) * hilbert (a : ℝ) (b : ℝ) := by
  rw [hilbertProduct, finprod_eq_prod_of_mulSupport_subset]
  intro p hp
  by_contra hc
  exact hp (h p hc)

def two : Nat.Primes := ⟨2, Nat.prime_two⟩

theorem ne_two_of_ne {p : Nat.Primes} (h : p ≠ two) : p.1 ≠ 2 := fun e => h (Subtype.ext e)

theorem not_dvd_of_prime_ne {p q : Nat.Primes} (h : p ≠ q) : ¬p.1 ∣ q.1 := fun hd =>
  h (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 q.2).1 hd))

theorem hilbert_int_eq_one {a b : ℤ} (p : Nat.Primes) (hp : p.1 ≠ 2)
    (h₁ : ¬(p.1 : ℤ) ∣ a) (h₂ : ¬(p.1 : ℤ) ∣ b) :
    hilbert ((a : ℚ) : ℚ_[p.1]) ((b : ℚ) : ℚ_[p.1]) = 1 := by
  have ha : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 fun e => h₁ (e ▸ dvd_zero _)
  have hb : (b : ℚ) ≠ 0 := Int.cast_ne_zero.2 fun e => h₂ (e ▸ dvd_zero _)
  refine hilbert_rat_eq_one ha hb p hp ?_ ?_
  · rwa [Rat.num_intCast, Rat.den_intCast, mul_one, ← Int.natCast_dvd]
  · rwa [Rat.num_intCast, Rat.den_intCast, mul_one, ← Int.natCast_dvd]

section TwoData

theorem two_data_unit {n : ℤ} (h : ¬(2 : ℤ) ∣ n) :
    (n : ℚ_[2]).valuation = 0 ∧ (res8 (unitPart (n : ℚ_[2])) : ZMod 8) = (n : ZMod 8) := by
  obtain ⟨h₁, h₂⟩ := intCast_data (p := 2) (n := n) (by exact_mod_cast h)
  refine ⟨h₁, ?_⟩
  rw [coe_res8, h₂, map_intCast]

theorem two_data_two :
    (2 : ℚ_[2]).valuation = 1 ∧ (res8 (unitPart (2 : ℚ_[2])) : ZMod 8) = 1 := by
  obtain ⟨h₁, h₂⟩ := prime_data (p := 2)
  rw [Nat.cast_ofNat] at h₁ h₂
  refine ⟨h₁, ?_⟩
  rw [h₂, coe_res8, Units.val_one, map_one]

theorem two_data_neg_one :
    (-1 : ℚ_[2]).valuation = 0 ∧ (res8 (unitPart (-1 : ℚ_[2])) : ZMod 8) = 7 := by
  have := two_data_unit (n := -1) (by norm_num)
  rw [Int.cast_neg, Int.cast_one, Int.cast_neg, Int.cast_one] at this
  exact ⟨this.1, this.2.trans (by decide)⟩

theorem two_data_odd {q : Nat.Primes} (hq : q.1 ≠ 2) :
    (q.1 : ℚ_[2]).valuation = 0 ∧ (res8 (unitPart (q.1 : ℚ_[2])) : ZMod 8) = (q.1 : ZMod 8) := by
  have h : ¬(2 : ℤ) ∣ (q.1 : ℤ) := by
    have := q.2.odd_of_ne_two hq
    rw [Nat.odd_iff] at this
    omega
  simpa using two_data_unit h

theorem hilbert_two {a b : ℚ_[2]} (ha : a ≠ 0) (hb : b ≠ 0) {i j : ℤ} {u v : (ZMod 8)ˣ}
    {x y : ZMod 8} (h₁ : a.valuation = i ∧ (res8 (unitPart a) : ZMod 8) = x)
    (h₂ : b.valuation = j ∧ (res8 (unitPart b) : ZMod 8) = y)
    (hu : (u : ZMod 8) = x) (hv : (v : ZMod 8) = y) : hilbert a b = twoSymbol i j u v := by
  rw [hilbert_eq_twoSymbol ha hb, h₁.1, h₂.1, Units.ext (h₁.2.trans hu.symm),
    Units.ext (h₂.2.trans hv.symm)]

end TwoData

section OddData

variable (q : Nat.Primes)

theorem odd_data_int {n : ℤ} (h : ¬(q.1 : ℤ) ∣ n) :
    (n : ℚ_[q.1]).valuation = 0 ∧
      (res (unitPart (n : ℚ_[q.1])) : ZMod q.1) = (n : ZMod q.1) := by
  obtain ⟨h₁, h₂⟩ := intCast_data h
  refine ⟨h₁, ?_⟩
  rw [coe_res, h₂, map_intCast]

theorem odd_data_self :
    (q.1 : ℚ_[q.1]).valuation = 1 ∧ (res (unitPart (q.1 : ℚ_[q.1])) : ZMod q.1) = 1 := by
  obtain ⟨h₁, h₂⟩ := prime_data (p := q.1)
  refine ⟨h₁, ?_⟩
  rw [h₂, coe_res, Units.val_one, map_one]

theorem hilbert_odd (hq : q.1 ≠ 2) {a b : ℚ_[q.1]} (ha : a ≠ 0) (hb : b ≠ 0) {i j : ℤ}
    {u v : (ZMod q.1)ˣ} {x y : ZMod q.1}
    (h₁ : a.valuation = i ∧ (res (unitPart a) : ZMod q.1) = x)
    (h₂ : b.valuation = j ∧ (res (unitPart b) : ZMod q.1) = y)
    (hu : (u : ZMod q.1) = x) (hv : (v : ZMod q.1) = y) : hilbert a b = oddSymbol i j u v := by
  rw [hilbert_eq_oddSymbol hq ha hb, h₁.1, h₂.1, Units.ext (h₁.2.trans hu.symm),
    Units.ext (h₂.2.trans hv.symm)]

theorem legendre_neg_one_eq_epsilon (hq : q.1 ≠ 2) {u : (ZMod 8)ˣ}
    (hu : (u : ZMod 8) = (q.1 : ZMod 8)) :
    legendre (-1 : (ZMod q.1)ˣ) = epsilon (-1) u := by
  have hodd := Nat.odd_iff.1 (q.2.odd_of_ne_two hq)
  have h8 : (u : ZMod 8) = ((q.1 % 8 : ℕ) : ZMod 8) := by rw [hu, ZMod.natCast_mod]
  have key : epsilon (-1) u = if q.1 % 4 = 3 then -1 else 1 := by
    have h4 : q.1 % 4 = q.1 % 8 % 4 := by omega
    have h7 : ((-1 : (ZMod 8)ˣ) : ZMod 8) = 7 := by decide
    have h2 : q.1 % 8 % 2 = 1 := by omega
    have h9 : q.1 % 8 < 8 := Nat.mod_lt _ (by norm_num)
    unfold epsilon
    rw [h8, h4, h7]
    generalize q.1 % 8 = r at h2 h9
    interval_cases r <;> first | omega | decide
  have hiff : legendre (-1 : (ZMod q.1)ˣ) = 1 ↔ q.1 % 4 ≠ 3 := by
    rw [legendre_eq_one_iff, Units.val_neg, Units.val_one, ZMod.exists_sq_eq_neg_one_iff]
  rw [key]
  split_ifs with h
  · exact (Int.units_eq_one_or _).resolve_left fun e => hiff.1 e h
  · exact hiff.2 h

theorem legendre_two_eq_chi8 (hq : q.1 ≠ 2) {u : (ZMod 8)ˣ} (hu : (u : ZMod 8) = (q.1 : ZMod 8))
    {v : (ZMod q.1)ˣ} (hv : (v : ZMod q.1) = 2) : legendre v = chi8 u := by
  have hodd := Nat.odd_iff.1 (q.2.odd_of_ne_two hq)
  have h8 : (u : ZMod 8) = ((q.1 % 8 : ℕ) : ZMod 8) := by rw [hu, ZMod.natCast_mod]
  have key : chi8 u = if q.1 % 8 = 1 ∨ q.1 % 8 = 7 then 1 else -1 := by
    have h2 : q.1 % 8 % 2 = 1 := by omega
    have h9 : q.1 % 8 < 8 := Nat.mod_lt _ (by norm_num)
    rw [chi8_eq, h8]
    generalize q.1 % 8 = r at h2 h9
    interval_cases r <;> first | omega | decide
  have hiff : legendre v = 1 ↔ q.1 % 8 = 1 ∨ q.1 % 8 = 7 := by
    rw [legendre_eq_one_iff, hv, ZMod.exists_sq_eq_two_iff hq]
  rw [key]
  split_ifs with h
  · exact hiff.2 h
  · exact (Int.units_eq_one_or _).resolve_left fun e => h (hiff.1 e)

theorem legendre_reciprocity (r : Nat.Primes) (hq : q.1 ≠ 2) (hr : r.1 ≠ 2) (hqr : q ≠ r)
    {u : (ZMod q.1)ˣ} {v : (ZMod r.1)ˣ} (hu : (u : ZMod q.1) = (r.1 : ZMod q.1))
    (hv : (v : ZMod r.1) = (q.1 : ZMod r.1)) {x y : (ZMod 8)ˣ}
    (hx : (x : ZMod 8) = (q.1 : ZMod 8)) (hy : (y : ZMod 8) = (r.1 : ZMod 8)) :
    epsilon x y * legendre u * legendre v = 1 := by
  have hqodd := Nat.odd_iff.1 (q.2.odd_of_ne_two hq)
  have hrodd := Nat.odd_iff.1 (r.2.odd_of_ne_two hr)
  have key : epsilon x y = (-1) ^ (q.1 / 2 * (r.1 / 2)) := by
    have h1 : (x : ZMod 8) = ((q.1 % 8 : ℕ) : ZMod 8) := by rw [hx, ZMod.natCast_mod]
    have h2 : (y : ZMod 8) = ((r.1 % 8 : ℕ) : ZMod 8) := by rw [hy, ZMod.natCast_mod]
    have e : ((-1 : ℤˣ)) ^ (q.1 / 2 * (r.1 / 2)) =
        (-1) ^ ((q.1 % 8 / 2) * (r.1 % 8 / 2)) := by
      rw [Int.units_pow_eq_pow_mod_two, Int.units_pow_eq_pow_mod_two _ (q.1 % 8 / 2 * _),
        Nat.mul_mod, Nat.mul_mod (q.1 % 8 / 2)]
      have a : q.1 / 2 % 2 = q.1 % 8 / 2 % 2 := by omega
      have b : r.1 / 2 % 2 = r.1 % 8 / 2 % 2 := by omega
      rw [a, b]
    have o₁ : q.1 % 8 % 2 = 1 := by omega
    have o₂ : r.1 % 8 % 2 = 1 := by omega
    have l₁ : q.1 % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have l₂ : r.1 % 8 < 8 := Nat.mod_lt _ (by norm_num)
    unfold epsilon
    rw [h1, h2, e]
    generalize q.1 % 8 = m at o₁ l₁
    generalize r.1 % 8 = n at o₂ l₂
    interval_cases m <;> interval_cases n <;> first | omega | decide
  have hrec := legendreSym.quadratic_reciprocity (p := q.1) (q := r.1) hq hr
    (fun e => hqr (Subtype.ext e))
  have h₁ : (legendre u : ℤ) = legendreSym q.1 (r.1 : ℤ) := by
    rw [legendre, MulChar.coe_toUnitHom, legendreSym, hu, Int.cast_natCast]
  have h₂ : (legendre v : ℤ) = legendreSym r.1 (q.1 : ℤ) := by
    rw [legendre, MulChar.coe_toUnitHom, legendreSym, hv, Int.cast_natCast]
  have h₃ : legendre v * legendre u = (-1 : ℤˣ) ^ (q.1 / 2 * (r.1 / 2)) := by
    refine Units.ext ?_
    rw [Units.val_mul, h₁, h₂, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, hrec]
  rw [mul_assoc, mul_comm (legendre u), h₃, key, Int.units_mul_self]

end OddData

theorem isUnit_natCast_odd {q : Nat.Primes} (hq : q.1 ≠ 2) : IsUnit (q.1 : ZMod 8) := by
  have h2 : q.1 % 8 % 2 = 1 := by
    have := Nat.odd_iff.1 (q.2.odd_of_ne_two hq)
    omega
  have h9 : q.1 % 8 < 8 := Nat.mod_lt _ (by norm_num)
  rw [← ZMod.natCast_mod]
  generalize q.1 % 8 = r at h2 h9
  interval_cases r <;> first | omega | decide

theorem isUnit_natCast_prime {q r : Nat.Primes} (h : q ≠ r) : IsUnit (r.1 : ZMod q.1) := by
  rw [isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
  exact not_dvd_of_prime_ne h

theorem hilbertProduct_neg_one_neg_one : hilbertProduct (-1) (-1) = 1 := by
  rw [hilbertProduct_eq_prod {two}]
  · have h : hilbert (-1 : ℚ_[2]) (-1) = -1 := by
      rw [hilbert_two (u := -1) (v := -1) (by norm_num) (by norm_num) two_data_neg_one
        two_data_neg_one (by decide) (by decide)]
      simp [twoSymbol]
      decide
    have h' : hilbert (-1 : ℝ) (-1) = -1 := by
      rw [hilbert_real _ _ (by norm_num) (by norm_num), ite_eq_left (by norm_num)]
    simp only [Finset.prod_singleton, Rat.cast_neg, Rat.cast_one]
    change hilbert (-1 : ℚ_[2]) (-1) * hilbert (-1 : ℝ) (-1) = 1
    rw [h, h']
    decide
  · intro p hp
    rw [Finset.mem_singleton] at hp
    have h := hilbert_int_eq_one (a := -1) (b := -1) p (ne_two_of_ne hp)
      (by rw [Int.dvd_neg]; exact_mod_cast p.2.not_dvd_one)
      (by rw [Int.dvd_neg]; exact_mod_cast p.2.not_dvd_one)
    simpa using h

theorem hilbert_real_pos {a b : ℝ} (ha : a ≠ 0) (hb : 0 < b) : hilbert a b = 1 := by
  rw [hilbert_real a b ha hb.ne', ite_eq_right (fun h => not_lt.2 hb.le h.2)]

theorem hilbertProduct_neg_one_two : hilbertProduct (-1) 2 = 1 := by
  rw [hilbertProduct_eq_prod {two}]
  · have h : hilbert (-1 : ℚ_[2]) 2 = 1 := by
      rw [hilbert_two (u := -1) (v := 1) (by norm_num) two_ne_zero two_data_neg_one
        two_data_two (by decide) (by decide)]
      simp [twoSymbol, chi8_eq]
      decide
    simp only [Finset.prod_singleton, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat]
    change hilbert (-1 : ℚ_[2]) 2 * hilbert (-1 : ℝ) 2 = 1
    rw [h, hilbert_real_pos (by norm_num) two_pos, mul_one]
  · intro p hp
    rw [Finset.mem_singleton] at hp
    have h := hilbert_int_eq_one (a := -1) (b := 2) p (ne_two_of_ne hp)
      (by rw [Int.dvd_neg]; exact_mod_cast p.2.not_dvd_one)
      (by exact_mod_cast not_dvd_of_prime_ne (q := two) hp)
    simpa using h

theorem hilbertProduct_neg_one_odd (q : Nat.Primes) (hq : q.1 ≠ 2) :
    hilbertProduct (-1) q.1 = 1 := by
  have hq2 : two ≠ q := fun e => hq (by rw [← e]; rfl)
  have hq0 : ∀ (K : Type) [Field K] [CharZero K], (q.1 : K) ≠ 0 := fun K _ _ =>
    Nat.cast_ne_zero.2 q.2.ne_zero
  obtain ⟨u, hu⟩ := isUnit_natCast_odd hq
  rw [hilbertProduct_eq_prod {two, q}]
  · have h2 : hilbert (-1 : ℚ_[2]) q.1 = epsilon (-1) u := by
      rw [hilbert_two (u := -1) (v := u) (by norm_num) (hq0 _) two_data_neg_one
        (two_data_odd hq) (by decide) hu]
      simp [twoSymbol]
    have hqq : hilbert (-1 : ℚ_[q.1]) q.1 = legendre (-1 : (ZMod q.1)ˣ) := by
      have d := odd_data_int q (n := -1) (by rw [Int.dvd_neg]; exact_mod_cast q.2.not_dvd_one)
      rw [Int.cast_neg, Int.cast_one, Int.cast_neg, Int.cast_one] at d
      rw [hilbert_odd q hq (u := -1) (v := 1) (by norm_num) (hq0 _) d (odd_data_self q)
        (by simp) (by simp)]
      simp [oddSymbol]
    rw [Finset.prod_pair hq2]
    simp only [Rat.cast_neg, Rat.cast_one, Rat.cast_natCast]
    change hilbert (-1 : ℚ_[2]) q.1 * hilbert (-1 : ℚ_[q.1]) q.1 * hilbert (-1 : ℝ) q.1 = 1
    rw [h2, hqq, legendre_neg_one_eq_epsilon q hq hu,
      hilbert_real_pos (by norm_num) (Nat.cast_pos.2 q.2.pos), mul_one, Int.units_mul_self]
  · intro p hp
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    have h := hilbert_int_eq_one (a := -1) (b := q.1) p (ne_two_of_ne hp.1)
      (by rw [Int.dvd_neg]; exact_mod_cast p.2.not_dvd_one)
      (by exact_mod_cast not_dvd_of_prime_ne hp.2)
    simpa using h

theorem hilbertProduct_two_odd (q : Nat.Primes) (hq : q.1 ≠ 2) : hilbertProduct 2 q.1 = 1 := by
  have hq2 : two ≠ q := fun e => hq (by rw [← e]; rfl)
  have hq0 : ∀ (K : Type) [Field K] [CharZero K], (q.1 : K) ≠ 0 := fun K _ _ =>
    Nat.cast_ne_zero.2 q.2.ne_zero
  obtain ⟨u, hu⟩ := isUnit_natCast_odd hq
  obtain ⟨v, hv⟩ : IsUnit (2 : ZMod q.1) := (two_ne_zero_zmod hq).isUnit
  rw [hilbertProduct_eq_prod {two, q}]
  · have h2 : hilbert (2 : ℚ_[2]) q.1 = chi8 u := by
      rw [hilbert_two (u := 1) (v := u) two_ne_zero (hq0 _) two_data_two
        (two_data_odd hq) (by decide) hu]
      have e : ∀ w : (ZMod 8)ˣ, epsilon 1 w = 1 := by decide
      simp [twoSymbol, e]
    have hqq : hilbert (2 : ℚ_[q.1]) q.1 = legendre v := by
      have d := odd_data_int q (n := 2) (by exact_mod_cast not_dvd_of_prime_ne hq2.symm)
      rw [Int.cast_ofNat, Int.cast_ofNat] at d
      rw [hilbert_odd q hq (u := v) (v := 1) two_ne_zero (hq0 _) d (odd_data_self q) hv
        (by simp)]
      simp [oddSymbol]
    rw [Finset.prod_pair hq2]
    simp only [Rat.cast_ofNat, Rat.cast_natCast]
    change hilbert (2 : ℚ_[2]) q.1 * hilbert (2 : ℚ_[q.1]) q.1 * hilbert (2 : ℝ) q.1 = 1
    rw [h2, hqq, legendre_two_eq_chi8 q hq hu hv,
      hilbert_real_pos two_ne_zero (Nat.cast_pos.2 q.2.pos), mul_one, Int.units_mul_self]
  · intro p hp
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    have h := hilbert_int_eq_one (a := 2) (b := q.1) p (ne_two_of_ne hp.1)
      (by exact_mod_cast not_dvd_of_prime_ne (q := two) hp.1)
      (by exact_mod_cast not_dvd_of_prime_ne hp.2)
    simpa using h

theorem hilbertProduct_odd_odd (q r : Nat.Primes) (hq : q.1 ≠ 2) (hr : r.1 ≠ 2) (hqr : q ≠ r) :
    hilbertProduct q.1 r.1 = 1 := by
  have hq2 : two ≠ q := fun e => hq (by rw [← e]; rfl)
  have hr2 : two ≠ r := fun e => hr (by rw [← e]; rfl)
  have hn0 : ∀ (s : Nat.Primes) (K : Type) [Field K] [CharZero K], (s.1 : K) ≠ 0 := fun s K _ _ =>
    Nat.cast_ne_zero.2 s.2.ne_zero
  obtain ⟨x, hx⟩ := isUnit_natCast_odd hq
  obtain ⟨y, hy⟩ := isUnit_natCast_odd hr
  obtain ⟨u, hu⟩ := isUnit_natCast_prime hqr
  obtain ⟨v, hv⟩ := isUnit_natCast_prime hqr.symm
  rw [hilbertProduct_eq_prod {two, q, r}]
  · have h2 : hilbert (q.1 : ℚ_[2]) r.1 = epsilon x y := by
      rw [hilbert_two (u := x) (v := y) (hn0 q _) (hn0 r _) (two_data_odd hq)
        (two_data_odd hr) hx hy]
      simp [twoSymbol]
    have hqq : hilbert (q.1 : ℚ_[q.1]) r.1 = legendre u := by
      have d := odd_data_int q (n := r.1) (by exact_mod_cast not_dvd_of_prime_ne hqr)
      rw [Int.cast_natCast, Int.cast_natCast] at d
      rw [hilbert_odd q hq (u := 1) (v := u) (hn0 q _) (hn0 r _) (odd_data_self q) d
        (by simp) hu]
      simp [oddSymbol]
    have hrr : hilbert (q.1 : ℚ_[r.1]) r.1 = legendre v := by
      have d := odd_data_int r (n := q.1) (by exact_mod_cast not_dvd_of_prime_ne hqr.symm)
      rw [Int.cast_natCast, Int.cast_natCast] at d
      rw [hilbert_odd r hr (u := v) (v := 1) (hn0 q _) (hn0 r _) d (odd_data_self r) hv
        (by simp)]
      simp [oddSymbol]
    rw [Finset.prod_insert (by simp [hq2, hr2]), Finset.prod_pair hqr]
    simp only [Rat.cast_natCast]
    change hilbert (q.1 : ℚ_[2]) r.1 *
      (hilbert (q.1 : ℚ_[q.1]) r.1 * hilbert (q.1 : ℚ_[r.1]) r.1) *
        hilbert (q.1 : ℝ) r.1 = 1
    rw [h2, hqq, hrr, hilbert_real_pos (Nat.cast_ne_zero.2 q.2.ne_zero) (Nat.cast_pos.2 r.2.pos),
      mul_one, ← mul_assoc, legendre_reciprocity q r hq hr hqr hu hv hx hy]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    have h := hilbert_int_eq_one (a := q.1) (b := r.1) p (ne_two_of_ne hp.1)
      (by exact_mod_cast not_dvd_of_prime_ne hp.2.1)
      (by exact_mod_cast not_dvd_of_prime_ne hp.2.2)
    simpa using h

theorem hilbert_self {K : Type*} [Field K] [BilinearHilbert K] {a : K} (ha : a ≠ 0) :
    hilbert a a = hilbert a (-1) := by
  have h : hilbert a a = hilbert a (-1 * -a) := by rw [neg_one_mul, neg_neg]
  rw [h, BilinearHilbert.hilbert_mul ha (neg_ne_zero.2 one_ne_zero) (neg_ne_zero.2 ha),
    hilbert_neg_self BilinearHilbert.two_ne_zero' ha, mul_one]

theorem hilbertProduct_self {a : ℚ} (ha : a ≠ 0) : hilbertProduct a a = hilbertProduct a (-1) := by
  unfold hilbertProduct
  congr 1
  · refine finprod_congr fun p => ?_
    rw [Rat.cast_neg, Rat.cast_one]
    exact hilbert_self (Rat.cast_ne_zero.2 ha)
  · rw [Rat.cast_neg, Rat.cast_one]
    exact hilbert_self (Rat.cast_ne_zero.2 ha)

theorem hilbertProduct_generators (a b : ℚ) (ha : a = -1 ∨ ∃ q : Nat.Primes, a = q.1)
    (hb : b = -1 ∨ ∃ q : Nat.Primes, b = q.1) : hilbertProduct a b = 1 := by
  have neg : ∀ q : Nat.Primes, hilbertProduct (-1) q.1 = 1 := fun q => by
    by_cases hq : q.1 = 2
    · rw [hq]
      exact_mod_cast hilbertProduct_neg_one_two
    · exact hilbertProduct_neg_one_odd q hq
  rcases ha with rfl | ⟨q, rfl⟩ <;> rcases hb with rfl | ⟨r, rfl⟩
  · exact hilbertProduct_neg_one_neg_one
  · exact neg r
  · rw [hilbertProduct_comm]
    exact neg q
  · by_cases hqr : q = r
    · subst hqr
      rw [hilbertProduct_self (Nat.cast_ne_zero.2 q.2.ne_zero), hilbertProduct_comm]
      exact neg q
    by_cases hq : q.1 = 2
    · have hr : r.1 ≠ 2 := fun hr => hqr (Subtype.ext (hq.trans hr.symm))
      rw [hq]
      exact_mod_cast hilbertProduct_two_odd r hr
    by_cases hr : r.1 = 2
    · rw [hr, hilbertProduct_comm]
      exact_mod_cast hilbertProduct_two_odd q hq
    exact hilbertProduct_odd_odd q r hq hr hqr

def ratGenerators : Set ℚˣ := {x | (x : ℚ) = -1 ∨ ∃ q : Nat.Primes, (x : ℚ) = q.1}

theorem closure_ratGenerators : Subgroup.closure ratGenerators = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have nat : ∀ n : ℕ, n ≠ 0 → ∀ y : ℚˣ, (y : ℚ) = n → y ∈ Subgroup.closure ratGenerators := by
    intro n
    induction n using induction_on_primes with
    | zero => exact fun h => (h rfl).elim
    | one =>
      intro _ y hy
      have : y = 1 := Units.ext (by simpa using hy)
      exact this ▸ one_mem _
    | prime_mul q n hq ih =>
      intro h y hy
      have hn : n ≠ 0 := right_ne_zero_of_mul h
      let z : ℚˣ := Units.mk0 (q : ℚ) (Nat.cast_ne_zero.2 hq.ne_zero)
      let w : ℚˣ := Units.mk0 (n : ℚ) (Nat.cast_ne_zero.2 hn)
      have e : y = z * w := Units.ext (by rw [hy, Nat.cast_mul]; rfl)
      rw [e]
      exact mul_mem (Subgroup.subset_closure (Or.inr ⟨⟨q, hq⟩, rfl⟩)) (ih hn w rfl)
  have int : ∀ n : ℤ, n ≠ 0 → ∀ y : ℚˣ, (y : ℚ) = n → y ∈ Subgroup.closure ratGenerators := by
    intro n hn y hy
    have hn' : n.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hn
    rcases Int.natAbs_eq n with h | h
    · refine nat _ hn' y ?_
      rw [hy]
      exact (congrArg (fun z : ℤ => (z : ℚ)) h).trans (Int.cast_natCast _)
    · let w : ℚˣ := Units.mk0 (n.natAbs : ℚ) (Nat.cast_ne_zero.2 hn')
      have e : y = -1 * w := Units.ext (by
        rw [hy, neg_one_mul, Units.val_neg]
        change (n : ℚ) = -(n.natAbs : ℚ)
        exact (congrArg (fun z : ℤ => (z : ℚ)) h).trans (by rw [Int.cast_neg, Int.cast_natCast]))
      rw [e]
      exact mul_mem (Subgroup.subset_closure (Or.inl (by simp))) (nat _ hn' w rfl)
  have hnum : (x : ℚ).num ≠ 0 := Rat.num_ne_zero.2 x.ne_zero
  have hden : ((x : ℚ).den : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (x : ℚ).den_nz
  let n : ℚˣ := Units.mk0 ((x : ℚ).num : ℚ) (Int.cast_ne_zero.2 hnum)
  let d : ℚˣ := Units.mk0 (((x : ℚ).den : ℤ) : ℚ) (Int.cast_ne_zero.2 hden)
  have e : x = n / d := Units.ext (by
    rw [Units.val_div_eq_div_val]
    change (x : ℚ) = ((x : ℚ).num : ℚ) / (((x : ℚ).den : ℤ) : ℚ)
    rw [Int.cast_natCast, Rat.num_div_den])
  rw [e]
  exact div_mem (int _ hnum n rfl) (int _ hden d rfl)

theorem hilbertProduct_eq_one {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) : hilbertProduct a b = 1 := by
  let φ : ℚˣ →* ℚˣ →* ℤˣ := MonoidHom.mk'
    (fun x => MonoidHom.mk' (fun y => hilbertProduct x y) fun y z => by
      rw [Units.val_mul]
      exact hilbertProduct_mul x.ne_zero y.ne_zero z.ne_zero)
    (fun x y => MonoidHom.ext fun z => by
      change hilbertProduct ((x * y : ℚˣ) : ℚ) z = hilbertProduct x z * hilbertProduct y z
      rw [Units.val_mul, hilbertProduct_comm, hilbertProduct_mul z.ne_zero x.ne_zero y.ne_zero,
        hilbertProduct_comm (z : ℚ), hilbertProduct_comm (z : ℚ)])
  have h : φ = 1 := by
    refine MonoidHom.eq_of_eqOn_dense closure_ratGenerators fun x hx => ?_
    refine MonoidHom.eq_of_eqOn_dense closure_ratGenerators fun y hy => ?_
    exact hilbertProduct_generators x y hx hy
  exact DFunLike.congr_fun (DFunLike.congr_fun h (Units.mk0 a ha)) (Units.mk0 b hb)

theorem exists_hilbert_eq_neg_one {p : ℕ} [Fact p.Prime] {b : ℚ_[p]} (hb : b ≠ 0)
    (h : ¬IsSquare b) : ∃ a : ℚ_[p], a ≠ 0 ∧ hilbert a b = -1 := by
  have form : ∀ (u : ℤ_[p]ˣ) (k : ℤ), ((u : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ k ≠ 0 := fun u k =>
    mul_ne_zero (coe_unit_ne_zero u) (zpow_ne_zero _ natCast_prime_ne_zero)
  have square : b.valuation % 2 = 0 → IsSquare ((unitPart b : ℤ_[p]ˣ) : ℤ_[p]) → False := by
    intro hv ⟨s, hs⟩
    refine h ⟨(s : ℚ_[p]) * (p : ℚ_[p]) ^ (b.valuation / 2), ?_⟩
    conv_lhs => rw [← unitPart_mul_zpow hb]
    have e : b.valuation = b.valuation / 2 + b.valuation / 2 := by omega
    conv_lhs => arg 2; rw [e]
    rw [zpow_add₀ natCast_prime_ne_zero, hs, PadicInt.coe_mul]
    ring
  by_cases hp : p = 2
  · subst hp
    have key : ∀ (i : Fin 2) (u : (ZMod 8)ˣ), ¬(i = 0 ∧ u = 1) →
        ∃ (j : Fin 2) (w : (ZMod 8)ˣ),
          (if (w : ZMod 8) = 1 ∨ (w : ZMod 8) = 7 then (1 : ℤˣ) else -1) ^ (i : ℕ) *
            (if (u : ZMod 8) = 1 ∨ (u : ZMod 8) = 7 then (1 : ℤˣ) else -1) ^ (j : ℕ) *
              epsilon w u = -1 := by decide
    have hi : ((b.valuation % 2).toNat) < 2 := by omega
    obtain ⟨j, w, hw⟩ := key ⟨_, hi⟩ (res8 (unitPart b)) (by
      rintro ⟨h₁, h₂⟩
      refine square (by simp [Fin.ext_iff] at h₁; omega) (isSquare_of_red8 ?_)
      rw [← coe_res8, h₂, Units.val_one])
    obtain ⟨c, hc⟩ : ∃ c : ℤ_[2]ˣ, res8 c = w := by
      have hu : IsUnit ((w : ZMod 8).val : ℤ_[2]) := by
        by_contra hc
        obtain ⟨d, hd⟩ := exists_two_mul_of_not_isUnit hc
        have h₁ := congrArg red8 hd
        rw [red8_natCast, map_mul, map_ofNat] at h₁
        have k : ∀ (x : (ZMod 8)ˣ) (y : ZMod 8), (x : ZMod 8) ≠ 2 * y := by decide
        exact k _ _ h₁
      exact ⟨hu.unit, Units.ext (by rw [coe_res8, IsUnit.unit_spec, red8_natCast])⟩
    refine ⟨((c : ℤ_[2]) : ℚ_[2]) * (2 : ℚ_[2]) ^ ((j : ℕ) : ℤ), by simp [c.ne_zero],
      ?_⟩
    have hv := valuation_unit_mul_zpow (p := 2) c ((j : ℕ) : ℤ)
    have hu := unitPart_unit_mul_zpow (p := 2) c ((j : ℕ) : ℤ)
    rw [Nat.cast_ofNat] at hv hu
    rw [hilbert_eq_twoSymbol (by simp [c.ne_zero]) hb, hv, hu, hc, twoSymbol_emod,
      twoSymbol, chi8_eq, chi8_eq]
    have e₁ : ((j : ℕ) : ℤ) % 2 = (j : ℕ) := by omega
    have e₂ : b.valuation % 2 = (((b.valuation % 2).toNat : ℕ) : ℤ) := by omega
    rw [e₁, e₂, zpow_natCast, zpow_natCast]
    exact hw
  · obtain ⟨n, hn⟩ : ∃ n : ZMod p, ¬IsSquare n :=
      FiniteField.exists_nonsquare (by rwa [ZMod.ringChar_zmod_n])
    have hn0 : n ≠ 0 := fun e => hn (e ▸ IsSquare.zero)
    have hu : IsUnit (n.val : ℤ_[p]) := by
      rw [isUnit_iff_toZMod_ne_zero, toZMod_surjective']
      exact hn0
    have hres : res hu.unit = Units.mk0 n hn0 :=
      Units.ext (by rw [coe_res, IsUnit.unit_spec, toZMod_surjective', Units.val_mk0])
    have nonsq : ∀ x : (ZMod p)ˣ, ¬IsSquare (x : ZMod p) → legendre x = -1 := fun x hx =>
      (Int.units_eq_one_or _).resolve_left fun e => hx ((legendre_eq_one_iff x).1 e)
    rcases Int.emod_two_eq_zero_or_one b.valuation with hv | hv
    · have ha : (p : ℚ_[p]) ≠ 0 := natCast_prime_ne_zero
      refine ⟨p, ha, ?_⟩
      obtain ⟨h₁, h₂⟩ := prime_data (p := p)
      have hub : ¬IsSquare (res (unitPart b) : ZMod p) := fun hc => by
        obtain ⟨s, hs⟩ := isSquare_unit_of_res hp _ hc
        exact square hv ⟨s, by rw [hs, Units.val_mul]⟩
      have h1 : res (1 : ℤ_[p]ˣ) = 1 := by unfold res; rw [map_one]
      rw [hilbert_eq_oddSymbol hp ha hb, h₁, h₂, h1, oddSymbol_emod, hv]
      norm_num [oddSymbol]
      exact nonsq _ hub
    · refine ⟨((hu.unit : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ (0 : ℤ), form hu.unit 0, ?_⟩
      rw [hilbert_eq_oddSymbol hp (form hu.unit 0) hb, valuation_unit_mul_zpow,
        unitPart_unit_mul_zpow, hres, oddSymbol_emod, hv]
      norm_num [oddSymbol]
      exact nonsq _ (by rwa [Units.val_mk0])

theorem exists_int_square_class (S : Finset Nat.Primes) (w : (p : Nat.Primes) → ℚ_[p.1])
    (hw : ∀ p ∈ S, w p ≠ 0) (σ : ℤˣ) :
    ∃ M : ℤ, 0 < (σ : ℤ) * M ∧ (∀ p ∈ S, IsSquare ((M : ℚ_[p.1]) / w p)) ∧
      ∃ P : Nat.Primes, P ∉ S ∧ ∀ q : Nat.Primes, (q.1 : ℤ) ∣ M → q ∈ S ∨ q = P := by
  classical
  set e : Nat.Primes → ℕ := fun p => ((w p).valuation % 2).toNat with he
  set c : Nat.Primes → ℤ := fun p => (σ : ℤ) * ∏ q ∈ S.erase p, (q.1 : ℤ) ^ e q with hc
  set m : S → ℕ := fun p => p.1.1 ^ 3 with hm
  have hco : Pairwise (Function.onFun Nat.Coprime m) := fun i j hij => by
    refine Nat.Coprime.pow 3 3 ((Nat.coprime_primes i.1.2 j.1.2).2 fun h => hij ?_)
    exact Subtype.ext (Subtype.ext h)
  have hcu : ∀ p : Nat.Primes, ¬(p.1 : ℤ) ∣ c p := by
    intro p h
    have hp : Prime (p.1 : ℤ) := Nat.prime_iff_prime_int.1 p.2
    rcases hp.dvd_mul.1 h with h | h
    · exact hp.not_isUnit (isUnit_of_dvd_unit h σ.isUnit)
    · obtain ⟨q, hq, hd⟩ := hp.exists_mem_finset_dvd h
      have := Int.natCast_dvd_natCast.1 (hp.dvd_of_dvd_pow hd)
      exact (Finset.mem_erase.1 hq).1 (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 q.2).1
        this).symm)
  have hcm : ∀ p : S, IsUnit ((c p.1 : ℤ) : ZMod (m p)) := by
    intro p
    rw [ZMod.coe_int_isUnit_iff_isCoprime, hm, Nat.cast_pow]
    exact IsCoprime.pow_left ((Nat.prime_iff_prime_int.1 p.1.2).coprime_iff_not_dvd.2 (hcu p.1))
  set t : (p : S) → ZMod (m p) := fun p =>
    PadicInt.toZModPow 3 ((unitPart (w p.1) : ℤ_[p.1.1])) *
      (((hcm p).unit⁻¹ : (ZMod (m p))ˣ)) with ht
  have htu : ∀ p : S, IsUnit (t p) := fun p =>
    ((unitPart (w p.1)).isUnit.map (PadicInt.toZModPow 3)).mul (Units.isUnit _)
  have hN : (∏ p : S, m p) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun p _ => pow_ne_zero 3 p.1.2.ne_zero
  have : NeZero (∏ p : S, m p) := ⟨hN⟩
  set E := ZMod.prodEquivPi m hco
  have htu' : IsUnit t :=
    ⟨⟨t, fun p => (((htu p).unit⁻¹ : (ZMod (m p))ˣ) : ZMod (m p)),
      funext fun p => (htu p).mul_val_inv, funext fun p => (htu p).val_inv_mul⟩, rfl⟩
  have hr : IsUnit (E.symm t) := htu'.map E.symm
  obtain ⟨P, hPgt, hPp, hPr⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod hr (S.sup fun p => p.1)
  set Q : Nat.Primes := ⟨P, hPp⟩ with hQ
  have hQS : Q ∉ S := fun h => by
    have := Finset.le_sup (f := fun p : Nat.Primes => p.1) h
    exact absurd hPgt (not_lt.2 this)
  set g : ℤ := ∏ q ∈ S, (q.1 : ℤ) ^ e q with hg
  set M : ℤ := (σ : ℤ) * g * P with hM
  refine ⟨M, ?_, ?_, Q, hQS, ?_⟩
  · have hgpos : 0 < g :=
      Finset.prod_pos fun q _ => pow_pos (Int.natCast_pos.2 q.2.pos) _
    have : (σ : ℤ) * M = g * P := by
      rw [hM, ← mul_assoc, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one,
        one_mul]
    rw [this]
    exact mul_pos hgpos (Int.natCast_pos.2 hPp.pos)
  · intro p hp
    have hw0 := hw p hp
    have hPt : (P : ZMod (m ⟨p, hp⟩)) = t ⟨p, hp⟩ := by
      have h := congrArg (fun x => E x ⟨p, hp⟩) hPr
      simpa only [map_natCast, Pi.natCast_apply, E.apply_symm_apply] using h
    have hMc : M = (p.1 : ℤ) ^ e p * (c p * P) := by
      rw [hM, hg, hc, ← Finset.mul_prod_erase S _ hp]
      ring
    have hsq : IsSquare (((c p * P : ℤ) : ℚ_[p.1]) /
        (((unitPart (w p) : ℤ_[p.1])) : ℚ_[p.1])) := by
      refine isSquare_of_norm_sub_one ?_
      have h0 : PadicInt.toZModPow 3
          (((c p * P : ℤ) : ℤ_[p.1]) - (unitPart (w p) : ℤ_[p.1])) = 0 := by
        have h₁ : ((c p : ℤ) : ZMod (p.1 ^ 3)) * (P : ZMod (p.1 ^ 3)) =
            PadicInt.toZModPow 3 ((unitPart (w p) : ℤ_[p.1])) := by
          have : ((c p : ℤ) : ZMod (m ⟨p, hp⟩)) * (P : ZMod (m ⟨p, hp⟩)) =
              PadicInt.toZModPow 3 ((unitPart (w p) : ℤ_[p.1])) := by
            rw [hPt, ht]
            change ((c p : ℤ) : ZMod (m ⟨p, hp⟩)) *
              (_ * (((hcm ⟨p, hp⟩).unit⁻¹ : (ZMod (m ⟨p, hp⟩))ˣ) : ZMod (m ⟨p, hp⟩))) = _
            rw [mul_left_comm, IsUnit.mul_val_inv, mul_one]
          exact this
        rw [map_sub, map_intCast, Int.cast_mul, Int.cast_natCast, h₁, sub_self]
      have h1 := (PadicInt.norm_le_pow_iff_mem_span_pow
        (((c p * P : ℤ) : ℤ_[p.1]) - (unitPart (w p) : ℤ_[p.1])) 3).2
        (by rw [← PadicInt.ker_toZModPow]; exact h0)
      have hu1 : ‖(((unitPart (w p) : ℤ_[p.1])) : ℚ_[p.1])‖ = 1 := by
        rw [← PadicInt.norm_def, PadicInt.norm_units]
      rw [div_sub_one (coe_unit_ne_zero _), norm_div, hu1, div_one]
      rw [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_intCast] at h1
      simpa using h1
    have hval : (w p).valuation = e p + ((w p).valuation / 2) * 2 := by
      rw [he]
      dsimp only
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ two_ne_zero)]
      omega
    have hpp : (p.1 : ℚ_[p.1]) ≠ 0 := natCast_prime_ne_zero
    have key : (M : ℚ_[p.1]) / w p =
        (((c p * P : ℤ) : ℚ_[p.1]) / (((unitPart (w p) : ℤ_[p.1])) : ℚ_[p.1])) *
          ((p.1 : ℚ_[p.1]) ^ (-((w p).valuation / 2))) ^ 2 := by
      conv_lhs => arg 2; rw [← unitPart_mul_zpow hw0]
      have hz : (p.1 : ℚ_[p.1]) ^ (w p).valuation =
          (p.1 : ℚ_[p.1]) ^ e p * ((p.1 : ℚ_[p.1]) ^ ((w p).valuation / 2)) ^ 2 := by
        conv_lhs => rw [hval]
        rw [zpow_add₀ hpp, zpow_natCast, zpow_mul, zpow_ofNat]
      rw [hz, hMc, zpow_neg]
      have h1 := coe_unit_ne_zero (unitPart (w p))
      have h2 : (p.1 : ℚ_[p.1]) ^ ((w p).valuation / 2) ≠ 0 := zpow_ne_zero _ hpp
      push_cast
      field_simp
    rw [key]
    exact hsq.mul (IsSquare.sq _)
  · intro q hq
    have hqp : Prime (q.1 : ℤ) := Nat.prime_iff_prime_int.1 q.2
    rw [hM] at hq
    rcases hqp.dvd_mul.1 hq with h | h
    · rcases hqp.dvd_mul.1 h with h | h
      · exact (hqp.not_isUnit (isUnit_of_dvd_unit h σ.isUnit)).elim
      · obtain ⟨r, hr, hd⟩ := hqp.exists_mem_finset_dvd h
        have := Int.natCast_dvd_natCast.1 (hqp.dvd_of_dvd_pow hd)
        have e : q = r := Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.2 r.2).1 this)
        exact Or.inl (e ▸ hr)
    · exact Or.inr (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.2 hPp).1
        (Int.natCast_dvd_natCast.1 h)))

theorem exists_int_hilbert (S : Finset Nat.Primes) (h2 : two ∈ S) (δ : ℚ) (hδ : δ ≠ 0)
    (hS : ∀ p : Nat.Primes, p.1 ∣ δ.num.natAbs * δ.den → p ∈ S)
    (c : Nat.Primes → ℤˣ) (cr : ℤˣ) (hc : ∀ p, p ∉ S → c p = 1) (hprod : (∏ p ∈ S, c p) * cr = 1)
    (w : (p : Nat.Primes) → ℚ_[p.1]) (hw : ∀ p ∈ S, w p ≠ 0)
    (hwc : ∀ p ∈ S, c p = hilbert (δ : ℚ_[p.1]) (w p))
    (σ : ℤˣ) (hσ : cr = hilbert (δ : ℝ) ((σ : ℤ) : ℝ)) :
    ∃ M : ℤ, 0 < (σ : ℤ) * M ∧ (∀ p ∈ S, IsSquare ((M : ℚ_[p.1]) / w p)) ∧
      (∀ p : Nat.Primes, c p = hilbert (δ : ℚ_[p.1]) (M : ℚ_[p.1])) ∧
      cr = hilbert (δ : ℝ) (M : ℝ) := by
  obtain ⟨M, hpos, hsq, P, hPS, hPM⟩ := exists_int_square_class S w hw σ
  have hM : M ≠ 0 := fun h => by simp [h] at hpos
  have hMq : (M : ℚ) ≠ 0 := Int.cast_ne_zero.2 hM
  have inS : ∀ p ∈ S, c p = hilbert (δ : ℚ_[p.1]) (M : ℚ_[p.1]) := by
    intro p hp
    obtain ⟨r, hr⟩ := hsq p hp
    have hMp : (M : ℚ_[p.1]) ≠ 0 := Int.cast_ne_zero.2 hM
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [mul_zero, div_eq_zero_iff] at hr
      exact hr.elim hMp (hw p hp)
    have e : (M : ℚ_[p.1]) = w p * r ^ 2 := by
      rw [sq, ← hr, mul_div_cancel₀ _ (hw p hp)]
    have h := hilbert_mul_sq (δ : ℚ_[p.1]) (w p) (one_ne_zero' ℚ_[p.1]) hr0
    rw [one_pow, mul_one, ← e] at h
    rw [h]
    exact hwc p hp
  have real : cr = hilbert (δ : ℝ) (M : ℝ) := by
    have hδr : (δ : ℝ) ≠ 0 := Rat.cast_ne_zero.2 hδ
    have hMr : (M : ℝ) ≠ 0 := Int.cast_ne_zero.2 hM
    have hσr : (((σ : ℤ)) : ℝ) ≠ 0 := Int.cast_ne_zero.2 σ.ne_zero
    rw [hσ, hilbert_real _ _ hδr hσr, hilbert_real _ _ hδr hMr]
    have : (((σ : ℤ)) : ℝ) < 0 ↔ (M : ℝ) < 0 := by
      rw [Int.cast_lt_zero, Int.cast_lt_zero]
      rcases Int.units_eq_one_or σ with rfl | rfl <;>
        simp only [Units.val_one, Units.val_neg] at hpos ⊢ <;> omega
    simp only [this]
  have out : ∀ p : Nat.Primes, p ∉ S → p ≠ P →
      hilbert ((δ : ℚ) : ℚ_[p.1]) (((M : ℚ)) : ℚ_[p.1]) = 1 := by
    intro p hp hpP
    refine hilbert_rat_eq_one hδ hMq p (fun h => hp ?_) (fun h => hp (hS p h)) (fun h => ?_)
    · have : p = two := Subtype.ext h
      exact this ▸ h2
    · rw [Rat.num_intCast, Rat.den_intCast, mul_one, ← Int.natCast_dvd] at h
      exact (hPM p h).elim hp hpP
  have cast : ∀ p : Nat.Primes, (((M : ℚ)) : ℚ_[p.1]) = (M : ℚ_[p.1]) := fun p => by
    rw [Rat.cast_intCast]
  have atP : hilbert (δ : ℚ_[P.1]) (M : ℚ_[P.1]) = 1 := by
    have h := hilbertProduct_eq_one hδ hMq
    rw [hilbertProduct_eq_prod (insert P S)] at h
    · simp only [Rat.cast_intCast] at h
      rw [Finset.prod_insert hPS, mul_assoc, ← real] at h
      have hS' : (∏ p ∈ S, hilbert (δ : ℚ_[p.1]) (M : ℚ_[p.1])) = ∏ p ∈ S, c p :=
        Finset.prod_congr rfl fun p hp => (inS p hp).symm
      rwa [hS', hprod, mul_one] at h
    · intro p hp
      rw [Finset.mem_insert, not_or] at hp
      exact out p hp.2 hp.1
  refine ⟨M, hpos, hsq, fun p => ?_, real⟩
  by_cases hp : p ∈ S
  · exact inS p hp
  rw [hc p hp]
  by_cases hpP : p = P
  · subst hpP
    exact atP.symm
  have h := out p hp hpP
  rw [cast] at h
  exact h.symm

end Novikov.QuadraticForms
