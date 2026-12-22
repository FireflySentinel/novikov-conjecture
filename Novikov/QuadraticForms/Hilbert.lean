module

public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Tactic

@[expose] public section

namespace Novikov.QuadraticForms

open Polynomial

instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

section Field

variable {K : Type*} [Field K]

def Solvable (a b : K) : Prop := ∃ x y : K, a * x ^ 2 + b * y ^ 2 = 1

theorem solvable_comm {a b : K} : Solvable a b ↔ Solvable b a := by
  constructor <;> rintro ⟨x, y, h⟩ <;> exact ⟨y, x, by rw [add_comm, h]⟩

theorem solvable_mul_sq {a b r s : K} (hr : r ≠ 0) (hs : s ≠ 0) :
    Solvable (a * r ^ 2) (b * s ^ 2) ↔ Solvable a b := by
  constructor
  · rintro ⟨x, y, h⟩
    exact ⟨r * x, s * y, by linear_combination h⟩
  · rintro ⟨x, y, h⟩
    exact ⟨x / r, y / s, by field_simp; linear_combination h⟩

theorem exists_sum_eq_of_isotropic {ι : Type*} [Fintype ι] [DecidableEq ι] (h2 : (2 : K) ≠ 0)
    {a x : ι → K} (hx : ∑ i, a i * x i ^ 2 = 0) {i₀ : ι} (ha : a i₀ ≠ 0) (hx0 : x i₀ ≠ 0)
    (c : K) : ∃ y : ι → K, ∑ i, a i * y i ^ 2 = c := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  set τ := c / (4 * a i₀ * x i₀ ^ 2) with hτ
  refine ⟨fun i => (1 - τ) * x i + if i = i₀ then 2 * τ * x i₀ else 0, ?_⟩
  have h : ∀ i, a i * ((1 - τ) * x i + if i = i₀ then 2 * τ * x i₀ else 0) ^ 2 =
      (1 - τ) ^ 2 * (a i * x i ^ 2) + if i = i₀ then 4 * τ * a i₀ * x i₀ ^ 2 else 0 := by
    intro i
    split_ifs with h
    · subst h
      ring
    · ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, hx, mul_zero, zero_add,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hτ]
  field_simp

theorem solvable_iff_exists (h2 : (2 : K) ≠ 0) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    Solvable a b ↔ ∃ x y z : K, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ a * x ^ 2 + b * y ^ 2 = z ^ 2 := by
  constructor
  · rintro ⟨x, y, h⟩
    exact ⟨x, y, 1, Or.inr (Or.inr one_ne_zero), by rw [h, one_pow]⟩
  · rintro ⟨x, y, z, hne, h⟩
    by_cases hz : z = 0
    · subst hz
      rw [zero_pow two_ne_zero] at h
      have hx : x ≠ 0 := by
        rintro rfl
        have : y = 0 := by simpa [hb] using h
        simp [this] at hne
      obtain ⟨w, hw⟩ := exists_sum_eq_of_isotropic h2 (a := ![a, b]) (x := ![x, y])
        (by simpa [Fin.sum_univ_two] using h) (i₀ := 0) (by simpa using ha) (by simpa using hx) 1
      exact ⟨w 0, w 1, by simpa [Fin.sum_univ_two] using hw⟩
    · exact ⟨x / z, y / z, by field_simp; linear_combination h⟩

open Classical in
noncomputable def hilbert (a b : K) : ℤˣ := if Solvable a b then 1 else -1

theorem hilbert_eq_one_iff {a b : K} : hilbert a b = 1 ↔ Solvable a b := by
  unfold hilbert
  split_ifs with h
  · simp [h]
  · simp [h]

theorem hilbert_eq_of_iff {a b : K} {z : ℤˣ} (h : Solvable a b ↔ z = 1) : hilbert a b = z := by
  unfold hilbert
  split_ifs with hs
  · exact (h.1 hs).symm
  · exact ((Int.units_eq_one_or z).resolve_left fun e => hs (h.2 e)).symm

theorem hilbert_comm (a b : K) : hilbert a b = hilbert b a :=
  hilbert_eq_of_iff (by rw [hilbert_eq_one_iff, solvable_comm])

theorem hilbert_mul_sq (a b : K) {r s : K} (hr : r ≠ 0) (hs : s ≠ 0) :
    hilbert (a * r ^ 2) (b * s ^ 2) = hilbert a b :=
  hilbert_eq_of_iff (by rw [hilbert_eq_one_iff, solvable_mul_sq hr hs])

theorem hilbert_sq_left (b : K) {r : K} (hr : r ≠ 0) : hilbert (r ^ 2) b = 1 :=
  hilbert_eq_one_iff.2 ⟨r⁻¹, 0, by field_simp; ring⟩

theorem hilbert_neg_self (h2 : (2 : K) ≠ 0) {a : K} (ha : a ≠ 0) : hilbert a (-a) = 1 := by
  refine hilbert_eq_one_iff.2 ⟨(1 + a⁻¹) / 2, (1 - a⁻¹) / 2, ?_⟩
  field_simp
  ring

end Field

class BilinearHilbert (K : Type*) [Field K] : Prop where
  two_ne_zero' : (2 : K) ≠ 0
  hilbert_mul : ∀ {a b c : K}, a ≠ 0 → b ≠ 0 → c ≠ 0 →
    hilbert a (b * c) = hilbert a b * hilbert a c

theorem hilbert_real (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    hilbert a b = if a < 0 ∧ b < 0 then -1 else 1 := by
  refine hilbert_eq_of_iff ?_
  have key : Solvable a b ↔ ¬(a < 0 ∧ b < 0) := by
    constructor
    · rintro ⟨x, y, h⟩ ⟨h₁, h₂⟩
      have e₁ : a * x ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h₁.le (sq_nonneg x)
      have e₂ : b * y ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h₂.le (sq_nonneg y)
      linarith
    · intro h
      have one : ∀ c : ℝ, 0 < c → c * (√c⁻¹) ^ 2 = 1 := fun c hc => by
        rw [Real.sq_sqrt (inv_nonneg.2 hc.le), mul_inv_cancel₀ hc.ne']
      rcases lt_or_gt_of_ne ha with h₁ | h₁
      · have h₂ : 0 < b := lt_of_le_of_ne (not_lt.1 fun h' => h ⟨h₁, h'⟩) hb.symm
        exact ⟨0, √b⁻¹, by rw [one b h₂]; ring⟩
      · exact ⟨√a⁻¹, 0, by rw [one a h₁]; ring⟩
  rw [key]
  split_ifs with h
  · exact iff_of_false (not_not_intro h) (by decide)
  · exact iff_of_true h rfl

instance : BilinearHilbert ℝ where
  two_ne_zero' := two_ne_zero
  hilbert_mul {a b c} ha hb hc := by
    rw [hilbert_real a _ ha (mul_ne_zero hb hc), hilbert_real a b ha hb, hilbert_real a c ha hc]
    rcases lt_or_gt_of_ne ha with h | h
    · rcases lt_or_gt_of_ne hb with h₁ | h₁ <;> rcases lt_or_gt_of_ne hc with h₂ | h₂
      · simp [h, h₁, h₂, not_lt.2 (mul_pos_of_neg_of_neg h₁ h₂).le]
      · simp [h, h₁, not_lt.2 h₂.le, mul_neg_of_neg_of_pos h₁ h₂]
      · simp [h, h₂, not_lt.2 h₁.le, mul_neg_of_pos_of_neg h₁ h₂]
      · simp [not_lt.2 h₁.le, not_lt.2 h₂.le, not_lt.2 (mul_pos h₁ h₂).le]
    · simp [not_lt.2 h.le]

section Padic

variable {p : ℕ} [Fact p.Prime]

theorem toZMod_eq_zero_iff (x : ℤ_[p]) : PadicInt.toZMod x = 0 ↔ ¬IsUnit x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

theorem isUnit_iff_toZMod_ne_zero (x : ℤ_[p]) : IsUnit x ↔ PadicInt.toZMod x ≠ 0 := by
  rw [Ne, toZMod_eq_zero_iff, not_not]

theorem dvd_of_toZMod_eq_zero {x : ℤ_[p]} (h : PadicInt.toZMod x = 0) : (p : ℤ_[p]) ∣ x := by
  rw [← PadicInt.norm_lt_one_iff_dvd, ← PadicInt.not_isUnit_iff, ← toZMod_eq_zero_iff]
  exact h

theorem toZMod_surjective' (x : ZMod p) : PadicInt.toZMod (x.val : ℤ_[p]) = x := by
  rw [map_natCast, ZMod.natCast_zmod_val]

theorem isSquare_of_hensel {u a : ℤ_[p]} (h : ‖a ^ 2 - u‖ < ‖2 * a‖ ^ 2) : IsSquare u := by
  have h₁ : (X ^ 2 - C u : ℤ_[p][X]).aeval a = a ^ 2 - u := by simp
  have h₂ : (X ^ 2 - C u : ℤ_[p][X]).derivative.aeval a = 2 * a := by
    rw [derivative_sub, derivative_C, sub_zero, derivative_X_sq]
    simp [map_ofNat]
  obtain ⟨z, hz, -⟩ := hensels_lemma (R := ℤ_[p]) (F := X ^ 2 - C u) (a := a) (by rwa [h₁, h₂])
  refine ⟨z, ?_⟩
  have : z ^ 2 - u = 0 := by simpa using hz
  linear_combination -this

theorem two_ne_zero_zmod (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h2
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h2)

theorem isSquare_of_toZMod (hp : p ≠ 2) {u : ℤ_[p]} (hu : IsUnit u)
    (h : IsSquare (PadicInt.toZMod u)) : IsSquare u := by
  obtain ⟨r, hr⟩ := h
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    exact (isUnit_iff_toZMod_ne_zero u).1 hu hr
  have h2a : ‖2 * (r.val : ℤ_[p])‖ = 1 := by
    rw [← PadicInt.isUnit_iff, isUnit_iff_toZMod_ne_zero, map_mul, map_ofNat, toZMod_surjective']
    exact mul_ne_zero (two_ne_zero_zmod hp) hr0
  refine isSquare_of_hensel (a := (r.val : ℤ_[p])) ?_
  rw [h2a, one_pow, ← PadicInt.not_isUnit_iff, ← toZMod_eq_zero_iff, map_sub, map_pow,
    toZMod_surjective', hr, sq, sub_self]

theorem isSquare_of_toZModPow_three {u : ℤ_[2]} (h : PadicInt.toZModPow 3 u = 1) : IsSquare u := by
  refine isSquare_of_hensel (a := 1) ?_
  have h2 : ‖(2 : ℤ_[2])‖ = 2⁻¹ := by simpa using PadicInt.norm_p (p := 2)
  have h3 : ‖(1 : ℤ_[2]) ^ 2 - u‖ ≤ (2 : ℝ) ^ (-(3 : ℕ) : ℤ) := by
    have h4 := (PadicInt.norm_le_pow_iff_mem_span_pow (p := 2) (1 ^ 2 - u) 3).2 (by
      rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_pow, map_one, h, one_pow,
        sub_self])
    simpa using h4
  rw [mul_one, h2]
  refine h3.trans_lt ?_
  norm_num

theorem norm_mul_zpow_neg_valuation {x : ℚ_[p]} (hx : x ≠ 0) :
    ‖x * (p : ℚ_[p]) ^ (-x.valuation)‖ = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  rw [norm_mul, norm_zpow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hx, inv_zpow',
    neg_neg, ← zpow_add₀ hp, neg_add_cancel, zpow_zero]

open Classical in
noncomputable def unitPart (x : ℚ_[p]) : ℤ_[p]ˣ :=
  if h : ‖x * (p : ℚ_[p]) ^ (-x.valuation)‖ = 1 then PadicInt.mkUnits h else 1

theorem coe_unitPart {x : ℚ_[p]} (hx : x ≠ 0) :
    ((unitPart x : ℤ_[p]) : ℚ_[p]) = x * (p : ℚ_[p]) ^ (-x.valuation) := by
  rw [unitPart, dite_eq_left (norm_mul_zpow_neg_valuation hx), PadicInt.mkUnits_eq]

theorem natCast_prime_ne_zero : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)

theorem unitPart_mul_zpow {x : ℚ_[p]} (hx : x ≠ 0) :
    ((unitPart x : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ x.valuation = x := by
  rw [coe_unitPart hx, mul_assoc, ← zpow_add₀ natCast_prime_ne_zero, neg_add_cancel, zpow_zero,
    mul_one]

theorem unitPart_mul {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) :
    unitPart (x * y) = unitPart x * unitPart y := by
  refine Units.ext (PadicInt.ext ?_)
  rw [Units.val_mul, PadicInt.coe_mul, coe_unitPart (mul_ne_zero hx hy), coe_unitPart hx,
    coe_unitPart hy, Padic.valuation_mul hx hy, neg_add, zpow_add₀ natCast_prime_ne_zero]
  ring

theorem valuation_coe_unit (u : ℤ_[p]ˣ) : ((u : ℤ_[p]) : ℚ_[p]).valuation = 0 := by
  have hu : ‖((u : ℤ_[p]) : ℚ_[p])‖ = 1 := by
    rw [← PadicInt.norm_def, PadicInt.norm_units]
  have h0 : ((u : ℤ_[p]) : ℚ_[p]) ≠ 0 := norm_ne_zero_iff.1 (hu ▸ one_ne_zero)
  rw [Padic.norm_eq_zpow_neg_valuation h0, zpow_eq_one_iff_right₀ (Nat.cast_nonneg p)
    (by exact_mod_cast (Fact.out : p.Prime).one_lt.ne')] at hu
  omega

theorem coe_unit_ne_zero (u : ℤ_[p]ˣ) : ((u : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
  rw [Ne, PadicInt.coe_eq_zero]
  exact u.ne_zero

theorem solvable_iff_primitive {a b : ℤ_[p]} (ha : a ≠ 0) (hb : b ≠ 0) :
    Solvable (a : ℚ_[p]) (b : ℚ_[p]) ↔ ∃ x y z : ℤ_[p], (IsUnit x ∨ IsUnit y ∨ IsUnit z) ∧
      a * x ^ 2 + b * y ^ 2 = z ^ 2 := by
  have ha' : (a : ℚ_[p]) ≠ 0 := by rwa [Ne, PadicInt.coe_eq_zero]
  have hb' : (b : ℚ_[p]) ≠ 0 := by rwa [Ne, PadicInt.coe_eq_zero]
  constructor
  · rintro ⟨x, y, h⟩
    obtain ⟨m, hm, hxm, hym, h1m⟩ : ∃ m : ℚ_[p], (m = x ∨ m = y ∨ m = 1) ∧ ‖x‖ ≤ ‖m‖ ∧
        ‖y‖ ≤ ‖m‖ ∧ 1 ≤ ‖m‖ := by
      rcases le_total ‖x‖ ‖y‖ with h₁ | h₁
      · rcases le_total ‖y‖ 1 with h₂ | h₂
        · exact ⟨1, by tauto, by simpa using h₁.trans h₂, by simpa using h₂, by simp⟩
        · exact ⟨y, by tauto, h₁, le_rfl, h₂⟩
      · rcases le_total ‖x‖ 1 with h₂ | h₂
        · exact ⟨1, by tauto, by simpa using h₂, by simpa using h₁.trans h₂, by simp⟩
        · exact ⟨x, by tauto, le_rfl, h₁, h₂⟩
    have hm0 : m ≠ 0 := norm_pos_iff.1 (one_pos.trans_le h1m)
    have le : ∀ t : ℚ_[p], ‖t‖ ≤ ‖m‖ → ‖t / m‖ ≤ 1 := fun t ht => by
      rw [norm_div]
      exact div_le_one_of_le₀ ht (norm_nonneg _)
    refine ⟨⟨x / m, le x hxm⟩, ⟨y / m, le y hym⟩, ⟨1 / m, le 1 (by simpa using h1m)⟩, ?_, ?_⟩
    · have one : ∀ t : ℤ_[p], (t : ℚ_[p]) = m / m → IsUnit t := fun t ht => by
        rw [PadicInt.isUnit_iff, PadicInt.norm_def, ht, div_self hm0, norm_one]
      rcases hm with rfl | rfl | rfl
      · exact Or.inl (one _ rfl)
      · exact Or.inr (Or.inl (one _ rfl))
      · exact Or.inr (Or.inr (one _ rfl))
    · refine PadicInt.ext ?_
      change (a : ℚ_[p]) * (x / m) ^ 2 + (b : ℚ_[p]) * (y / m) ^ 2 = (1 / m) ^ 2
      field_simp
      linear_combination h
  · rintro ⟨x, y, z, hu, h⟩
    refine (solvable_iff_exists two_ne_zero ha' hb').2 ⟨x, y, z, ?_, ?_⟩
    · simp only [Ne, PadicInt.coe_eq_zero]
      rcases hu with h | h | h
      · exact Or.inl h.ne_zero
      · exact Or.inr (Or.inl h.ne_zero)
      · exact Or.inr (Or.inr h.ne_zero)
    · exact_mod_cast congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) h

noncomputable def res (u : ℤ_[p]ˣ) : (ZMod p)ˣ :=
  Units.map (PadicInt.toZMod (p := p)).toMonoidHom u

theorem coe_res (u : ℤ_[p]ˣ) : (res u : ZMod p) = PadicInt.toZMod (u : ℤ_[p]) := rfl

theorem isSquare_unit_of_res (hp : p ≠ 2) (u : ℤ_[p]ˣ) (h : IsSquare (res u : ZMod p)) :
    ∃ s : ℤ_[p]ˣ, u = s * s := by
  obtain ⟨s, hs⟩ := isSquare_of_toZMod hp u.isUnit h
  have hsu : IsUnit s := isUnit_of_mul_isUnit_left (hs ▸ u.isUnit)
  exact ⟨hsu.unit, Units.ext hs⟩

theorem prime_cast_ne_zero' : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)

theorem not_isUnit_prime : ¬IsUnit (p : ℤ_[p]) := by
  rw [PadicInt.not_isUnit_iff, PadicInt.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem toZMod_prime : PadicInt.toZMod (p : ℤ_[p]) = 0 :=
  (toZMod_eq_zero_iff _).2 not_isUnit_prime

theorem solvable_units (hp : p ≠ 2) (u v : ℤ_[p]ˣ) :
    Solvable ((u : ℤ_[p]) : ℚ_[p]) ((v : ℤ_[p]) : ℚ_[p]) := by
  have hcard : Fintype.card (ZMod p) % 2 = 1 := by
    rw [ZMod.card]
    exact (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  obtain ⟨x, y, h⟩ := FiniteField.exists_root_sum_quadratic
    (f := C (res u : ZMod p) * X ^ 2) (g := C (res v : ZMod p) * X ^ 2 - 1)
    (degree_C_mul_X_pow 2 (res u).ne_zero)
    (by rw [degree_sub_eq_left_of_degree_lt] <;> simp [degree_C_mul_X_pow 2 (res v).ne_zero]) hcard
  have h' : (res u : ZMod p) * x ^ 2 + ((res v : ZMod p) * y ^ 2 - 1) = 0 := by simpa using h
  by_cases hx : x = 0
  · have hv : IsSquare (res v : ZMod p) := by
      have hy : y ≠ 0 := by
        rintro rfl
        simp [hx] at h'
      refine ⟨y⁻¹, ?_⟩
      have e : (res v : ZMod p) * y ^ 2 = 1 := by
        rw [hx] at h'
        linear_combination h'
      field_simp
      exact e
    obtain ⟨s, rfl⟩ := isSquare_unit_of_res hp v hv
    refine ⟨0, (((s⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]), ?_⟩
    have e : (((s * s : ℤ_[p]ˣ) : ℤ_[p]) * ((s⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ 2 : ℤ_[p]) = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_one]
      congr 1
      group
    rw [zero_pow two_ne_zero, mul_zero, zero_add]
    exact_mod_cast congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) e
  · set w : ℤ_[p] := (y.val : ℤ_[p]) with hw
    set t : ℤ_[p] := ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (1 - (v : ℤ_[p]) * w ^ 2) with ht
    have htx : PadicInt.toZMod t = x ^ 2 := by
      have e : PadicInt.toZMod ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (res u : ZMod p) = 1 := by
        rw [coe_res, ← map_mul, Units.inv_mul, map_one]
      rw [ht, hw, map_mul, map_sub, map_one, map_mul, map_pow, toZMod_surjective', ← coe_res v]
      linear_combination (-PadicInt.toZMod ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) * h' + x ^ 2 * e
    have htu : IsUnit t := by
      rw [isUnit_iff_toZMod_ne_zero, htx]
      exact pow_ne_zero 2 hx
    obtain ⟨s, hs⟩ := isSquare_of_toZMod hp htu (htx ▸ IsSquare.sq x)
    refine ⟨s, w, ?_⟩
    have e : (u : ℤ_[p]) * s ^ 2 + (v : ℤ_[p]) * w ^ 2 = 1 := by
      rw [sq s, ← hs, ht, Units.mul_inv_cancel_left]
      ring
    exact_mod_cast congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) e

theorem solvable_prime_unit (hp : p ≠ 2) (u v : ℤ_[p]ˣ) :
    Solvable (((p : ℤ_[p]) * u : ℤ_[p]) : ℚ_[p]) ((v : ℤ_[p]) : ℚ_[p]) ↔
      IsSquare (res v : ZMod p) := by
  have hpu : (p : ℤ_[p]) * u ≠ 0 := mul_ne_zero prime_cast_ne_zero' u.ne_zero
  constructor
  · rw [solvable_iff_primitive hpu v.ne_zero]
    rintro ⟨x, y, z, hprim, h⟩
    have h₁ : (res v : ZMod p) * PadicInt.toZMod y ^ 2 = PadicInt.toZMod z ^ 2 := by
      have := congrArg PadicInt.toZMod h
      simpa [toZMod_prime, coe_res] using this
    by_cases hy : PadicInt.toZMod y = 0
    · exfalso
      have hz : PadicInt.toZMod z = 0 := by
        rw [hy, zero_pow two_ne_zero, mul_zero] at h₁
        exact pow_eq_zero_iff two_ne_zero |>.1 h₁.symm
      obtain ⟨y', rfl⟩ := dvd_of_toZMod_eq_zero hy
      obtain ⟨z', rfl⟩ := dvd_of_toZMod_eq_zero hz
      have e : (u : ℤ_[p]) * x ^ 2 = p * (z' ^ 2 - v * y' ^ 2) := by
        refine mul_left_cancel₀ prime_cast_ne_zero' ?_
        linear_combination h
      have hx : PadicInt.toZMod x = 0 := by
        have := congrArg PadicInt.toZMod e
        rw [map_mul, map_mul, toZMod_prime, zero_mul, map_pow] at this
        exact pow_eq_zero_iff two_ne_zero |>.1
          ((mul_eq_zero.1 this).resolve_left (res u).ne_zero)
      rcases hprim with h | h | h
      · exact (isUnit_iff_toZMod_ne_zero _).1 h hx
      · exact (isUnit_iff_toZMod_ne_zero _).1 h hy
      · exact (isUnit_iff_toZMod_ne_zero _).1 h hz
    · refine ⟨PadicInt.toZMod z / PadicInt.toZMod y, ?_⟩
      field_simp
      exact h₁
  · intro hv
    obtain ⟨s, rfl⟩ := isSquare_unit_of_res hp v hv
    have hs : ((s : ℤ_[p]) : ℚ_[p]) ≠ 0 := coe_unit_ne_zero s
    refine ⟨0, ((s : ℤ_[p]) : ℚ_[p])⁻¹, ?_⟩
    push_cast
    field_simp
    ring

theorem solvable_prime_prime (hp : p ≠ 2) (u v : ℤ_[p]ˣ) :
    Solvable (((p : ℤ_[p]) * u : ℤ_[p]) : ℚ_[p]) (((p : ℤ_[p]) * v : ℤ_[p]) : ℚ_[p]) ↔
      IsSquare (-(res u : ZMod p) * res v) := by
  have hpu : ∀ w : ℤ_[p]ˣ, (p : ℤ_[p]) * w ≠ 0 := fun w =>
    mul_ne_zero prime_cast_ne_zero' w.ne_zero
  rw [solvable_iff_primitive (hpu u) (hpu v)]
  constructor
  · rintro ⟨x, y, z, hprim, h⟩
    have hz : PadicInt.toZMod z = 0 := by
      have := congrArg PadicInt.toZMod h
      rw [map_add, map_mul, map_mul, map_mul, map_mul, toZMod_prime, map_pow PadicInt.toZMod z]
        at this
      simp only [zero_mul, add_zero] at this
      exact pow_eq_zero_iff two_ne_zero |>.1 this.symm
    obtain ⟨w, rfl⟩ := dvd_of_toZMod_eq_zero hz
    have e : (u : ℤ_[p]) * x ^ 2 + v * y ^ 2 = p * w ^ 2 := by
      refine mul_left_cancel₀ prime_cast_ne_zero' ?_
      linear_combination h
    have h₁ : (res u : ZMod p) * PadicInt.toZMod x ^ 2 +
        (res v : ZMod p) * PadicInt.toZMod y ^ 2 = 0 := by
      have := congrArg PadicInt.toZMod e
      simpa [toZMod_prime, coe_res] using this
    by_cases hx : PadicInt.toZMod x = 0
    · exfalso
      have hy : PadicInt.toZMod y = 0 := by
        rw [hx, zero_pow two_ne_zero, mul_zero, zero_add] at h₁
        exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h₁).resolve_left (res v).ne_zero)
      obtain ⟨x', rfl⟩ := dvd_of_toZMod_eq_zero hx
      obtain ⟨y', rfl⟩ := dvd_of_toZMod_eq_zero hy
      have e' : (p : ℤ_[p]) * (u * x' ^ 2 + v * y' ^ 2) = w ^ 2 := by
        refine mul_left_cancel₀ prime_cast_ne_zero' ?_
        linear_combination e
      have hw : PadicInt.toZMod w = 0 := by
        have := congrArg PadicInt.toZMod e'
        rw [map_mul, toZMod_prime, zero_mul, map_pow] at this
        exact pow_eq_zero_iff two_ne_zero |>.1 this.symm
      rcases hprim with h | h | h
      · exact (isUnit_iff_toZMod_ne_zero _).1 h hx
      · exact (isUnit_iff_toZMod_ne_zero _).1 h hy
      · exact (isUnit_iff_toZMod_ne_zero _).1 h hz
    · refine ⟨(res v : ZMod p) * PadicInt.toZMod y / PadicInt.toZMod x, ?_⟩
      field_simp
      linear_combination -h₁
  · intro hsq
    have h : IsSquare (res (-(u⁻¹ * v)) : ZMod p) := by
      obtain ⟨r, hr⟩ := hsq
      refine ⟨r / res u, ?_⟩
      have e : (res (-(u⁻¹ * v)) : ZMod p) = -((res u : ZMod p)⁻¹ * res v) := by
        have h1 : (res (u⁻¹ * v) : ZMod p) = (res u : ZMod p)⁻¹ * res v := by
          rw [show res (u⁻¹ * v) = (res u)⁻¹ * res v by unfold res; rw [map_mul, map_inv],
            Units.val_mul, Units.val_inv_eq_inv_val]
        rw [← h1, coe_res, coe_res, Units.val_neg, map_neg]
      rw [e]
      have hu := (res u).ne_zero
      field_simp
      linear_combination hr
    obtain ⟨s, hs⟩ := isSquare_unit_of_res hp _ h
    refine ⟨s, 1, 0, Or.inr (Or.inl isUnit_one), ?_⟩
    have e : (u : ℤ_[p]) * (s : ℤ_[p]) ^ 2 = -(v : ℤ_[p]) := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_neg, sq, ← hs]
      congr 1
      rw [mul_neg, mul_inv_cancel_left]
    linear_combination (p : ℤ_[p]) * e

noncomputable def legendre : (ZMod p)ˣ →* ℤˣ := (quadraticChar (ZMod p)).toUnitHom

theorem legendre_eq_one_iff (u : (ZMod p)ˣ) : legendre u = 1 ↔ IsSquare (u : ZMod p) := by
  rw [← quadraticChar_one_iff_isSquare u.ne_zero, Units.ext_iff]
  exact Iff.of_eq (by rw [legendre, MulChar.coe_toUnitHom, Units.val_one])

theorem zpow_eq_zpow_emod_two (z : ℤˣ) (n : ℤ) : z ^ n = z ^ (n % 2) := by
  conv_lhs => rw [← Int.emod_add_mul_ediv n 2]
  rw [zpow_add, zpow_mul, zpow_two, Int.units_mul_self, one_zpow, mul_one]

noncomputable def oddSymbol (i j : ℤ) (u v : (ZMod p)ˣ) : ℤˣ :=
  legendre (-1 : (ZMod p)ˣ) ^ (i * j) * legendre u ^ j * legendre v ^ i

theorem oddSymbol_emod (i j : ℤ) (u v : (ZMod p)ˣ) :
    oddSymbol i j u v = oddSymbol (i % 2) (j % 2) u v := by
  unfold oddSymbol
  rw [zpow_eq_zpow_emod_two _ (i * j), zpow_eq_zpow_emod_two _ (i % 2 * (j % 2)),
    Int.mul_emod, zpow_eq_zpow_emod_two (legendre u), zpow_eq_zpow_emod_two (legendre v)]

theorem coe_eq_unit_mul_sq {x : ℚ_[p]} (hx : x ≠ 0) :
    x = ((((p : ℤ_[p]) ^ (x.valuation % 2).toNat * unitPart x : ℤ_[p])) : ℚ_[p]) *
      ((p : ℚ_[p]) ^ (x.valuation / 2)) ^ 2 := by
  conv_lhs => rw [← unitPart_mul_zpow hx]
  have e : x.valuation = ((x.valuation % 2).toNat : ℤ) + x.valuation / 2 * 2 := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ two_ne_zero)]
    omega
  conv_lhs => arg 2; rw [e]
  push_cast
  rw [zpow_add₀ natCast_prime_ne_zero, zpow_mul, zpow_natCast, zpow_ofNat]
  ring

theorem solvable_reduce {a b : ℚ_[p]} (ha : a ≠ 0) (hb : b ≠ 0) :
    Solvable a b ↔ Solvable
      ((((p : ℤ_[p]) ^ (a.valuation % 2).toNat * unitPart a : ℤ_[p])) : ℚ_[p])
      ((((p : ℤ_[p]) ^ (b.valuation % 2).toNat * unitPart b : ℤ_[p])) : ℚ_[p]) := by
  conv_lhs => rw [coe_eq_unit_mul_sq ha, coe_eq_unit_mul_sq hb]
  exact solvable_mul_sq (zpow_ne_zero _ natCast_prime_ne_zero)
    (zpow_ne_zero _ natCast_prime_ne_zero)

theorem hilbert_eq_oddSymbol (hp : p ≠ 2) {a b : ℚ_[p]} (ha : a ≠ 0) (hb : b ≠ 0) :
    hilbert a b =
      oddSymbol a.valuation b.valuation (res (unitPart a)) (res (unitPart b)) := by
  refine hilbert_eq_of_iff ?_
  rw [solvable_reduce ha hb, oddSymbol_emod]
  generalize unitPart a = u
  generalize unitPart b = v
  rcases Int.emod_two_eq_zero_or_one a.valuation with h₁ | h₁ <;>
    rcases Int.emod_two_eq_zero_or_one b.valuation with h₂ | h₂ <;>
    simp only [h₁, h₂, Int.toNat_zero, Int.toNat_one, pow_zero, pow_one, one_mul, oddSymbol,
      mul_zero, mul_one, zpow_zero, zpow_one]
  · exact iff_of_true (solvable_units hp u v) trivial
  · rw [solvable_comm, solvable_prime_unit hp, legendre_eq_one_iff]
  · rw [solvable_prime_unit hp, legendre_eq_one_iff]
  · rw [solvable_prime_prime hp, ← map_mul, ← map_mul, legendre_eq_one_iff]
    simp

end Padic

section TwoAdic

noncomputable def res8 (u : ℤ_[2]ˣ) : (ZMod 8)ˣ :=
  Units.map (show ℤ_[2] →+* ZMod 8 from PadicInt.toZModPow 3).toMonoidHom u

noncomputable def red8 : ℤ_[2] →+* ZMod 8 := PadicInt.toZModPow 3

theorem coe_res8 (u : ℤ_[2]ˣ) : (res8 u : ZMod 8) = red8 (u : ℤ_[2]) := rfl

theorem isSquare_of_red8 {u : ℤ_[2]} (h : red8 u = 1) : IsSquare u :=
  isSquare_of_toZModPow_three h

theorem red8_natCast (n : ZMod 8) : red8 (n.val : ℤ_[2]) = n := by
  rw [map_natCast, ZMod.natCast_zmod_val]

theorem not_isUnit_of_red8 {x : ℤ_[2]} (h : ¬IsUnit (red8 x)) : ¬IsUnit x :=
  fun hx => h (hx.map red8)

theorem exists_two_mul_of_not_isUnit {x : ℤ_[2]} (h : ¬IsUnit x) : ∃ y, x = 2 * y := by
  have := dvd_of_toZMod_eq_zero ((toZMod_eq_zero_iff x).2 h)
  exact this

theorem not_isUnit_two : ¬IsUnit (2 : ℤ_[2]) := by simpa using not_isUnit_prime (p := 2)

theorem two_ne_zero_padicInt : (2 : ℤ_[2]) ≠ 0 := by simp

def epsilon (u v : (ZMod 8)ˣ) : ℤˣ :=
  if ((u : ZMod 8) = 3 ∨ (u : ZMod 8) = 7) ∧ ((v : ZMod 8) = 3 ∨ (v : ZMod 8) = 7) then -1 else 1

noncomputable def chi8 : (ZMod 8)ˣ →* ℤˣ := ZMod.χ₈.toUnitHom

theorem chi8_eq (u : (ZMod 8)ˣ) :
    chi8 u = if (u : ZMod 8) = 1 ∨ (u : ZMod 8) = 7 then 1 else -1 := by
  refine Units.ext ?_
  rw [chi8, MulChar.coe_toUnitHom]
  revert u
  decide

noncomputable def twoSymbol (i j : ℤ) (u v : (ZMod 8)ˣ) : ℤˣ :=
  chi8 u ^ j * chi8 v ^ i * epsilon u v

theorem twoSymbol_emod (i j : ℤ) (u v : (ZMod 8)ˣ) :
    twoSymbol i j u v = twoSymbol (i % 2) (j % 2) u v := by
  unfold twoSymbol
  rw [zpow_eq_zpow_emod_two (chi8 u), zpow_eq_zpow_emod_two (chi8 v)]

theorem solvable_two_of_sq {a b z : ℤ_[2]} (ha : a ≠ 0) (hb : b ≠ 0) (x y : ℤ_[2])
    (hz : IsUnit x ∨ IsUnit y ∨ IsUnit z) (h : a * x ^ 2 + b * y ^ 2 = z ^ 2) :
    Solvable (a : ℚ_[2]) (b : ℚ_[2]) :=
  (solvable_iff_primitive ha hb).2 ⟨x, y, z, hz, h⟩

theorem solvable_two_of_red8 {a b : ℤ_[2]} (ha : a ≠ 0) (hb : b ≠ 0) (x y : ℤ_[2])
    (h : red8 (a * x ^ 2 + b * y ^ 2) = 1) : Solvable (a : ℚ_[2]) (b : ℚ_[2]) := by
  obtain ⟨z, hz⟩ := isSquare_of_red8 h
  refine solvable_two_of_sq ha hb x y (z := z) (Or.inr (Or.inr ?_)) (by rw [hz, sq])
  by_contra hc
  obtain ⟨w, rfl⟩ := exists_two_mul_of_not_isUnit hc
  have h₁ := congrArg red8 hz
  rw [h, map_mul, map_mul, map_ofNat] at h₁
  have key : ∀ t : ZMod 8, (1 : ZMod 8) ≠ 2 * t * (2 * t) := by decide
  exact key _ h₁

theorem solvable_two_units (u v : ℤ_[2]ˣ) :
    Solvable ((u : ℤ_[2]) : ℚ_[2]) ((v : ℤ_[2]) : ℚ_[2]) ↔
      ¬(((res8 u : ZMod 8) = 3 ∨ (res8 u : ZMod 8) = 7) ∧
        ((res8 v : ZMod 8) = 3 ∨ (res8 v : ZMod 8) = 7)) := by
  constructor
  · rw [solvable_iff_primitive u.ne_zero v.ne_zero]
    rintro ⟨x, y, z, hprim, h⟩ ⟨hu, hv⟩
    have h₁ := congrArg red8 h
    rw [map_add, map_mul, map_mul, map_pow, map_pow, map_pow, ← coe_res8, ← coe_res8] at h₁
    have key : ∀ a b x y z : ZMod 8, (a = 3 ∨ a = 7) → (b = 3 ∨ b = 7) →
        a * x ^ 2 + b * y ^ 2 = z ^ 2 → ¬IsUnit x ∧ ¬IsUnit y ∧ ¬IsUnit z := by decide
    obtain ⟨kx, ky, kz⟩ := key _ _ _ _ _ hu hv h₁
    rcases hprim with h | h | h
    · exact not_isUnit_of_red8 kx h
    · exact not_isUnit_of_red8 ky h
    · exact not_isUnit_of_red8 kz h
  · intro h
    have key : ∀ a b : (ZMod 8)ˣ,
        ¬(((a : ZMod 8) = 3 ∨ (a : ZMod 8) = 7) ∧ ((b : ZMod 8) = 3 ∨ (b : ZMod 8) = 7)) →
        ∃ x y : ZMod 8, (a : ZMod 8) * x ^ 2 + (b : ZMod 8) * y ^ 2 = 1 := by decide
    obtain ⟨x, y, hxy⟩ := key _ _ h
    refine solvable_two_of_red8 u.ne_zero v.ne_zero (x.val : ℤ_[2]) (y.val : ℤ_[2]) ?_
    rw [map_add, map_mul, map_mul, map_pow, map_pow, red8_natCast, red8_natCast, ← coe_res8,
      ← coe_res8, hxy]

theorem solvable_two_prime_unit (u v : ℤ_[2]ˣ) :
    Solvable ((2 * u : ℤ_[2]) : ℚ_[2]) ((v : ℤ_[2]) : ℚ_[2]) ↔
      (res8 v : ZMod 8) = 1 ∨ 2 * (res8 u : ZMod 8) + (res8 v : ZMod 8) = 1 := by
  have h2u : (2 : ℤ_[2]) * u ≠ 0 := mul_ne_zero two_ne_zero_padicInt u.ne_zero
  constructor
  · rw [solvable_iff_primitive h2u v.ne_zero]
    rintro ⟨x, y, z, hprim, h⟩
    by_contra hc
    have h₁ := congrArg red8 h
    rw [map_add, map_mul, map_mul, map_mul, map_ofNat, map_pow, map_pow, map_pow, ← coe_res8,
      ← coe_res8] at h₁
    have key : ∀ a b : (ZMod 8)ˣ, ¬((b : ZMod 8) = 1 ∨ 2 * (a : ZMod 8) + b = 1) →
        ∀ x y z : ZMod 8, 2 * (a : ZMod 8) * x ^ 2 + b * y ^ 2 = z ^ 2 →
          ¬IsUnit x ∧ ¬IsUnit y ∧ ¬IsUnit z := by decide
    obtain ⟨kx, ky, kz⟩ := key _ _ hc _ _ _ h₁
    rcases hprim with h | h | h
    · exact not_isUnit_of_red8 kx h
    · exact not_isUnit_of_red8 ky h
    · exact not_isUnit_of_red8 kz h
  · intro h
    rcases h with h | h
    · refine solvable_two_of_red8 h2u v.ne_zero 0 1 ?_
      rw [zero_pow two_ne_zero, mul_zero, zero_add, one_pow, mul_one, ← coe_res8, h]
    · refine solvable_two_of_red8 h2u v.ne_zero 1 1 ?_
      rw [one_pow, mul_one, mul_one, map_add, map_mul, map_ofNat, ← coe_res8, ← coe_res8, h]

theorem solvable_two_prime_prime (u v : ℤ_[2]ˣ) :
    Solvable ((2 * u : ℤ_[2]) : ℚ_[2]) ((2 * v : ℤ_[2]) : ℚ_[2]) ↔
      (res8 u : ZMod 8) + (res8 v : ZMod 8) = 0 ∨
        (res8 u : ZMod 8) + (res8 v : ZMod 8) = 2 := by
  have h2 : ∀ w : ℤ_[2]ˣ, (2 : ℤ_[2]) * w ≠ 0 := fun w =>
    mul_ne_zero two_ne_zero_padicInt w.ne_zero
  rw [solvable_iff_primitive (h2 u) (h2 v)]
  constructor
  · rintro ⟨x, y, z, hprim, h⟩
    have hz : ¬IsUnit z := by
      intro hz
      have : IsUnit (z ^ 2) := hz.pow 2
      rw [← h, mul_assoc, mul_assoc, ← mul_add] at this
      exact not_isUnit_two (isUnit_of_mul_isUnit_left this)
    obtain ⟨w, rfl⟩ := exists_two_mul_of_not_isUnit hz
    have e : (u : ℤ_[2]) * x ^ 2 + v * y ^ 2 = 2 * w ^ 2 := by
      refine mul_left_cancel₀ two_ne_zero_padicInt ?_
      linear_combination h
    have h₁ := congrArg red8 e
    rw [map_add, map_mul, map_mul, map_mul, map_ofNat, map_pow, map_pow, map_pow, ← coe_res8,
      ← coe_res8] at h₁
    by_contra hc
    have key : ∀ a b : (ZMod 8)ˣ, ¬((a : ZMod 8) + b = 0 ∨ (a : ZMod 8) + b = 2) →
        ∀ x y w : ZMod 8, (a : ZMod 8) * x ^ 2 + b * y ^ 2 = 2 * w ^ 2 →
          ¬IsUnit x ∧ ¬IsUnit y := by decide
    obtain ⟨kx, ky⟩ := key _ _ hc _ _ _ h₁
    rcases hprim with h | h | h
    · exact not_isUnit_of_red8 kx h
    · exact not_isUnit_of_red8 ky h
    · exact hz h
  · intro h
    have key : ∀ a b : (ZMod 8)ˣ, (a : ZMod 8) + b = 0 ∨ (a : ZMod 8) + b = 2 →
        ∃ w : ZMod 8, (w = 0 ∨ w = 1) ∧
          ((a⁻¹ : (ZMod 8)ˣ) : ZMod 8) * (2 * w ^ 2 - b) = 1 := by decide
    obtain ⟨w, hw, hk⟩ := key _ _ h
    set t : ℤ_[2] := ((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * (2 * (w.val : ℤ_[2]) ^ 2 - v) with ht
    have ht1 : red8 t = 1 := by
      have e : red8 ((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) = (((res8 u)⁻¹ : (ZMod 8)ˣ) : ZMod 8) := by
        rw [show (res8 u)⁻¹ = res8 u⁻¹ by unfold res8; rw [map_inv], coe_res8]
      rw [ht, map_mul, map_sub, map_mul, map_ofNat, map_pow, red8_natCast, e, ← coe_res8, hk]
    obtain ⟨s, hs⟩ := isSquare_of_red8 ht1
    have hsu : IsUnit s := by
      have : IsUnit t := by
        by_contra hc
        obtain ⟨c, hc⟩ := exists_two_mul_of_not_isUnit hc
        have h₁ := congrArg red8 hc
        rw [ht1, map_mul, map_ofNat] at h₁
        have k : ∀ c : ZMod 8, (1 : ZMod 8) ≠ 2 * c := by decide
        exact k _ h₁
      exact isUnit_of_mul_isUnit_left (hs ▸ this)
    refine ⟨s, 1, 2 * (w.val : ℤ_[2]), Or.inl hsu, ?_⟩
    have e : (u : ℤ_[2]) * s ^ 2 = 2 * (w.val : ℤ_[2]) ^ 2 - v := by
      rw [sq s, ← hs, ht, Units.mul_inv_cancel_left]
    linear_combination 2 * e

theorem hilbert_eq_twoSymbol {a b : ℚ_[2]} (ha : a ≠ 0) (hb : b ≠ 0) :
    hilbert a b =
      twoSymbol a.valuation b.valuation (res8 (unitPart a)) (res8 (unitPart b)) := by
  refine hilbert_eq_of_iff ?_
  rw [solvable_reduce ha hb, twoSymbol_emod]
  generalize unitPart a = u
  generalize unitPart b = v
  rcases Int.emod_two_eq_zero_or_one a.valuation with h₁ | h₁ <;>
    rcases Int.emod_two_eq_zero_or_one b.valuation with h₂ | h₂ <;>
    simp only [h₁, h₂, Int.toNat_zero, Int.toNat_one, pow_zero, pow_one, one_mul, twoSymbol,
      zpow_zero, zpow_one, mul_one, Nat.cast_ofNat]
  · rw [solvable_two_units]
    unfold epsilon
    split_ifs with h
    · exact iff_of_false (not_not_intro h) (by decide)
    · exact iff_of_true h rfl
  · rw [solvable_comm, solvable_two_prime_unit, chi8_eq]
    unfold epsilon
    generalize res8 u = a
    generalize res8 v = b
    revert a b
    decide
  · rw [solvable_two_prime_unit, chi8_eq]
    unfold epsilon
    generalize res8 u = a
    generalize res8 v = b
    revert a b
    decide
  · rw [solvable_two_prime_prime, chi8_eq, chi8_eq]
    unfold epsilon
    generalize res8 u = a
    generalize res8 v = b
    revert a b
    decide

theorem epsilon_mul (u v w : (ZMod 8)ˣ) : epsilon u (v * w) = epsilon u v * epsilon u w := by
  revert u v w
  decide

end TwoAdic

instance (p : ℕ) [Fact p.Prime] : BilinearHilbert ℚ_[p] where
  two_ne_zero' := two_ne_zero
  hilbert_mul {a b c} ha hb hc := by
    by_cases hp : p = 2
    · subst hp
      have hres : res8 (unitPart (b * c)) = res8 (unitPart b) * res8 (unitPart c) := by
        rw [unitPart_mul hb hc]
        exact map_mul _ _ _
      rw [hilbert_eq_twoSymbol ha (mul_ne_zero hb hc), hilbert_eq_twoSymbol ha hb,
        hilbert_eq_twoSymbol ha hc, hres, Padic.valuation_mul hb hc]
      unfold twoSymbol
      rw [map_mul, epsilon_mul, mul_zpow, zpow_add]
      apply Additive.ofMul.injective
      simp only [ofMul_mul]
      abel
    · have hres : res (unitPart (b * c)) = res (unitPart b) * res (unitPart c) := by
        rw [unitPart_mul hb hc]
        exact map_mul _ _ _
      rw [hilbert_eq_oddSymbol hp ha (mul_ne_zero hb hc), hilbert_eq_oddSymbol hp ha hb,
        hilbert_eq_oddSymbol hp ha hc, hres, Padic.valuation_mul hb hc]
      unfold oddSymbol
      rw [mul_add, zpow_add, zpow_add, map_mul, mul_zpow]
      apply Additive.ofMul.injective
      simp only [ofMul_mul]
      abel

end Novikov.QuadraticForms
