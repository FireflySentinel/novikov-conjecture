module

public import Novikov.QuadraticForms.ProductFormula
public import Novikov.QuadraticForms.Diagonal
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

namespace Novikov.QuadraticForms

section Generic

variable {K : Type*} [Field K]

theorem isotropic_smul {ι : Type*} [Fintype ι] {a : ι → K} {ω : K} (hω : ω ≠ 0) :
    Isotropic (fun i => ω * a i) ↔ Isotropic a := by
  have e : ∀ x : ι → K, ∑ i, ω * a i * x i ^ 2 = ω * ∑ i, a i * x i ^ 2 := fun x => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  constructor <;> rintro ⟨x, hx, h⟩ <;> refine ⟨x, hx, ?_⟩
  · rw [e] at h
    exact (mul_eq_zero.1 h).resolve_left hω
  · rw [e, h, mul_zero]

theorem isotropic_two {a₁ a₂ : K} (h₁ : a₁ ≠ 0) :
    Isotropic ![a₁, a₂] ↔ IsSquare (-(a₁ * a₂)) := by
  constructor
  · rintro ⟨x, hx0, hx⟩
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hx
    have h1 : x 1 ≠ 0 := by
      intro h
      rw [h, zero_pow two_ne_zero, mul_zero, add_zero] at hx
      have h0 : x 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 hx).resolve_left h₁)
      exact hx0 (by
        funext i
        fin_cases i <;> assumption)
    refine ⟨a₁ * x 0 / x 1, ?_⟩
    field_simp
    linear_combination -hx
  · rintro ⟨r, hr⟩
    refine ⟨![r, a₁], fun h => h₁ (congrFun h 1), ?_⟩
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination -a₁ * hr

theorem isotropic_three (h2 : (2 : K) ≠ 0) {a₁ a₂ a₃ : K} (h₁ : a₁ ≠ 0) (h₂ : a₂ ≠ 0)
    (h₃ : a₃ ≠ 0) : Isotropic ![a₁, a₂, a₃] ↔ Solvable (-(a₁ * a₂)) (-(a₂ * a₃)) := by
  rw [solvable_iff_exists h2 (neg_ne_zero.2 (mul_ne_zero h₁ h₂))
    (neg_ne_zero.2 (mul_ne_zero h₂ h₃))]
  constructor
  · rintro ⟨x, hx0, hx⟩
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hx
    refine ⟨x 0, x 2, a₂ * x 1, ?_, by linear_combination (-a₂) * hx⟩
    by_contra hc
    simp only [not_or, not_not] at hc
    obtain ⟨c0, c2, c1⟩ := hc
    exact hx0 (by
      funext i
      fin_cases i
      · exact c0
      · exact (mul_eq_zero.1 c1).resolve_left h₂
      · exact c2)
  · rintro ⟨x, y, z, hne, h⟩
    refine ⟨![x, z / a₂, y], fun h0 => ?_, ?_⟩
    · have e0 : x = 0 := congrFun h0 0
      have e1 : z / a₂ = 0 := congrFun h0 1
      have e2 : y = 0 := congrFun h0 2
      rw [div_eq_zero_iff, or_iff_left h₂] at e1
      rcases hne with h | h | h
      exacts [h e0, h e2, h e1]
    · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      field_simp
      linear_combination -h

variable [BilinearHilbert K]

omit [BilinearHilbert K] in
theorem hilbert_one_right (a : K) : hilbert a 1 = 1 :=
  hilbert_eq_one_iff.2 ⟨0, 1, by ring⟩

theorem hasse_three {a₁ a₂ a₃ : K} (h₁ : a₁ ≠ 0) (h₂ : a₂ ≠ 0) (h₃ : a₃ ≠ 0) :
    hasse ![a₁, a₂, a₃] = hilbert (-(a₁ * a₂)) (-(a₂ * a₃)) := by
  have m1 : (-1 : K) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have e : List.ofFn ![a₁, a₂, a₃] = [a₁, a₂, a₃] := by simp [List.ofFn_succ]
  have n : ∀ a b : K, -(a * b) = -1 * a * b := fun a b => by ring
  have n1 : ∀ a : K, -a = -1 * a := fun a => by ring
  have self : hilbert a₂ a₂ = hilbert (-1) a₂ := by rw [hilbert_self h₂, hilbert_comm]
  rw [hasse, e]
  simp only [hasseList, List.prod_cons, List.prod_nil, mul_one]
  rw [n1 (a₂ * a₃), n1 a₃, n a₁ a₂]
  simp only [hilbert_mul_left, hilbert_mul_right, ne_eq, mul_eq_zero, not_or, not_false_eq_true,
    and_self, m1, h₁, h₂, h₃]
  rw [self, hilbert_comm a₁ (-1), hilbert_comm a₂ (-1), hilbert_comm a₃ a₂, hilbert_comm a₃ a₁,
    hilbert_comm a₂ a₁]
  generalize hilbert (-1 : K) (-1) = A
  generalize hilbert (-1) a₁ = B
  generalize hilbert (-1) a₂ = C
  generalize hilbert (-1) a₃ = D
  generalize hilbert a₁ a₂ = E
  generalize hilbert a₁ a₃ = F
  generalize hilbert a₂ a₃ = G
  revert A B C D E F G
  decide

theorem hasse_four {a b c d : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    hasse ![a, b, c, d] = hilbert (-1 : K) (-1) *
      (hilbert (-1) a * hilbert (-1) b * hilbert (-1) c * hilbert (-1) d) *
      (hilbert a b * hilbert a c * hilbert a d * hilbert b c * hilbert b d * hilbert c d) := by
  have e : List.ofFn ![a, b, c, d] = [a, b, c, d] := by simp [List.ofFn_succ]
  rw [hasse, e]
  simp only [hasseList, List.prod_cons, List.prod_nil, mul_one]
  rw [hilbert_neg hd hc, hilbert_neg (mul_ne_zero hc hd) hb,
    hilbert_neg (mul_ne_zero hb (mul_ne_zero hc hd)) ha, hilbert_mul_left hc hd hb,
    hilbert_mul_left hb (mul_ne_zero hc hd) ha, hilbert_mul_left hc hd ha, hilbert_comm d c,
    hilbert_comm c b, hilbert_comm d b, hilbert_comm b a, hilbert_comm c a, hilbert_comm d a]
  simp only [mul_comm, mul_left_comm, mul_assoc]

theorem isotropic_three_iff_hasse {a : Fin 3 → K} (ha : ∀ i, a i ≠ 0) :
    Isotropic a ↔ hasse a = 1 := by
  have e : a = ![a 0, a 1, a 2] := by
    funext i
    fin_cases i <;> rfl
  rw [e, isotropic_three BilinearHilbert.two_ne_zero' (ha 0) (ha 1) (ha 2),
    hasse_three (ha 0) (ha 1) (ha 2), hilbert_eq_one_iff]

theorem hasseList_smul {ω : K} (hω : ω ≠ 0) (l : List K) (hl : ∀ x ∈ l, x ≠ 0) :
    hasseList (l.map (ω * ·)) = hasseList l *
      hilbert ω ((-1) ^ ((l.length + 1) / 2) * if Even l.length then l.prod else 1) := by
  induction l with
  | nil => simp [hasseList, hilbert_one_right]
  | cons x l ih =>
    have hx : x ≠ 0 := hl x (by simp)
    have hl' : ∀ y ∈ l, y ≠ 0 := fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have hP : l.prod ≠ 0 := List.prod_ne_zero fun h => hl' 0 h rfl
    have hN : -l.prod ≠ 0 := neg_ne_zero.2 hP
    have m1 : (-1 : K) ≠ 0 := neg_ne_zero.2 one_ne_zero
    have hs : ∀ k : ℕ, (-1 : K) ^ k ≠ 0 := fun k => pow_ne_zero k m1
    have prod : (l.map (ω * ·)).prod = ω ^ l.length * l.prod := by
      clear ih hl hl' hP hN
      induction l with
      | nil => simp
      | cons y l ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, ih, pow_succ]
        ring
    have neg : hilbert ω (-l.prod) = hilbert ω (-1) * hilbert ω l.prod := by
      rw [← neg_one_mul, hilbert_mul_right hω m1 hP]
    rw [List.map_cons, hasseList, hasseList, ih hl', prod]
    rcases Nat.even_or_odd l.length with ⟨m, hm⟩ | ⟨m, hm⟩
    · have ev : Even l.length := ⟨m, hm⟩
      have od : ¬Even (l.length + 1) := by simp [Nat.even_add_one, ev]
      have h1 : (l.length + 1) / 2 = m := by omega
      have h2 : (l.length + 1 + 1) / 2 = m + 1 := by omega
      have e : -(ω ^ l.length * l.prod) = -l.prod * (ω ^ m) ^ 2 := by
        rw [hm]
        ring
      have sq := hilbert_mul_sq (-l.prod) (ω * x) (pow_ne_zero m hω) one_ne_zero
      rw [one_pow, mul_one] at sq
      simp only [List.length_cons, ite_eq_left ev, ite_eq_right od, mul_one, h1, h2]
      rw [e, sq, hilbert_mul_right hN hω hx, hilbert_comm (-l.prod) ω, neg, pow_succ,
        hilbert_mul_right hω (hs m) hP, hilbert_mul_right hω (hs m) m1]
      generalize hasseList l = A
      generalize hilbert (-l.prod) x = B
      generalize hilbert ω (-1) = C
      generalize hilbert ω l.prod = D
      generalize hilbert ω ((-1) ^ m) = E
      revert A B C D E
      decide
    · have od : ¬Even l.length := Nat.not_even_iff_odd.2 ⟨m, hm⟩
      have ev : Even (l.length + 1) := Nat.even_add_one.2 od
      have h1 : (l.length + 1) / 2 = m + 1 := by omega
      have h2 : (l.length + 1 + 1) / 2 = m + 1 := by omega
      have e : -(ω ^ l.length * l.prod) = -(ω * l.prod) * (ω ^ m) ^ 2 := by
        rw [hm]
        ring
      have hωP : -(ω * l.prod) ≠ 0 := neg_ne_zero.2 (mul_ne_zero hω hP)
      have sq := hilbert_mul_sq (-(ω * l.prod)) (ω * x) (pow_ne_zero m hω) one_ne_zero
      rw [one_pow, mul_one] at sq
      have first : hilbert (-(ω * l.prod)) ω = hilbert ω l.prod := by
        have : -(ω * l.prod) = -ω * l.prod := by ring
        rw [this, hilbert_comm, hilbert_mul_right hω (neg_ne_zero.2 hω) hP,
          hilbert_neg_self BilinearHilbert.two_ne_zero' hω, one_mul]
      have second : hilbert (-(ω * l.prod)) x = hilbert ω x * hilbert (-l.prod) x := by
        have : -(ω * l.prod) = ω * -l.prod := by ring
        rw [this, hilbert_mul_left hω hN hx]
      simp only [List.length_cons, List.prod_cons, ite_eq_right od, ite_eq_left ev, mul_one, h1,
        h2]
      rw [e, sq, hilbert_mul_right hωP hω hx, first, second,
        hilbert_mul_right hω (hs _) (mul_ne_zero hx hP), hilbert_mul_right hω hx hP]
      generalize hasseList l = A
      generalize hilbert (-l.prod) x = B
      generalize hilbert ω x = C
      generalize hilbert ω l.prod = D
      generalize hilbert ω ((-1) ^ (m + 1)) = E
      revert A B C D E
      decide

theorem hasse_smul {n : ℕ} {ω : K} (hω : ω ≠ 0) {a : Fin n → K} (ha : ∀ i, a i ≠ 0) :
    hasse (fun i => ω * a i) =
      hasse a * hilbert ω ((-1) ^ ((n + 1) / 2) * if Even n then ∏ i, a i else 1) := by
  have h := hasseList_smul hω (List.ofFn a) fun x hx => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact ha i
  rwa [List.map_ofFn, List.length_ofFn, List.prod_ofFn] at h

omit [BilinearHilbert K] in
theorem hasse_mul_sq {n : ℕ} {a s : Fin n → K} (ha : ∀ i, a i ≠ 0) (hs : ∀ i, s i ≠ 0) :
    hasse (fun i => a i * s i ^ 2) = hasse a := by
  induction n with
  | zero => rw [hasse_zero, hasse_zero]
  | succ n ih =>
    have ea : a = Fin.cons (a 0) (Fin.tail a) := (Fin.cons_self_tail a).symm
    have eb : (fun i => a i * s i ^ 2) =
        Fin.cons (a 0 * s 0 ^ 2) (fun i => Fin.tail a i * Fin.tail s i ^ 2) :=
      (Fin.cons_self_tail fun i => a i * s i ^ 2).symm
    have ht : ∏ i, Fin.tail s i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hs _
    conv_rhs => rw [ea]
    rw [eb, hasse_cons, hasse_cons,
      ih (a := Fin.tail a) (s := Fin.tail s) (fun i => ha _) fun i => hs _]
    congr 1
    have e : -∏ i, Fin.tail a i * Fin.tail s i ^ 2 =
        (-∏ i, Fin.tail a i) * (∏ i, Fin.tail s i) ^ 2 := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow, neg_mul]
    rw [e, hilbert_mul_sq _ _ ht (hs 0)]

omit [BilinearHilbert K] in
theorem same_mul_sq {n : ℕ} {a s : Fin n → K} (ha : ∀ i, a i ≠ 0) (hs : ∀ i, s i ≠ 0) :
    Same a (fun i => a i * s i ^ 2) :=
  ⟨Congr.mul_sq a s, (hasse_mul_sq ha hs).symm, ∏ i, s i,
    Finset.prod_ne_zero_iff.2 fun i _ => hs i, by
    rw [Finset.prod_mul_distrib, Finset.prod_pow, mul_comm]⟩

def Criterion (a : Fin 4 → K) : Prop := Isotropic a ↔ (IsSquare (∏ i, a i) → hasse a = 1)

omit [BilinearHilbert K] in
theorem Same.criterion_iff {a b : Fin 4 → K} (h : Same a b) (ha : ∀ i, a i ≠ 0)
    (hb : ∀ i, b i ≠ 0) : Criterion a ↔ Criterion b := by
  obtain ⟨t, ht, et⟩ := h.det
  have iso : Isotropic a ↔ Isotropic b :=
    ⟨(h.congr.symm hb).isotropic ha, h.congr.isotropic hb⟩
  have sq : IsSquare (∏ i, b i) ↔ IsSquare (∏ i, a i) := by
    rw [et]
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨r / t, ?_⟩
      field_simp
      linear_combination hr
    · rintro ⟨r, hr⟩
      exact ⟨t * r, by rw [hr]; ring⟩
  unfold Criterion
  rw [iso, sq, h.hasse_eq]

theorem criterion_smul_iff {a : Fin 4 → K} {ω : K} (hω : ω ≠ 0) (ha : ∀ i, a i ≠ 0) :
    Criterion (fun i => ω * a i) ↔ Criterion a := by
  have m1 : (-1 : K) ^ ((4 + 1) / 2) = 1 := by norm_num
  have prod : ∏ i, ω * a i = (ω ^ 2) ^ 2 * ∏ i, a i := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  have sq : IsSquare (∏ i, ω * a i) ↔ IsSquare (∏ i, a i) := by
    rw [prod]
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨r / ω ^ 2, ?_⟩
      field_simp
      linear_combination hr
    · rintro ⟨r, hr⟩
      exact ⟨ω ^ 2 * r, by rw [hr]; ring⟩
  have hs : IsSquare (∏ i, a i) → hasse (fun i => ω * a i) = hasse a := by
    rintro ⟨r, hr⟩
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hr
      exact Finset.prod_ne_zero_iff.2 (fun i _ => ha i) hr
    rw [hasse_smul hω ha, ite_eq_left (by decide : Even 4), m1, one_mul, hr, ← pow_two,
      hilbert_comm,
      hilbert_sq_left ω hr0, mul_one]
  unfold Criterion
  rw [isotropic_smul hω, sq]
  exact iff_congr Iff.rfl (imp_congr_right fun h => by rw [hs h])

theorem represents_binary {h₁ h₂ N : K} (a₁ : h₁ ≠ 0) (a₂ : h₂ ≠ 0) (hN : N ≠ 0) :
    Represents ![h₁, h₂] N ↔ hasse ![h₁, h₂] = hilbert (-(h₁ * h₂)) (-N) := by
  have h2 : (2 : K) ≠ 0 := BilinearHilbert.two_ne_zero'
  have hN' : -N ≠ 0 := neg_ne_zero.2 hN
  have ha : ∀ i, ![h₁, h₂] i ≠ 0 := fun i => by
    fin_cases i <;> assumption
  have key := isotropic_snoc_iff h2 ha (c := N)
  have hc : ∀ i, (Fin.cons (-N) ![h₁, h₂] : Fin 3 → K) i ≠ 0 := fun i => by
    fin_cases i <;> assumption
  rw [← key, isotropic_three_iff_hasse hc, hasse_cons, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor
  · intro h
    rw [eq_inv_of_mul_eq_one_left h, Int.units_inv_eq_self]
  · intro h
    rw [h, Int.units_mul_self]

end Generic

section Padic

variable {p : ℕ} [Fact p.Prime]

theorem exists_primitive_of_isotropic {ι : Type*} [Fintype ι] {a : ι → ℤ_[p]}
    (h : Isotropic fun i => (a i : ℚ_[p])) :
    ∃ x : ι → ℤ_[p], (∑ i, a i * x i ^ 2 = 0) ∧ ∃ i, IsUnit (x i) := by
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
  obtain ⟨y, hy⟩ : ∃ y : ι → ℤ_[p], ∀ i, (y i : ℚ_[p]) = x i / x m :=
    ⟨fun i => ⟨x i / x m, le i⟩, fun _ => rfl⟩
  refine ⟨y, ?_, m, ?_⟩
  · refine PadicInt.coe_eq_zero.1 ?_
    have e : ((∑ i, a i * y i ^ 2 : ℤ_[p]) : ℚ_[p]) =
        (∑ i, (a i : ℚ_[p]) * x i ^ 2) / x m ^ 2 := by
      rw [Finset.sum_div]
      change PadicInt.Coe.ringHom (∑ i, a i * y i ^ 2) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow]
      change (a i : ℚ_[p]) * (y i : ℚ_[p]) ^ 2 = _
      rw [hy, div_pow, mul_div_assoc]
    rw [e, hx, zero_div]
  · rw [PadicInt.isUnit_iff, PadicInt.norm_def, hy, div_self hm0, norm_one]

theorem isotropic_of_int {ι : Type*} [Fintype ι] {a x : ι → ℤ_[p]} (h : ∑ i, a i * x i ^ 2 = 0)
    {i : ι} (hi : x i ≠ 0) : Isotropic fun i => (a i : ℚ_[p]) := by
  refine ⟨fun i => (x i : ℚ_[p]), fun hc => hi (PadicInt.coe_eq_zero.1 (congrFun hc i)), ?_⟩
  have := congrArg PadicInt.Coe.ringHom h
  rw [map_sum, map_zero] at this
  refine (Finset.sum_congr rfl fun j _ => ?_).trans this
  rw [map_mul, map_pow]
  rfl

theorem isSquare_unit_iff_res (hp : p ≠ 2) (u : ℤ_[p]ˣ) :
    IsSquare ((u : ℤ_[p]) : ℚ_[p]) ↔ IsSquare (res u : ZMod p) := by
  constructor
  · rintro ⟨t, ht⟩
    have hn : ‖t‖ ≤ 1 := by
      have h1 : ‖t‖ * ‖t‖ = 1 := by
        rw [← norm_mul, ← ht, ← PadicInt.norm_def, PadicInt.norm_units]
      nlinarith [norm_nonneg t]
    obtain ⟨y, hy⟩ : ∃ y : ℤ_[p], (y : ℚ_[p]) = t := ⟨⟨t, hn⟩, rfl⟩
    have e : (u : ℤ_[p]) = y * y := PadicInt.ext (by rw [PadicInt.coe_mul, hy]; exact ht)
    exact ⟨PadicInt.toZMod y, by rw [coe_res, e, map_mul]⟩
  · intro h
    obtain ⟨s, hs⟩ := isSquare_unit_of_res hp u h
    exact ⟨(s : ℤ_[p]), by rw [hs, Units.val_mul, PadicInt.coe_mul]⟩

theorem isSquare_mul_sq_iff {K : Type*} [Field K] {a t : K} (ht : t ≠ 0) :
    IsSquare (a * t ^ 2) ↔ IsSquare a := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r / t, ?_⟩
    field_simp
    linear_combination hr
  · rintro ⟨r, hr⟩
    exact ⟨r * t, by rw [hr]; ring⟩

theorem not_isSquare_of_odd_valuation {x : ℚ_[p]} (hx : x ≠ 0) (h : x.valuation % 2 = 1) :
    ¬IsSquare x := by
  rintro ⟨r, hr⟩
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hx (by rw [hr, mul_zero])
  rw [hr, Padic.valuation_mul hr0 hr0] at h
  omega

theorem isotropic_of_three {a : Fin 4 → ℚ_[p]} (h : Isotropic ![a 0, a 1, a 2]) : Isotropic a := by
  obtain ⟨x, hx0, hx⟩ := h
  refine ⟨![x 0, x 1, x 2, 0], fun hc => hx0 ?_, ?_⟩
  · funext i
    fin_cases i
    exacts [congrFun hc 0, congrFun hc 1, congrFun hc 2]
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hx
    simp [Fin.sum_univ_four, hx]

theorem isotropic_of_two {a : Fin 4 → ℚ_[p]} {i j : Fin 4} (hij : i ≠ j)
    (h : Isotropic ![a i, a j]) : Isotropic a := by
  obtain ⟨x, hx0, hx⟩ := h
  refine ⟨fun k => (if k = i then x 0 else 0) + if k = j then x 1 else 0, fun hc => hx0 ?_, ?_⟩
  · funext l
    fin_cases l
    · simpa [hij] using congrFun hc i
    · simpa [hij.symm] using congrFun hc j
  · have e : ∀ k, a k * ((if k = i then x 0 else 0) + if k = j then x 1 else 0) ^ 2 =
        (if k = i then a i * x 0 ^ 2 else 0) + if k = j then a j * x 1 ^ 2 else 0 := by
      intro k
      by_cases h1 : k = i
      · subst h1
        simp [hij]
      · by_cases h2 : k = j
        · subst h2
          simp [h1]
        · simp [h1, h2]
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simpa [Fin.sum_univ_two] using hx

theorem criterion_odd (hp : p ≠ 2) (u : Fin 4 → ℤ_[p]ˣ) (e₂ e₃ : ℕ) (he : e₂ ≤ e₃) (h₃ : e₃ ≤ 1) :
    Criterion ![((u 0 : ℤ_[p]) : ℚ_[p]), ((u 1 : ℤ_[p]) : ℚ_[p]),
      (p : ℚ_[p]) ^ e₂ * ((u 2 : ℤ_[p]) : ℚ_[p]),
      (p : ℚ_[p]) ^ e₃ * ((u 3 : ℤ_[p]) : ℚ_[p])] := by
  have hu : ∀ i, ((u i : ℤ_[p]) : ℚ_[p]) ≠ 0 := fun i => coe_unit_ne_zero _
  have hpp : (p : ℚ_[p]) ≠ 0 := natCast_prime_ne_zero
  have m1 : (-1 : ℚ_[p]) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have units : ∀ v w : ℤ_[p]ˣ, hilbert ((v : ℤ_[p]) : ℚ_[p]) ((w : ℤ_[p]) : ℚ_[p]) = 1 :=
    fun v w => hilbert_eq_one_of_valuation hp (coe_unit_ne_zero _) (coe_unit_ne_zero _)
      (valuation_coe_unit _) (valuation_coe_unit _)
  have neg1 : (-1 : ℚ_[p]) = (((-1 : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) := by simp
  have um : ∀ w : ℤ_[p]ˣ, hilbert (-1) ((w : ℤ_[p]) : ℚ_[p]) = 1 := fun w => by
    rw [neg1]
    exact units _ _
  have mm : hilbert (-1 : ℚ_[p]) (-1) = 1 := by
    conv_lhs => arg 2; rw [neg1]
    exact um _
  have ternary : ∀ i j k : Fin 4, Isotropic ![((u i : ℤ_[p]) : ℚ_[p]),
      ((u j : ℤ_[p]) : ℚ_[p]), ((u k : ℤ_[p]) : ℚ_[p])] := by
    intro i j k
    rw [isotropic_three two_ne_zero (hu _) (hu _) (hu _)]
    have h := solvable_units hp (-(u i * u j)) (-(u j * u k))
    simpa using h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (he.trans h₃) with rfl | rfl
  · rw [pow_zero, one_mul]
    have iso : Isotropic ![((u 0 : ℤ_[p]) : ℚ_[p]), ((u 1 : ℤ_[p]) : ℚ_[p]),
        ((u 2 : ℤ_[p]) : ℚ_[p]), (p : ℚ_[p]) ^ e₃ * ((u 3 : ℤ_[p]) : ℚ_[p])] :=
      isotropic_of_three (ternary 0 1 2)
    refine iff_of_true iso fun hsq => ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h₃ with rfl | rfl
    · rw [pow_zero, one_mul]
      have all : ∀ l : List ℤ_[p]ˣ,
          hasseList (l.map fun v : ℤ_[p]ˣ => ((v : ℤ_[p]) : ℚ_[p])) = 1 := by
        intro l
        induction l with
        | nil => exact mm
        | cons v l ih =>
          have prod : -(l.map fun v : ℤ_[p]ˣ => ((v : ℤ_[p]) : ℚ_[p])).prod =
              (((-l.prod : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) := by
            have e : ∀ l : List ℤ_[p]ˣ, (l.map fun v : ℤ_[p]ˣ => ((v : ℤ_[p]) : ℚ_[p])).prod =
                (((l.prod : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) := by
              intro l
              induction l with
              | nil => simp
              | cons w l ih =>
                rw [List.map_cons, List.prod_cons, List.prod_cons, ih, Units.val_mul,
                  PadicInt.coe_mul]
            rw [e, Units.val_neg, PadicInt.coe_neg]
          rw [List.map_cons, hasseList, ih, prod, units, one_mul]
      exact all [u 0, u 1, u 2, u 3]
    · refine absurd hsq (not_isSquare_of_odd_valuation ?_ ?_)
      · exact Finset.prod_ne_zero_iff.2 fun i _ => by
          fin_cases i <;> simp [hu, hpp]
      · have e : ∏ i, ![((u 0 : ℤ_[p]) : ℚ_[p]), ((u 1 : ℤ_[p]) : ℚ_[p]),
            ((u 2 : ℤ_[p]) : ℚ_[p]), (p : ℚ_[p]) ^ 1 * ((u 3 : ℤ_[p]) : ℚ_[p])] i =
            (((u 0 * u 1 * u 2 * u 3 : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ (1 : ℤ) := by
          simp [Fin.prod_univ_four]
          ring
        rw [e, valuation_unit_mul_zpow]
        rfl
  · obtain rfl : e₃ = 1 := le_antisymm h₃ he
    rw [pow_one]
    set c := ![((u 0 : ℤ_[p]) : ℚ_[p]), ((u 1 : ℤ_[p]) : ℚ_[p]),
      (p : ℚ_[p]) * ((u 2 : ℤ_[p]) : ℚ_[p]), (p : ℚ_[p]) * ((u 3 : ℤ_[p]) : ℚ_[p])] with hc
    have up : ∀ w : ℤ_[p]ˣ, hilbert (p : ℚ_[p]) ((w : ℤ_[p]) : ℚ_[p]) = 1 ↔
        IsSquare (res w : ZMod p) := fun w => by
      have h := solvable_prime_unit hp 1 w
      rw [Units.val_one, mul_one, PadicInt.coe_natCast] at h
      rw [hilbert_eq_one_iff, h]
    have hasse_c : hasse c = hilbert (p : ℚ_[p])
        (((-(u 2 * u 3) : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) := by
      have e : (((-(u 2 * u 3) : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) =
          -1 * ((u 2 : ℤ_[p]) : ℚ_[p]) * ((u 3 : ℤ_[p]) : ℚ_[p]) := by
        simp
      have self : hilbert (p : ℚ_[p]) p = hilbert (p : ℚ_[p]) (-1) := hilbert_self hpp
      have pu : ∀ w : ℤ_[p]ˣ, hilbert ((w : ℤ_[p]) : ℚ_[p]) p =
          hilbert (p : ℚ_[p]) ((w : ℤ_[p]) : ℚ_[p]) := fun w => hilbert_comm _ _
      have pm : hilbert (-1 : ℚ_[p]) p = hilbert (p : ℚ_[p]) (-1) := hilbert_comm _ _
      have h2 := mul_ne_zero hpp (hu 2)
      have h3 := mul_ne_zero hpp (hu 3)
      have expand : hasse c = hilbert (-1 : ℚ_[p]) (-1) *
          hilbert (-1) ((p : ℚ_[p]) * ((u 3 : ℤ_[p]) : ℚ_[p])) *
          hilbert (-((p : ℚ_[p]) * ((u 3 : ℤ_[p]) : ℚ_[p])))
            ((p : ℚ_[p]) * ((u 2 : ℤ_[p]) : ℚ_[p])) *
          hilbert (-((p : ℚ_[p]) * ((u 2 : ℤ_[p]) : ℚ_[p]) *
            ((p : ℚ_[p]) * ((u 3 : ℤ_[p]) : ℚ_[p])))) ((u 1 : ℤ_[p]) : ℚ_[p]) *
          hilbert (-(((u 1 : ℤ_[p]) : ℚ_[p]) * ((p : ℚ_[p]) * ((u 2 : ℤ_[p]) : ℚ_[p]) *
            ((p : ℚ_[p]) * ((u 3 : ℤ_[p]) : ℚ_[p]))))) ((u 0 : ℤ_[p]) : ℚ_[p]) := by
        rw [hc]
        simp only [hasse, List.ofFn_succ, List.ofFn_zero, hasseList, List.prod_cons,
          List.prod_nil, mul_one, Matrix.cons_val_zero, Matrix.cons_val_succ, mul_assoc]
      rw [expand, e, hilbert_neg h3 h2, hilbert_neg (mul_ne_zero h2 h3) (hu 1),
        hilbert_neg (mul_ne_zero (hu 1) (mul_ne_zero h2 h3)) (hu 0)]
      simp only [hilbert_mul_left, hilbert_mul_right, ne_eq, mul_eq_zero, not_or, not_false_eq_true,
        and_self, m1, hu, hpp, um, units, mm, pu, pm, self, one_mul, mul_one]
      generalize hilbert (p : ℚ_[p]) (-1) = A
      generalize hilbert (p : ℚ_[p]) (((u 0 : ℤ_[p])) : ℚ_[p]) = B
      generalize hilbert (p : ℚ_[p]) (((u 1 : ℤ_[p])) : ℚ_[p]) = C
      generalize hilbert (p : ℚ_[p]) (((u 2 : ℤ_[p])) : ℚ_[p]) = D
      generalize hilbert (p : ℚ_[p]) (((u 3 : ℤ_[p])) : ℚ_[p]) = E
      revert A B C D E
      decide
    have prod_c : ∏ i, c i =
        (((u 0 * u 1 * u 2 * u 3 : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ 2 := by
      rw [hc]
      simp [Fin.prod_univ_four]
      ring
    have hsq : IsSquare (∏ i, c i) ↔ IsSquare (res (u 0 * u 1 * u 2 * u 3) : ZMod p) := by
      rw [prod_c, isSquare_mul_sq_iff hpp, isSquare_unit_iff_res hp]
    have res_neg : ∀ v w : ℤ_[p]ˣ, (res (-(v * w)) : ZMod p) = -((res v : ZMod p) * res w) := by
      intro v w
      rw [coe_res, coe_res, coe_res, Units.val_neg, Units.val_mul, map_neg, map_mul]
    have res_four : (res (u 0 * u 1 * u 2 * u 3) : ZMod p) =
        (res (-(u 0 * u 1)) : ZMod p) * res (-(u 2 * u 3)) := by
      rw [res_neg, res_neg]
      simp only [coe_res, Units.val_mul, map_mul]
      ring
    have binary : ∀ i j : Fin 4, IsSquare (res (-(u i * u j)) : ZMod p) →
        Isotropic ![((u i : ℤ_[p]) : ℚ_[p]), ((u j : ℤ_[p]) : ℚ_[p])] := by
      intro i j h
      rw [← isSquare_unit_iff_res hp] at h
      rw [isotropic_two (hu _)]
      simpa using h
    unfold Criterion
    rw [hsq, hasse_c, up, res_four]
    have mulsq : ∀ x y : (ZMod p)ˣ, IsSquare ((x : ZMod p) * y) ↔
        (IsSquare (x : ZMod p) ↔ IsSquare (y : ZMod p)) := by
      intro x y
      rw [← Units.val_mul, ← legendre_eq_one_iff, ← legendre_eq_one_iff, ← legendre_eq_one_iff,
        map_mul]
      generalize legendre x = a
      generalize legendre y = b
      revert a b
      decide
    rw [mulsq]
    by_cases h23 : IsSquare (res (-(u 2 * u 3)) : ZMod p)
    · have iso : Isotropic c := by
        refine isotropic_of_two (i := 2) (j := 3) (by decide) ?_
        have e : ![c 2, c 3] = fun i => (p : ℚ_[p]) *
            ![((u 2 : ℤ_[p]) : ℚ_[p]), ((u 3 : ℤ_[p]) : ℚ_[p])] i := by
          funext i
          fin_cases i <;> rfl
        rw [e, isotropic_smul hpp]
        exact binary 2 3 h23
      exact iff_of_true iso fun _ => h23
    by_cases h01 : IsSquare (res (-(u 0 * u 1)) : ZMod p)
    · have iso : Isotropic c := isotropic_of_two (i := 0) (j := 1) (by decide) (binary 0 1 h01)
      exact iff_of_true iso fun h => absurd (h.1 h01) h23
    · refine iff_of_false (fun iso => ?_) fun h => h23 (h (iff_of_false h01 h23))
      set a : Fin 4 → ℤ_[p] := ![(u 0 : ℤ_[p]), (u 1 : ℤ_[p]), (p : ℤ_[p]) * u 2,
        (p : ℤ_[p]) * u 3] with ha
      have ec : c = fun i => (a i : ℚ_[p]) := by
        funext i
        fin_cases i <;> simp [hc, ha]
      rw [ec] at iso
      obtain ⟨x, hx, i, hi⟩ := exists_primitive_of_isotropic iso
      rw [Fin.sum_univ_four] at hx
      change (u 0 : ℤ_[p]) * x 0 ^ 2 + (u 1 : ℤ_[p]) * x 1 ^ 2 +
        (p : ℤ_[p]) * u 2 * x 2 ^ 2 + (p : ℤ_[p]) * u 3 * x 3 ^ 2 = 0 at hx
      have aniso : ∀ (v w : ℤ_[p]ˣ) (y z : ℤ_[p]), ¬IsSquare (res (-(v * w)) : ZMod p) →
          PadicInt.toZMod ((v : ℤ_[p]) * y ^ 2 + (w : ℤ_[p]) * z ^ 2) = 0 →
          PadicInt.toZMod y = 0 ∧ PadicInt.toZMod z = 0 := by
        intro v w y z hns h
        rw [map_add, map_mul, map_mul, map_pow, map_pow, ← coe_res, ← coe_res] at h
        by_cases hy : PadicInt.toZMod y = 0
        · rw [hy, zero_pow two_ne_zero, mul_zero, zero_add] at h
          exact ⟨hy, pow_eq_zero_iff two_ne_zero |>.1
            ((mul_eq_zero.1 h).resolve_left (res w).ne_zero)⟩
        · refine absurd ⟨(res w : ZMod p) * PadicInt.toZMod z / PadicInt.toZMod y, ?_⟩ hns
          rw [res_neg]
          field_simp
          linear_combination -h
      have h₁ := aniso (u 0) (u 1) (x 0) (x 1) h01 (by
        have := congrArg PadicInt.toZMod hx
        rw [map_zero, map_add, map_add, map_mul _ ((p : ℤ_[p]) * _),
          map_mul _ ((p : ℤ_[p]) * _), map_mul _ (p : ℤ_[p]), map_mul _ (p : ℤ_[p]),
          toZMod_prime] at this
        simpa using this)
      obtain ⟨y0, hy0⟩ := dvd_of_toZMod_eq_zero h₁.1
      obtain ⟨y1, hy1⟩ := dvd_of_toZMod_eq_zero h₁.2
      have hx' : (u 2 : ℤ_[p]) * x 2 ^ 2 + u 3 * x 3 ^ 2 =
          (p : ℤ_[p]) * -((u 0 : ℤ_[p]) * y0 ^ 2 + u 1 * y1 ^ 2) := by
        refine mul_left_cancel₀ prime_cast_ne_zero' ?_
        rw [hy0, hy1] at hx
        linear_combination hx
      have h₂ := aniso (u 2) (u 3) (x 2) (x 3) h23 (by
        rw [hx', map_mul, toZMod_prime, zero_mul])
      have : PadicInt.toZMod (x i) = 0 := by
        fin_cases i
        exacts [h₁.1, h₁.2, h₂.1, h₂.2]
      exact (isUnit_iff_toZMod_ne_zero _).1 hi this

end Padic

section TwoAdic

def symbolTwo (i j : ℕ) (u v : (ZMod 8)ˣ) : ℤˣ :=
  (if (u : ZMod 8) = 1 ∨ (u : ZMod 8) = 7 then 1 else -1) ^ j *
    (if (v : ZMod 8) = 1 ∨ (v : ZMod 8) = 7 then 1 else -1) ^ i * epsilon u v

theorem hilbert_two_units (u v : ℤ_[2]ˣ) (i j : ℕ) :
    hilbert ((2 : ℚ_[2]) ^ i * ((u : ℤ_[2]) : ℚ_[2])) ((2 : ℚ_[2]) ^ j * ((v : ℤ_[2]) : ℚ_[2])) =
      symbolTwo i j (res8 u) (res8 v) := by
  have form : ∀ (w : ℤ_[2]ˣ) (k : ℕ), (2 : ℚ_[2]) ^ k * ((w : ℤ_[2]) : ℚ_[2]) =
      ((w : ℤ_[2]) : ℚ_[2]) * ((2 : ℕ) : ℚ_[2]) ^ (k : ℤ) := fun w k => by
    rw [zpow_natCast, Nat.cast_ofNat, mul_comm]
  have ne : ∀ (w : ℤ_[2]ˣ) (k : ℕ), (2 : ℚ_[2]) ^ k * ((w : ℤ_[2]) : ℚ_[2]) ≠ 0 := fun w k =>
    mul_ne_zero (pow_ne_zero _ two_ne_zero) (coe_unit_ne_zero w)
  rw [hilbert_eq_twoSymbol (ne u i) (ne v j), form u i, form v j, valuation_unit_mul_zpow,
    valuation_unit_mul_zpow, unitPart_unit_mul_zpow, unitPart_unit_mul_zpow]
  unfold twoSymbol symbolTwo
  rw [chi8_eq, chi8_eq, zpow_natCast, zpow_natCast]

theorem isotropic_two_of_witness {a : Fin 4 → ℤ_[2]} (s : Fin 4 → ZMod 8)
    (h : ∑ i, red8 (a i) * s i ^ 2 = 0) {i : Fin 4} (hi : IsUnit (a i)) (hs : s i ^ 2 = 1) :
    Isotropic fun i => (a i : ℚ_[2]) := by
  set w : Fin 4 → ℤ_[2] := fun j => ((s j).val : ℤ_[2]) with hw
  have hw8 : ∀ j, red8 (w j) = s j := fun j => red8_natCast _
  set r : ℤ_[2] := ∑ j ∈ Finset.univ.erase i, a j * w j ^ 2 with hr
  set t : ℤ_[2] := ((hi.unit⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * -r with ht
  have hred : red8 (a i) + red8 r = 0 := by
    rw [hr, map_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hs, mul_one] at h
    rw [← h]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul, map_pow, hw8]
  have ht1 : red8 t = 1 := by
    have e : red8 ((hi.unit⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * red8 (a i) = 1 := by
      rw [← map_mul, IsUnit.val_inv_mul, map_one]
    rw [ht, map_mul, map_neg]
    have : -red8 r = red8 (a i) := by linear_combination -hred
    rw [this, e]
  obtain ⟨z, hz⟩ := isSquare_of_red8 ht1
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hz
    rw [hz, map_zero] at ht1
    exact (by decide : (0 : ZMod 8) ≠ 1) ht1
  set x : Fin 4 → ℤ_[2] := Function.update w i z with hx
  have hsum : ∑ j, a j * x j ^ 2 = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have e1 : x i = z := Function.update_self ..
    have e2 : ∑ j ∈ Finset.univ.erase i, a j * x j ^ 2 = r := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hx, Function.update_of_ne (Finset.mem_erase.1 hj).1]
    have e3 : a i * t = -r := by
      rw [ht, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
    rw [e1, e2, sq, ← hz, e3, neg_add_cancel]
  exact isotropic_of_int hsum (i := i) (by rw [hx, Function.update_self]; exact hz0)

theorem not_isotropic_two_of_mod8 {a : Fin 4 → ℤ_[2]}
    (h : ∀ s : Fin 4 → ZMod 8, (∀ i, s i = 0 ∨ s i = 1 ∨ s i = 4) →
      ∑ i, red8 (a i) * s i = 0 → ∀ i, s i ≠ 1) :
    ¬Isotropic fun i => (a i : ℚ_[2]) := by
  intro iso
  obtain ⟨x, hx, i, hi⟩ := exists_primitive_of_isotropic iso
  have squares : ∀ y : ZMod 8, y ^ 2 = 0 ∨ y ^ 2 = 1 ∨ y ^ 2 = 4 := by decide
  have unit : ∀ y : ZMod 8, IsUnit y → y ^ 2 = 1 := by decide
  refine h (fun j => red8 (x j) ^ 2) (fun j => squares _) ?_ i (unit _ (hi.map red8))
  have := congrArg red8 hx
  rw [map_sum, map_zero] at this
  refine (Finset.sum_congr rfl fun j _ => ?_).trans this
  rw [map_mul, map_pow]

def Witness (c₀ c₁ c₂ c₃ : ZMod 8) (u₀ u₁ u₂ u₃ : Bool) : Prop :=
  ∃ x ∈ [(0 : ZMod 8), 1, 4], ∃ y ∈ [(0 : ZMod 8), 1, 4], ∃ z ∈ [(0 : ZMod 8), 1, 4],
    ∃ w ∈ [(0 : ZMod 8), 1, 4], c₀ * x + c₁ * y + c₂ * z + c₃ * w = 0 ∧
      (u₀ = true ∧ x = 1 ∨ u₁ = true ∧ y = 1 ∨ u₂ = true ∧ z = 1 ∨ u₃ = true ∧ w = 1)

def NoPair (c₀ c₁ c₂ c₃ : ZMod 8) : Prop :=
  ∀ x ∈ [(0 : ZMod 8), 1, 4], ∀ y ∈ [(0 : ZMod 8), 1, 4], ∀ z ∈ [(0 : ZMod 8), 1, 4],
    ∀ w ∈ [(0 : ZMod 8), 1, 4], c₀ * x + c₁ * y + c₂ * z + c₃ * w = 0 → x ≠ 1 ∧ y ≠ 1

instance (c₀ c₁ c₂ c₃ : ZMod 8) : Decidable (NoPair c₀ c₁ c₂ c₃) := by
  unfold NoPair
  infer_instance

def NoSolution (c₀ c₁ c₂ c₃ : ZMod 8) : Prop :=
  ∀ x ∈ [(0 : ZMod 8), 1, 4], ∀ y ∈ [(0 : ZMod 8), 1, 4], ∀ z ∈ [(0 : ZMod 8), 1, 4],
    ∀ w ∈ [(0 : ZMod 8), 1, 4], c₀ * x + c₁ * y + c₂ * z + c₃ * w = 0 →
      x ≠ 1 ∧ y ≠ 1 ∧ z ≠ 1 ∧ w ≠ 1

instance (c₀ c₁ c₂ c₃ : ZMod 8) (u₀ u₁ u₂ u₃ : Bool) :
    Decidable (Witness c₀ c₁ c₂ c₃ u₀ u₁ u₂ u₃) := by
  unfold Witness
  infer_instance

instance (c₀ c₁ c₂ c₃ : ZMod 8) : Decidable (NoSolution c₀ c₁ c₂ c₃) := by
  unfold NoSolution
  infer_instance

def symbolHasse (e₂ e₃ : ℕ) (b₀ b₁ b₂ b₃ : (ZMod 8)ˣ) : ℤˣ :=
  symbolTwo 0 0 (-1) (-1) *
    (symbolTwo 0 0 (-1) b₀ * symbolTwo 0 0 (-1) b₁ * symbolTwo 0 e₂ (-1) b₂ *
      symbolTwo 0 e₃ (-1) b₃) *
    (symbolTwo 0 0 b₀ b₁ * symbolTwo 0 e₂ b₀ b₂ * symbolTwo 0 e₃ b₀ b₃ *
      symbolTwo 0 e₂ b₁ b₂ * symbolTwo 0 e₃ b₁ b₃ * symbolTwo e₂ e₃ b₂ b₃)

theorem check_two_zero : ∀ b₁ b₂ b₃ : (ZMod 8)ˣ,
    if (((b₁ : ZMod 8) * b₂ * b₃ = 1 → symbolHasse 0 0 1 b₁ b₂ b₃ = 1)) then
      Witness 1 b₁ b₂ b₃ true true true true
    else NoSolution 1 b₁ b₂ b₃ := by decide

theorem check_two_one : ∀ b₁ b₂ b₃ : (ZMod 8)ˣ,
    Witness 1 b₁ b₂ (2 * b₃) true true true false := by decide

theorem check_two_seven : ∀ b₀ b₁ b₂ b₃ : (ZMod 8)ˣ, (b₀ : ZMod 8) * b₁ = 7 →
    ((b₀ : ZMod 8) * b₁ * b₂ * b₃ = 1 → symbolHasse 1 1 b₀ b₁ b₂ b₃ = 1) ∧
      (b₀ : ZMod 8) * 1 + b₁ * 1 + 2 * b₂ * 0 + 2 * b₃ * 0 = 0 := by decide

theorem check_two_three : ∀ b₁ b₂ b₃ : (ZMod 8)ˣ, (b₁ : ZMod 8) = 3 → (b₂ : ZMod 8) * b₃ = 3 →
    (b₁ : ZMod 8) * b₂ * b₃ = 1 ∧ symbolHasse 1 1 1 b₁ b₂ b₃ = -1 ∧
      NoPair 1 b₁ (2 * b₂) (2 * b₃) ∧ NoPair b₂ b₃ (2 * 1) (2 * b₁) := by decide

theorem hasse_two_four (u : Fin 4 → ℤ_[2]ˣ) (e₂ e₃ : ℕ) :
    hasse ![((u 0 : ℤ_[2]) : ℚ_[2]), ((u 1 : ℤ_[2]) : ℚ_[2]),
      (2 : ℚ_[2]) ^ e₂ * ((u 2 : ℤ_[2]) : ℚ_[2]), (2 : ℚ_[2]) ^ e₃ * ((u 3 : ℤ_[2]) : ℚ_[2])] =
      symbolHasse e₂ e₃ (res8 (u 0)) (res8 (u 1)) (res8 (u 2)) (res8 (u 3)) := by
  have hu : ∀ i, ((u i : ℤ_[2]) : ℚ_[2]) ≠ 0 := fun i => coe_unit_ne_zero _
  have hp : ∀ (k : ℕ) (i), (2 : ℚ_[2]) ^ k * ((u i : ℤ_[2]) : ℚ_[2]) ≠ 0 := fun k i =>
    mul_ne_zero (pow_ne_zero _ two_ne_zero) (hu i)
  have zero : ∀ i, ((u i : ℤ_[2]) : ℚ_[2]) = (2 : ℚ_[2]) ^ 0 * ((u i : ℤ_[2]) : ℚ_[2]) :=
    fun i => by rw [pow_zero, one_mul]
  have neg : (-1 : ℚ_[2]) = (2 : ℚ_[2]) ^ 0 * (((-1 : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) := by simp
  have rneg : res8 (-1) = -1 := Units.ext (by
    rw [coe_res8, Units.val_neg, Units.val_one, map_neg, map_one, Units.val_neg, Units.val_one])
  rw [hasse_four (hu 0) (hu 1) (hp e₂ 2) (hp e₃ 3), zero 0, zero 1, neg]
  simp only [hilbert_two_units, rneg]
  rfl

theorem isSquare_two_iff (w : ℤ_[2]ˣ) (k : ℕ) :
    IsSquare ((2 : ℚ_[2]) ^ k * ((w : ℤ_[2]) : ℚ_[2])) ↔ Even k ∧ (res8 w : ZMod 8) = 1 := by
  have hw : ((w : ℤ_[2]) : ℚ_[2]) ≠ 0 := coe_unit_ne_zero w
  have even : ∀ m, IsSquare ((2 : ℚ_[2]) ^ (m + m) * ((w : ℤ_[2]) : ℚ_[2])) ↔
      (res8 w : ZMod 8) = 1 := by
    intro m
    have e : (2 : ℚ_[2]) ^ (m + m) * ((w : ℤ_[2]) : ℚ_[2]) =
        ((w : ℤ_[2]) : ℚ_[2]) * ((2 : ℚ_[2]) ^ m) ^ 2 := by ring
    rw [e, isSquare_mul_sq_iff (pow_ne_zero _ two_ne_zero)]
    constructor
    · rintro ⟨t, ht⟩
      have hn : ‖t‖ ≤ 1 := by
        have h1 : ‖t‖ * ‖t‖ = 1 := by
          rw [← norm_mul, ← ht, ← PadicInt.norm_def, PadicInt.norm_units]
        nlinarith [norm_nonneg t]
      obtain ⟨y, hy⟩ : ∃ y : ℤ_[2], (y : ℚ_[2]) = t := ⟨⟨t, hn⟩, rfl⟩
      have e : (w : ℤ_[2]) = y * y := PadicInt.ext (by rw [PadicInt.coe_mul, hy]; exact ht)
      have hy' : IsUnit (red8 y) :=
        (isUnit_of_mul_isUnit_left (e ▸ w.isUnit)).map red8
      have k : ∀ z : ZMod 8, IsUnit z → z * z = 1 := by decide
      rw [coe_res8, e, map_mul]
      exact k _ hy'
    · intro h
      rw [coe_res8] at h
      obtain ⟨s, hs⟩ := isSquare_of_red8 h
      exact ⟨(s : ℤ_[2]), by rw [hs, PadicInt.coe_mul]⟩
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | hk
  · rw [even m]
    exact ⟨fun h => ⟨⟨m, rfl⟩, h⟩, fun h => h.2⟩
  · refine iff_of_false (not_isSquare_of_odd_valuation
      (mul_ne_zero (pow_ne_zero _ two_ne_zero) hw) ?_) fun h => Nat.not_even_iff_odd.2 hk h.1
    have e : (2 : ℚ_[2]) ^ k * ((w : ℤ_[2]) : ℚ_[2]) =
        ((w : ℤ_[2]) : ℚ_[2]) * ((2 : ℕ) : ℚ_[2]) ^ (k : ℤ) := by
      rw [zpow_natCast, Nat.cast_ofNat, mul_comm]
    rw [e, valuation_unit_mul_zpow]
    rw [Nat.odd_iff] at hk
    omega

theorem isSquare_prod_two (u : Fin 4 → ℤ_[2]ˣ) (e₂ e₃ : ℕ) :
    IsSquare (∏ i, ![((u 0 : ℤ_[2]) : ℚ_[2]), ((u 1 : ℤ_[2]) : ℚ_[2]),
      (2 : ℚ_[2]) ^ e₂ * ((u 2 : ℤ_[2]) : ℚ_[2]),
      (2 : ℚ_[2]) ^ e₃ * ((u 3 : ℤ_[2]) : ℚ_[2])] i) ↔
      Even (e₂ + e₃) ∧ (res8 (u 0) : ZMod 8) * res8 (u 1) * res8 (u 2) * res8 (u 3) = 1 := by
  have e : ∏ i, ![((u 0 : ℤ_[2]) : ℚ_[2]), ((u 1 : ℤ_[2]) : ℚ_[2]),
      (2 : ℚ_[2]) ^ e₂ * ((u 2 : ℤ_[2]) : ℚ_[2]),
      (2 : ℚ_[2]) ^ e₃ * ((u 3 : ℤ_[2]) : ℚ_[2])] i =
      (2 : ℚ_[2]) ^ (e₂ + e₃) * (((u 0 * u 1 * u 2 * u 3 : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) := by
    simp [Fin.prod_univ_four, pow_add]
    ring
  have r : res8 (u 0 * u 1 * u 2 * u 3) = res8 (u 0) * res8 (u 1) * res8 (u 2) * res8 (u 3) := by
    unfold res8
    rw [map_mul, map_mul, map_mul]
  rw [e, isSquare_two_iff, r, Units.val_mul, Units.val_mul, Units.val_mul]

theorem two_ne_zero_units (u : Fin 4 → ℤ_[2]ˣ) (e₂ e₃ : ℕ) (i : Fin 4) :
    ![((u 0 : ℤ_[2]) : ℚ_[2]), ((u 1 : ℤ_[2]) : ℚ_[2]),
      (2 : ℚ_[2]) ^ e₂ * ((u 2 : ℤ_[2]) : ℚ_[2]),
      (2 : ℚ_[2]) ^ e₃ * ((u 3 : ℤ_[2]) : ℚ_[2])] i ≠ 0 := by
  fin_cases i <;> simp

theorem isotropic_two_witness (u : Fin 4 → ℤ_[2]ˣ) (e₂ e₃ : ℕ) {u₀ u₁ u₂ u₃ : Bool}
    (h₂ : u₂ = true → e₂ = 0) (h₃ : u₃ = true → e₃ = 0)
    (h : Witness (res8 (u 0)) (res8 (u 1)) (2 ^ e₂ * res8 (u 2)) (2 ^ e₃ * res8 (u 3))
      u₀ u₁ u₂ u₃) :
    Isotropic ![((u 0 : ℤ_[2]) : ℚ_[2]), ((u 1 : ℤ_[2]) : ℚ_[2]),
      (2 : ℚ_[2]) ^ e₂ * ((u 2 : ℤ_[2]) : ℚ_[2]),
      (2 : ℚ_[2]) ^ e₃ * ((u 3 : ℤ_[2]) : ℚ_[2])] := by
  obtain ⟨x, hx, y, hy, z, hz, w, hw, hsum, hunit⟩ := h
  set a : Fin 4 → ℤ_[2] := ![(u 0 : ℤ_[2]), (u 1 : ℤ_[2]), 2 ^ e₂ * (u 2 : ℤ_[2]),
    2 ^ e₃ * (u 3 : ℤ_[2])] with ha
  have ec : ![((u 0 : ℤ_[2]) : ℚ_[2]), ((u 1 : ℤ_[2]) : ℚ_[2]),
      (2 : ℚ_[2]) ^ e₂ * ((u 2 : ℤ_[2]) : ℚ_[2]),
      (2 : ℚ_[2]) ^ e₃ * ((u 3 : ℤ_[2]) : ℚ_[2])] = fun i => (a i : ℚ_[2]) := by
    funext i
    fin_cases i <;> simp [ha, PadicInt.coe_mul, PadicInt.coe_pow] <;> rfl
  rw [ec]
  have root : ∀ t ∈ [(0 : ZMod 8), 1, 4], ∃ s : ZMod 8, s ^ 2 = t := by decide
  obtain ⟨s₀, hs₀⟩ := root x hx
  obtain ⟨s₁, hs₁⟩ := root y hy
  obtain ⟨s₂, hs₂⟩ := root z hz
  obtain ⟨s₃, hs₃⟩ := root w hw
  have hred : ∑ i, red8 (a i) * ![s₀, s₁, s₂, s₃] i ^ 2 = 0 := by
    rw [Fin.sum_univ_four]
    simp only [ha, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, map_mul, map_pow, map_ofNat,
      hs₀, hs₁, hs₂, hs₃, ← coe_res8]
    exact hsum
  rcases hunit with ⟨-, h⟩ | ⟨-, h⟩ | ⟨hb, h⟩ | ⟨hb, h⟩
  · exact isotropic_two_of_witness _ hred (i := 0) (u 0).isUnit (by
      change s₀ ^ 2 = 1
      rw [hs₀, h])
  · exact isotropic_two_of_witness _ hred (i := 1) (u 1).isUnit (by
      change s₁ ^ 2 = 1
      rw [hs₁, h])
  · exact isotropic_two_of_witness _ hred (i := 2) (by simp [ha, h₂ hb]) (by
      change s₂ ^ 2 = 1
      rw [hs₂, h])
  · exact isotropic_two_of_witness _ hred (i := 3) (by simp [ha, h₃ hb]) (by
      change s₃ ^ 2 = 1
      rw [hs₃, h])

theorem criterion_two_zero (u : Fin 4 → ℤ_[2]ˣ) :
    Criterion ![((u 0 : ℤ_[2]) : ℚ_[2]), ((u 1 : ℤ_[2]) : ℚ_[2]),
      (2 : ℚ_[2]) ^ 0 * ((u 2 : ℤ_[2]) : ℚ_[2]), (2 : ℚ_[2]) ^ 0 * ((u 3 : ℤ_[2]) : ℚ_[2])] := by
  have normal : ∀ v : Fin 4 → ℤ_[2]ˣ, v 0 = 1 →
      Criterion ![((v 0 : ℤ_[2]) : ℚ_[2]), ((v 1 : ℤ_[2]) : ℚ_[2]),
        (2 : ℚ_[2]) ^ 0 * ((v 2 : ℤ_[2]) : ℚ_[2]),
        (2 : ℚ_[2]) ^ 0 * ((v 3 : ℤ_[2]) : ℚ_[2])] := by
    intro v hv
    have r0 : res8 (v 0) = 1 := by
      rw [hv]
      unfold res8
      rw [map_one]
    have h := check_two_zero (res8 (v 1)) (res8 (v 2)) (res8 (v 3))
    unfold Criterion
    rw [isSquare_prod_two, hasse_two_four, r0, Units.val_one, one_mul]
    simp only [add_zero, Even.zero, true_and]
    split_ifs at h with hc
    · refine iff_of_true (isotropic_two_witness v 0 0 (u₀ := true) (u₁ := true) (u₂ := true)
        (u₃ := true) (fun _ => rfl) (fun _ => rfl) ?_) hc
      rwa [r0, Units.val_one, pow_zero, one_mul, one_mul]
    · refine iff_of_false ?_ hc
      have e : ![((v 0 : ℤ_[2]) : ℚ_[2]), ((v 1 : ℤ_[2]) : ℚ_[2]),
          (2 : ℚ_[2]) ^ 0 * ((v 2 : ℤ_[2]) : ℚ_[2]),
          (2 : ℚ_[2]) ^ 0 * ((v 3 : ℤ_[2]) : ℚ_[2])] =
          fun i => (((v i : ℤ_[2])) : ℚ_[2]) := by
        funext i
        fin_cases i <;> simp
      rw [e]
      refine not_isotropic_two_of_mod8 fun s hs hsum i => ?_
      have mem : ∀ j, s j ∈ [(0 : ZMod 8), 1, 4] := fun j => by simpa using hs j
      rw [Fin.sum_univ_four] at hsum
      simp only [← coe_res8, r0, Units.val_one] at hsum
      have k := h _ (mem 0) _ (mem 1) _ (mem 2) _ (mem 3) hsum
      fin_cases i
      exacts [k.1, k.2.1, k.2.2.1, k.2.2.2]
  have h := normal (fun i => (u 0)⁻¹ * u i) (inv_mul_cancel _)
  have inv : ((((u 0)⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) * ((u 0 : ℤ_[2]) : ℚ_[2]) = 1 := by
    rw [← PadicInt.coe_mul, Units.inv_mul, PadicInt.coe_one]
  have e' : ![((((u 0)⁻¹ * u 0 : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]),
      ((((u 0)⁻¹ * u 1 : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]),
      (2 : ℚ_[2]) ^ 0 * ((((u 0)⁻¹ * u 2 : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]),
      (2 : ℚ_[2]) ^ 0 * ((((u 0)⁻¹ * u 3 : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2])] =
      fun i => ((((u 0)⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) *
        ![((u 0 : ℤ_[2]) : ℚ_[2]), ((u 1 : ℤ_[2]) : ℚ_[2]),
          (2 : ℚ_[2]) ^ 0 * ((u 2 : ℤ_[2]) : ℚ_[2]),
          (2 : ℚ_[2]) ^ 0 * ((u 3 : ℤ_[2]) : ℚ_[2])] i := by
    funext i
    fin_cases i <;> simp
    exact inv.symm
  rw [e', criterion_smul_iff (coe_unit_ne_zero _) (two_ne_zero_units u 0 0)] at h
  exact h

theorem criterion_two_pair (u : Fin 4 → ℤ_[2]ˣ)
    (h : (res8 (u 0) : ZMod 8) * res8 (u 1) = 1 ∨ (res8 (u 0) : ZMod 8) * res8 (u 1) = 5) :
    Criterion ![((u 0 : ℤ_[2]) : ℚ_[2]), ((u 1 : ℤ_[2]) : ℚ_[2]),
      (2 : ℚ_[2]) ^ 1 * ((u 2 : ℤ_[2]) : ℚ_[2]), (2 : ℚ_[2]) ^ 1 * ((u 3 : ℤ_[2]) : ℚ_[2])] := by
  have half : red8 ((u 0 : ℤ_[2]) + u 1) = 2 ∨ red8 ((u 0 : ℤ_[2]) + u 1) = 6 := by
    have k : ∀ a b : (ZMod 8)ˣ, (a : ZMod 8) * b = 1 ∨ (a : ZMod 8) * b = 5 →
        (a : ZMod 8) + b = 2 ∨ (a : ZMod 8) + b = 6 := by decide
    rw [map_add, ← coe_res8, ← coe_res8]
    exact k _ _ h
  have nu : ¬IsUnit ((u 0 : ℤ_[2]) + u 1) := by
    intro hu
    have k : ∀ t : ZMod 8, t = 2 ∨ t = 6 → ¬IsUnit t := by decide
    exact k _ half (hu.map red8)
  obtain ⟨v, hv⟩ := exists_two_mul_of_not_isUnit nu
  have hvu : IsUnit v := by
    by_contra hc
    obtain ⟨w, hw⟩ := exists_two_mul_of_not_isUnit hc
    have k : ∀ t : ZMod 8, 2 * (2 * t) ≠ 2 ∧ 2 * (2 * t) ≠ 6 := by decide
    rw [hv, hw, map_mul, map_mul, map_ofNat] at half
    exact half.elim (k _).1 (k _).2
  set w : Fin 4 → ℤ_[2]ˣ := ![hvu.unit, hvu.unit * u 0 * u 1, u 2, u 3] with hw
  have h0 := criterion_two_zero w
  have hu : ∀ i, ((u i : ℤ_[2]) : ℚ_[2]) ≠ 0 := fun i => coe_unit_ne_zero _
  set β : ℚ_[2] := ((u 0 : ℤ_[2]) : ℚ_[2]) + ((u 1 : ℤ_[2]) : ℚ_[2]) with hβ
  have eβ : β = 2 * (v : ℚ_[2]) := by
    have := congrArg PadicInt.Coe.ringHom hv
    rw [map_add, map_mul, map_ofNat] at this
    exact this
  have hv0 : (v : ℚ_[2]) ≠ 0 := by
    have := coe_unit_ne_zero hvu.unit
    rwa [IsUnit.unit_spec] at this
  have hβ0 : β ≠ 0 := by
    rw [eβ]
    exact mul_ne_zero two_ne_zero hv0
  have binary := Same.binary (n := 2)
    (a := ![(2 : ℚ_[2]) ^ 1 * ((u 2 : ℤ_[2]) : ℚ_[2]), (2 : ℚ_[2]) ^ 1 * ((u 3 : ℤ_[2]) : ℚ_[2])])
    (fun i => by fin_cases i <;> simp) (x := ((u 0 : ℤ_[2]) : ℚ_[2]))
    (y := ((u 1 : ℤ_[2]) : ℚ_[2])) (s := 1) (t := 1) (β := β) (hu 0) (hu 1) hβ0 (by simp [hβ])
  have e : (Fin.cons β (Fin.cons (β * ((u 0 : ℤ_[2]) : ℚ_[2]) * ((u 1 : ℤ_[2]) : ℚ_[2]))
      ![(2 : ℚ_[2]) ^ 1 * ((u 2 : ℤ_[2]) : ℚ_[2]), (2 : ℚ_[2]) ^ 1 * ((u 3 : ℤ_[2]) : ℚ_[2])]) :
        Fin 4 → ℚ_[2]) =
      fun i => (2 : ℚ_[2]) * ![((w 0 : ℤ_[2]) : ℚ_[2]), ((w 1 : ℤ_[2]) : ℚ_[2]),
        (2 : ℚ_[2]) ^ 0 * ((w 2 : ℤ_[2]) : ℚ_[2]),
        (2 : ℚ_[2]) ^ 0 * ((w 3 : ℤ_[2]) : ℚ_[2])] i := by
    funext i
    fin_cases i
    · change β = 2 * (((hvu.unit : ℤ_[2])) : ℚ_[2])
      rw [IsUnit.unit_spec, eβ]
    · change β * ((u 0 : ℤ_[2]) : ℚ_[2]) * ((u 1 : ℤ_[2]) : ℚ_[2]) =
        2 * ((((hvu.unit * u 0 * u 1 : ℤ_[2]ˣ)) : ℤ_[2]) : ℚ_[2])
      rw [Units.val_mul, Units.val_mul, IsUnit.unit_spec, PadicInt.coe_mul, PadicInt.coe_mul, eβ]
      ring
    · change (2 : ℚ_[2]) ^ 1 * ((u 2 : ℤ_[2]) : ℚ_[2]) =
        2 * ((2 : ℚ_[2]) ^ 0 * ((u 2 : ℤ_[2]) : ℚ_[2]))
      ring
    · change (2 : ℚ_[2]) ^ 1 * ((u 3 : ℤ_[2]) : ℚ_[2]) =
        2 * ((2 : ℚ_[2]) ^ 0 * ((u 3 : ℤ_[2]) : ℚ_[2]))
      ring
  have src : (Fin.cons ((u 0 : ℤ_[2]) : ℚ_[2]) (Fin.cons ((u 1 : ℤ_[2]) : ℚ_[2])
      ![(2 : ℚ_[2]) ^ 1 * ((u 2 : ℤ_[2]) : ℚ_[2]), (2 : ℚ_[2]) ^ 1 * ((u 3 : ℤ_[2]) : ℚ_[2])]) :
        Fin 4 → ℚ_[2]) =
      ![((u 0 : ℤ_[2]) : ℚ_[2]), ((u 1 : ℤ_[2]) : ℚ_[2]),
        (2 : ℚ_[2]) ^ 1 * ((u 2 : ℤ_[2]) : ℚ_[2]),
        (2 : ℚ_[2]) ^ 1 * ((u 3 : ℤ_[2]) : ℚ_[2])] := rfl
  rw [e, src] at binary
  have hw0 := two_ne_zero_units w 0 0
  rw [binary.criterion_iff (two_ne_zero_units u 1 1) fun i => mul_ne_zero two_ne_zero (hw0 i),
    criterion_smul_iff two_ne_zero hw0]
  exact h0

theorem same_dual (u : Fin 4 → ℤ_[2]ˣ) :
    Criterion ![((u 0 : ℤ_[2]) : ℚ_[2]), ((u 1 : ℤ_[2]) : ℚ_[2]),
      (2 : ℚ_[2]) ^ 1 * ((u 2 : ℤ_[2]) : ℚ_[2]), (2 : ℚ_[2]) ^ 1 * ((u 3 : ℤ_[2]) : ℚ_[2])] ↔
    Criterion ![((u 2 : ℤ_[2]) : ℚ_[2]), ((u 3 : ℤ_[2]) : ℚ_[2]),
      (2 : ℚ_[2]) ^ 1 * ((u 0 : ℤ_[2]) : ℚ_[2]),
      (2 : ℚ_[2]) ^ 1 * ((u 1 : ℤ_[2]) : ℚ_[2])] := by
  have hu := two_ne_zero_units u 1 1
  have h2 : (2 : ℚ_[2]) ≠ 0 := two_ne_zero
  set b : Fin 4 → ℚ_[2] := fun i => 2 * ![((u 0 : ℤ_[2]) : ℚ_[2]), ((u 1 : ℤ_[2]) : ℚ_[2]),
    (2 : ℚ_[2]) ^ 1 * ((u 2 : ℤ_[2]) : ℚ_[2]), (2 : ℚ_[2]) ^ 1 * ((u 3 : ℤ_[2]) : ℚ_[2])] i
    with hb
  have hb0 : ∀ i, b i ≠ 0 := fun i => mul_ne_zero h2 (hu i)
  have s1 := same_mul_sq (a := b) (s := ![1, 1, 2⁻¹, 2⁻¹]) hb0 (fun i => by
    fin_cases i <;> simp)
  have hc0 : ∀ i, b i * (![1, 1, 2⁻¹, 2⁻¹] : Fin 4 → ℚ_[2]) i ^ 2 ≠ 0 := fun i =>
    mul_ne_zero (hb0 i) (pow_ne_zero _ (by fin_cases i <;> simp))
  set σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3 with hσ
  have s2 := Same.of_perm hc0 σ
  have e : (fun i => b i * (![1, 1, 2⁻¹, 2⁻¹] : Fin 4 → ℚ_[2]) i ^ 2) ∘
      ⇑σ =
      ![((u 2 : ℤ_[2]) : ℚ_[2]), ((u 3 : ℤ_[2]) : ℚ_[2]),
        (2 : ℚ_[2]) ^ 1 * ((u 0 : ℤ_[2]) : ℚ_[2]),
        (2 : ℚ_[2]) ^ 1 * ((u 1 : ℤ_[2]) : ℚ_[2])] := by
    have p0 : σ 0 = 2 := by decide
    have p1 : σ 1 = 3 := by decide
    have p2 : σ 2 = 0 := by decide
    have p3 : σ 3 = 1 := by decide
    funext i
    fin_cases i
    · change b (σ 0) *
        (![1, 1, 2⁻¹, 2⁻¹] : Fin 4 → ℚ_[2]) (σ 0) ^ 2 =
        ((u 2 : ℤ_[2]) : ℚ_[2])
      rw [p0]
      change 2 * (2 ^ 1 * ((u 2 : ℤ_[2]) : ℚ_[2])) * (2⁻¹) ^ 2 = _
      field_simp
    · change b (σ 1) *
        (![1, 1, 2⁻¹, 2⁻¹] : Fin 4 → ℚ_[2]) (σ 1) ^ 2 =
        ((u 3 : ℤ_[2]) : ℚ_[2])
      rw [p1]
      change 2 * (2 ^ 1 * ((u 3 : ℤ_[2]) : ℚ_[2])) * (2⁻¹) ^ 2 = _
      field_simp
    · change b (σ 2) *
        (![1, 1, 2⁻¹, 2⁻¹] : Fin 4 → ℚ_[2]) (σ 2) ^ 2 =
        2 ^ 1 * ((u 0 : ℤ_[2]) : ℚ_[2])
      rw [p2]
      change 2 * ((u 0 : ℤ_[2]) : ℚ_[2]) * 1 ^ 2 = _
      ring
    · change b (σ 3) *
        (![1, 1, 2⁻¹, 2⁻¹] : Fin 4 → ℚ_[2]) (σ 3) ^ 2 =
        2 ^ 1 * ((u 1 : ℤ_[2]) : ℚ_[2])
      rw [p3]
      change 2 * ((u 1 : ℤ_[2]) : ℚ_[2]) * 1 ^ 2 = _
      ring
  have s := s1.trans s2
  rw [e] at s
  rw [← criterion_smul_iff h2 hu]
  exact s.criterion_iff hb0 (two_ne_zero_units (![u 2, u 3, u 0, u 1]) 1 1)

theorem aniso_two_aux (u : Fin 4 → ℤ_[2]ˣ)
    (h : NoPair (res8 (u 0)) (res8 (u 1)) (2 * res8 (u 2)) (2 * res8 (u 3)))
    (x₀ x₁ x₂ x₃ : ℤ_[2]) (hx : (u 0 : ℤ_[2]) * x₀ ^ 2 + (u 1 : ℤ_[2]) * x₁ ^ 2 +
      2 * (u 2 : ℤ_[2]) * x₂ ^ 2 + 2 * (u 3 : ℤ_[2]) * x₃ ^ 2 = 0) :
    ¬IsUnit x₀ ∧ ¬IsUnit x₁ := by
  have squares : ∀ y : ZMod 8, y ^ 2 ∈ [(0 : ZMod 8), 1, 4] := by decide
  have unit : ∀ y : ZMod 8, IsUnit y → y ^ 2 = 1 := by decide
  have hred := congrArg red8 hx
  simp only [map_add, map_mul, map_pow, map_zero, map_ofNat, ← coe_res8] at hred
  have k := h _ (squares (red8 x₀)) _ (squares (red8 x₁)) _ (squares (red8 x₂))
    _ (squares (red8 x₃)) hred
  exact ⟨fun hu => k.1 (unit _ (hu.map red8)), fun hu => k.2 (unit _ (hu.map red8))⟩

theorem criterion_two_seven (u : Fin 4 → ℤ_[2]ˣ)
    (h : (res8 (u 0) : ZMod 8) * res8 (u 1) = 7) :
    Criterion ![((u 0 : ℤ_[2]) : ℚ_[2]), ((u 1 : ℤ_[2]) : ℚ_[2]),
      (2 : ℚ_[2]) ^ 1 * ((u 2 : ℤ_[2]) : ℚ_[2]), (2 : ℚ_[2]) ^ 1 * ((u 3 : ℤ_[2]) : ℚ_[2])] := by
  have k := check_two_seven (res8 (u 0)) (res8 (u 1)) (res8 (u 2)) (res8 (u 3)) h
  have iso : Isotropic ![((u 0 : ℤ_[2]) : ℚ_[2]), ((u 1 : ℤ_[2]) : ℚ_[2]),
      (2 : ℚ_[2]) ^ 1 * ((u 2 : ℤ_[2]) : ℚ_[2]),
      (2 : ℚ_[2]) ^ 1 * ((u 3 : ℤ_[2]) : ℚ_[2])] := by
    refine isotropic_two_witness u 1 1 (u₀ := true) (u₁ := true) (u₂ := false) (u₃ := false)
      (fun h => by simp at h) (fun h => by simp at h) ?_
    exact ⟨1, by decide, 1, by decide, 0, by decide, 0, by decide, k.2, Or.inl ⟨rfl, rfl⟩⟩
  refine iff_of_true iso fun hsq => ?_
  rw [isSquare_prod_two] at hsq
  rw [hasse_two_four]
  exact k.1 hsq.2

theorem criterion_two_one_one (u : Fin 4 → ℤ_[2]ˣ) :
    Criterion ![((u 0 : ℤ_[2]) : ℚ_[2]), ((u 1 : ℤ_[2]) : ℚ_[2]),
      (2 : ℚ_[2]) ^ 1 * ((u 2 : ℤ_[2]) : ℚ_[2]), (2 : ℚ_[2]) ^ 1 * ((u 3 : ℤ_[2]) : ℚ_[2])] := by
  have normal : ∀ v : Fin 4 → ℤ_[2]ˣ, v 0 = 1 →
      Criterion ![((v 0 : ℤ_[2]) : ℚ_[2]), ((v 1 : ℤ_[2]) : ℚ_[2]),
        (2 : ℚ_[2]) ^ 1 * ((v 2 : ℤ_[2]) : ℚ_[2]),
        (2 : ℚ_[2]) ^ 1 * ((v 3 : ℤ_[2]) : ℚ_[2])] := by
    intro v hv
    have r0 : res8 (v 0) = 1 := by
      rw [hv]
      unfold res8
      rw [map_one]
    have cases4 : ∀ t : (ZMod 8)ˣ, ((t : ZMod 8) = 1 ∨ (t : ZMod 8) = 5) ∨
        (t : ZMod 8) = 7 ∨ (t : ZMod 8) = 3 := by decide
    have produ : ∀ a b : (ZMod 8)ˣ, ((a * b : (ZMod 8)ˣ) : ZMod 8) = (a : ZMod 8) * b :=
      fun a b => Units.val_mul a b
    rcases cases4 (res8 (v 1)) with h1 | h1
    · exact criterion_two_pair v (by rwa [r0, Units.val_one, one_mul])
    rcases cases4 (res8 (v 2) * res8 (v 3)) with h23 | h23
    · rw [same_dual]
      have h := criterion_two_pair (![v 2, v 3, v 0, v 1]) (by
        rw [produ] at h23
        exact h23)
      exact h
    rcases h1 with h1 | h1
    · exact criterion_two_seven v (by rw [r0, Units.val_one, one_mul, h1])
    rcases h23 with h23 | h23
    · rw [same_dual]
      rw [produ] at h23
      exact criterion_two_seven (![v 2, v 3, v 0, v 1]) h23
    · rw [produ] at h23
      obtain ⟨hsq, hh, a1, a2⟩ := check_two_three (res8 (v 1)) (res8 (v 2)) (res8 (v 3)) h1 h23
      unfold Criterion
      rw [isSquare_prod_two, hasse_two_four, r0, Units.val_one, one_mul, hh]
      refine iff_of_false (fun iso => ?_) fun h => absurd (h ⟨by decide, hsq⟩) (by decide)
      set a : Fin 4 → ℤ_[2] := ![(v 0 : ℤ_[2]), (v 1 : ℤ_[2]), 2 * (v 2 : ℤ_[2]),
        2 * (v 3 : ℤ_[2])] with ha
      have ec : ![((v 0 : ℤ_[2]) : ℚ_[2]), ((v 1 : ℤ_[2]) : ℚ_[2]),
          (2 : ℚ_[2]) ^ 1 * ((v 2 : ℤ_[2]) : ℚ_[2]),
          (2 : ℚ_[2]) ^ 1 * ((v 3 : ℤ_[2]) : ℚ_[2])] = fun i => (a i : ℚ_[2]) := by
        funext i
        fin_cases i
        · rfl
        · rfl
        · change (2 : ℚ_[2]) ^ 1 * ((v 2 : ℤ_[2]) : ℚ_[2]) =
            PadicInt.Coe.ringHom (2 * (v 2 : ℤ_[2]))
          rw [map_mul, map_ofNat, pow_one]
          rfl
        · change (2 : ℚ_[2]) ^ 1 * ((v 3 : ℤ_[2]) : ℚ_[2]) =
            PadicInt.Coe.ringHom (2 * (v 3 : ℤ_[2]))
          rw [map_mul, map_ofNat, pow_one]
          rfl
      rw [ec] at iso
      obtain ⟨x, hx, i, hi⟩ := exists_primitive_of_isotropic iso
      rw [Fin.sum_univ_four] at hx
      change (v 0 : ℤ_[2]) * x 0 ^ 2 + (v 1 : ℤ_[2]) * x 1 ^ 2 +
        2 * (v 2 : ℤ_[2]) * x 2 ^ 2 + 2 * (v 3 : ℤ_[2]) * x 3 ^ 2 = 0 at hx
      have first := aniso_two_aux v (by rwa [r0, Units.val_one]) _ _ _ _ hx
      obtain ⟨y0, hy0⟩ := exists_two_mul_of_not_isUnit first.1
      obtain ⟨y1, hy1⟩ := exists_two_mul_of_not_isUnit first.2
      have hx' : (v 2 : ℤ_[2]) * x 2 ^ 2 + (v 3 : ℤ_[2]) * x 3 ^ 2 +
          2 * (v 0 : ℤ_[2]) * y0 ^ 2 + 2 * (v 1 : ℤ_[2]) * y1 ^ 2 = 0 := by
        refine mul_left_cancel₀ two_ne_zero_padicInt ?_
        rw [hy0, hy1] at hx
        linear_combination hx
      have second := aniso_two_aux (![v 2, v 3, v 0, v 1]) (by
        have e0 : res8 ((![v 2, v 3, v 0, v 1] : Fin 4 → ℤ_[2]ˣ) 2) = 1 := r0
        rw [e0, Units.val_one]
        exact a2) _ _ _ _ hx'
      fin_cases i
      exacts [first.1 hi, first.2 hi, second.1 hi, second.2 hi]
  have h := normal (fun i => (u 0)⁻¹ * u i) (inv_mul_cancel _)
  have inv : ((((u 0)⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) * ((u 0 : ℤ_[2]) : ℚ_[2]) = 1 := by
    rw [← PadicInt.coe_mul, Units.inv_mul, PadicInt.coe_one]
  have e' : ![((((u 0)⁻¹ * u 0 : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]),
      ((((u 0)⁻¹ * u 1 : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]),
      (2 : ℚ_[2]) ^ 1 * ((((u 0)⁻¹ * u 2 : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]),
      (2 : ℚ_[2]) ^ 1 * ((((u 0)⁻¹ * u 3 : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2])] =
      fun i => ((((u 0)⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) *
        ![((u 0 : ℤ_[2]) : ℚ_[2]), ((u 1 : ℤ_[2]) : ℚ_[2]),
          (2 : ℚ_[2]) ^ 1 * ((u 2 : ℤ_[2]) : ℚ_[2]),
          (2 : ℚ_[2]) ^ 1 * ((u 3 : ℤ_[2]) : ℚ_[2])] i := by
    funext i
    fin_cases i <;> simp [mul_left_comm]
    exact inv.symm
  rw [e', criterion_smul_iff (coe_unit_ne_zero _) (two_ne_zero_units u 1 1)] at h
  exact h

theorem criterion_two_adic (u : Fin 4 → ℤ_[2]ˣ) (e₂ e₃ : ℕ) (he : e₂ ≤ e₃) (h₃ : e₃ ≤ 1) :
    Criterion ![((u 0 : ℤ_[2]) : ℚ_[2]), ((u 1 : ℤ_[2]) : ℚ_[2]),
      (2 : ℚ_[2]) ^ e₂ * ((u 2 : ℤ_[2]) : ℚ_[2]),
      (2 : ℚ_[2]) ^ e₃ * ((u 3 : ℤ_[2]) : ℚ_[2])] := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      e₂ = 0 ∧ e₃ = 0 ∨ e₂ = 0 ∧ e₃ = 1 ∨ e₂ = 1 ∧ e₃ = 1 := by omega
  · exact criterion_two_zero u
  · have iso := isotropic_two_witness u 0 1 (u₀ := true) (u₁ := true) (u₂ := true)
      (u₃ := false) (fun _ => rfl) (fun h => by simp at h)
    have normal : ∀ v : Fin 4 → ℤ_[2]ˣ, v 0 = 1 →
        (∀ h : Witness (res8 (v 0)) (res8 (v 1)) (2 ^ 0 * res8 (v 2)) (2 ^ 1 * res8 (v 3))
          true true true false, Isotropic ![((v 0 : ℤ_[2]) : ℚ_[2]), ((v 1 : ℤ_[2]) : ℚ_[2]),
          (2 : ℚ_[2]) ^ 0 * ((v 2 : ℤ_[2]) : ℚ_[2]),
          (2 : ℚ_[2]) ^ 1 * ((v 3 : ℤ_[2]) : ℚ_[2])]) →
        Isotropic ![((v 0 : ℤ_[2]) : ℚ_[2]), ((v 1 : ℤ_[2]) : ℚ_[2]),
          (2 : ℚ_[2]) ^ 0 * ((v 2 : ℤ_[2]) : ℚ_[2]),
          (2 : ℚ_[2]) ^ 1 * ((v 3 : ℤ_[2]) : ℚ_[2])] := by
      intro v hv h
      have r0 : res8 (v 0) = 1 := by
        rw [hv]
        unfold res8
        rw [map_one]
      refine h ?_
      rw [r0, Units.val_one, pow_zero, one_mul, pow_one]
      exact check_two_one _ _ _
    have hn := normal (fun i => (u 0)⁻¹ * u i) (inv_mul_cancel _)
      (fun h => isotropic_two_witness (fun i => (u 0)⁻¹ * u i) 0 1 (u₀ := true) (u₁ := true)
        (u₂ := true) (u₃ := false) (fun _ => rfl) (fun h => by simp at h) h)
    have inv : ((((u 0)⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) * ((u 0 : ℤ_[2]) : ℚ_[2]) = 1 := by
      rw [← PadicInt.coe_mul, Units.inv_mul, PadicInt.coe_one]
    have e' : ![((((u 0)⁻¹ * u 0 : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]),
        ((((u 0)⁻¹ * u 1 : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]),
        (2 : ℚ_[2]) ^ 0 * ((((u 0)⁻¹ * u 2 : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]),
        (2 : ℚ_[2]) ^ 1 * ((((u 0)⁻¹ * u 3 : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2])] =
        fun i => ((((u 0)⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) *
          ![((u 0 : ℤ_[2]) : ℚ_[2]), ((u 1 : ℤ_[2]) : ℚ_[2]),
            (2 : ℚ_[2]) ^ 0 * ((u 2 : ℤ_[2]) : ℚ_[2]),
            (2 : ℚ_[2]) ^ 1 * ((u 3 : ℤ_[2]) : ℚ_[2])] i := by
      funext i
      fin_cases i <;> simp [mul_left_comm]
      exact inv.symm
    rw [e', isotropic_smul (coe_unit_ne_zero _)] at hn
    refine iff_of_true hn fun h => ?_
    rw [isSquare_prod_two] at h
    exact absurd h.1 (by decide)
  · exact criterion_two_one_one u

end TwoAdic

end Novikov.QuadraticForms
