module

public import Novikov.QuadraticForms.Diagonal
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace Novikov.QuadraticForms

open Matrix Module

section Field

variable {K : Type*} [Field K] {n : ℕ}

def MIso (A : Matrix (Fin n) (Fin n) K) : Prop := ∃ x : Fin n → K, x ≠ 0 ∧ x ⬝ᵥ A *ᵥ x = 0

def MCongr (a : Fin n → K) (A : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ P : Matrix (Fin n) (Fin n) K, P.det ≠ 0 ∧ P * diagonal a * Pᵀ = A

theorem quad_conj (T A : Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    x ⬝ᵥ (T * A * Tᵀ) *ᵥ x = (Tᵀ *ᵥ x) ⬝ᵥ A *ᵥ (Tᵀ *ᵥ x) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

theorem quad_diagonal (a x : Fin n → K) : x ⬝ᵥ diagonal a *ᵥ x = ∑ i, a i * x i ^ 2 := by
  rw [dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring

theorem miso_diagonal (a : Fin n → K) : MIso (diagonal a) ↔ Isotropic a := by
  unfold MIso Isotropic
  simp only [quad_diagonal]

theorem miso_conj {T : Matrix (Fin n) (Fin n) K} (hT : T.det ≠ 0) (A : Matrix (Fin n) (Fin n) K) :
    MIso (T * A * Tᵀ) ↔ MIso A := by
  have hu : IsUnit Tᵀ.det := by
    rw [det_transpose]
    exact isUnit_iff_ne_zero.2 hT
  constructor
  · rintro ⟨x, hx, h⟩
    refine ⟨Tᵀ *ᵥ x, fun h0 => hx ?_, by rwa [← quad_conj]⟩
    have := congrArg (fun y => (Tᵀ)⁻¹ *ᵥ y) h0
    simpa [mulVec_mulVec, nonsing_inv_mul _ hu] using this
  · rintro ⟨y, hy, h⟩
    have e : Tᵀ *ᵥ ((Tᵀ)⁻¹ *ᵥ y) = y := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
    refine ⟨(Tᵀ)⁻¹ *ᵥ y, fun h0 => hy ?_, by rwa [quad_conj, e]⟩
    rw [← e, h0, mulVec_zero]

theorem miso_smul {c : K} (hc : c ≠ 0) (A : Matrix (Fin n) (Fin n) K) :
    MIso (c • A) ↔ MIso A := by
  unfold MIso
  simp only [smul_mulVec, dotProduct_smul, smul_eq_mul, mul_eq_zero, hc, false_or]

theorem MCongr.miso_iff {a : Fin n → K} {A : Matrix (Fin n) (Fin n) K} (h : MCongr a A) :
    MIso A ↔ Isotropic a := by
  obtain ⟨P, hP, rfl⟩ := h
  rw [miso_conj hP, miso_diagonal]

theorem MCongr.conj {a : Fin n → K} {A T : Matrix (Fin n) (Fin n) K} (h : MCongr a A)
    (hT : T.det ≠ 0) : MCongr a (T * A * Tᵀ) := by
  obtain ⟨P, hP, rfl⟩ := h
  refine ⟨T * P, by rw [det_mul]; exact mul_ne_zero hT hP, ?_⟩
  rw [transpose_mul]
  simp only [Matrix.mul_assoc]

theorem MCongr.smul {a : Fin n → K} {A : Matrix (Fin n) (Fin n) K} (h : MCongr a A) (c : K) :
    MCongr (fun i => c * a i) (c • A) := by
  obtain ⟨P, hP, rfl⟩ := h
  refine ⟨P, hP, ?_⟩
  have e : diagonal (fun i => c * a i) = c • diagonal a := diagonal_smul c a
  rw [e, Matrix.mul_smul, Matrix.smul_mul]

theorem mcongr_diagonal_iff {a b : Fin n → K} (hb : ∀ i, b i ≠ 0) :
    MCongr a (diagonal b) ↔ Congr a b := by
  have key : ∀ P : Matrix (Fin n) (Fin n) K, P * diagonal a * Pᵀ = diagonal b ↔
      ∀ i j, ∑ k, a k * P i k * P j k = if i = j then b i else 0 := by
    intro P
    rw [← Matrix.ext_iff]
    refine forall₂_congr fun i j => ?_
    rw [mul_apply, diagonal_apply]
    refine Eq.congr_left (Finset.sum_congr rfl fun k _ => ?_)
    rw [mul_diagonal, transpose_apply, mul_comm (P i k)]
  constructor
  · rintro ⟨P, -, h⟩
    exact ⟨fun i k => P i k, (key P).1 h⟩
  · rintro ⟨P, h⟩
    have e := (key (Matrix.of P)).2 h
    refine ⟨Matrix.of P, fun h0 => ?_, e⟩
    have d := congrArg Matrix.det e
    rw [det_mul, det_mul, det_transpose, det_diagonal, det_diagonal, h0, zero_mul,
      zero_mul] at d
    exact Finset.prod_ne_zero_iff.2 (fun i _ => hb i) d.symm

theorem MCongr.det {a : Fin n → K} {A : Matrix (Fin n) (Fin n) K} (h : MCongr a A) :
    ∃ t : K, t ≠ 0 ∧ A.det = t ^ 2 * ∏ i, a i := by
  obtain ⟨P, hP, rfl⟩ := h
  exact ⟨P.det, hP, by rw [det_mul, det_mul, det_transpose, det_diagonal]; ring⟩

theorem MCongr.congr {a b : Fin n → K} {A : Matrix (Fin n) (Fin n) K} (ha : MCongr a A)
    (hb : MCongr b A) (hb0 : ∀ i, b i ≠ 0) : Congr a b := by
  obtain ⟨P, hP, e₁⟩ := ha
  obtain ⟨Q, hQ, e₂⟩ := hb
  rw [← mcongr_diagonal_iff hb0]
  have hQu : IsUnit Q.det := isUnit_iff_ne_zero.2 hQ
  have hQT : IsUnit Qᵀ.det := by rwa [det_transpose]
  refine ⟨Q⁻¹ * P, ?_, ?_⟩
  · rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_ne_zero (inv_ne_zero hQ) hP
  · have : Q⁻¹ * P * diagonal a * (Q⁻¹ * P)ᵀ = Q⁻¹ * (P * diagonal a * Pᵀ) * (Q⁻¹)ᵀ := by
      rw [transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [this, e₁, ← e₂, transpose_nonsing_inv]
    have : Q⁻¹ * (Q * diagonal b * Qᵀ) * (Qᵀ)⁻¹ = (Q⁻¹ * Q) * diagonal b * (Qᵀ * (Qᵀ)⁻¹) := by
      simp only [Matrix.mul_assoc]
    rw [this, nonsing_inv_mul _ hQu, mul_nonsing_inv _ hQT, Matrix.one_mul, Matrix.mul_one]

theorem MCongr.map {L : Type*} [Field L] (f : K →+* L) {a : Fin n → K}
    {A : Matrix (Fin n) (Fin n) K} (h : MCongr a A) : MCongr (fun i => f (a i)) (A.map f) := by
  obtain ⟨P, hP, rfl⟩ := h
  refine ⟨P.map f, ?_, ?_⟩
  · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero f).2 hP
  · rw [Matrix.map_mul, Matrix.map_mul, diagonal_map (map_zero f), transpose_map]

theorem exists_mcongr (h2 : (2 : K) ≠ 0) {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm)
    (hdet : A.det ≠ 0) : ∃ a : Fin n → K, (∀ i, a i ≠ 0) ∧ MCongr a A := by
  have : Invertible (2 : K) := invertibleOfNonzero h2
  set B : LinearMap.BilinForm K (Fin n → K) := Matrix.toBilin' A with hB
  have hsymm : LinearMap.IsSymm B := ⟨fun x y => by
    change B x y = B y x
    rw [hB, toBilin'_apply', toBilin'_apply', dotProduct_mulVec, ← mulVec_transpose, hA.eq,
      dotProduct_comm]⟩
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hsymm
  have hn : finrank K (Fin n → K) = n := finrank_fin_fun K
  set e : Basis (Fin n) K (Fin n → K) := v.reindex (finCongr hn) with he
  have orth : ∀ i j, i ≠ j → B (e i) (e j) = 0 := by
    intro i j hij
    rw [he, Basis.reindex_apply, Basis.reindex_apply]
    exact hv fun h => hij ((finCongr hn).symm.injective h)
  set E : Matrix (Fin n) (Fin n) K := Matrix.of fun i => e i with hE
  have key : E * A * Eᵀ = diagonal fun i => B (e i) (e i) := by
    refine Matrix.ext fun i j => ?_
    have h1 : (E * A * Eᵀ) i j = B (e i) (e j) := by
      rw [hB, toBilin'_apply', Matrix.mul_assoc]
      rfl
    rw [h1, diagonal_apply]
    split_ifs with h
    · rw [h]
    · exact orth i j h
  have hEdet : E.det ≠ 0 := by
    have : LinearIndependent K fun i => E i := e.linearIndependent
    exact ((Matrix.isUnit_iff_isUnit_det E).1
      (Matrix.linearIndependent_row_iff_isUnit.1 this)).ne_zero
  have hprod : ∏ i, B (e i) (e i) ≠ 0 := by
    have d := congrArg Matrix.det key
    rw [det_mul, det_mul, det_transpose, det_diagonal] at d
    rw [← d]
    exact mul_ne_zero (mul_ne_zero hEdet hdet) hEdet
  have hEu : IsUnit E.det := isUnit_iff_ne_zero.2 hEdet
  have hET : IsUnit Eᵀ.det := by rwa [det_transpose]
  refine ⟨fun i => B (e i) (e i), fun i => Finset.prod_ne_zero_iff.1 hprod i (Finset.mem_univ i),
    E⁻¹, ?_, ?_⟩
  · rw [det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hEdet
  · have : E⁻¹ * (E * A * Eᵀ) * (Eᵀ)⁻¹ = (E⁻¹ * E) * A * (Eᵀ * (Eᵀ)⁻¹) := by
      simp only [Matrix.mul_assoc]
    rw [← key, transpose_nonsing_inv, this, nonsing_inv_mul _ hEu, mul_nonsing_inv _ hET,
      Matrix.one_mul, Matrix.mul_one]

end Field

section Integral

variable {n : ℕ}

def toQ (A : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℚ := A.map (Int.castRingHom ℚ)

theorem toQ_apply (A : Matrix (Fin n) (Fin n) ℤ) (i j) : toQ A i j = (A i j : ℚ) := rfl

theorem det_toQ (A : Matrix (Fin n) (Fin n) ℤ) : (toQ A).det = (A.det : ℚ) :=
  (RingHom.map_det (Int.castRingHom ℚ) A).symm

theorem isSymm_toQ {A : Matrix (Fin n) (Fin n) ℤ} (h : A.IsSymm) : (toQ A).IsSymm := h.map _

def Iso (K : Type*) [Field K] (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  MIso (A.map (Int.castRingHom K))

theorem map_toQ (K : Type*) [Field K] [CharZero K] (A : Matrix (Fin n) (Fin n) ℤ) :
    (toQ A).map (Rat.castHom K) = A.map (Int.castRingHom K) := by
  refine Matrix.ext fun i j => ?_
  simp [toQ]

def Sim (A B : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ (T : Matrix (Fin n) (Fin n) ℚ) (c : ℚ), T.det ≠ 0 ∧ c ≠ 0 ∧ toQ B = c • (T * toQ A * Tᵀ)

theorem Sim.iso_iff {A B : Matrix (Fin n) (Fin n) ℤ} (h : Sim A B) (K : Type*) [Field K]
    [CharZero K] : Iso K B ↔ Iso K A := by
  obtain ⟨T, c, hT, hc, e⟩ := h
  have hT' : (T.map (Rat.castHom K)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero _).2 hT
  have e' : B.map (Int.castRingHom K) =
      (c : K) • (T.map (Rat.castHom K) * A.map (Int.castRingHom K) *
        (T.map (Rat.castHom K))ᵀ) := by
    rw [← map_toQ K B, ← map_toQ K A, e]
    refine Matrix.ext fun i j => ?_
    simp only [map_apply, Matrix.smul_apply, mul_apply, transpose_apply, smul_eq_mul,
      Rat.coe_castHom, Rat.cast_mul, Rat.cast_sum]
  unfold Iso
  rw [e', miso_smul (Rat.cast_ne_zero.2 hc), miso_conj hT']

theorem isSymm_conj (T : Matrix (Fin n) (Fin n) ℤ) {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.IsSymm) :
    (T * A * Tᵀ).IsSymm := by
  unfold Matrix.IsSymm
  rw [transpose_mul, transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]

theorem exists_diagonal_mod (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (k : ℕ)
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.IsSymm) :
    ∃ U : Matrix (Fin n) (Fin n) ℤ, IsUnit U.det ∧
      ∀ i j, i ≠ j → (p : ℤ) ^ k ∣ (U * A * Uᵀ) i j := by
  have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 Fact.out
  have trivial_case : ∀ {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ),
      (∀ i j, (p : ℤ) ^ k ∣ A i j) → ∃ U : Matrix (Fin m) (Fin m) ℤ, IsUnit U.det ∧
        ∀ i j, i ≠ j → (p : ℤ) ^ k ∣ (U * A * Uᵀ) i j := fun A h =>
    ⟨1, by rw [det_one]; exact isUnit_one, fun i j _ => by
      rw [Matrix.one_mul, transpose_one, Matrix.mul_one]
      exact h i j⟩
  induction n with
  | zero => exact ⟨1, by rw [det_one]; exact isUnit_one, fun i => i.elim0⟩
  | succ n ih =>
    by_cases hall : ∀ i j, (p : ℤ) ^ k ∣ A i j
    · exact trivial_case A hall
    obtain ⟨t, htk, hdiv, hmin⟩ : ∃ t, t < k ∧ (∀ i j, (p : ℤ) ^ t ∣ A i j) ∧
        ¬∀ i j, (p : ℤ) ^ (t + 1) ∣ A i j := by
      classical
      have hex : ∃ t, ¬∀ i j, (p : ℤ) ^ (t + 1) ∣ A i j := by
        refine ⟨k, fun h => hall fun i j => ?_⟩
        exact (pow_dvd_pow _ k.le_succ).trans (h i j)
      refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
      · by_contra hc
        refine hall fun i j => ?_
        rcases Nat.eq_zero_or_pos k with hk | hk
        · rw [hk, pow_zero]
          exact one_dvd _
        have h := Nat.find_min hex (m := k - 1) (by omega)
        rw [not_not, Nat.sub_add_cancel hk] at h
        exact h i j
      · intro i j
        cases h : Nat.find hex with
        | zero =>
          rw [pow_zero]
          exact one_dvd _
        | succ m =>
          have := Nat.find_min hex (m := m) (by omega)
          rw [not_not] at this
          exact this i j
    have sym : ∀ i j, A j i = A i j := fun i j => by
      have := congrFun (congrFun hA.eq i) j
      rwa [transpose_apply] at this
    obtain ⟨V, hV, hV0⟩ : ∃ V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, IsUnit V.det ∧
        ¬(p : ℤ) ^ (t + 1) ∣ (V * A * Vᵀ) 0 0 := by
      have value : ∀ V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ,
          (V * A * Vᵀ) 0 0 = V 0 ⬝ᵥ A *ᵥ V 0 := by
        intro V
        rw [Matrix.mul_assoc]
        rfl
      have perm : ∀ i : Fin (n + 1), ∀ W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ,
          IsUnit W.det → ¬(p : ℤ) ^ (t + 1) ∣ W i ⬝ᵥ A *ᵥ W i →
          ∃ V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, IsUnit V.det ∧
            ¬(p : ℤ) ^ (t + 1) ∣ (V * A * Vᵀ) 0 0 := by
        intro i W hW h
        refine ⟨W.submatrix (Equiv.swap 0 i) id, ?_, ?_⟩
        · rw [det_permute]
          exact ((Equiv.Perm.sign _).isUnit.map (Int.castRingHom ℤ)).mul hW
        · rw [value]
          have : (W.submatrix (Equiv.swap 0 i) id) 0 = W i := by
            funext j
            simp
          rwa [this]
      have single : ∀ i : Fin (n + 1), Pi.single i (1 : ℤ) ⬝ᵥ A *ᵥ Pi.single i 1 = A i i := by
        intro i
        rw [mulVec_single_one, single_one_dotProduct]
        rfl
      by_cases hd : ∃ i, ¬(p : ℤ) ^ (t + 1) ∣ A i i
      · obtain ⟨i, hi⟩ := hd
        refine perm i 1 (by rw [det_one]; exact isUnit_one) ?_
        have : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) i = Pi.single i 1 := by
          funext j
          rw [one_apply, Pi.single_apply]
          simp [eq_comm]
        rwa [this, single]
      · simp only [not_exists, not_not] at hd
        obtain ⟨i, j, hij⟩ : ∃ i j, ¬(p : ℤ) ^ (t + 1) ∣ A i j := by
          by_contra! h
          exact hmin h
        have hne : i ≠ j := fun h => hij (h ▸ hd i)
        set W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
          updateRow 1 i (Pi.single i 1 + Pi.single j 1) with hW
        have hWd : W.det = 1 := by
          have e : (Pi.single i 1 + Pi.single j 1 : Fin (n + 1) → ℤ) =
              (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) i +
                (1 : ℤ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) j := by
            funext l
            simp [one_apply, Pi.single_apply, eq_comm]
          rw [hW, e, det_updateRow_add_smul_self 1 hne, det_one]
        refine perm i W (by rw [hWd]; exact isUnit_one) ?_
        have hWi : W i = Pi.single i 1 + Pi.single j 1 := by
          rw [hW, updateRow_self]
        have val : (Pi.single i 1 + Pi.single j 1 : Fin (n + 1) → ℤ) ⬝ᵥ
            A *ᵥ (Pi.single i 1 + Pi.single j 1) = A i i + 2 * A i j + A j j := by
          rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
          simp only [mulVec_single_one, single_one_dotProduct, col_apply]
          rw [sym i j]
          ring
        rw [hWi, val]
        intro h
        have h2 : (p : ℤ) ^ (t + 1) ∣ 2 * A i j := by
          have := dvd_sub (dvd_sub h (hd i)) (hd j)
          have e : A i i + 2 * A i j + A j j - A i i - A j j = 2 * A i j := by ring
          rwa [e] at this
        have h3 : ¬(p : ℤ) ∣ 2 := fun h => by
          have : p ∣ 2 := by exact_mod_cast h
          exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 this)
        exact hij (pp.pow_dvd_of_dvd_mul_left _ h3 h2)
    set M := V * A * Vᵀ with hM
    have hMsymm : M.IsSymm := isSymm_conj V hA
    have hMdiv : ∀ i j, (p : ℤ) ^ t ∣ M i j := by
      intro i j
      rw [hM, mul_apply]
      refine Finset.dvd_sum fun l _ => Dvd.dvd.mul_right ?_ _
      rw [mul_apply]
      exact Finset.dvd_sum fun m _ => Dvd.dvd.mul_left (hdiv m l) _
    obtain ⟨u, hu⟩ := hMdiv 0 0
    have hup : ¬(p : ℤ) ∣ u := fun h => by
      refine hV0 ?_
      rw [hu, pow_succ]
      exact mul_dvd_mul_left _ h
    have hcop : IsCoprime u ((p : ℤ) ^ k) :=
      (IsCoprime.symm (pp.coprime_iff_not_dvd.2 hup)).pow_right
    obtain ⟨v, w, hvw⟩ := hcop
    choose m hm using fun j => hMdiv 0 j
    set r : Fin (n + 1) → ℤ := fun j => if j = 0 then 0 else -(m j * v) with hr
    set R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
      Matrix.of fun i j => (if i = j then 1 else 0) + if j = 0 then r i else 0 with hR
    have hRrow : ∀ i l, (R * M) i l = M i l + r i * M 0 l := by
      intro i l
      rw [mul_apply]
      simp only [hR, of_apply, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hRdet : R.det = 1 := by
      have htri : R.BlockTriangular OrderDual.toDual := by
        intro i j hij
        have hij' : i < j := hij
        have h0 : j ≠ 0 := (Fin.zero_le i |>.trans_lt hij').ne'
        simp [hR, hij'.ne, h0]
      rw [det_of_isLowerTriangular R htri]
      refine Finset.prod_eq_one fun i _ => ?_
      by_cases h : i = 0
      · simp [hR, hr, h]
      · simp [hR, h]
    set N := R * M * Rᵀ with hN
    have hNsymm : N.IsSymm := isSymm_conj R hMsymm
    have hN0 : ∀ j : Fin n, (p : ℤ) ^ k ∣ N j.succ 0 := by
      intro j
      have e : N j.succ 0 = M j.succ 0 + r j.succ * M 0 0 := by
        rw [hN, mul_apply]
        have : ∀ l, Rᵀ l 0 = if l = 0 then 1 else 0 := by
          intro l
          by_cases h : l = 0
          · simp [hR, hr, h]
          · simp [hR, h, Ne.symm h]
        simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true]
        exact hRrow _ _
      have hs : M j.succ 0 = M 0 j.succ := by
        have := congrFun (congrFun hMsymm.eq 0) j.succ
        rwa [transpose_apply] at this
      rw [e, hs, hm j.succ, hu, hr]
      simp only [Fin.succ_ne_zero, ite_false]
      refine ⟨(p : ℤ) ^ t * m j.succ * w, ?_⟩
      linear_combination (-(p : ℤ) ^ t * m j.succ) * hvw
    set N' : Matrix (Fin n) (Fin n) ℤ := N.submatrix Fin.succ Fin.succ with hN'
    obtain ⟨U, hU, hUd⟩ := ih (A := N') (hNsymm.submatrix _)
    set W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
      Matrix.of (Fin.cons (Fin.cons 1 0) fun i => Fin.cons 0 (U i)) with hW
    have hW00 : W 0 0 = 1 := rfl
    have hW0s : ∀ j : Fin n, W 0 j.succ = 0 := fun j => rfl
    have hWs0 : ∀ i : Fin n, W i.succ 0 = 0 := fun i => rfl
    have hWss : ∀ i j : Fin n, W i.succ j.succ = U i j := fun i j => rfl
    have hWdet : W.det = U.det := by
      rw [det_succ_row_zero, Fin.sum_univ_succ]
      have e : W.submatrix Fin.succ Fin.succ = U := Matrix.ext fun i j => hWss i j
      simp [hW00, hW0s, e]
    have row0 : ∀ l, (W * N) 0 l = N 0 l := by
      intro l
      rw [mul_apply, Fin.sum_univ_succ]
      simp [hW00, hW0s]
    have rows : ∀ (i : Fin n) l, (W * N) i.succ l = ∑ a, U i a * N a.succ l := by
      intro i l
      rw [mul_apply, Fin.sum_univ_succ]
      simp [hWs0, hWss]
    have e0 : ∀ j : Fin n, (W * N * Wᵀ) 0 j.succ = ∑ b, N 0 b.succ * U j b := by
      intro j
      rw [mul_apply, Fin.sum_univ_succ]
      simp [row0, hWs0, hWss]
    have es : ∀ i j : Fin n, (W * N * Wᵀ) i.succ j.succ = (U * N' * Uᵀ) i j := by
      intro i j
      rw [mul_apply, Fin.sum_univ_succ, mul_apply]
      simp only [transpose_apply, hWs0, mul_zero, zero_add, hWss, rows, mul_apply, hN',
        submatrix_apply]
    have off0 : ∀ j : Fin n, (p : ℤ) ^ k ∣ (W * N * Wᵀ) 0 j.succ := by
      intro j
      rw [e0]
      refine Finset.dvd_sum fun b _ => Dvd.dvd.mul_right ?_ _
      have : N 0 b.succ = N b.succ 0 := by
        have := congrFun (congrFun hNsymm.eq b.succ) 0
        rwa [transpose_apply] at this
      rw [this]
      exact hN0 b
    have hWsymm : (W * N * Wᵀ).IsSymm := isSymm_conj W hNsymm
    refine ⟨W * R * V, ?_, fun i j hij => ?_⟩
    · rw [det_mul, det_mul, hWdet, hRdet, mul_one]
      exact hU.mul hV
    have e : W * R * V * A * (W * R * V)ᵀ = W * N * Wᵀ := by
      rw [hN, hM, transpose_mul, transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [e]
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact (hij rfl).elim
      | succ j => exact off0 j
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        have := congrFun (congrFun hWsymm.eq 0) i.succ
        rw [transpose_apply] at this
        rw [this]
        exact off0 i
      | succ j =>
        rw [es]
        exact hUd i j fun h => hij (by rw [h])

theorem exists_rescale {H T : Matrix (Fin n) (Fin n) ℤ} (hH : H.IsSymm) (hT : T.det ≠ 0) {c : ℤ}
    (hc : c ≠ 0) {d : Fin n → ℤ} (hd : ∀ i, d i ≠ 0)
    (h : ∀ i j, c * d i * d j ∣ (T * H * Tᵀ) i j) :
    ∃ B : Matrix (Fin n) (Fin n) ℤ, B.IsSymm ∧ Sim H B ∧
      B.det * (c ^ n * (∏ i, d i) ^ 2) = T.det ^ 2 * H.det := by
  have hM : (T * H * Tᵀ).IsSymm := isSymm_conj T hH
  choose q hq using h
  set B : Matrix (Fin n) (Fin n) ℤ := Matrix.of q with hB
  have hsymm : B.IsSymm := by
    refine Matrix.IsSymm.ext fun i j => ?_
    have e := hM.apply i j
    rw [hq, hq] at e
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hc (hd i)) (hd j)) ?_
    change c * d i * d j * q j i = c * d i * d j * q i j
    rw [← e]
    ring
  have key : T * H * Tᵀ = c • (diagonal d * B * diagonal d) := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.smul_apply, mul_diagonal, diagonal_mul, hq, smul_eq_mul]
    change _ = c * (d i * q i j * d j)
    ring
  have hcq : (c : ℚ) ≠ 0 := Int.cast_ne_zero.2 hc
  have hdq : ∀ i, (d i : ℚ) ≠ 0 := fun i => Int.cast_ne_zero.2 (hd i)
  set D : Matrix (Fin n) (Fin n) ℚ := diagonal fun i => (d i : ℚ)⁻¹ with hD
  have hDd : D * diagonal (fun i => (d i : ℚ)) = 1 := by
    rw [hD, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => inv_mul_cancel₀ (hdq i))
  have hDd' : diagonal (fun i => (d i : ℚ)) * D = 1 := by
    rw [hD, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => mul_inv_cancel₀ (hdq i))
  have keyq : toQ T * toQ H * (toQ T)ᵀ =
      (c : ℚ) • (diagonal (fun i => (d i : ℚ)) * toQ B * diagonal fun i => (d i : ℚ)) := by
    have := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => (Int.castRingHom ℚ).mapMatrix M) key
    have hdiag : (Int.castRingHom ℚ).mapMatrix (diagonal d) = diagonal fun i => (d i : ℚ) := by
      rw [RingHom.mapMatrix_apply, diagonal_map (map_zero _)]
      rfl
    have hsm : (Int.castRingHom ℚ).mapMatrix (c • (diagonal d * B * diagonal d)) =
        (c : ℚ) • (Int.castRingHom ℚ).mapMatrix (diagonal d * B * diagonal d) := by
      refine Matrix.ext fun i j => ?_
      change ((c * (diagonal d * B * diagonal d) i j : ℤ) : ℚ) =
        (c : ℚ) * (((diagonal d * B * diagonal d) i j : ℤ) : ℚ)
      rw [Int.cast_mul]
    rw [hsm, map_mul, map_mul, map_mul, map_mul, hdiag] at this
    exact this
  refine ⟨B, hsymm, ⟨D * toQ T, (c : ℚ)⁻¹, ?_, inv_ne_zero hcq, ?_⟩, ?_⟩
  · rw [det_mul, det_toQ, hD, det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hdq i))
      (Int.cast_ne_zero.2 hT)
  · have e : D * toQ T * toQ H * (D * toQ T)ᵀ = D * (toQ T * toQ H * (toQ T)ᵀ) * D := by
      rw [transpose_mul, hD, diagonal_transpose]
      simp only [Matrix.mul_assoc]
    rw [e, keyq, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hcq, one_smul]
    have : D * (diagonal (fun i => (d i : ℚ)) * toQ B * diagonal fun i => (d i : ℚ)) * D =
        (D * diagonal fun i => (d i : ℚ)) * toQ B * (diagonal (fun i => (d i : ℚ)) * D) := by
      simp only [Matrix.mul_assoc]
    rw [this, hDd, hDd', Matrix.one_mul, Matrix.mul_one]
  · have := congrArg Matrix.det key
    rw [det_mul, det_mul, det_transpose, det_smul, det_mul, det_mul, det_diagonal,
      Fintype.card_fin] at this
    linear_combination -this

theorem exists_scaled_unit_block {H : Matrix (Fin n) (Fin n) ℤ} (hH : H.IsSymm) {p : ℤ}
    (hp : p ≠ 0) (hoff : ∀ i j, i ≠ j → p ∣ H i j) (I : Finset (Fin n)) (w : Fin n → ℤ)
    {m : Fin n} (hm : m ∈ I) (hwm : w m = 1) (hw : ∀ i ∉ I, w i = 0)
    (hsum : p ∣ ∑ i, H i i * w i ^ 2) (hrest : ∀ i ∉ I, p ∣ H i i) :
    ∃ B : Matrix (Fin n) (Fin n) ℤ, B.IsSymm ∧ Sim H B ∧
      B.det * p ^ n = (p ^ (I.card - 1)) ^ 2 * H.det := by
  set U : Matrix (Fin n) (Fin n) ℤ := updateRow 1 m w with hU
  set s : Fin n → ℤ := fun l => if l ∈ I.erase m then p else 1 with hs
  set T := diagonal s * U with hT
  have hUd : U.det = 1 := by
    have e : ∑ k, w k • (1 : Matrix (Fin n) (Fin n) ℤ) k = w := by
      funext j
      simp [Finset.sum_apply, one_apply]
    have h := det_updateRow_sum (1 : Matrix (Fin n) (Fin n) ℤ) m w
    rw [e, det_one, hwm, one_smul] at h
    exact h
  have hsd : ∏ i, s i = p ^ (I.card - 1) := by
    rw [hs, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const,
      Finset.card_erase_of_mem hm]
  have hTd : T.det = p ^ (I.card - 1) := by
    rw [hT, det_mul, det_diagonal, hUd, mul_one, hsd]
  have row_m : ∀ j, U m j = w j := fun j => by rw [hU, updateRow_self]
  have row_o : ∀ i ≠ m, ∀ j, U i j = if i = j then 1 else 0 := fun i hi j => by
    rw [hU, updateRow_ne hi, one_apply]
  have entry : ∀ i j, (T * H * Tᵀ) i j = s i * s j * (U * H * Uᵀ) i j := by
    intro i j
    have : T * H * Tᵀ = diagonal s * (U * H * Uᵀ) * diagonal s := by
      rw [hT, transpose_mul, diagonal_transpose]
      simp only [Matrix.mul_assoc]
    rw [this, mul_diagonal, diagonal_mul]
    ring
  have left : ∀ i ≠ m, ∀ l, (U * H) i l = H i l := fun i hi l => by
    rw [mul_apply]
    simp [row_o i hi]
  have left_m : ∀ l, (U * H) m l = ∑ k, w k * H k l := fun l => by
    rw [mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [row_m]
  have om : ∀ i ≠ m, ∀ j ≠ m, (U * H * Uᵀ) i j = H i j := fun i hi j hj => by
    rw [mul_apply]
    simp [left i hi, row_o j hj]
  have mo : ∀ j ≠ m, (U * H * Uᵀ) m j = ∑ k, w k * H k j := fun j hj => by
    rw [mul_apply]
    simp [left_m, row_o j hj]
  have mm : (U * H * Uᵀ) m m = ∑ l, (∑ k, w k * H k l) * w l := by
    rw [mul_apply]
    exact Finset.sum_congr rfl fun l _ => by rw [left_m, transpose_apply, row_m]
  have hsymm : (U * H * Uᵀ).IsSymm := isSymm_conj U hH
  have out : ∀ j ∉ I, p ∣ ∑ k, w k * H k j := by
    intro j hj
    refine Finset.dvd_sum fun k _ => ?_
    by_cases hk : k = j
    · rw [hk, hw j hj, zero_mul]
      exact dvd_zero _
    · exact Dvd.dvd.mul_left (hoff _ _ hk) _
  have diag_m : p ∣ (U * H * Uᵀ) m m := by
    rw [mm]
    have e : ∑ l, (∑ k, w k * H k l) * w l =
        ∑ l, H l l * w l ^ 2 + ∑ l, ∑ k ∈ Finset.univ.erase l, w k * H k l * w l := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
      congr 1
      ring
    rw [e]
    refine dvd_add hsum (Finset.dvd_sum fun l _ => Finset.dvd_sum fun k hk => ?_)
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (hoff _ _ (Finset.mem_erase.1 hk).1) _) _
  have div : ∀ i j, p * 1 * 1 ∣ (T * H * Tᵀ) i j := by
    intro i j
    rw [mul_one, mul_one, entry]
    have big : ∀ l ∈ I.erase m, s l = p := fun l hl => ite_eq_left hl
    by_cases hi : i ∈ I.erase m
    · rw [big i hi]
      exact Dvd.dvd.mul_right (dvd_mul_right _ _) _
    by_cases hj : j ∈ I.erase m
    · rw [big j hj]
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_left dvd_rfl _) _
    refine Dvd.dvd.mul_left ?_ _
    have cases : ∀ l ∉ I.erase m, l = m ∨ l ∉ I := fun l hl => by
      by_cases h : l = m
      · exact Or.inl h
      · exact Or.inr fun hI => hl (Finset.mem_erase.2 ⟨h, hI⟩)
    have ne : ∀ l ∉ I, l ≠ m := fun l hl e => hl (e ▸ hm)
    rcases cases i hi with hi' | hi' <;> rcases cases j hj with hj' | hj'
    · rw [hi', hj']
      exact diag_m
    · rw [hi', mo j (ne j hj')]
      exact out j hj'
    · rw [← hsymm.apply i j, hj', mo i (ne i hi')]
      exact out i hi'
    · rw [om i (ne i hi') j (ne j hj')]
      by_cases hij : i = j
      · rw [← hij]
        exact hrest i hi'
      · exact hoff i j hij
  obtain ⟨B, hB, hS, hd⟩ := exists_rescale hH (by rw [hTd]; exact pow_ne_zero _ hp) hp
    (d := fun _ => 1) (fun _ => one_ne_zero) div
  refine ⟨B, hB, hS, ?_⟩
  rw [Finset.prod_const_one, one_pow, mul_one] at hd
  rw [hd, hTd]

theorem exists_lowered {H : Matrix (Fin n) (Fin n) ℤ} (hH : H.IsSymm) {p : ℤ}
    (hp : p ≠ 0) (hoff : ∀ i j, i ≠ j → p ^ 2 ∣ H i j) (w : Fin n → ℤ) {m : Fin n}
    (hwm : w m = 1) (hw : ∀ i, w i ≠ 0 → p ∣ H i i) (hsum : p ^ 2 ∣ ∑ i, H i i * w i ^ 2) :
    ∃ B : Matrix (Fin n) (Fin n) ℤ, B.IsSymm ∧ Sim H B ∧ B.det * p ^ 2 = H.det := by
  set U : Matrix (Fin n) (Fin n) ℤ := updateRow 1 m w with hU
  set d : Fin n → ℤ := fun l => if l = m then p else 1 with hd
  have hUd : U.det = 1 := by
    have e : ∑ k, w k • (1 : Matrix (Fin n) (Fin n) ℤ) k = w := by
      funext j
      simp [Finset.sum_apply, one_apply]
    have h := det_updateRow_sum (1 : Matrix (Fin n) (Fin n) ℤ) m w
    rw [e, det_one, hwm, one_smul] at h
    exact h
  have row_m : ∀ j, U m j = w j := fun j => by rw [hU, updateRow_self]
  have row_o : ∀ i ≠ m, ∀ j, U i j = if i = j then 1 else 0 := fun i hi j => by
    rw [hU, updateRow_ne hi, one_apply]
  have left : ∀ i ≠ m, ∀ l, (U * H) i l = H i l := fun i hi l => by
    rw [mul_apply]
    simp [row_o i hi]
  have left_m : ∀ l, (U * H) m l = ∑ k, w k * H k l := fun l => by
    rw [mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [row_m]
  have om : ∀ i ≠ m, ∀ j ≠ m, (U * H * Uᵀ) i j = H i j := fun i hi j hj => by
    rw [mul_apply]
    simp [left i hi, row_o j hj]
  have mo : ∀ j ≠ m, (U * H * Uᵀ) m j = ∑ k, w k * H k j := fun j hj => by
    rw [mul_apply]
    simp [left_m, row_o j hj]
  have mm : (U * H * Uᵀ) m m = ∑ l, (∑ k, w k * H k l) * w l := by
    rw [mul_apply]
    exact Finset.sum_congr rfl fun l _ => by rw [left_m, transpose_apply, row_m]
  have hsymm : (U * H * Uᵀ).IsSymm := isSymm_conj U hH
  have hpp : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero
  have out : ∀ j, p ∣ ∑ k, w k * H k j := by
    intro j
    refine Finset.dvd_sum fun k _ => ?_
    by_cases hk : k = j
    · subst hk
      by_cases h0 : w k = 0
      · rw [h0, zero_mul]
        exact dvd_zero _
      · exact Dvd.dvd.mul_left (hw k h0) _
    · exact Dvd.dvd.mul_left (hpp.trans (hoff _ _ hk)) _
  have diag_m : p ^ 2 ∣ (U * H * Uᵀ) m m := by
    rw [mm]
    have e : ∑ l, (∑ k, w k * H k l) * w l =
        ∑ l, H l l * w l ^ 2 + ∑ l, ∑ k ∈ Finset.univ.erase l, w k * H k l * w l := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
      congr 1
      ring
    rw [e]
    refine dvd_add hsum (Finset.dvd_sum fun l _ => Finset.dvd_sum fun k hk => ?_)
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (hoff _ _ (Finset.mem_erase.1 hk).1) _) _
  have div : ∀ i j, 1 * d i * d j ∣ (U * H * Uᵀ) i j := by
    intro i j
    rw [one_mul]
    by_cases hi : i = m
    · by_cases hj : j = m
      · rw [hi, hj]
        have : d m = p := ite_eq_left rfl
        rw [this, ← sq]
        exact diag_m
      · have h1 : d i = p := ite_eq_left hi
        have h2 : d j = 1 := ite_eq_right hj
        rw [h1, h2, mul_one, hi, mo j hj]
        exact out j
    · by_cases hj : j = m
      · have h1 : d i = 1 := ite_eq_right hi
        have h2 : d j = p := ite_eq_left hj
        rw [h1, h2, one_mul, ← hsymm.apply i j, hj, mo i hi]
        exact out i
      · have h1 : d i = 1 := ite_eq_right hi
        have h2 : d j = 1 := ite_eq_right hj
        rw [h1, h2, mul_one]
        exact one_dvd _
  have hd0 : ∀ i, d i ≠ 0 := fun i => by
    rw [hd]
    dsimp only
    split_ifs
    exacts [hp, one_ne_zero]
  obtain ⟨B, hB, hS, he⟩ := exists_rescale hH (by rw [hUd]; exact one_ne_zero) one_ne_zero hd0 div
  refine ⟨B, hB, hS, ?_⟩
  have hprod : ∏ i, d i = p := by
    rw [hd, Finset.prod_ite_eq']
    simp
  rw [hprod, one_pow, one_mul, hUd, one_pow, one_mul] at he
  exact he

end Integral

section Lattice

variable {M : Type*} [AddCommGroup M]

theorem det_toMatrix_eq {n : ℕ} (b c : Basis (Fin n) ℤ M) (B : LinearMap.BilinForm ℤ M) :
    (LinearMap.BilinForm.toMatrix c B).det = (LinearMap.BilinForm.toMatrix b B).det := by
  have hu : IsUnit (b.toMatrix c).det := by
    refine IsUnit.of_mul_eq_one (c.toMatrix b).det ?_
    rw [← det_mul, b.toMatrix_mul_toMatrix_flip, det_one]
  rw [← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b c B, det_mul, det_mul, det_transpose,
    mul_right_comm, Int.isUnit_mul_self hu, one_mul]

theorem exists_split {n : ℕ} (b : Basis (Fin (n + 1)) ℤ M) (x : M) (φ : M →ₗ[ℤ] ℤ)
    (hx : φ x = 1) : ∃ c : Basis (Fin n) ℤ (LinearMap.ker φ), ∃ e : Basis (Fin (n + 1)) ℤ M,
      e 0 = x ∧ ∀ i, e i.succ = (c i : M) := by
  have : Module.Finite ℤ M := Module.Finite.of_basis b
  have : Module.Free ℤ M := Module.Free.of_basis b
  have hsurj : Function.Surjective φ := fun k =>
    ⟨k • x, by rw [map_zsmul, hx, smul_eq_mul, mul_one]⟩
  have hrank : finrank ℤ (LinearMap.ker φ) = n := by
    have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker φ)
    have h2 := (φ.quotKerEquivOfSurjective hsurj).finrank_eq
    rw [finrank_self] at h2
    rw [h2, finrank_eq_card_basis b, Fintype.card_fin] at h1
    omega
  set c := finBasisOfFinrankEq ℤ (LinearMap.ker φ) hrank with hc
  have hli : ∀ (k : ℤ), ∀ z ∈ LinearMap.ker φ, k • x + z = 0 → k = 0 := by
    intro k z hz h
    have := congrArg φ h
    rwa [map_add, map_zsmul, hx, LinearMap.mem_ker.1 hz, map_zero, add_zero, smul_eq_mul,
      mul_one] at this
  have hsp : ∀ z : M, ∃ k : ℤ, z + k • x ∈ LinearMap.ker φ := fun z =>
    ⟨-φ z, by rw [LinearMap.mem_ker, map_add, map_zsmul, hx, smul_eq_mul, mul_one, add_neg_cancel]⟩
  refine ⟨c, Basis.mkFinCons x c hli hsp, ?_, fun i => ?_⟩
  · rw [Basis.coe_mkFinCons, Fin.cons_zero]
  · rw [Basis.coe_mkFinCons, Fin.cons_succ]
    rfl

theorem exists_dual_of_minimal [Module.Free ℤ M] [Module.Finite ℤ M]
    (B : LinearMap.BilinForm ℤ M) {x : M} (h0 : B x x ≠ 0)
    (hmin : ∀ y : M, y ≠ 0 → (B x x).natAbs ≤ (B y y).natAbs) : ∃ φ : M →ₗ[ℤ] ℤ, φ x = 1 := by
  have hx : x ≠ 0 := fun h => h0 (by simp [h])
  let e := Module.Free.chooseBasis ℤ M
  let I : Ideal ℤ := Ideal.span (Set.range fun i => e.repr x i)
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal I).principal
  have hc : ∀ i, d ∣ e.repr x i := by
    intro i
    have hi : e.repr x i ∈ I := Ideal.subset_span ⟨i, rfl⟩
    rw [hd] at hi
    exact Ideal.mem_span_singleton.mp hi
  choose k hk using hc
  set y := ∑ i, k i • e i with hy
  have hxy : x = d • y := by
    rw [hy, Finset.smul_sum]
    conv_lhs => rw [← e.sum_repr x]
    exact Finset.sum_congr rfl fun i _ => by rw [hk i, mul_smul]
  have hdI : d ∈ I := hd ▸ Submodule.mem_span_singleton_self d
  obtain ⟨a, ha⟩ := Submodule.mem_span_range_iff_exists_fun ℤ |>.mp hdI
  have hBx : B x x = d ^ 2 * B y y := by
    rw [hxy]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hd0 : d ≠ 0 := fun h => h0 (by rw [hBx, h]; ring)
  have hy0 : y ≠ 0 := fun h => hx (by rw [hxy, h, smul_zero])
  have hByy : B y y ≠ 0 := fun h => h0 (by rw [hBx, h, mul_zero])
  have hd1 : d.natAbs = 1 := by
    have h := hmin y hy0
    rw [hBx, Int.natAbs_mul, Int.natAbs_pow] at h
    have hpos : 0 < (B y y).natAbs := Int.natAbs_pos.2 hByy
    have h1 : d.natAbs ^ 2 ≤ 1 := Nat.le_of_mul_le_mul_right (by rwa [one_mul]) hpos
    have h2 : 0 < d.natAbs := Int.natAbs_pos.2 hd0
    nlinarith
  refine ⟨∑ i, (d * a i) • e.coord i, ?_⟩
  have hdd : d * d = 1 := by
    rcases Int.natAbs_eq_iff.1 hd1 with h | h <;> rw [h] <;> rfl
  rw [LinearMap.sum_apply]
  have h1 : ∑ i, a i * e.repr x i = d := ha
  have h2 : ∑ i, ((d * a i) • e.coord i) x = d * ∑ i, a i * e.repr x i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, Basis.coord_apply, smul_eq_mul, mul_assoc]
  rw [h2, h1, hdd]

theorem hermite {n : ℕ} (b : Basis (Fin (n + 1)) ℤ M) (B : LinearMap.BilinForm ℤ M)
    (hB : ∀ x y, B y x = B x y) (haniso : ∀ x, B x x = 0 → x = 0)
    (hdet : (LinearMap.BilinForm.toMatrix b B).det ≠ 0) :
    ∃ x : M, x ≠ 0 ∧ (B x x).natAbs ^ (n + 1) * 3 ^ (n + 1).choose 2 ≤
      4 ^ (n + 1).choose 2 * (LinearMap.BilinForm.toMatrix b B).det.natAbs := by
  induction n generalizing M with
  | zero =>
    have hx : b 0 ≠ 0 := b.ne_zero 0
    refine ⟨b 0, hx, ?_⟩
    have e : (LinearMap.BilinForm.toMatrix b B).det = B (b 0) (b 0) := by
      rw [det_fin_one, LinearMap.BilinForm.toMatrix_apply]
    rw [e]
    simp
  | succ n ih =>
    have : Module.Finite ℤ M := Module.Finite.of_basis b
    have : Module.Free ℤ M := Module.Free.of_basis b
    classical
    have hex : ∃ k : ℕ, ∃ x : M, x ≠ 0 ∧ (B x x).natAbs = k :=
      ⟨_, b 0, b.ne_zero 0, rfl⟩
    obtain ⟨x, hx0, hxk⟩ := Nat.find_spec hex
    have hmin : ∀ y : M, y ≠ 0 → (B x x).natAbs ≤ (B y y).natAbs := by
      intro y hy
      rw [hxk]
      exact Nat.find_min' hex ⟨y, hy, rfl⟩
    have haB : B x x ≠ 0 := fun h => hx0 (haniso x h)
    set a := B x x with ha
    refine ⟨x, hx0, ?_⟩
    obtain ⟨φ, hφ⟩ := exists_dual_of_minimal B haB hmin
    obtain ⟨c, e, he0, hes⟩ := exists_split b x φ hφ
    let N : Submodule ℤ M := LinearMap.ker φ
    set B₁ : LinearMap.BilinForm ℤ N :=
      a • B.compl₁₂ N.subtype N.subtype -
        LinearMap.mk₂ ℤ (fun y z : N => B x y * B x z)
          (fun y y' z => by simp [add_mul])
          (fun k y z => by simp [mul_assoc])
          (fun y z z' => by simp [mul_add])
          (fun k y z => by simp [mul_left_comm]) with hB₁
    have app : ∀ y z : N, B₁ y z = a * B y z - B x y * B x z := fun y z => by
      simp [hB₁]
    have hB₁s : ∀ y z, B₁ z y = B₁ y z := fun y z => by
      rw [app, app, hB (y : M) z, mul_comm (B x z)]
    have hB₁a : ∀ y, B₁ y y = 0 → y = 0 := by
      intro y hy
      rw [app] at hy
      have h : B (a • (y : M) - B x y • x) (a • (y : M) - B x y • x) = 0 := by
        simp only [map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          hB x y, ← ha]
        linear_combination a * hy
      have h' := haniso _ h
      have h1 := congrArg φ h'
      have hy' : φ (y : M) = 0 := y.2
      rw [map_sub, map_zsmul, map_zsmul, hy', hφ, map_zero, smul_eq_mul, smul_eq_mul, mul_zero,
        mul_one, zero_sub, neg_eq_zero] at h1
      rw [h1, zero_smul, sub_zero, smul_eq_zero] at h'
      exact Subtype.ext (h'.resolve_left haB)
    have hdet₁ : (LinearMap.BilinForm.toMatrix c B₁).det =
        a ^ n * (LinearMap.BilinForm.toMatrix b B).det := by
      set G := LinearMap.BilinForm.toMatrix c B₁ with hG
      set E := LinearMap.BilinForm.toMatrix e B with hE
      have hEd : E.det = (LinearMap.BilinForm.toMatrix b B).det := det_toMatrix_eq b e B
      have E00 : E 0 0 = a := by rw [hE, LinearMap.BilinForm.toMatrix_apply, he0, ha]
      set R : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ :=
        Matrix.of fun i j => Fin.cases (if j = 0 then 1 else 0)
          (fun i' => (if j = 0 then -(B x (c i')) else 0) + if j = i'.succ then a else 0) i with hR
      have hRd : R.det = a ^ (n + 1) := by
        have htri : R.BlockTriangular OrderDual.toDual := by
          intro i j hij
          have hij' : i < j := hij
          have h0 : j ≠ 0 := (Fin.zero_le i |>.trans_lt hij').ne'
          induction i using Fin.cases with
          | zero => simp [hR, h0]
          | succ i => simp [hR, h0, hij'.ne']
        rw [det_of_isLowerTriangular R htri, Fin.prod_univ_succ]
        have d0 : R 0 0 = 1 := by simp [hR]
        have ds : ∀ i : Fin (n + 1), R i.succ i.succ = a := fun i => by
          simp [hR, Fin.succ_ne_zero]
        simp only [d0, ds, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have row0 : ∀ l, (R * E) 0 l = E 0 l := by
        intro l
        rw [mul_apply]
        simp [hR]
      have rows : ∀ (i : Fin (n + 1)) l, (R * E) i.succ l =
          -(B x (c i)) * E 0 l + a * E i.succ l := by
        intro i l
        rw [mul_apply]
        simp only [hR, of_apply, Fin.cases_succ, add_mul, ite_mul, zero_mul,
          Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have E0s : ∀ j : Fin (n + 1), E 0 j.succ = B x (c j) := fun j => by
        rw [hE, LinearMap.BilinForm.toMatrix_apply, he0, hes]
      have Es0 : ∀ j : Fin (n + 1), E j.succ 0 = B x (c j) := fun j => by
        rw [hE, LinearMap.BilinForm.toMatrix_apply, he0, hes, hB]
      have Ess : ∀ i j : Fin (n + 1), E i.succ j.succ = B (c i) (c j) := fun i j => by
        rw [hE, LinearMap.BilinForm.toMatrix_apply, hes, hes]
      have below : ∀ i : Fin (n + 1), (R * E) i.succ 0 = 0 := fun i => by
        rw [rows, E00, Es0]
        ring
      have block : ∀ i j : Fin (n + 1), (R * E) i.succ j.succ = G i j := fun i j => by
        rw [rows, E0s, Ess, hG, LinearMap.BilinForm.toMatrix_apply, app]
        ring
      have hRE : (R * E).det = a * G.det := by
        rw [det_succ_column_zero, Fin.sum_univ_succ]
        have e00 : (R * E) 0 0 = a := by rw [row0, E00]
        have sub : (R * E).submatrix Fin.succ Fin.succ = G := Matrix.ext fun i j => block i j
        simp [e00, below, sub]
      rw [det_mul, hRd, hEd, pow_succ, mul_comm (a ^ n), mul_assoc] at hRE
      exact (mul_left_cancel₀ haB hRE).symm
    have hdet₁0 : (LinearMap.BilinForm.toMatrix c B₁).det ≠ 0 := by
      rw [hdet₁]
      exact mul_ne_zero (pow_ne_zero _ haB) hdet
    obtain ⟨y, hy0, hy⟩ := ih c B₁ hB₁s hB₁a hdet₁0
    obtain ⟨t, ht⟩ : ∃ t : ℤ, 2 * (B x y + t * a).natAbs ≤ a.natAbs := by
      refine ⟨-((B x y).bdiv a.natAbs) * a.sign, ?_⟩
      have h1 : -((B x y).bdiv a.natAbs) * a.sign * a =
          -((a.natAbs : ℤ) * (B x y).bdiv a.natAbs) := by
        rw [mul_assoc, Int.sign_mul_self_eq_natAbs]
        ring
      have h2 : B x y + -((B x y).bdiv a.natAbs) * a.sign * a = (B x y).bmod a.natAbs := by
        rw [h1, Int.bmod_eq_self_sub_mul_bdiv]
        ring
      rw [h2]
      have hpos : 0 < a.natAbs := Int.natAbs_pos.2 haB
      have l := Int.le_bmod (x := B x y) hpos
      have u := Int.bmod_lt (x := B x y) hpos
      omega
    set z : M := (y : M) + t • x with hz
    have hz0 : z ≠ 0 := by
      intro h
      have h1 := congrArg φ h
      have hy' : φ (y : M) = 0 := y.2
      rw [hz, map_add, map_zsmul, hy', hφ, map_zero, zero_add, smul_eq_mul, mul_one] at h1
      rw [hz, h1, zero_smul, add_zero] at h
      exact hy0 (Subtype.ext h)
    have hL : B x z = B x y + t * a := by
      rw [hz, map_add, map_zsmul, smul_eq_mul]
    have hzz : a * B z z = (B x z) ^ 2 + B₁ y y := by
      rw [app, hL, hz]
      simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hB x y, ← ha]
      ring
    have hkey : 3 * a.natAbs ^ 2 ≤ 4 * (B₁ y y).natAbs := by
      have h1 : a.natAbs ^ 2 ≤ (a * B z z).natAbs := by
        rw [sq, Int.natAbs_mul]
        exact Nat.mul_le_mul_left _ (hmin z hz0)
      have h2 : (a * B z z).natAbs ≤ (B x z).natAbs ^ 2 + (B₁ y y).natAbs := by
        rw [hzz, ← Int.natAbs_pow]
        exact Int.natAbs_add_le _ _
      have h3 : 4 * (B x z).natAbs ^ 2 ≤ a.natAbs ^ 2 := by
        have := Nat.pow_le_pow_left ht 2
        rw [hL]
        linarith
      omega
    set d := (LinearMap.BilinForm.toMatrix b B).det.natAbs with hd
    have hd₁ : (LinearMap.BilinForm.toMatrix c B₁).det.natAbs = a.natAbs ^ n * d := by
      rw [hdet₁, Int.natAbs_mul, Int.natAbs_pow]
    rw [hd₁] at hy
    have hchoose : (n + 2).choose 2 = (n + 1).choose 2 + (n + 1) := by
      rw [Nat.choose_succ_succ' (n + 1) 1, Nat.choose_one_right, add_comm]
    have hpos : 0 < a.natAbs ^ n := pow_pos (Int.natAbs_pos.2 haB) _
    have hpow := Nat.pow_le_pow_left hkey (n + 1)
    rw [mul_pow, mul_pow, ← pow_mul] at hpow
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    change a.natAbs ^ (n + 2) * 3 ^ (n + 2).choose 2 * a.natAbs ^ n ≤
      4 ^ (n + 2).choose 2 * d * a.natAbs ^ n
    have e1 : a.natAbs ^ (n + 2) * 3 ^ (n + 2).choose 2 * a.natAbs ^ n =
        (3 ^ (n + 1) * a.natAbs ^ (2 * (n + 1))) * 3 ^ (n + 1).choose 2 := by
      rw [hchoose, pow_add, show 2 * (n + 1) = (n + 2) + n by omega, pow_add a.natAbs]
      ring
    have e2 : 4 ^ (n + 2).choose 2 * d * a.natAbs ^ n =
        4 ^ (n + 1) * (4 ^ (n + 1).choose 2 * (a.natAbs ^ n * d)) := by
      rw [hchoose, pow_add]
      ring
    rw [e1, e2]
    calc 3 ^ (n + 1) * a.natAbs ^ (2 * (n + 1)) * 3 ^ (n + 1).choose 2
        ≤ 4 ^ (n + 1) * (B₁ y y).natAbs ^ (n + 1) * 3 ^ (n + 1).choose 2 :=
          Nat.mul_le_mul_right _ hpow
      _ = 4 ^ (n + 1) * ((B₁ y y).natAbs ^ (n + 1) * 3 ^ (n + 1).choose 2) := by ring
      _ ≤ 4 ^ (n + 1) * (4 ^ (n + 1).choose 2 * (a.natAbs ^ n * d)) := Nat.mul_le_mul_left _ hy

theorem split_unit {n : ℕ} (b : Basis (Fin (n + 1)) ℤ M) (B : LinearMap.BilinForm ℤ M)
    (hB : ∀ x y, B y x = B x y) {x : M} (hx : B x x * B x x = 1) :
    ∃ (N : Submodule ℤ M) (c : Basis (Fin n) ℤ N), (∀ y ∈ N, B x y = 0) ∧
      (LinearMap.BilinForm.toMatrix b B).det =
        B x x * (LinearMap.BilinForm.toMatrix c (B.compl₁₂ N.subtype N.subtype)).det := by
  set φ : M →ₗ[ℤ] ℤ := B x x • B x with hφ
  have hφx : φ x = 1 := hx
  obtain ⟨c, e, he0, hes⟩ := exists_split b x φ hφx
  have horth : ∀ y ∈ LinearMap.ker φ, B x y = 0 := by
    intro y hy
    have h : B x x * B x y = 0 := hy
    refine (mul_eq_zero.1 h).resolve_left fun h0 => ?_
    rw [h0, mul_zero] at hx
    exact zero_ne_one hx
  refine ⟨LinearMap.ker φ, c, horth, ?_⟩
  rw [← det_toMatrix_eq b e B, det_succ_column_zero, Fin.sum_univ_succ]
  set E := LinearMap.BilinForm.toMatrix e B with hE
  have e00 : E 0 0 = B x x := by rw [hE, LinearMap.BilinForm.toMatrix_apply, he0]
  have es0 : ∀ i : Fin n, E i.succ 0 = 0 := fun i => by
    rw [hE, LinearMap.BilinForm.toMatrix_apply, he0, hes, hB]
    exact horth _ (c i).2
  have sub : E.submatrix Fin.succ Fin.succ =
      LinearMap.BilinForm.toMatrix c (B.compl₁₂ (LinearMap.ker φ).subtype
        (LinearMap.ker φ).subtype) := Matrix.ext fun i j => by
    rw [submatrix_apply, hE, LinearMap.BilinForm.toMatrix_apply,
      LinearMap.BilinForm.toMatrix_apply, hes, hes]
    rfl
  simp [e00, es0, sub]

def Diagonalized (B : LinearMap.BilinForm ℤ M) (n : ℕ) (e : Fin n → M) : Prop :=
  ∀ i j, i ≠ j → B (e i) (e j) = 0

theorem unit_basis (n : ℕ) (hn : n ≤ 5) {M : Type*} [AddCommGroup M] (b : Basis (Fin n) ℤ M)
    (B : LinearMap.BilinForm ℤ M) (hB : ∀ x y, B y x = B x y)
    (haniso : ∀ x, B x x = 0 → x = 0)
    (hdet : (LinearMap.BilinForm.toMatrix b B).det.natAbs = 1) :
    ∃ (s : ℤ) (e : Fin n → M), Diagonalized B n e ∧ ∀ i, s * B (e i) (e i) = 1 := by
  induction n generalizing M with
  | zero => exact ⟨1, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    have hdet0 : (LinearMap.BilinForm.toMatrix b B).det ≠ 0 := fun h => by
      rw [h] at hdet
      exact zero_ne_one hdet
    obtain ⟨x, hx0, hx⟩ := hermite b B hB haniso hdet0
    rw [hdet, mul_one] at hx
    have haB : B x x ≠ 0 := fun h => hx0 (haniso x h)
    have h1 : (B x x).natAbs = 1 := by
      have hpos : 0 < (B x x).natAbs := Int.natAbs_pos.2 haB
      by_contra h
      have h2 : 2 ≤ (B x x).natAbs := by omega
      have h3 := Nat.mul_le_mul_right (3 ^ (n + 1).choose 2) (Nat.pow_le_pow_left h2 (n + 1))
      have h4 := h3.trans hx
      have : n ≤ 4 := by omega
      interval_cases n <;> simp [Nat.choose] at h4
    have hsq : B x x * B x x = 1 := by
      rcases Int.natAbs_eq_iff.1 h1 with h | h <;> rw [h] <;> rfl
    obtain ⟨N, c, horth, hd⟩ := split_unit b B hB hsq
    set B' := B.compl₁₂ N.subtype N.subtype with hB'
    have hdet' : (LinearMap.BilinForm.toMatrix c B').det.natAbs = 1 := by
      rw [hd, Int.natAbs_mul, h1, one_mul] at hdet
      exact hdet
    obtain ⟨s, e, horthe, hs⟩ := ih (by omega) c B' (fun y z => hB y z)
      (fun y hy => Subtype.ext (haniso _ hy)) hdet'
    have key : ∀ t : ℤ, t * B x x = 1 → (∀ i, t * B (e i : M) (e i : M) = 1) →
        ∃ (s : ℤ) (f : Fin (n + 1) → M), Diagonalized B (n + 1) f ∧
          ∀ i, s * B (f i) (f i) = 1 := by
      intro t ht hte
      refine ⟨t, Fin.cons x fun i => (e i : M), fun i j hij => ?_, fun i => ?_⟩
      · induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => exact (hij rfl).elim
          | succ j => exact horth _ (e j).2
        | succ i =>
          induction j using Fin.cases with
          | zero =>
            rw [Fin.cons_succ, Fin.cons_zero, hB]
            exact horth _ (e i).2
          | succ j => exact horthe i j fun h => hij (by rw [h])
      · induction i using Fin.cases with
        | zero => exact ht
        | succ i => exact hte i
    cases n with
    | zero => exact key (B x x) hsq fun i => i.elim0
    | succ m =>
      have hs2 : s * s = 1 := by
        have h := hs 0
        exact Int.isUnit_mul_self (IsUnit.of_mul_eq_one _ h)
      by_cases hsx : s * B x x = 1
      · exact key s hsx hs
      exfalso
      have hsx' : s * B x x = -1 := by
        have : (s * B x x) * (s * B x x) = 1 := by
          linear_combination (B x x * B x x) * hs2 + hsq
        rcases mul_self_eq_one_iff.1 this with h | h
        exacts [(hsx h).elim, h]
      have h0 : B (x + e 0) (x + e 0) = 0 := by
        have h1' : B x (e 0 : M) = 0 := horth _ (e 0).2
        have h2' : B (e 0 : M) x = 0 := by rw [hB, h1']
        have h3 : s * B (e 0 : M) (e 0 : M) = 1 := hs 0
        have : s * (B x x + B (e 0 : M) (e 0 : M)) = 0 := by linear_combination hsx' + h3
        have hs0 : s ≠ 0 := fun h => by rw [h, mul_zero] at hs2; exact zero_ne_one hs2
        have sum := (mul_eq_zero.1 this).resolve_left hs0
        simp only [map_add, LinearMap.add_apply, h1', h2']
        linear_combination sum
      have h4 := haniso _ h0
      have h5 : B x (x + e 0) = B x x := by
        rw [map_add, horth _ (e 0).2, add_zero]
      rw [h4, map_zero] at h5
      exact haB h5.symm

end Lattice

theorem iso_rat_of_small_det {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.IsSymm)
    (hn : n ≤ 5) (hdet : A.det.natAbs = 1 ∨ n = 3 ∧ A.det.natAbs = 2) (hR : Iso ℝ A) :
    Iso ℚ A := by
  by_contra hq
  set B : LinearMap.BilinForm ℤ (Fin n → ℤ) := Matrix.toBilin' A with hBdef
  have hB : ∀ x y, B y x = B x y := fun x y => by
    rw [hBdef, toBilin'_apply', toBilin'_apply', dotProduct_mulVec, ← mulVec_transpose, hA.eq,
      dotProduct_comm]
  have haniso : ∀ x, B x x = 0 → x = 0 := by
    intro x hx
    by_contra h
    refine hq ⟨fun i => (x i : ℚ), fun h0 => h (funext fun i => ?_), ?_⟩
    · exact Int.cast_eq_zero.1 (congrFun h0 i)
    · have e := congrArg (Int.castRingHom ℚ) hx
      rw [hBdef, toBilin'_apply', map_zero, RingHom.map_dotProduct] at e
      rw [← e]
      refine congrArg _ (funext fun i => ?_)
      exact (RingHom.map_mulVec (Int.castRingHom ℚ) A x i).symm
  have htm : LinearMap.BilinForm.toMatrix (Pi.basisFun ℤ (Fin n)) B = A := by
    rw [hBdef, ← LinearMap.BilinForm.toMatrix'_toBilin' A]
    refine Matrix.ext fun i j => ?_
    rw [LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.toMatrix'_apply,
      LinearMap.BilinForm.toMatrix'_toBilin', Pi.basisFun_apply, Pi.basisFun_apply]
  obtain ⟨e, v, horth, hval, hsign, hv0⟩ : ∃ (e : Fin n → (Fin n → ℤ)) (v : Fin n → ℤ),
      Diagonalized B n e ∧ (∀ i, B (e i) (e i) = v i) ∧
      (∃ s : ℤ, ∀ i, 0 < s * v i) ∧ ∀ i, v i ≠ 0 := by
    rcases hdet with h1 | ⟨h3, h2⟩
    · obtain ⟨s, e, horth, hs⟩ := unit_basis n hn (Pi.basisFun ℤ (Fin n)) B hB haniso
        (by rw [htm]; exact h1)
      refine ⟨e, fun i => B (e i) (e i), horth, fun _ => rfl, ⟨s, fun i => by rw [hs]; norm_num⟩,
        fun i h => ?_⟩
      have := hs i
      change B (e i) (e i) = 0 at h
      rw [h, mul_zero] at this
      exact zero_ne_one this
    subst h3
    have hd0 : (LinearMap.BilinForm.toMatrix (Pi.basisFun ℤ (Fin 3)) B).det ≠ 0 := by
      rw [htm]
      intro h
      rw [h] at h2
      exact absurd h2 (by decide)
    obtain ⟨x, hx0, hx⟩ := hermite (n := 2) (Pi.basisFun ℤ (Fin 3)) B hB haniso hd0
    rw [htm, h2] at hx
    have haB : B x x ≠ 0 := fun h => hx0 (haniso x h)
    have h1 : (B x x).natAbs = 1 := by
      have hpos : 0 < (B x x).natAbs := Int.natAbs_pos.2 haB
      by_contra h
      have h5 : 2 ≤ (B x x).natAbs := by omega
      have h6 := (Nat.mul_le_mul_right (3 ^ (3 : ℕ).choose 2) (Nat.pow_le_pow_left h5 3)).trans hx
      simp [Nat.choose] at h6
    have hsq : B x x * B x x = 1 := by
      rcases Int.natAbs_eq_iff.1 h1 with h | h <;> rw [h] <;> rfl
    obtain ⟨N, c, horthx, hd⟩ := split_unit (n := 2) (Pi.basisFun ℤ (Fin 3)) B hB hsq
    set B' := B.compl₁₂ N.subtype N.subtype with hB'
    have hdet' : (LinearMap.BilinForm.toMatrix c B').det.natAbs = 2 := by
      rw [htm] at hd
      rw [hd, Int.natAbs_mul, h1, one_mul] at h2
      exact h2
    have haniso' : ∀ y : N, B' y y = 0 → y = 0 := fun y hy => Subtype.ext (haniso _ hy)
    have hB's : ∀ y z : N, B' z y = B' y z := fun y z => hB y z
    have hd0' : (LinearMap.BilinForm.toMatrix c B').det ≠ 0 := fun h => by
      rw [h] at hdet'
      exact absurd hdet' (by decide)
    obtain ⟨y, hy0, hy⟩ := hermite (n := 1) c B' hB's haniso' hd0'
    rw [hdet'] at hy
    have hbB : B' y y ≠ 0 := fun h => hy0 (haniso' y h)
    have h1' : (B' y y).natAbs = 1 := by
      have hpos : 0 < (B' y y).natAbs := Int.natAbs_pos.2 hbB
      by_contra h
      have h5 : 2 ≤ (B' y y).natAbs := by omega
      have h6 := (Nat.mul_le_mul_right (3 ^ (2 : ℕ).choose 2) (Nat.pow_le_pow_left h5 2)).trans hy
      simp [Nat.choose] at h6
    have hsq' : B' y y * B' y y = 1 := by
      rcases Int.natAbs_eq_iff.1 h1' with h | h <;> rw [h] <;> rfl
    obtain ⟨N', c', horthy, hd'⟩ := split_unit (n := 1) c B' hB's hsq'
    set z : N := (c' 0 : N) with hz
    have hzz : (B' z z).natAbs = 2 := by
      rw [hd', Int.natAbs_mul, h1', one_mul, det_fin_one,
        LinearMap.BilinForm.toMatrix_apply] at hdet'
      exact hdet'
    have xy : B x y = 0 := horthx _ y.2
    have xz : B x z = 0 := horthx _ z.2
    have yz : B y z = 0 := horthy _ (c' 0).2
    have yx : B y x = 0 := by rw [hB, xy]
    have zx : B z x = 0 := by rw [hB, xz]
    have zy : B z y = 0 := by rw [hB, yz]
    set a := B x x with ha
    set b := B (y : Fin 3 → ℤ) y with hb
    set d := B (z : Fin 3 → ℤ) z with hd''
    have ha1 : a = 1 ∨ a = -1 := Int.natAbs_eq_iff.1 h1
    have hb1 : b = 1 ∨ b = -1 := Int.natAbs_eq_iff.1 h1'
    have hd2 : d = 2 ∨ d = -2 := Int.natAbs_eq_iff.1 hzz
    have hab : a = b := by
      by_contra hne
      have h0 : B (x + y) (x + y) = 0 := by
        simp only [map_add, LinearMap.add_apply, xy, yx, ← ha, ← hb]
        omega
      have h4 := haniso _ h0
      have h5 : B x (x + y) = a := by rw [map_add, xy, add_zero]
      rw [h4, map_zero] at h5
      exact haB h5.symm
    have had : 0 < a * d := by
      by_contra hne
      have h0 : B (x + y + z) (x + y + z) = 0 := by
        simp only [map_add, LinearMap.add_apply, xy, yx, xz, zx, yz, zy, ← ha, ← hb, ← hd'']
        rcases ha1 with h | h <;> rcases hd2 with h' | h' <;> rw [h, h'] at hne <;> omega
      have h4 := haniso _ h0
      have h5 : B x (x + y + z) = a := by rw [map_add, map_add, xy, xz, add_zero, add_zero]
      rw [h4, map_zero] at h5
      exact haB h5.symm
    refine ⟨![x, y, z], ![a, b, d], fun i j hij => ?_, fun i => ?_, ⟨a, fun i => ?_⟩, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | assumption
    · fin_cases i <;> rfl
    · fin_cases i
      · change 0 < a * a
        rcases ha1 with h | h <;> rw [h] <;> decide
      · change 0 < a * b
        rw [← hab]
        rcases ha1 with h | h <;> rw [h] <;> decide
      · exact had
    · fin_cases i
      · exact haB
      · change b ≠ 0
        omega
      · change d ≠ 0
        omega
  set P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (e i j : ℝ) with hP
  set AR := A.map (Int.castRingHom ℝ) with hAR
  have key : P * AR * Pᵀ = diagonal fun i => (v i : ℝ) := by
    refine Matrix.ext fun i j => ?_
    have h1 : (P * AR * Pᵀ) i j = ((B (e i) (e j) : ℤ) : ℝ) := by
      rw [hBdef, toBilin'_apply']
      simp only [mul_apply, dotProduct, mulVec, Int.cast_sum, Int.cast_mul, hP, hAR, of_apply,
        map_apply, transpose_apply, Finset.sum_mul, Finset.mul_sum, eq_intCast]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [h1, diagonal_apply]
    split_ifs with h
    · rw [h, hval]
    · rw [horth i j h, Int.cast_zero]
  have hPd : P.det ≠ 0 := by
    intro h
    have d := congrArg Matrix.det key
    rw [det_mul, det_mul, det_transpose, h, zero_mul, zero_mul, det_diagonal] at d
    exact Finset.prod_ne_zero_iff.2 (fun i _ => Int.cast_ne_zero.2 (hv0 i)) d.symm
  have : MIso (P * AR * Pᵀ) := (miso_conj hPd AR).2 hR
  rw [key, miso_diagonal] at this
  obtain ⟨y, hy0, hy⟩ := this
  obtain ⟨s, hs⟩ := hsign
  have hpos : ∀ i, 0 < (s : ℝ) * (v i : ℝ) := fun i => by exact_mod_cast hs i
  have h0 : ∑ i, (s : ℝ) * (v i : ℝ) * y i ^ 2 = 0 := by
    have : ∑ i, (s : ℝ) * (v i : ℝ) * y i ^ 2 = (s : ℝ) * ∑ i, (v i : ℝ) * y i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hy, mul_zero]
  refine hy0 (funext fun i => ?_)
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (hpos i).le (sq_nonneg (y i))).1 h0 i (Finset.mem_univ i)
  exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h).resolve_left (hpos i).ne')

end Novikov.QuadraticForms
