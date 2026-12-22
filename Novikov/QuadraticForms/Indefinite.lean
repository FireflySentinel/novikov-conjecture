module

public import Novikov.QuadraticForms.HasseMinkowski
public import Mathlib.LinearAlgebra.QuadraticForm.Signature

@[expose] public section

namespace Novikov.QuadraticForms

open Matrix Module Polynomial QuadraticMap

theorem iso_of_unimodular_odd {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.IsSymm) (hn : 3 ≤ n)
    (hdet : IsUnit A.det) {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : Iso ℚ_[p] A := by
  have pp : p.Prime := Fact.out
  obtain ⟨U, hU, hoff⟩ := exists_diagonal_mod p hp 1 hA
  obtain ⟨hHs, hHd, hHsim⟩ := unimodular_transform hA hU
  set H := U * A * Uᵀ with hH
  refine (hHsim.iso_iff ℚ_[p]).1 ?_
  have off : ∀ i j, i ≠ j → (p : ℤ) ∣ H i j := fun i j h => by simpa using hoff i j h
  have unit : ∀ i, (H i i : ZMod p) ≠ 0 := by
    intro i h
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 pp
    have h1 : (p : ℤ) ∣ ∏ j, H j j :=
      ((int_dvd_iff_zmod _).2 h).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    have h2 := det_eq_prod_of_diagonal_mod (m := p) off
    have h3 : (p : ℤ) ∣ H.det := by simpa using dvd_add h2 h1
    rw [hHd] at h3
    exact hpz.not_isUnit (isUnit_of_dvd_unit h3 hdet)
  set i₀ : Fin n := ⟨0, by omega⟩ with hi₀
  set i₁ : Fin n := ⟨1, by omega⟩ with hi₁
  set i₂ : Fin n := ⟨2, by omega⟩ with hi₂
  have d01 : i₀ ≠ i₁ := by simp [hi₀, hi₁, Fin.ext_iff]
  have d02 : i₀ ≠ i₂ := by simp [hi₀, hi₂, Fin.ext_iff]
  have d12 : i₁ ≠ i₂ := by simp [hi₁, hi₂, Fin.ext_iff]
  obtain ⟨x, y, hxy⟩ : ∃ x y : ZMod p,
      (H i₀ i₀ : ZMod p) * x ^ 2 + (H i₁ i₁ : ZMod p) * y ^ 2 + (H i₂ i₂ : ZMod p) = 0 := by
    have hcard : Fintype.card (ZMod p) % 2 = 1 := by
      rw [ZMod.card]
      exact pp.eq_two_or_odd.resolve_left hp
    obtain ⟨x, y, h⟩ := FiniteField.exists_root_sum_quadratic
      (f := C (H i₀ i₀ : ZMod p) * X ^ 2)
      (g := C (H i₁ i₁ : ZMod p) * X ^ 2 + C (H i₂ i₂ : ZMod p))
      (degree_C_mul_X_pow 2 (unit i₀))
      (by
        rw [degree_add_eq_left_of_degree_lt]
        · exact degree_C_mul_X_pow 2 (unit i₁)
        · rw [degree_C_mul_X_pow 2 (unit i₁)]
          exact lt_of_le_of_lt degree_C_le (by decide)) hcard
    refine ⟨x, y, ?_⟩
    simp only [eval_mul, eval_C, eval_pow, eval_X, eval_add] at h
    linear_combination h
  set w : Fin n → ℤ_[p] :=
    Pi.single i₀ (x.val : ℤ_[p]) + Pi.single i₁ (y.val : ℤ_[p]) + Pi.single i₂ 1 with hw
  set Hp : Matrix (Fin n) (Fin n) ℤ_[p] := H.map (Int.castRingHom ℤ_[p]) with hHp
  have sym : Hp.IsSymm := hHs.map _
  set e : Fin n → ℤ_[p] := Pi.single i₂ 1 with he
  set F : ℤ_[p][X] := C (w ⬝ᵥ Hp *ᵥ w) + C (2 * (e ⬝ᵥ Hp *ᵥ w)) * X +
    C (e ⬝ᵥ Hp *ᵥ e) * X ^ 2 with hF
  have swap : w ⬝ᵥ Hp *ᵥ e = e ⬝ᵥ Hp *ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, sym.eq, dotProduct_comm]
  have value : ∀ t : ℤ_[p], (w + t • e) ⬝ᵥ Hp *ᵥ (w + t • e) = F.eval t := by
    intro t
    simp only [hF, eval_add, eval_mul, eval_C, eval_pow, eval_X, mulVec_add, mulVec_smul,
      add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, swap]
    ring
  have wm : ∀ i, PadicInt.toZMod (w i) =
      (Pi.single i₀ x + Pi.single i₁ y + Pi.single i₂ 1 : Fin n → ZMod p) i := by
    intro i
    simp only [hw, he, Pi.add_apply, map_add, Pi.single_apply, apply_ite PadicInt.toZMod, map_zero,
      map_one, toZMod_surjective']
  have Hm : Hp.map PadicInt.toZMod = diagonal fun i => (H i i : ZMod p) := by
    refine Matrix.ext fun i j => ?_
    rw [map_apply, hHp, map_apply, diagonal_apply, eq_intCast, map_intCast]
    split_ifs with h
    · rw [h]
    · exact (int_dvd_iff_zmod _).1 (off i j h)
  have value0 : PadicInt.toZMod (w ⬝ᵥ Hp *ᵥ w) = 0 := by
    rw [RingHom.map_dotProduct]
    have e1 : (PadicInt.toZMod ∘ (Hp *ᵥ w) : Fin n → ZMod p) =
        (Hp.map PadicInt.toZMod) *ᵥ (PadicInt.toZMod ∘ w) :=
      funext fun i => RingHom.map_mulVec _ _ _ _
    have e2 : (PadicInt.toZMod ∘ w : Fin n → ZMod p) =
        Pi.single i₀ x + Pi.single i₁ y + Pi.single i₂ 1 := funext wm
    rw [e1, Hm, e2]
    simp only [mulVec_add, add_dotProduct, dotProduct_add, diagonal_mulVec_single,
      single_dotProduct, Pi.single_apply, d01, d02, d12, d01.symm, d02.symm, d12.symm, ite_true,
      ite_false, mul_zero, add_zero, zero_add, mul_one, one_mul]
    linear_combination hxy
  have deriv : F.derivative.eval 0 = 2 * (e ⬝ᵥ Hp *ᵥ w) := by
    simp [hF, derivative_pow]
  have dunit : IsUnit (2 * (e ⬝ᵥ Hp *ᵥ w)) := by
    rw [isUnit_iff_toZMod_ne_zero, map_mul, map_ofNat]
    refine mul_ne_zero (two_ne_zero_zmod hp) ?_
    have e3 : e ⬝ᵥ Hp *ᵥ w = (Hp *ᵥ w) i₂ := by rw [he, single_one_dotProduct]
    have e2 : (PadicInt.toZMod ∘ w : Fin n → ZMod p) =
        Pi.single i₀ x + Pi.single i₁ y + Pi.single i₂ 1 := funext wm
    rw [e3, RingHom.map_mulVec, Hm, e2, mulVec_diagonal]
    simp only [Pi.add_apply, Pi.single_apply, d02.symm, d12.symm, ite_true, ite_false, add_zero,
      zero_add, mul_one]
    exact unit i₂
  have small : ‖F.aeval (0 : ℤ_[p])‖ < ‖F.derivative.aeval (0 : ℤ_[p])‖ ^ 2 := by
    change ‖F.eval 0‖ < ‖F.derivative.eval 0‖ ^ 2
    rw [deriv, PadicInt.isUnit_iff.1 dunit, one_pow,
      ← PadicInt.not_isUnit_iff, ← toZMod_eq_zero_iff, ← value 0, zero_smul, add_zero]
    exact value0
  obtain ⟨t, ht, ht0, -⟩ := hensels_lemma small
  have tsmall : PadicInt.toZMod t = 0 := by
    rw [toZMod_eq_zero_iff, PadicInt.not_isUnit_iff]
    change ‖t - 0‖ < ‖F.derivative.eval 0‖ at ht0
    rw [deriv, PadicInt.isUnit_iff.1 dunit, sub_zero] at ht0
    exact ht0
  set z : Fin n → ℤ_[p] := w + t • e with hz
  have zero : z ⬝ᵥ Hp *ᵥ z = 0 := by
    rw [hz, value]
    exact ht
  have z0 : z i₂ ≠ 0 := by
    intro h
    have := congrArg PadicInt.toZMod h
    rw [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, tsmall, zero_mul,
      add_zero, wm, map_zero] at this
    simp [d02.symm, d12.symm] at this
  refine ⟨fun i => (z i : ℚ_[p]), fun h => z0 (PadicInt.coe_eq_zero.1 (congrFun h i₂)), ?_⟩
  have key := congrArg PadicInt.Coe.ringHom zero
  rw [map_zero, RingHom.map_dotProduct] at key
  rw [← key]
  refine congrArg _ (funext fun i => ?_)
  rw [Function.comp_apply, RingHom.map_mulVec]
  refine congrFun (congrArg (fun M : Matrix (Fin n) (Fin n) ℚ_[p] =>
    M *ᵥ (PadicInt.Coe.ringHom ∘ z)) (Matrix.ext fun a b => ?_)) i
  simp [hHp]

theorem exists_pos_of_sigPos {M : Type*} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    {Q : QuadraticForm ℤ M} (h : 0 < sigPos Q) : ∃ x : M, 0 < Q x := by
  obtain ⟨P, hP, hpos⟩ := exists_finrank_eq_sigPos_and_posDef (Q := Q)
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.1 (hP ▸ h)
  exact ⟨x, hpos x hx⟩

theorem isotropic_of_unimodular {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.IsSymm)
    (hdet : A.det.natAbs = 1) {a : Fin n → ℚ} (ha : ∀ i, a i ≠ 0) (hm : MCongr a (toQ A))
    (hpos : ∃ i, 0 < a i) (hneg : ∃ i, a i < 0) : Isotropic a := by
  have hdu : IsUnit A.det := Int.isUnit_iff_natAbs_eq.2 hdet
  have det1 : A.det = 1 ∨ A.det = -1 := Int.natAbs_eq_iff.1 hdet
  have real : Isotropic fun i => (a i : ℝ) := by
    obtain ⟨i, hi⟩ := hpos
    obtain ⟨j, hj⟩ := hneg
    have hij : i ≠ j := fun h => lt_asymm hi (h ▸ hj)
    have hir : (0 : ℝ) < a i := by exact_mod_cast hi
    have hjr : (a j : ℝ) < 0 := by exact_mod_cast hj
    refine ⟨Pi.single i (√(-(a j : ℝ))) + Pi.single j (√(a i : ℝ)), fun h => ?_, ?_⟩
    · have := congrFun h i
      rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero] at this
      exact (Real.sqrt_pos.2 (neg_pos.2 hjr)).ne' this
    · rw [Finset.sum_eq_add i j hij]
      · simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij,
          Pi.single_eq_of_ne hij.symm, add_zero, zero_add]
        rw [Real.sq_sqrt (neg_nonneg.2 hjr.le), Real.sq_sqrt hir.le]
        ring
      · intro k _ hk
        rw [Pi.add_apply, Pi.single_eq_of_ne hk.1, Pi.single_eq_of_ne hk.2, add_zero,
          zero_pow two_ne_zero, mul_zero]
      · exact fun h => (h (Finset.mem_univ _)).elim
      · exact fun h => (h (Finset.mem_univ _)).elim
  have two : 2 ≤ n := by
    obtain ⟨i, hi⟩ := hpos
    obtain ⟨j, hj⟩ := hneg
    have hij : i ≠ j := fun h => lt_asymm hi (h ▸ hj)
    have := Fintype.one_lt_card_iff.2 ⟨i, j, hij⟩
    rwa [Fintype.card_fin] at this
  have cast : ∀ (K : Type) [Field K] [CharZero K], ∀ i, (a i : K) ≠ 0 := fun K _ _ i =>
    Rat.cast_ne_zero.2 (ha i)
  have local_odd : 3 ≤ n → ∀ p : Nat.Primes, p.1 ≠ 2 →
      Isotropic fun i => (a i : ℚ_[p.1]) := by
    intro h3 p p2
    have h := hm.map (Rat.castHom ℚ_[p.1])
    rw [map_toQ] at h
    exact h.miso_iff.1 (iso_of_unimodular_odd hA h3 hdu p2)
  obtain ⟨t, ht0, ht⟩ := hm.det
  rw [det_toQ] at ht
  have N0 : 2 * ∏ i, (a i).num.natAbs * (a i).den ≠ 0 := by
    refine mul_ne_zero two_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
    exact mul_ne_zero (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 (ha i))) (a i).den_nz
  obtain ⟨S, hS⟩ := exists_primes_finset N0
  have h2 : Novikov.QuadraticForms.two ∈ S := (hS _).2 (by
    change 2 ∣ _
    exact dvd_mul_right 2 _)
  have hSa : ∀ i (p : Nat.Primes), p ∉ S → ¬p.1 ∣ (a i).num.natAbs * (a i).den := fun i p hp h =>
    hp ((hS p).2 (dvd_mul_of_dvd_right
      (h.trans (Finset.dvd_prod_of_mem (fun i => (a i).num.natAbs * (a i).den)
        (Finset.mem_univ i))) _))
  have at_two : (∀ p : Nat.Primes, p.1 ≠ 2 → (hasse fun i => (a i : ℚ_[p.1])) = 1) →
      (hasse fun i => (a i : ℝ)) = 1 → (hasse fun i => (a i : ℚ_[2])) = 1 := by
    intro hodd hr
    have h := prod_hasse_eq_one ha S h2 hSa
    rw [hr, mul_one, ← Finset.mul_prod_erase S _ h2, Finset.prod_eq_one, mul_one] at h
    · exact h
    · intro p hp
      exact hodd p (ne_two_of_ne (Finset.mem_erase.1 hp).1)
  have everywhere : (∀ p : Nat.Primes, p.1 ≠ 2 → Isotropic fun i => (a i : ℚ_[p.1])) →
      (Isotropic fun i => (a i : ℚ_[2])) → LocallyIsotropic a := fun h1 h3 => by
    refine ⟨fun p => ?_, real⟩
    by_cases hp : p.1 = 2
    · have : p = Novikov.QuadraticForms.two := Subtype.ext hp
      subst this
      exact h3
    · exact h1 p hp
  have cases : n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n := by omega
  rcases cases with h | h | h | h
  · subst h
    have e : a = ![a 0, a 1] := by
      funext i
      fin_cases i <;> rfl
    have prod : a 0 * a 1 < 0 := by
      obtain ⟨i, hi⟩ := hpos
      obtain ⟨j, hj⟩ := hneg
      fin_cases i <;> fin_cases j
      exacts [(lt_asymm hi hj).elim, mul_neg_of_pos_of_neg hi hj,
        mul_neg_of_neg_of_pos hj hi, (lt_asymm hi hj).elim]
    have detA : (A.det : ℚ) = -1 := by
      rcases det1 with h | h
      · rw [h, Fin.prod_univ_two] at ht
        push_cast at ht
        have := mul_neg_of_pos_of_neg (pow_two_pos_of_ne_zero ht0) prod
        rw [← ht] at this
        exact absurd this (by norm_num)
      · rw [h]
        norm_num
    rw [e, isotropic_two (ha 0)]
    refine ⟨t⁻¹, ?_⟩
    rw [detA, Fin.prod_univ_two] at ht
    field_simp
    linear_combination ht
  · subst h
    have odd : ∀ p : Nat.Primes, p.1 ≠ 2 → Isotropic fun i => (a i : ℚ_[p.1]) :=
      local_odd le_rfl
    have hr := (isotropic_three_iff_hasse (cast ℝ)).1 real
    have h22 := at_two (fun p hp => (isotropic_three_iff_hasse (cast _)).1 (odd p hp)) hr
    exact hasse_minkowski_three ha
      (everywhere odd ((isotropic_three_iff_hasse (cast _)).2 h22))
  · subst h
    have odd : ∀ p : Nat.Primes, p.1 ≠ 2 → Isotropic fun i => (a i : ℚ_[p.1]) :=
      local_odd (by norm_num)
    have dK : ∀ (K : Type) [Field K] [CharZero K],
        ((A.det : ℚ) : K) = (t : K) ^ 2 * ∏ i, (a i : K) := fun K _ _ => by
      rw [ht, Rat.cast_mul, Rat.cast_pow, Rat.cast_prod]
    have tK : ∀ (K : Type) [Field K] [CharZero K], (t : K) ≠ 0 := fun K _ _ =>
      Rat.cast_ne_zero.2 ht0
    have two_adic : Isotropic fun i => (a i : ℚ_[2]) := by
      refine (criterion 2 (cast _)).2 fun hsq => ?_
      rcases det1 with hd | hd
      · have square : ∀ (K : Type) [Field K] [CharZero K], IsSquare (∏ i, (a i : K)) := by
          intro K _ _
          refine ⟨(t : K)⁻¹, ?_⟩
          have h := dK K
          rw [hd, Int.cast_one, Rat.cast_one] at h
          have := tK K
          field_simp
          linear_combination -h
        have dpos : 0 < ∏ i, (a i : ℝ) := by
          have h := dK ℝ
          rw [hd, Int.cast_one, Rat.cast_one] at h
          exact pos_of_mul_pos_right (h ▸ one_pos) (sq_nonneg _)
        have hr := real_hasse_four (cast ℝ) real dpos
        exact at_two (fun p hp => (criterion p.1 (cast _)).1 (odd p hp) (square _)) hr
      · exfalso
        have h := dK ℚ_[2]
        rw [hd, Int.cast_neg, Int.cast_one, Rat.cast_neg, Rat.cast_one] at h
        obtain ⟨r, hr⟩ := hsq
        have neg : IsSquare (-1 : ℚ_[2]) := ⟨(t : ℚ_[2]) * r, by rw [h, hr]; ring⟩
        have h7 := isSquare_two_iff (-1) 0
        rw [pow_zero, one_mul, Units.val_neg, Units.val_one, PadicInt.coe_neg,
          PadicInt.coe_one] at h7
        have c := (h7.1 neg).2
        rw [coe_res8, Units.val_neg, Units.val_one, map_neg, map_one] at c
        exact absurd c (by decide)
    exact hasse_minkowski_four ha (everywhere odd two_adic)
  · exact meyer h ha hpos hneg

theorem exists_isotropic_of_indefinite_unimodular {H : Type*} [AddCommGroup H] [Module.Free ℤ H]
    [Module.Finite ℤ H] (B : LinearMap.BilinForm ℤ H) (hB : B.IsSymm) (hu : Function.Bijective B)
    (hpos : 0 < sigPos B.toQuadraticMap) (hneg : 0 < sigNeg B.toQuadraticMap) :
    ∃ x : H, x ≠ 0 ∧ B x x = 0 := by
  set b := finBasis ℤ H with hb
  set n := finrank ℤ H with hn
  set A := LinearMap.BilinForm.toMatrix b B with hAdef
  have hA : A.IsSymm := Matrix.IsSymm.ext fun i j => by
    rw [hAdef, LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.toMatrix_apply, hB.eq]
  have hdet : A.det.natAbs = 1 := by
    let f : H ≃ₗ[ℤ] Module.Dual ℤ H := LinearEquiv.ofBijective B hu
    have e : LinearMap.toMatrix b b.dualBasis f.toLinearMap = Aᵀ := by
      refine Matrix.ext fun i j => ?_
      rw [LinearMap.toMatrix_apply, transpose_apply, hAdef, LinearMap.BilinForm.toMatrix_apply,
        b.dualBasis_repr]
      rfl
    have h := f.isUnit_det b b.dualBasis
    rw [e, det_transpose] at h
    exact Int.isUnit_iff_natAbs_eq.1 h
  have expand : ∀ x : H, B x x = b.repr x ⬝ᵥ A *ᵥ b.repr x := by
    intro x
    rw [hAdef, LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec b]
  have hq : (toQ A).det ≠ 0 := by
    rw [det_toQ]
    refine Int.cast_ne_zero.2 fun h => ?_
    rw [h] at hdet
    exact zero_ne_one hdet
  obtain ⟨a, ha, hm⟩ := exists_mcongr two_ne_zero (isSymm_toQ hA) hq
  have castq : ∀ v : Fin n → ℤ, (fun i => (v i : ℚ)) ⬝ᵥ toQ A *ᵥ (fun i => (v i : ℚ)) =
      ((v ⬝ᵥ A *ᵥ v : ℤ) : ℚ) := by
    intro v
    simp only [dotProduct, mulVec, Int.cast_sum, Int.cast_mul, toQ_apply]
  have signs : ∀ s : ℚ, (∀ i, 0 < s * a i) → ∀ v : Fin n → ℤ, 0 ≤ s * ((v ⬝ᵥ A *ᵥ v : ℤ) : ℚ) := by
    intro s h v
    obtain ⟨P, -, hP⟩ := hm
    rw [← castq, ← hP, quad_conj, quad_diagonal, Finset.mul_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [← mul_assoc]
    exact mul_nonneg (h i).le (sq_nonneg _)
  obtain ⟨x, hx⟩ := exists_pos_of_sigPos hpos
  obtain ⟨y, hy⟩ := exists_pos_of_sigPos (Q := -B.toQuadraticMap)
    (by rwa [← (sigNeg_isGreatest B.toQuadraticMap).unique
      (sigPos_isGreatest (-B.toQuadraticMap))])
  change 0 < B x x at hx
  change 0 < -(B y y) at hy
  have apos : ∃ i, 0 < a i := by
    by_contra! h
    have h' : ∀ i, 0 < (-1 : ℚ) * a i := fun i => by
      rw [neg_one_mul, neg_pos]
      exact lt_of_le_of_ne (h i) (ha i)
    have := signs (-1) h' (b.repr x)
    rw [← expand, neg_one_mul, neg_nonneg] at this
    have : B x x ≤ 0 := by exact_mod_cast this
    omega
  have aneg : ∃ i, a i < 0 := by
    by_contra! h
    have h' : ∀ i, 0 < (1 : ℚ) * a i := fun i => by
      rw [one_mul]
      exact lt_of_le_of_ne (h i) (ha i).symm
    have := signs 1 h' (b.repr y)
    rw [← expand, one_mul] at this
    have : 0 ≤ B y y := by exact_mod_cast this
    omega
  have iso := isotropic_of_unimodular hA hdet ha hm apos aneg
  obtain ⟨v, hv0, hv⟩ := hm.miso_iff.2 iso
  set D : ℕ := ∏ i, (v i).den with hD
  have D0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (v i).den_nz)
  have int : ∀ i, ∃ z : ℤ, (z : ℚ) = D * v i := by
    intro i
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun i => (v i).den) (Finset.mem_univ i)
    refine ⟨(v i).num * c, ?_⟩
    rw [hD, hc, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ← Rat.mul_den_eq_num]
    ring
  choose z hz using int
  set u := b.equivFun.symm z with hu'
  have hur : (b.repr u : Fin n → ℤ) = z := by
    funext i
    rw [hu', ← b.equivFun_apply, b.equivFun.apply_symm_apply]
  refine ⟨u, fun h => hv0 (funext fun i => ?_), ?_⟩
  · have : z i = 0 := by
      rw [← hur, h, map_zero]
      rfl
    have h' := hz i
    rw [this, Int.cast_zero] at h'
    exact (mul_eq_zero.1 h'.symm).resolve_left D0
  · have e : (fun i => (z i : ℚ)) = (D : ℚ) • v := funext fun i => by
      rw [hz, Pi.smul_apply, smul_eq_mul]
    have h := castq z
    rw [e, mulVec_smul, smul_dotProduct, dotProduct_smul, hv, smul_zero, smul_zero] at h
    rw [expand, hur]
    exact_mod_cast h.symm

end Novikov.QuadraticForms
