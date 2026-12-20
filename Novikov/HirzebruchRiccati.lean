module

public import Novikov.HirzebruchLPolynomial
public import Mathlib.RingTheory.PowerSeries.Derivative

@[expose] public section

noncomputable section

open PowerSeries
open scoped PowerSeries BigOperators

namespace Novikov

def hirzebruchDualSeries : PowerSeries ℚ := X * hirzebruchDenominator * hirzebruchNumerator⁻¹

@[simp] lemma hirzebruchDualSeries_constantCoeff : constantCoeff hirzebruchDualSeries = 0 := by
  simp [hirzebruchDualSeries]

lemma hirzebruchDualSeries_mul_numerator :
    hirzebruchDualSeries * hirzebruchNumerator = X * hirzebruchDenominator := by
  rw [hirzebruchDualSeries,mul_assoc,PowerSeries.inv_mul_cancel _ (by simp),mul_one]

lemma hirzebruchNumerator_derivative : 2 * derivative hirzebruchNumerator = hirzebruchDenominator := by
  ext n
  rw [show (2 : PowerSeries ℚ) = C 2 from (map_ofNat C 2).symm,coeff_C_mul,coeff_derivative,hirzebruchNumerator,
    hirzebruchDenominator,coeff_mk,coeff_mk]
  have hn : 2*(n+1) = 2*n+1+1 := by omega
  rw [hn,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp
  push_cast
  ring

lemma hirzebruchDenominator_derivative :
    hirzebruchDenominator + 2 * X * derivative hirzebruchDenominator = hirzebruchNumerator := by
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [show (2 : PowerSeries ℚ) = C 2 from (map_ofNat C 2).symm,map_add,mul_assoc,
      coeff_C_mul,coeff_succ_X_mul,coeff_derivative,hirzebruchDenominator,hirzebruchNumerator,coeff_mk,coeff_mk]
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp
    push_cast
    ring

lemma hirzebruchQSeries_Riccati :
    2 * X * derivative hirzebruchQSeries =
      hirzebruchQSeries + X - hirzebruchQSeries^2 := by
  have h := congrArg derivative hirzebruchQSeries_mul_denominator
  rw [Derivation.leibniz] at h
  simp only [smul_eq_mul] at h
  have h₁ : 2 * X * derivative hirzebruchNumerator = X * hirzebruchDenominator := by
    rw [show 2 * X * derivative hirzebruchNumerator = X * (2 * derivative hirzebruchNumerator) by ring,
      hirzebruchNumerator_derivative]
  have h₂ : 2 * X * derivative hirzebruchDenominator = hirzebruchNumerator - hirzebruchDenominator :=
    eq_sub_of_add_eq' hirzebruchDenominator_derivative
  apply mul_right_cancel₀ (show hirzebruchDenominator ≠ 0 by
    intro he; have hh := congrArg constantCoeff he; simp at hh)
  calc
    _ = 2 * X * derivative hirzebruchNumerator -
          hirzebruchQSeries * (2 * X * derivative hirzebruchDenominator) := by rw [←h]; ring
    _ = X * hirzebruchDenominator - hirzebruchQSeries * (hirzebruchNumerator - hirzebruchDenominator) := by rw [h₁,h₂]
    _ = _ := by rw [←hirzebruchQSeries_mul_denominator]; ring

lemma hirzebruchDualSeries_Riccati :
    2 * X * derivative hirzebruchDualSeries =
      hirzebruchDualSeries + X - hirzebruchDualSeries^2 := by
  have h := congrArg derivative hirzebruchDualSeries_mul_numerator
  rw [Derivation.leibniz,Derivation.leibniz,derivative_X] at h
  simp only [smul_eq_mul,mul_one] at h
  have h₁ : 2 * X * derivative hirzebruchNumerator = X * hirzebruchDenominator := by
    rw [show 2 * X * derivative hirzebruchNumerator = X * (2 * derivative hirzebruchNumerator) by ring,
      hirzebruchNumerator_derivative]
  have h₂ : 2 * X * derivative hirzebruchDenominator = hirzebruchNumerator - hirzebruchDenominator :=
    eq_sub_of_add_eq' hirzebruchDenominator_derivative
  apply mul_right_cancel₀ (show hirzebruchNumerator ≠ 0 by
    intro he; have hh := congrArg constantCoeff he; simp at hh)
  calc
    _ = 2 * X * (X * derivative hirzebruchDenominator + hirzebruchDenominator) -
          hirzebruchDualSeries * (2 * X * derivative hirzebruchNumerator) := by rw [←h]; ring
    _ = 2 * X * hirzebruchDenominator + X * (2 * X * derivative hirzebruchDenominator) -
          hirzebruchDualSeries * (2 * X * derivative hirzebruchNumerator) := by ring
    _ = 2 * X * hirzebruchDenominator + X * (hirzebruchNumerator - hirzebruchDenominator) -
          hirzebruchDualSeries * (X * hirzebruchDenominator) := by rw [h₁,h₂]
    _ = _ := by linear_combination (hirzebruchDualSeries-1) * hirzebruchDualSeries_mul_numerator

lemma hirzebruchDualSeries_eq : hirzebruchDualSeries = X * hirzebruchQSeries⁻¹ := by
  apply mul_right_cancel₀ (show hirzebruchQSeries ≠ 0 by
    intro he; have hh := congrArg constantCoeff he; simp at hh)
  rw [mul_assoc,PowerSeries.inv_mul_cancel _ (by simp),mul_one]
  apply mul_right_cancel₀ (show hirzebruchDenominator ≠ 0 by
    intro he; have hh := congrArg constantCoeff he; simp at hh)
  rw [mul_assoc,hirzebruchQSeries_mul_denominator,hirzebruchDualSeries_mul_numerator]

def hirzebruchLogDerivative : PowerSeries ℚ := X * derivative hirzebruchQSeries * hirzebruchQSeries⁻¹

lemma hirzebruchLogDerivative_formula :
    2 * hirzebruchLogDerivative = 1 + hirzebruchDualSeries - hirzebruchQSeries := by
  rw [hirzebruchLogDerivative,←mul_assoc,←mul_assoc,hirzebruchQSeries_Riccati,hirzebruchDualSeries_eq,
    sub_mul,add_mul,PowerSeries.mul_inv_cancel _ (by simp)]
  rw [pow_two,mul_assoc,PowerSeries.mul_inv_cancel _ (by simp),mul_one]

lemma powerSeries_coeff_succ_mul_self (f : PowerSeries ℚ) (n : ℕ) :
    coeff (n+1) (f*f) = 2 * constantCoeff f * coeff (n+1) f +
      ∑ i ∈ Finset.range n, coeff (i+1) f * coeff (n-i) f := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,Finset.sum_range_succ']
  simp only [Nat.sub_zero,Nat.sub_self,coeff_zero_eq_constantCoeff_apply]
  have he : ∑ i ∈ Finset.range n, coeff (i+1) f * coeff (n+1-(i+1)) f =
      ∑ i ∈ Finset.range n, coeff (i+1) f * coeff (n-i) f := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.add_sub_add_right]
  rw [he]
  ring

lemma powerSeries_Riccati_recurrence (f : PowerSeries ℚ)
    (h : 2 * X * derivative f = f + X - f^2) (n : ℕ) :
    ((2 : ℚ)*(n+1) - 1 + 2*constantCoeff f) * coeff (n+1) f =
      (if n=0 then 1 else 0) - ∑ i ∈ Finset.range n, coeff (i+1) f * coeff (n-i) f := by
  have h' := congrArg (coeff (n+1)) h
  rw [show (2 : PowerSeries ℚ) = C 2 from (map_ofNat C 2).symm,mul_assoc,coeff_C_mul,
    coeff_succ_X_mul,coeff_derivative,map_sub,map_add,pow_two,powerSeries_coeff_succ_mul_self,coeff_X] at h'
  have he : n+1=1 ↔ n=0 := by omega
  simp only [he] at h'
  nlinarith

lemma hirzebruchQSeries_recurrence (n : ℕ) :
    ((2 : ℚ)*n+3) * coeff (n+1) hirzebruchQSeries =
      (if n=0 then 1 else 0) - ∑ i ∈ Finset.range n, coeff (i+1) hirzebruchQSeries * coeff (n-i) hirzebruchQSeries := by
  have h := powerSeries_Riccati_recurrence hirzebruchQSeries hirzebruchQSeries_Riccati n
  rw [hirzebruchQSeries_constantCoeff] at h
  linarith

lemma hirzebruchDualSeries_recurrence (n : ℕ) :
    ((2 : ℚ)*n+1) * coeff (n+1) hirzebruchDualSeries =
      (if n=0 then 1 else 0) - ∑ i ∈ Finset.range n, coeff (i+1) hirzebruchDualSeries * coeff (n-i) hirzebruchDualSeries := by
  have h := powerSeries_Riccati_recurrence hirzebruchDualSeries hirzebruchDualSeries_Riccati n
  rw [hirzebruchDualSeries_constantCoeff] at h
  linarith

def signedHirzebruchCoeff (f : PowerSeries ℚ) (n : ℕ) : ℚ := (-1 : ℚ)^n * coeff (n+1) f

lemma signedHirzebruchCoeff_recurrence (f : PowerSeries ℚ) (a : ℚ) (n : ℕ) (_hn : 0<n)
    (h : a * coeff (n+1) f = - ∑ i ∈ Finset.range n, coeff (i+1) f * coeff (n-i) f) :
    a * signedHirzebruchCoeff f n =
      ∑ i ∈ Finset.range n, signedHirzebruchCoeff f i * signedHirzebruchCoeff f (n-i-1) := by
  unfold signedHirzebruchCoeff
  rw [mul_left_comm a, h, mul_neg, Finset.mul_sum,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hk : n-i-1+1=n-i := by have := Finset.mem_range.mp hi; omega
  have hs : i+(n-i-1)+1=n := by have := Finset.mem_range.mp hi; omega
  rw [hk]
  have hpow : (-1 : ℚ)^n = (-1 : ℚ)^i * (-1 : ℚ)^(n-i-1) * (-1) := by
    rw [←pow_add,←pow_succ,hs]
  rw [hpow]
  ring

lemma signedHirzebruchQSeries_recurrence (n : ℕ) (hn : 0<n) :
    ((2:ℚ)*n+3) * signedHirzebruchCoeff hirzebruchQSeries n =
      ∑ i ∈ Finset.range n, signedHirzebruchCoeff hirzebruchQSeries i *
        signedHirzebruchCoeff hirzebruchQSeries (n-i-1) := by
  apply signedHirzebruchCoeff_recurrence _ _ n hn
  rw [hirzebruchQSeries_recurrence,ite_eq_right hn.ne',zero_sub]

lemma signedHirzebruchDualSeries_recurrence (n : ℕ) (hn : 0<n) :
    ((2:ℚ)*n+1) * signedHirzebruchCoeff hirzebruchDualSeries n =
      ∑ i ∈ Finset.range n, signedHirzebruchCoeff hirzebruchDualSeries i *
        signedHirzebruchCoeff hirzebruchDualSeries (n-i-1) := by
  apply signedHirzebruchCoeff_recurrence _ _ n hn
  rw [hirzebruchDualSeries_recurrence,ite_eq_right hn.ne',zero_sub]

theorem signedHirzebruchCoeff_pos_lt (n : ℕ) :
    0 < signedHirzebruchCoeff hirzebruchQSeries n ∧
      signedHirzebruchCoeff hirzebruchQSeries n < signedHirzebruchCoeff hirzebruchDualSeries n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · subst n
      have h := hirzebruchDualSeries_recurrence 0
      norm_num [signedHirzebruchCoeff,hirzebruchQSeries_coeff_one] at h ⊢
      rw [h]
      norm_num
    · have hn' : 0 < n := Nat.pos_of_ne_zero hn
      have hQ := signedHirzebruchQSeries_recurrence n hn'
      have hR := signedHirzebruchDualSeries_recurrence n hn'
      have hp (i : ℕ) (hi : i ∈ Finset.range n) :
          0 < signedHirzebruchCoeff hirzebruchQSeries i * signedHirzebruchCoeff hirzebruchQSeries (n-i-1) := by
        have h₁ := ih i (Finset.mem_range.mp hi)
        have h₂ := ih (n-i-1) (by omega)
        exact mul_pos h₁.1 h₂.1
      have hsum := Finset.sum_pos hp ⟨0,Finset.mem_range.mpr hn'⟩
      have hlt : ∑ i ∈ Finset.range n, signedHirzebruchCoeff hirzebruchQSeries i *
          signedHirzebruchCoeff hirzebruchQSeries (n-i-1) <
          ∑ i ∈ Finset.range n, signedHirzebruchCoeff hirzebruchDualSeries i *
          signedHirzebruchCoeff hirzebruchDualSeries (n-i-1) := by
        apply Finset.sum_lt_sum_of_nonempty ⟨0,Finset.mem_range.mpr hn'⟩
        intro i hi
        have h₁ := ih i (Finset.mem_range.mp hi)
        have h₂ := ih (n-i-1) (by omega)
        exact mul_lt_mul h₁.2 h₂.2.le h₂.1 (h₁.1.trans h₁.2).le
      rw [←hQ] at hsum hlt
      rw [←hR] at hlt
      have ha : 0 < (2:ℚ)*n+3 := by positivity
      have hb : 0 < (2:ℚ)*n+1 := by positivity
      have hq : 0 < signedHirzebruchCoeff hirzebruchQSeries n := pos_of_mul_pos_right hsum ha.le
      refine ⟨hq,?_⟩
      by_contra hneg
      push Not at hneg
      have hm := mul_le_mul_of_nonneg_left hneg hb.le
      nlinarith

theorem hirzebruchLogDerivative_coeff_ne_zero (n : ℕ) (hn : 0<n) :
    coeff n hirzebruchLogDerivative ≠ 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  intro h
  have he := congrArg (coeff (m+1)) hirzebruchLogDerivative_formula
  rw [show (2 : PowerSeries ℚ) = C 2 from (map_ofNat C 2).symm,coeff_C_mul,h,mul_zero,map_sub,map_add,
    coeff_one,ite_eq_right (Nat.succ_ne_zero _),zero_add] at he
  have h' := sub_eq_zero.mp he.symm
  exact (signedHirzebruchCoeff_pos_lt m).2.ne (by simp [signedHirzebruchCoeff,h'])

theorem hirzebruchQSeries_projective_recursion (n : ℕ) :
    coeff (n+1) (hirzebruchQSeries^(2*(n+1)+1)) =
      coeff n (hirzebruchQSeries^(2*n+1)) := by
  let F := hirzebruchQSeries
  let k := 2*n+1
  have hd : derivative (F^(k+1))=((k+1 : ℕ) : PowerSeries ℚ)*(F^k*derivative F) := by
    simp [nsmul_eq_mul,smul_eq_mul]
  have hR : 2*X*derivative F=F+X-F^2 := hirzebruchQSeries_Riccati
  have hs : 2*X*derivative (F^(k+1)) =
      C ((k+1 : ℕ) : ℚ) * (F^(k+1)+X*F^k-F^(k+2)) := by
    calc
      _ = C ((k+1 : ℕ) : ℚ)*(F^k*(2*X*derivative F)) := by
        rw [hd,map_natCast]
        ring
      _ = _ := by
        rw [hR,show k+2=(k+1)+1 from rfl,pow_succ F (k+1),pow_succ F k,pow_two]
        ring
  have h := congrArg (coeff (n+1)) hs
  rw [show (2 : PowerSeries ℚ)=C 2 from (map_ofNat C 2).symm,mul_assoc,coeff_C_mul,
    coeff_succ_X_mul,coeff_derivative,coeff_C_mul,map_sub,map_add,coeff_succ_X_mul] at h
  have hcast : ((k+1 : ℕ) : ℚ)=2*((n+1 : ℕ) : ℚ) := by
    simp only [k,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    ring
  rw [hcast] at h
  change coeff (n+1) (F^(2*(n+1)+1))=coeff n (F^k)
  rw [show 2*(n+1)+1=k+2 from by dsimp [k]; omega]
  apply mul_left_cancel₀ (show (2 : ℚ)*((n+1 : ℕ) : ℚ)≠0 by positivity)
  simp only [Nat.cast_add,Nat.cast_one] at h ⊢
  linear_combination h

theorem hirzebruchQSeries_projective_coefficient (n : ℕ) :
    coeff n (hirzebruchQSeries^(2*n+1))=1 := by
  induction n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ n ih => exact (hirzebruchQSeries_projective_recursion n).trans ih

theorem hirzebruchRootPolynomial_allOne (n k : ℕ) :
    MvPolynomial.aeval (fun _ : Fin n => (1:ℚ)) (hirzebruchRootPolynomial (Fin n) k) =
      coeff k (hirzebruchQSeries^n) := by
  let f : MvPolynomial (Fin n) ℚ →ₐ[ℚ] ℚ := MvPolynomial.aeval (fun _ : Fin n => (1:ℚ))
  change f.toRingHom (coeff k (hirzebruchRootSeries (Fin n)))=_
  rw [←PowerSeries.coeff_map]
  unfold hirzebruchRootSeries
  rw [map_prod]
  have hf (i : Fin n) : PowerSeries.map f.toRingHom (hirzebruchRootFactor i)=hirzebruchQSeries := by
    ext j
    rw [PowerSeries.coeff_map,hirzebruchRootFactor,PowerSeries.coeff_mk,map_mul,map_pow]
    change f (MvPolynomial.C (coeff j hirzebruchQSeries)) * f (MvPolynomial.X i)^j=_
    simp [f]
  simp only [hf,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem elementarySymmetric_allOne (n k : ℕ) :
    MvPolynomial.aeval (fun _ : Fin n => (1:ℚ)) (MvPolynomial.esymm (Fin n) ℚ k)=
      (Nat.choose n k:ℚ) := by
  rw [MvPolynomial.esymm]
  simp only [map_sum,map_prod,MvPolynomial.aeval_X,Finset.prod_const_one,Finset.sum_const,
    nsmul_one,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

theorem hirzebruchLPolynomial_projective_coefficient (k : ℕ) :
    MvPolynomial.aeval (fun i : Fin (2*k+1) => (Nat.choose (2*k+1) (i.val+1):ℚ))
      (hirzebruchLPolynomial (2*k+1) k)=1 := by
  let n := 2*k+1
  let p := hirzebruchLPolynomial n k
  let f : MvPolynomial (Fin n) ℚ →ₐ[ℚ] ℚ := MvPolynomial.aeval (fun _ : Fin n => (1:ℚ))
  let e := fun i : Fin n => MvPolynomial.esymm (Fin n) ℚ (i+1)
  have he : (fun i : Fin n => f (e i)) = (fun i => (Nat.choose n (i.val+1):ℚ)) := by
    funext i
    exact elementarySymmetric_allOne n (i.val+1)
  change MvPolynomial.aeval (fun i : Fin n => (Nat.choose n (i.val+1):ℚ)) p=1
  rw [←he,←MvPolynomial.comp_aeval_apply e f p]
  rw [show MvPolynomial.aeval e p=hirzebruchRootPolynomial (Fin n) k from hirzebruchLPolynomial_esymm n k]
  exact (hirzebruchRootPolynomial_allOne n k).trans (hirzebruchQSeries_projective_coefficient k)

private theorem hirzebruchLPolynomial_eval_congr (n k : ℕ) (f g : Fin n → ℚ)
    (h : ∀ i : Fin n, i.val<k → f i=g i) :
    MvPolynomial.aeval f (hirzebruchLPolynomial n k)=
      MvPolynomial.aeval g (hirzebruchLPolynomial n k) := by
  let p := hirzebruchLPolynomial n k
  change MvPolynomial.aeval f p=MvPolynomial.aeval g p
  rw [p.as_sum]
  simp only [map_sum,MvPolynomial.aeval_monomial,Finsupp.prod]
  apply Finset.sum_congr rfl
  intro d hd
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have hw := hirzebruchLPolynomial_weightedHomogeneous n k (MvPolynomial.mem_support_iff.mp hd)
  have hp := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have hs : d i • (i.val+1) ≤ k := by
    rw [←hw,Finsupp.weight_eq_sum]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (d j • (j.val+1))) (Finset.mem_univ i)
  have hval : i.val+1 ≤ d i • (i.val+1) := by
    rw [nsmul_eq_mul]
    exact (one_mul (i.val+1)).symm.le.trans (Nat.mul_le_mul_right (i.val+1) hp)
  rw [h i (Nat.lt_of_succ_le (hval.trans hs))]

theorem hirzebruchLPolynomial_eval_dropLast (n k : ℕ) (hk : k≤n) (f : Fin (n+1) → ℚ) :
    MvPolynomial.aeval f (hirzebruchLPolynomial (n+1) k) =
      MvPolynomial.aeval (fun i : Fin n => f i.castSucc) (hirzebruchLPolynomial n k) := by
  let a : MvPolynomial (Fin n) ℚ →ₐ[ℚ] ℚ := MvPolynomial.aeval (fun i : Fin n => f i.castSucc)
  let g : Fin (n+1) → ℚ := Fin.lastCases 0 (fun i => f i.castSucc)
  have h : a.comp (polynomialDropLast n)=MvPolynomial.aeval g := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [a,g]
    · simp [a,g]
  calc
    _ = MvPolynomial.aeval g (hirzebruchLPolynomial (n+1) k) := by
      apply hirzebruchLPolynomial_eval_congr
      intro i
      refine Fin.lastCases ?_ (fun j _ => ?_) i
      · intro hi
        exact False.elim (Nat.not_lt_of_ge hk hi)
      · simp [g]
    _ = a (polynomialDropLast n (hirzebruchLPolynomial (n+1) k)) :=
      (congrArg (fun b : MvPolynomial (Fin (n+1)) ℚ →ₐ[ℚ] ℚ => b (hirzebruchLPolynomial (n+1) k)) h).symm
    _ = _ := by rw [hirzebruchLPolynomial_dropLast]

theorem hirzebruchLPolynomial_projective_small_coefficient (k : ℕ) :
    MvPolynomial.aeval (fun i : Fin k => (Nat.choose (2*k+1) (i.val+1):ℚ))
      (hirzebruchLPolynomial k k)=1 := by
  have h (n : ℕ) (hn : k≤n) :
      MvPolynomial.aeval (fun i : Fin n => (Nat.choose (2*k+1) (i.val+1):ℚ))
          (hirzebruchLPolynomial n k) =
        MvPolynomial.aeval (fun i : Fin k => (Nat.choose (2*k+1) (i.val+1):ℚ))
          (hirzebruchLPolynomial k k) := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      exact (hirzebruchLPolynomial_eval_dropLast n k hn _).trans ih
  exact (h (2*k+1) (by omega)).symm.trans (hirzebruchLPolynomial_projective_coefficient k)

end Novikov
