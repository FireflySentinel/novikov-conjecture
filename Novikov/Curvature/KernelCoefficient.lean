module

public import Novikov.Curvature.ExteriorBound
public import Novikov.Curvature.CoefficientBound

@[expose] public section

open scoped BigOperators
open Finset Matrix Filter

namespace Novikov

noncomputable section

theorem intervalLengthProduct {d : ℕ} (hd : 0 < d) (u : Fin d → ℝ) (hu : ∀ i, 0 ≤ u i)
    (T : ℝ) (hT : ∑ i,u i ≤ T) : ∏ i,u i ≤ (T/(d:ℝ))^d := by
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have h := Real.geom_mean_le_arith_mean (Finset.univ : Finset (Fin d)) (fun _ => (1:ℝ)) u
    (fun _ _ => zero_le_one) (by simpa using hd') (fun i _ => hu i)
  simp only [Real.rpow_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,one_mul] at h
  have hp := Real.rpow_le_rpow (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => hu i) _) h (Nat.cast_nonneg d)
  rw [← Real.rpow_mul (Finset.prod_nonneg fun i _ => hu i), inv_mul_cancel₀ hd'.ne',Real.rpow_one,Real.rpow_natCast] at hp
  exact hp.trans (pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun i _ => hu i) hd'.le) (div_le_div_of_nonneg_right hT hd'.le) d)

theorem integratedBetaExterior {d : ℕ} (hd : 0 < d) (I : Finset ℤ) (hI : I.card=d)
    (c : Fin d → ℤ → ℝ) (u : Fin d → ℝ) (hu : ∀ a, 0≤u a)
    (A T : ℝ) (hA : 0≤A) (hT : ∑ a,u a ≤ T)
    (hc : ∀ a i, i∈I → |c a i| ≤ A*u a) :
    |(List.ofFn fun a => Gr.oneForm (c a)).prod I| ≤ (A*T/√(d:ℝ))^d := by
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  let D (a : Fin d) := A*u a*√(d:ℝ)
  have hD (a) : 0≤D a := mul_nonneg (mul_nonneg hA (hu a)) (Real.sqrt_nonneg _)
  have h : ∀ a, ∑ i ∈ I,c a i ^ 2 ≤ D a ^ 2 := by
    intro a
    calc _ ≤ ∑ _ ∈ I,(A*u a)^2 := Finset.sum_le_sum fun i hi => by
          have hh := pow_le_pow_left₀ (abs_nonneg _) (hc a i hi) 2
          simpa using hh
      _ = D a ^ 2 := by simp [D,hI,mul_pow,Real.sq_sqrt hd'.le]; ring
  refine (abs_prod_oneForm_le c I hI D hD h).trans ?_
  have ht := intervalLengthProduct hd u hu T hT
  calc ∏ a,D a = (A*√(d:ℝ))^d*∏ a,u a := by
        unfold D
        simp_rw [show ∀ a : Fin d, A*u a*√(d:ℝ)= (A*√(d:ℝ))*u a by intro; ring]
        simp [Finset.prod_mul_distrib]
    _ ≤ (A*√(d:ℝ))^d*(T/(d:ℝ))^d := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by
      rw [← mul_pow]
      congr 1
      have hsq : (√(d:ℝ))^2=(d:ℝ) := Real.sq_sqrt hd'.le
      field_simp [ne_of_gt (Real.sqrt_pos.2 hd')]
      rw [hsq]
      ring

theorem timeBetaExterior {d : ℕ} (I : Finset ℤ) (hI : I.card=2*d)
    (c : Fin (2*d) → ℤ → ℝ) (P : Finset (Fin (2*d))) (hP : P.card=d)
    (i : Fin (2*d) → ℤ) (A : ℝ) (hA : 0≤A)
    (hprescribed : ∀ a ∈ P, ∀ j∈I, c a j = if i a=j then 1 else 0)
    (hbeta : ∀ a ∉ P, ∀ j∈I, |c a j| ≤ A) :
    |(List.ofFn fun a => Gr.oneForm (c a)).prod I| ≤ (A*√(2*(d:ℝ)))^d := by
  classical
  let D (a : Fin (2*d)) := if a∈P then 1 else A*√(2*(d:ℝ))
  have hD : ∀ a, 0≤D a := fun a => by unfold D; split_ifs <;> positivity
  have h : ∀ a, ∑ j ∈ I,c a j ^ 2 ≤ D a ^ 2 := by
    intro a
    by_cases ha : a∈P
    · simp only [D,ite_eq_left ha,one_pow]
      calc _ = ∑ j ∈ I, (if i a=j then (1:ℝ) else 0) := Finset.sum_congr rfl fun j hj => by rw [hprescribed a ha j hj]; split_ifs <;> norm_num
        _ ≤ _ := by by_cases hi : i a∈I <;> simp [hi,eq_comm]
    · simp only [D,ite_eq_right ha]
      calc _ ≤ ∑ _ ∈ I,A^2 := Finset.sum_le_sum fun j hj => by
              have hh := pow_le_pow_left₀ (abs_nonneg _) (hbeta a ha j hj) 2
              simpa using hh
        _ = _ := by simp [hI,mul_pow]; ring
  refine (abs_prod_oneForm_le c I hI D hD h).trans_eq ?_
  unfold D
  rw [Finset.prod_ite]
  simp only [Finset.prod_const_one,one_mul,Finset.prod_const]
  have he : (Finset.univ.filter fun a : Fin (2*d) => a∉P) = Pᶜ := by ext a; simp
  rw [he,Finset.card_compl,Fintype.card_fin,hP,show 2*d-d=d by omega]

def FormDegree (f : Gr ℝ) (k : ℕ) : Prop := ∀ I : Finset ℤ, I.card ≠ k → f I=0

theorem formDegree_mul {f g : Gr ℝ} {a b : ℕ} (hf : FormDegree f a) (hg : FormDegree g b) : FormDegree (f*g) (a+b) := by
  intro I hI
  rw [Gr.mul_apply]
  refine Finset.sum_eq_zero fun J hJ => ?_
  have hJI := Finset.mem_powerset.1 hJ
  by_cases h : J.card=a
  · have h' : (I \ J).card ≠ b := by
      have hc := Finset.card_sdiff_add_card_eq_card hJI
      omega
    rw [hg _ h',mul_zero,smul_zero]
  · rw [hf _ h,zero_mul,smul_zero]

theorem formDegree_oneForm (c : ℤ → ℝ) : FormDegree (Gr.oneForm c) 1 := fun _ h => Gr.oneForm_of_card_ne c h

theorem formDegree_twoForm (M : ℤ → ℤ → ℝ) : FormDegree (Gr.twoForm M) 2 := fun _ h => Gr.twoForm_of_card_ne M h

theorem formDegree_one : FormDegree (1 : Gr ℝ) 0 := by
  intro I h
  rw [Gr.one_apply,ite_eq_right (fun he => h (by simp [he]))]

theorem formDegree_product (l : List (Gr ℝ)) (k : ℕ) (h : ∀ f∈l, FormDegree f k) :
    FormDegree l.prod (k*l.length) := by
  induction l with
  | nil => simpa using formDegree_one
  | cons f l ih =>
      simpa [List.prod_cons,List.length_cons,Nat.mul_succ,Nat.add_comm] using
        formDegree_mul (h f (by simp)) (ih fun g hg => h g (by simp [hg]))

theorem homogeneousMul_coeff_bound (f g : Gr ℝ) (a b : ℕ) (hf : FormDegree f a) (hg : FormDegree g b)
    (I : Finset ℤ) (ell : ℤ → ℝ) (hell : ∀ i∈I,0≤ell i) {A B : ℝ} (hA : 0≤A) (hB : 0≤B)
    (hfa : ∀ J⊆I, J.card=a → |f J| ≤ A*∏ i∈J,ell i)
    (hgb : ∀ J⊆I, J.card=b → |g J| ≤ B*∏ i∈J,ell i) :
    |(f*g) I| ≤ (2:ℝ)^I.card * A*B*∏ i∈I,ell i := by
  classical
  rw [Gr.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _∈I.powerset,A*B*∏ i∈I,ell i := Finset.sum_le_sum fun J hJ => by
        have hJI := Finset.mem_powerset.1 hJ
        have hK : I \ J⊆I := Finset.sdiff_subset
        have he : (∏ i∈J,ell i)*(∏ i∈I \ J,ell i)=∏ i∈I,ell i := by
          rw [mul_comm]
          exact Finset.prod_sdiff hJI
        have hp : 0 ≤ ∏ i∈I,ell i := Finset.prod_nonneg hell
        by_cases hj : J.card=a
        · by_cases hk : (I \ J).card=b
          · rw [zsmul_eq_mul,abs_mul]
            simp only [Int.cast_pow,Int.cast_neg,Int.cast_one,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_mul]
            refine (mul_le_mul (hfa J hJI hj) (hgb (I \ J) hK hk) (abs_nonneg _) (mul_nonneg hA (Finset.prod_nonneg fun i hi => hell i (hJI hi)))).trans_eq ?_
            calc _ = A*B*((∏ i∈J,ell i)*(∏ i∈I \ J,ell i)) := by ring
              _ = _ := by rw [he]
          · rw [hg _ hk,mul_zero,smul_zero,abs_zero]; positivity
        · rw [hf _ hj,zero_mul,smul_zero,abs_zero]; positivity
    _ = _ := by simp [Finset.card_powerset,Nat.cast_pow]; ring

def coefficientPower (ζ n : ℝ) (k : ℕ) : ℝ := (ζ*n)^k * (1+(k:ℝ)/n)^((k:ℝ)/4)

theorem coefficientPower_mul (ζ n : ℝ) (hζ : 0≤ζ) (hn : 0<n) (a b : ℕ) :
    coefficientPower ζ n a * coefficientPower ζ n b ≤ coefficientPower ζ n (a+b) := by
  have h0 (k : ℕ) : 1 ≤ 1+(k:ℝ)/n := by linarith [div_nonneg (Nat.cast_nonneg k) hn.le]
  have ha : (1+(a:ℝ)/n)^((a:ℝ)/4) ≤ (1+((a+b:ℕ):ℝ)/n)^((a:ℝ)/4) := by
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    have h : (a:ℝ) ≤ ((a+b:ℕ):ℝ) := by exact_mod_cast (show a≤a+b by omega)
    exact add_le_add_right (div_le_div_of_nonneg_right h hn.le) 1
  have hb : (1+(b:ℝ)/n)^((b:ℝ)/4) ≤ (1+((a+b:ℕ):ℝ)/n)^((b:ℝ)/4) := by
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    have h : (b:ℝ) ≤ ((a+b:ℕ):ℝ) := by exact_mod_cast (show b≤a+b by omega)
    exact add_le_add_right (div_le_div_of_nonneg_right h hn.le) 1
  unfold coefficientPower
  calc _ = (ζ*n)^(a+b)*((1+(a:ℝ)/n)^((a:ℝ)/4)*(1+(b:ℝ)/n)^((b:ℝ)/4)) := by rw [pow_add,mul_mul_mul_comm]
    _ ≤ (ζ*n)^(a+b)*((1+((a+b:ℕ):ℝ)/n)^((a:ℝ)/4)*(1+((a+b:ℕ):ℝ)/n)^((b:ℝ)/4)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul ha hb (by positivity) (by positivity)) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (by positivity : 0 < 1+((a+b:ℕ):ℝ)/n)]
      have he : (a:ℝ)/4+(b:ℝ)/4=((a+b:ℕ):ℝ)/4 := by push_cast; ring
      rw [he]

theorem threeForm_coefficient_bound (F T B : Gr ℝ) (k₁ k₂ k₃ : ℕ)
    (hF : FormDegree F k₁) (hT : FormDegree T k₂) (hB : FormDegree B k₃)
    (I : Finset ℤ) (hI : I.card=k₁+k₂+k₃) (ell : ℤ → ℝ) (hell : ∀ i∈I,0≤ell i)
    (ζ n A : ℝ) (hζ : 0≤ζ) (hn : 0<n) (hA : 0≤A)
    (hf : ∀ J⊆I, J.card=k₁ → |F J| ≤ coefficientPower ζ n k₁*∏ i∈J,ell i)
    (ht : ∀ J⊆I, J.card=k₂ → |T J| ≤ coefficientPower ζ n k₂*∏ i∈J,ell i)
    (hb : ∀ J⊆I, J.card=k₃ → |B J| ≤ A*coefficientPower ζ n k₃*∏ i∈J,ell i) :
    |(F*T*B) I| ≤ (4:ℝ)^I.card*A*coefficientPower ζ n I.card*∏ i∈I,ell i := by
  have hpow (j : ℕ) : 0≤coefficientPower ζ n j := by unfold coefficientPower; positivity
  have hFT (J : Finset ℤ) (hJ : J⊆I) (hc : J.card=k₁+k₂) :
      |(F*T) J| ≤ (2:ℝ)^I.card*coefficientPower ζ n (k₁+k₂)*∏ i∈J,ell i := by
    have h := homogeneousMul_coeff_bound F T k₁ k₂ hF hT J ell (fun i hi => hell i (hJ hi))
      (hpow _) (hpow _) (fun K hK hc => hf K (hK.trans hJ) hc) (fun K hK hc => ht K (hK.trans hJ) hc)
    refine h.trans ?_
    have hbase := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (Finset.card_le_card hJ)
    have hcoef := coefficientPower_mul ζ n hζ hn k₁ k₂
    calc _ = (2:ℝ)^J.card*(coefficientPower ζ n k₁*coefficientPower ζ n k₂)*(∏ i∈J,ell i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hbase hcoef (mul_nonneg (hpow _) (hpow _)) (by positivity)) (Finset.prod_nonneg fun i hi => hell i (hJ hi))
  have h := homogeneousMul_coeff_bound (F*T) B (k₁+k₂) k₃ (formDegree_mul hF hT) hB I ell hell
    (mul_nonneg (by positivity) (hpow (k₁+k₂)))
    (mul_nonneg hA (hpow _)) hFT hb
  refine h.trans ?_
  have hc := coefficientPower_mul ζ n hζ hn (k₁+k₂) k₃
  rw [← hI] at hc
  calc _ = (4:ℝ)^I.card*A*(coefficientPower ζ n (k₁+k₂)*coefficientPower ζ n k₃)*(∏ i∈I,ell i) := by rw [show (4:ℝ)=2*2 by norm_num,mul_pow];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity)) (Finset.prod_nonneg hell)

end
end Novikov
