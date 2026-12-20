module

public import Novikov.Curvature.DirectionalKernelJets

@[expose] public section

open Polynomial Finset
open scoped BigOperators

namespace Novikov

noncomputable section

def DyadicPolynomialGrowth (f : ℝ→ℕ→ℝ) : Prop :=
  ∃ C : ℝ, 0≤C ∧ ∃ k : ℕ, ∀ (n : ℝ), 1≤n → ∀ j : ℕ, (j:ℝ)≤n → |f n j|≤C*n^k

namespace DyadicPolynomialGrowth

theorem const (a : ℝ) : DyadicPolynomialGrowth (fun _ _=>a) := ⟨|a|,abs_nonneg _,0,by intros; simp⟩

theorem scale : DyadicPolynomialGrowth (fun n _=>n) := ⟨1,zero_le_one,1,by intro n hn j hj; simp [abs_of_nonneg (zero_le_one.trans hn)]⟩

theorem index : DyadicPolynomialGrowth (fun _ j=>(j:ℝ)) := ⟨1,zero_le_one,1,by intro n hn j hj; simpa using hj⟩

theorem add {f g : ℝ→ℕ→ℝ} (hf : DyadicPolynomialGrowth f) (hg : DyadicPolynomialGrowth g) : DyadicPolynomialGrowth (fun n j=>f n j+g n j) := by
  obtain ⟨C,hC,k,hf⟩ := hf
  obtain ⟨D,hD,l,hg⟩ := hg
  refine ⟨C+D,add_nonneg hC hD,k+l,?_⟩
  intro n hn j hj
  have hn0 : 0≤n := zero_le_one.trans hn
  have hf' := (hf n hn j hj).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (Nat.le_add_right k l)) hC)
  have hg' := (hg n hn j hj).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (Nat.le_add_left l k)) hD)
  exact (abs_add_le _ _).trans ((add_le_add hf' hg').trans_eq (by ring))

theorem mul {f g : ℝ→ℕ→ℝ} (hf : DyadicPolynomialGrowth f) (hg : DyadicPolynomialGrowth g) : DyadicPolynomialGrowth (fun n j=>f n j*g n j) := by
  obtain ⟨C,hC,k,hf⟩ := hf
  obtain ⟨D,hD,l,hg⟩ := hg
  refine ⟨C*D,mul_nonneg hC hD,k+l,?_⟩
  intro n hn j hj
  rw [abs_mul,pow_add]
  exact (mul_le_mul (hf n hn j hj) (hg n hn j hj) (abs_nonneg _) (mul_nonneg hC (pow_nonneg (zero_le_one.trans hn) _))).trans_eq (by ring)

theorem pow {f : ℝ→ℕ→ℝ} (hf : DyadicPolynomialGrowth f) (k : ℕ) : DyadicPolynomialGrowth (fun n j=>f n j^k) := by
  induction k with
  | zero => simpa using const 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem sum {ι : Type*} (s : Finset ι) (f : ι→ℝ→ℕ→ℝ) (hf : ∀ i∈s,DyadicPolynomialGrowth (f i)) : DyadicPolynomialGrowth (fun n j=>∑ i∈s,f i n j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi=>hf i (Finset.mem_insert_of_mem hi))

theorem prod {ι : Type*} (s : Finset ι) (f : ι→ℝ→ℕ→ℝ) (hf : ∀ i∈s,DyadicPolynomialGrowth (f i)) : DyadicPolynomialGrowth (fun n j=>∏ i∈s,f i n j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul (ih fun i hi=>hf i (Finset.mem_insert_of_mem hi))

theorem sum_range {f : ℝ→ℕ→ℝ} (hf : DyadicPolynomialGrowth f) : DyadicPolynomialGrowth (fun n j=>∑ i∈Finset.range j,f n i) := by
  obtain ⟨C,hC,k,hf⟩ := hf
  refine ⟨C,hC,k+1,?_⟩
  intro n hn j hj
  calc _ ≤ ∑ i∈Finset.range j,|f n i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _∈Finset.range j,C*n^k := Finset.sum_le_sum fun i hi=>hf n hn i ((by exact_mod_cast (Finset.mem_range.mp hi).le : (i:ℝ)≤j).trans hj)
    _ = (j:ℝ)*(C*n^k) := by simp [nsmul_eq_mul]
    _ ≤ n*(C*n^k) := mul_le_mul_of_nonneg_right hj (mul_nonneg hC (pow_nonneg (zero_le_one.trans hn) _))
    _ = _ := by rw [pow_succ]; ring

theorem polynomial_eval (p : Polynomial ℝ) {f : ℝ→ℕ→ℝ} (hf : DyadicPolynomialGrowth f) : DyadicPolynomialGrowth (fun n j=>p.eval (f n j)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial k a => simpa only [Polynomial.eval_monomial] using (const a).mul (hf.pow k)

end DyadicPolynomialGrowth

open DyadicPolynomialGrowth

theorem DyadicPolynomialGrowth.mono {f g : ℝ→ℕ→ℝ} (hg : DyadicPolynomialGrowth g)
    (h : ∀ n : ℝ, 1≤n → ∀ j : ℕ, (j:ℝ)≤n → |f n j|≤|g n j|) : DyadicPolynomialGrowth f := by
  obtain ⟨C,hC,k,hg⟩ := hg
  exact ⟨C,hC,k,fun n hn j hj=>(h n hn j hj).trans (hg n hn j hj)⟩

theorem dyadicRadius_inverse_growth {L : ℝ} (hL : 0<L) : DyadicPolynomialGrowth (fun n j=>(dyadicRadius L n j)⁻¹) := by
  refine ⟨L⁻¹,inv_nonneg.mpr hL.le,1,?_⟩
  intro n hn j hj
  have hn' : 0<n := zero_lt_one.trans_le hn
  have he : (dyadicRadius L n j)⁻¹=n/(2^j*L) := by unfold dyadicRadius; field_simp
  change |(dyadicRadius L n j)⁻¹|≤L⁻¹*n^1
  rw [he,abs_of_nonneg (by positivity),pow_one,←div_eq_inv_mul]
  exact div_le_div_of_nonneg_left hn'.le hL (le_mul_of_one_le_left hL.le (one_le_pow₀ (by norm_num : (1:ℝ)≤2)))

theorem scoreEta_inverse_growth {ηstar : ℝ} (hη : 0<ηstar) : DyadicPolynomialGrowth (fun _ j => (ηstar/(2+(j:ℝ))^2)⁻¹) := by
  have h := (DyadicPolynomialGrowth.const ηstar⁻¹).mul (((DyadicPolynomialGrowth.const 2).add DyadicPolynomialGrowth.index).pow 2)
  refine h.mono fun n hn j hj=>?_ 
  have he : (ηstar/(2+(j:ℝ))^2)⁻¹ = ηstar⁻¹*(2+(j:ℝ))^2 := by field_simp
  rw [he]

theorem scoreLambda_growth (c r ηstar : ℝ) (hr : 1≤r) (hη : 0<ηstar) (hη' : ηstar≤1/1000) :
    DyadicPolynomialGrowth (fun _ j=>scoreLambda (scoreCG c) r (ηstar/(2+(j:ℝ))^2)) := by
  let f (n : ℝ) (j : ℕ) := (ηstar/(2+(j:ℝ))^2)⁻¹
  have hf : DyadicPolynomialGrowth f := scoreEta_inverse_growth hη
  have hg := (DyadicPolynomialGrowth.const (scoreCG c)).mul (((DyadicPolynomialGrowth.const r).add hf).mul hf)
  refine hg.mono fun n hn j hj=>?_ 
  have hCG : 0 ≤ scoreCG c := by linarith [scoreCG_ge_four c]
  let η := ηstar/(2+(j:ℝ))^2
  have he : 0<η := by dsimp [η]; positivity
  have hη1 : η≤1 := (div_le_self hη.le (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) j] : (1:ℝ)≤2+(j:ℝ)))).trans (by linarith)
  have hf1 : 1≤1/η := (le_div_iff₀ he).2 (by linarith)
  have hlog : 0≤Real.log (1/η) := Real.log_nonneg hf1
  have hll : Real.log (1/η)≤η⁻¹ := by
    have h := Real.log_le_sub_one_of_pos (show 0<1/η by positivity)
    rw [one_div] at h ⊢
    linarith
  change |scoreLambda (scoreCG c) r η| ≤ |scoreCG c*((r+η⁻¹)*η⁻¹)|
  unfold scoreLambda
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  rw [div_eq_mul_inv,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (add_le_add_right hll _) (inv_nonneg.mpr he.le)) hCG

theorem chartFieldJetBound_growth (c r L ηstar : ℝ) (hr : 1≤r) (hL : 0<L) (hη : 0<ηstar) (hη' : ηstar≤1/1000) (N k : ℕ) :
    DyadicPolynomialGrowth (fun n J=>chartFieldJetBound c r L n ηstar J N k) := by
  let H := Real.exp (c*r)
  let Q (l : ℕ) (n : ℝ) (j : ℕ) := 1+2*((dyadicRadius L n j)⁻¹)^l*Cdf.Cmu l
  let P (l : ℕ) (n : ℝ) (j : ℕ) := scoreJetUpper (1+H+scoreLambda (scoreCG c) r (ηstar/(2+(j:ℝ))^2)+1/(ηstar/(2+(j:ℝ))^2)) l
  have hQ (l : ℕ) : DyadicPolynomialGrowth (Q l) := (DyadicPolynomialGrowth.const 1).add (((DyadicPolynomialGrowth.const 2).mul ((dyadicRadius_inverse_growth hL).pow l)).mul (DyadicPolynomialGrowth.const (Cdf.Cmu l)))
  have hP (l : ℕ) : DyadicPolynomialGrowth (P l) := by
    have hX := ((DyadicPolynomialGrowth.const (1+H)).add (scoreLambda_growth c r ηstar hr hη hη')).add (scoreEta_inverse_growth hη)
    simpa only [P,one_div,scoreJetUpperPolynomial_eval] using polynomial_eval (scoreJetUpperPolynomial l) hX
  let B (n : ℝ) (j : ℕ) := ∑ p : OrderedFinpartition k,P p.length n j * ∏ i,Q (p.partSize i) n j
  have hB : DyadicPolynomialGrowth B := DyadicPolynomialGrowth.sum _ _ fun p _ => (hP p.length).mul (DyadicPolynomialGrowth.prod _ _ fun i _=>hQ (p.partSize i))
  let BT (n : ℝ) (j : ℕ) := ∑ p : OrderedFinpartition k,terminalJetConstant N p.length*H^p.length * ∏ i,Q (p.partSize i) n j
  have hBT : DyadicPolynomialGrowth BT := DyadicPolynomialGrowth.sum _ _ fun p _=>(DyadicPolynomialGrowth.const (terminalJetConstant N p.length*H^p.length)).mul (DyadicPolynomialGrowth.prod _ _ fun i _=>hQ (p.partSize i))
  exact hBT.add hB.sum_range

theorem chartDirectionalFieldJetBound_growth (c r L ηstar : ℝ) (hr : 1≤r) (hL : 0<L) (hη : 0<ηstar) (hη' : ηstar≤1/1000) (N k : ℕ) :
    DyadicPolynomialGrowth (fun n J=>chartDirectionalFieldJetBound c r L n ηstar J N k) :=
  DyadicPolynomialGrowth.sum _ _ fun q _=>chartFieldJetBound_growth c r L ηstar hr hL hη hη' N q


theorem chartDirectionalPairJetBound_growth (c r L ρ ηstar : ℝ) (hr : 1≤r) (hL : 0<L) (hρ : 0<ρ) (hη : 0<ηstar) (hη' : ηstar≤1/1000) (N k : ℕ) :
    DyadicPolynomialGrowth (fun n J=>chartDirectionalPairJetBound c r L n ρ ηstar J N k) := by
  let A := (ρ*Cdf.bumpSquareMass)⁻¹
  let D (n : ℝ) (J : ℕ) := chartDirectionalFieldJetBound c r L n ηstar J N (k+1)
  have hA : 0≤A := inv_nonneg.mpr (mul_nonneg hρ.le Cdf.bumpSquareMass_pos.le)
  have hD : DyadicPolynomialGrowth D := chartDirectionalFieldJetBound_growth c r L ηstar hr hL hη hη' N (k+1)
  have h := ((DyadicPolynomialGrowth.index.add (DyadicPolynomialGrowth.const 1)).mul (DyadicPolynomialGrowth.const 3)).mul
    (((DyadicPolynomialGrowth.scale.pow 2).mul (DyadicPolynomialGrowth.const A)).mul ((DyadicPolynomialGrowth.const ((2:ℝ)^k)).mul (hD.pow 2)))
  refine h.mono fun n hn J hJ=>?_
  have hn0 : 0≤n := zero_le_one.trans hn
  have hK (j : Fin (J+1)) : 0≤chartKernelBound n ρ J j ∧ chartKernelBound n ρ J j≤n^2*A := by
    unfold chartKernelBound
    refine Fin.lastCases ?_ (fun i=>?_) j
    · simp only [Fin.lastCases_last]
      refine ⟨mul_nonneg (Real.rpow_nonneg hn0 _) hA,mul_le_mul_of_nonneg_right ?_ hA⟩
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
    · simp only [Fin.lastCases_castSucc]
      refine ⟨mul_nonneg hn0 hA,mul_le_mul_of_nonneg_right ?_ hA⟩
      nlinarith [mul_nonneg hn0 (sub_nonneg.mpr hn)]
  unfold chartDirectionalPairJetBound
  rw [abs_of_nonneg (Finset.sum_nonneg fun j _=>mul_nonneg (mul_nonneg (by norm_num) (hK j).1) (by positivity))]
  calc _ ≤ ∑ _ : Fin (J+1),3*(n^2*A)*(2^k*D n J^2) := Finset.sum_le_sum fun j _=>
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK j).2 (by norm_num)) (by positivity)
    _ = _ := by
      change (∑ _ : Fin (J+1),3*(n^2*A)*(2^k*D n J^2)) = |((J:ℝ)+1)*3*(n^2*A*(2^k*D n J^2))|
      rw [abs_of_nonneg (by positivity)]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      ring

theorem dyadicIndex_le_scale {L n : ℝ} (hL : 1≤L) (hn : 0<n) (J : ℕ) (hJ : dyadicRadius L n J≤1/32) : (J:ℝ)≤n := by
  have hpow : (J:ℝ)≤(2:ℝ)^J := by exact_mod_cast J.lt_two_pow_self.le
  have h' : (2:ℝ)^J*L≤(1/32:ℝ)*n := (div_le_iff₀ hn).mp hJ
  have h'' : (2:ℝ)^J≤(2:ℝ)^J*L := le_mul_of_one_le_right (by positivity) hL
  exact hpow.trans (h''.trans (h'.trans (by linarith)))


end
end Novikov
