module

public import Novikov.Curvature.ScorePolynomialRegularity
public import Novikov.PathTransportDerivatives
public import Novikov.PathPrefixDerivatives
public import Novikov.PathTraceFactorBounds

@[expose] public section

open MeasureTheory Set Filter Finset Novikov.PathCalculus
open scoped BigOperators ContDiff NNReal

namespace Novikov

noncomputable section

def UniformDyadicGrowth {X : Type*} (f : X→ℝ→ℕ→ℝ) : Prop :=
  ∃ k : ℕ, ∀ x : X, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℝ, 1 ≤ n → ∀ j : ℕ, (j:ℝ) ≤ n → |f x n j| ≤ C*n^k

namespace UniformDyadicGrowth

variable {X : Type*}

theorem const (a : X→ℝ) : UniformDyadicGrowth (fun x _ _=>a x) :=
  ⟨0,fun x=>⟨|a x|,abs_nonneg _,by intros; simp⟩⟩

theorem scale : UniformDyadicGrowth (fun (_ : X) n _=>n) :=
  ⟨1,fun _=>⟨1,zero_le_one,by intro n hn j hj; simp [abs_of_nonneg (zero_le_one.trans hn)]⟩⟩

theorem index : UniformDyadicGrowth (fun (_ : X) _ j=>(j:ℝ)) :=
  ⟨1,fun _=>⟨1,zero_le_one,by intro n hn j hj; simpa using hj⟩⟩

theorem add {f g : X→ℝ→ℕ→ℝ} (hf : UniformDyadicGrowth f) (hg : UniformDyadicGrowth g) :
    UniformDyadicGrowth (fun x n j=>f x n j+g x n j) := by
  obtain ⟨k,hf⟩ := hf
  obtain ⟨l,hg⟩ := hg
  refine ⟨k+l,fun x=>?_⟩
  obtain ⟨C,hC,hf⟩ := hf x
  obtain ⟨D,hD,hg⟩ := hg x
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  intro n hn j hj
  have hf' := (hf n hn j hj).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (Nat.le_add_right k l)) hC)
  have hg' := (hg n hn j hj).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (Nat.le_add_left l k)) hD)
  exact (abs_add_le _ _).trans ((add_le_add hf' hg').trans_eq (by ring))

theorem mul {f g : X→ℝ→ℕ→ℝ} (hf : UniformDyadicGrowth f) (hg : UniformDyadicGrowth g) :
    UniformDyadicGrowth (fun x n j=>f x n j*g x n j) := by
  obtain ⟨k,hf⟩ := hf
  obtain ⟨l,hg⟩ := hg
  refine ⟨k+l,fun x=>?_⟩
  obtain ⟨C,hC,hf⟩ := hf x
  obtain ⟨D,hD,hg⟩ := hg x
  refine ⟨C*D,mul_nonneg hC hD,?_⟩
  intro n hn j hj
  rw [abs_mul,pow_add]
  exact (mul_le_mul (hf n hn j hj) (hg n hn j hj) (abs_nonneg _) (mul_nonneg hC (pow_nonneg (zero_le_one.trans hn) _))).trans_eq (by ring)

theorem pow {f : X→ℝ→ℕ→ℝ} (hf : UniformDyadicGrowth f) (k : ℕ) :
    UniformDyadicGrowth (fun x n j=>f x n j^k) := by
  induction k with
  | zero => simpa using const (X:=X) (fun _=>1)
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem sum {ι : Type*} (s : Finset ι) (f : ι→X→ℝ→ℕ→ℝ) (hf : ∀ i∈s,UniformDyadicGrowth (f i)) :
    UniformDyadicGrowth (fun x n j=>∑ i∈s,f i x n j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (X:=X) (fun _=>0)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi=>hf i (Finset.mem_insert_of_mem hi))

theorem prod {ι : Type*} (s : Finset ι) (f : ι→X→ℝ→ℕ→ℝ) (hf : ∀ i∈s,UniformDyadicGrowth (f i)) :
    UniformDyadicGrowth (fun x n j=>∏ i∈s,f i x n j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (X:=X) (fun _=>1)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul (ih fun i hi=>hf i (Finset.mem_insert_of_mem hi))

theorem sum_range {f : X→ℝ→ℕ→ℝ} (hf : UniformDyadicGrowth f) :
    UniformDyadicGrowth (fun x n j=>∑ i∈Finset.range j,f x n i) := by
  obtain ⟨k,hf⟩ := hf
  refine ⟨k+1,fun x=>?_⟩
  obtain ⟨C,hC,hf⟩ := hf x
  refine ⟨C,hC,?_⟩
  intro n hn j hj
  calc _ ≤ ∑ i∈Finset.range j,|f x n i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _∈Finset.range j,C*n^k := Finset.sum_le_sum fun i hi=>hf n hn i ((by exact_mod_cast (Finset.mem_range.mp hi).le : (i:ℝ) ≤ j).trans hj)
    _ = (j:ℝ)*(C*n^k) := by simp [nsmul_eq_mul]
    _ ≤ n*(C*n^k) := mul_le_mul_of_nonneg_right hj (mul_nonneg hC (pow_nonneg (zero_le_one.trans hn) _))
    _ = _ := by rw [pow_succ]; ring

theorem polynomial_eval (p : Polynomial ℝ) {f : X→ℝ→ℕ→ℝ} (hf : UniformDyadicGrowth f) :
    UniformDyadicGrowth (fun x n j=>p.eval (f x n j)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial k a => simpa only [Polynomial.eval_monomial] using (const (X:=X) (fun _=>a)).mul (hf.pow k)

theorem mono {f g : X→ℝ→ℕ→ℝ} (hg : UniformDyadicGrowth g)
    (h : ∀ x n, 1 ≤ n → ∀ j : ℕ, (j:ℝ) ≤ n → |f x n j| ≤ |g x n j|) : UniformDyadicGrowth f := by
  obtain ⟨k,hg⟩ := hg
  refine ⟨k,fun x=>?_⟩
  obtain ⟨C,hC,hg⟩ := hg x
  exact ⟨C,hC,fun n hn j hj=>(h x n hn j hj).trans (hg n hn j hj)⟩

theorem radiusInverse (L : X→ℝ) (hL : ∀ x,0 < L x) :
    UniformDyadicGrowth (fun x n j=>(dyadicRadius (L x) n j)⁻¹) := by
  refine ⟨1,fun x=>⟨(L x)⁻¹,inv_nonneg.mpr (hL x).le,?_⟩⟩
  intro n hn j hj
  have hn' : 0 < n := zero_lt_one.trans_le hn
  have he : (dyadicRadius (L x) n j)⁻¹=n/(2^j*L x) := by unfold dyadicRadius; field_simp
  change |(dyadicRadius (L x) n j)⁻¹| ≤ (L x)⁻¹*n^1
  have hL' := hL x
  rw [he,abs_of_nonneg (by positivity),pow_one,←div_eq_inv_mul]
  exact div_le_div_of_nonneg_left hn'.le (hL x) (le_mul_of_one_le_left (hL x).le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))

theorem etaInverse (ηstar : X→ℝ) (_hη : ∀ x,0 < ηstar x) :
    UniformDyadicGrowth (fun x _ j=>(ηstar x/(2+(j:ℝ))^2)⁻¹) := by
  have h := (const (fun x=>(ηstar x)⁻¹)).mul (((const (X:=X) (fun _=>2)).add index).pow 2)
  refine h.mono fun x n hn j hj=>?_
  have he : (ηstar x/(2+(j:ℝ))^2)⁻¹ = (ηstar x)⁻¹*(2+(j:ℝ))^2 := by field_simp
  rw [he]

theorem lambda (c r ηstar : X→ℝ) (hr : ∀ x,1 ≤ r x) (hη : ∀ x,0 < ηstar x)
    (hη' : ∀ x,ηstar x ≤ 1/1000) :
    UniformDyadicGrowth (fun x _ j=>scoreLambda (scoreCG (c x)) (r x) (ηstar x/(2+(j:ℝ))^2)) := by
  let f (x : X) (_n : ℝ) (j : ℕ) := (ηstar x/(2+(j:ℝ))^2)⁻¹
  have hf : UniformDyadicGrowth f := etaInverse ηstar hη
  have hg := (const (fun x=>scoreCG (c x))).mul (((const r).add hf).mul hf)
  refine hg.mono fun x n hn j hj=>?_
  have hCG : 0 ≤ scoreCG (c x) := by linarith [scoreCG_ge_four (c x)]
  let η := ηstar x/(2+(j:ℝ))^2
  have hηx := hη x
  have hrx := hr x
  have he : 0 < η := by dsimp [η]; positivity
  have hη1 : η ≤ 1 := (div_le_self (hη x).le (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) j] : (1:ℝ) ≤ 2+(j:ℝ)))).trans (by linarith [hη' x])
  have hf1 : 1 ≤ 1/η := (le_div_iff₀ he).2 (by linarith)
  have hlog : 0 ≤ Real.log (1/η) := Real.log_nonneg hf1
  have hll : Real.log (1/η) ≤ η⁻¹ := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1/η by positivity)
    rw [one_div] at h ⊢
    linarith
  change |scoreLambda (scoreCG (c x)) (r x) η| ≤ |scoreCG (c x)*((r x+η⁻¹)*η⁻¹)|
  unfold scoreLambda
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  rw [div_eq_mul_inv,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (add_le_add_right hll _) (inv_nonneg.mpr he.le)) hCG

theorem fieldJet (c r L ηstar : X→ℝ) (hr : ∀ x,1 ≤ r x) (hL : ∀ x,0 < L x)
    (hη : ∀ x,0 < ηstar x) (hη' : ∀ x,ηstar x ≤ 1/1000) (N : X→ℕ) (k : ℕ) :
    UniformDyadicGrowth (fun x n J=>chartFieldJetBound (c x) (r x) (L x) n (ηstar x) J (N x) k) := by
  let H (x : X) := Real.exp (c x*r x)
  let Q (l : ℕ) (x : X) (n : ℝ) (j : ℕ) := 1+2*((dyadicRadius (L x) n j)⁻¹)^l*Cdf.Cmu l
  let P (l : ℕ) (x : X) (_n : ℝ) (j : ℕ) := scoreJetUpper (1+H x+scoreLambda (scoreCG (c x)) (r x) (ηstar x/(2+(j:ℝ))^2)+1/(ηstar x/(2+(j:ℝ))^2)) l
  have hQ (l : ℕ) : UniformDyadicGrowth (Q l) := (const (X:=X) (fun _=>1)).add (((const (X:=X) (fun _=>2)).mul ((radiusInverse L hL).pow l)).mul (const (X:=X) (fun _=>Cdf.Cmu l)))
  have hP (l : ℕ) : UniformDyadicGrowth (P l) := by
    have hX := ((const (fun x=>1+H x)).add (lambda c r ηstar hr hη hη')).add (etaInverse ηstar hη)
    simpa only [P,one_div,scoreJetUpperPolynomial_eval] using polynomial_eval (scoreJetUpperPolynomial l) hX
  let B (x : X) (n : ℝ) (j : ℕ) := ∑ p : OrderedFinpartition k,P p.length x n j * ∏ i,Q (p.partSize i) x n j
  have hB : UniformDyadicGrowth B := sum _ _ fun p _=>(hP p.length).mul (prod _ _ fun i _=>hQ (p.partSize i))
  let BT (x : X) (n : ℝ) (j : ℕ) := ∑ p : OrderedFinpartition k,terminalJetConstant (N x) p.length*(H x)^p.length * ∏ i,Q (p.partSize i) x n j
  have hBT : UniformDyadicGrowth BT := sum _ _ fun p _=>(const (fun x=>terminalJetConstant (N x) p.length*(H x)^p.length)).mul (prod _ _ fun i _=>hQ (p.partSize i))
  exact hBT.add hB.sum_range

theorem directionalFieldJet (c r L ηstar : X→ℝ) (hr : ∀ x,1 ≤ r x) (hL : ∀ x,0 < L x)
    (hη : ∀ x,0 < ηstar x) (hη' : ∀ x,ηstar x ≤ 1/1000) (N : X→ℕ) (k : ℕ) :
    UniformDyadicGrowth (fun x n J=>chartDirectionalFieldJetBound (c x) (r x) (L x) n (ηstar x) J (N x) k) :=
  sum _ _ fun q _=>fieldJet c r L ηstar hr hL hη hη' N q

theorem directionalPairJet (c r L ρ ηstar : X→ℝ) (hr : ∀ x,1 ≤ r x) (hL : ∀ x,0 < L x)
    (hρ : ∀ x,0 < ρ x) (hη : ∀ x,0 < ηstar x) (hη' : ∀ x,ηstar x ≤ 1/1000) (N : X→ℕ) (k : ℕ) :
    UniformDyadicGrowth (fun x n J=>chartDirectionalPairJetBound (c x) (r x) (L x) n (ρ x) (ηstar x) J (N x) k) := by
  let A (x : X) := (ρ x*Cdf.bumpSquareMass)⁻¹
  let D (x : X) (n : ℝ) (J : ℕ) := chartDirectionalFieldJetBound (c x) (r x) (L x) n (ηstar x) J (N x) (k+1)
  have hD : UniformDyadicGrowth D := directionalFieldJet c r L ηstar hr hL hη hη' N (k+1)
  have h := ((index (X:=X) |>.add (const (fun _=>1))).mul (const (fun _=>3))).mul
    (((scale (X:=X) |>.pow 2).mul (const A)).mul ((const (X:=X) (fun _=>(2:ℝ)^k)).mul (hD.pow 2)))
  refine h.mono fun x n hn J hJ=>?_
  have hn0 : 0 ≤ n := zero_le_one.trans hn
  have hA : 0 ≤ A x := inv_nonneg.mpr (mul_nonneg (hρ x).le Cdf.bumpSquareMass_pos.le)
  have hK (j : Fin (J+1)) : 0 ≤ chartKernelBound n (ρ x) J j ∧ chartKernelBound n (ρ x) J j ≤ n^2*A x := by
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
  calc _ ≤ ∑ _ : Fin (J+1),3*(n^2*A x)*(2^k*D x n J^2) := Finset.sum_le_sum fun j _=>
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK j).2 (by norm_num)) (by positivity)
    _ = _ := by
      change (∑ _ : Fin (J+1),3*(n^2*A x)*(2^k*D x n J^2)) = |((J:ℝ)+1)*3*(n^2*A x*(2^k*D x n J^2))|
      rw [abs_of_nonneg (by positivity)]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      ring

end UniformDyadicGrowth

variable {G A : Type*} [Group G] [Fintype A] [DecidableEq G] [MeasurableSpace G] [MeasurableSingletonClass G]

omit [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem scoreConnection_directionalPairJet_global (P : Group.Generators G A) (c : ℝ) (k : ℕ) :
    ∃ q : ℕ, ∀ η : ℝ, ∀ hη0 : 0 < η, ∀ hη1 : η ≤ 1/1000, ∀ L : ℝ, ∀ hL : 1 ≤ L,
    (letI := P.normedGroup; ∀ (S : Finset G) (j : S),∑ i : S,scoreKernel (L^2) i j ≤ Real.exp (c*(L^2))) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℝ, ∀ hn : 1 ≤ n, ∀ J : ℕ, ∀ hJ : dyadicRadius L n J ≤ 1/32,
    letI := P.normedGroup
    let p := CurvatureParameters.ofScore P c L n hL (zero_lt_one.trans_le hn) η hη0 hη1 J hJ
    ∀ {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ), Monotone v →
      ∀ τ : Set.Icc (0:ℝ) 1, ∀ l : List (Fin d→ℝ), l.length=k → (∀ x∈l,x∈Set.range (@chartMotionDirection d)) →
      ∀ a u : Option (Fin d→ℝ), (∀ x∈a,x∈Set.range (@chartMotionDirection d)) → (∀ x∈u,x∈Set.range (@chartMotionDirection d)) →
        |directionalJets l (fun v=>p.directionalPair b v τ a u) v| ≤ C*n^q := by
  let X := Set.Ici (1 : ℝ) × Set.Ioc (0 : ℝ) (1/1000)
  let N' (x : X) := (scoreWordBall P ⌈4*(x.1:ℝ)^2⌉₊).card
  have hg := UniformDyadicGrowth.directionalPairJet (X:=X) (fun _=>c) (fun x=>(x.1:ℝ)^2)
    (fun x=>(x.1:ℝ)) (fun _=>scorePositionRadius) (fun x=>(x.2:ℝ))
    (fun x=>one_le_pow₀ x.1.property) (fun x=>zero_lt_one.trans_le x.1.property)
    (fun _=>scorePositionRadius_pos) (fun x=>x.2.property.1) (fun x=>x.2.property.2) N' k
  obtain ⟨e,hpoly⟩ := hg
  refine ⟨e,fun η hη0 hη1 L hL hrow=>?_⟩
  let N := (scoreWordBall P ⌈4*L^2⌉₊).card
  have hr : 1 ≤ L^2 := one_le_pow₀ hL
  obtain ⟨D,hD,hpoly⟩ := hpoly (⟨L,hL⟩,⟨η,hη0,hη1⟩)
  refine ⟨D,hD,?_⟩
  intro n hn J hJ
  let := P.normedGroup
  let p := CurvatureParameters.ofScore P c L n hL (zero_lt_one.trans_le hn) η hη0 hη1 J hJ
  have hJ' : (J:ℝ) ≤ n := dyadicIndex_le_scale hL (zero_lt_one.trans_le hn) J hJ
  have hnum : chartDirectionalPairJetBound c (L^2) L n scorePositionRadius η J N k ≤ D*n^e :=
    (le_abs_self _).trans (hpoly n hn J hJ')
  have hB : ∀ {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ), Monotone v →
      ∀ τ : Set.Icc (0:ℝ) 1, ∀ l : List (Fin d→ℝ), l.length=k → (∀ x∈l,x∈Set.range (@chartMotionDirection d)) →
      ∀ a u : Option (Fin d→ℝ), (∀ x∈a,x∈Set.range (@chartMotionDirection d)) → (∀ x∈u,x∈Set.range (@chartMotionDirection d)) →
        |directionalJets l (fun v=>p.directionalPair b v τ a u) v| ≤ D*n^e := by
    intro d b v hv τ l hl hdir a u ha hu
    let S := p.siteSet b
    have hcol (j : S) : ∑ i : S,scoreMatrix (L^2) i j ≤ Real.exp (c*L^2) := hrow S j
    have hrow' (i : S) : ∑ j : S,scoreMatrix (L^2) i j ≤ Real.exp (c*L^2) := by
      calc _ = ∑ j : S,scoreMatrix (L^2) j i := Finset.sum_congr rfl fun j _=>(scoreMatrix_symm _).apply j i
        _ ≤ _ := hcol i
    have hball (g : S) : (Finset.univ.filter fun h : S=>dist g h<4*L^2).card ≤ N := scoreWordMetric_ballCard P _ S g
    have hτ : |(τ:ℝ)| ≤ 1 := by rw [abs_of_nonneg τ.property.1]; exact τ.property.2
    have hh := (chartDirectionalPairIntegral_jet_fixed c (L^2) L n scorePositionRadius η hr p.L_pos p.n_pos p.rho_pos p.rho_bound hη0 hη1 J hJ p.eta_pos p.lambda_pos N k).2
      S hrow' hball (p.siteLabels b) v hv τ hτ a u ha hu l hl.le hdir
    exact hh.trans hnum
  exact fun {d}=>@hB d

omit [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem scoreConnection_directionalPairJet_uniform (P : Group.Generators G A) (c η : ℝ)
    (hη0 : 0 < η) (hη1 : η ≤ 1/1000) (k : ℕ) :
    ∃ q : ℕ, ∀ L : ℝ, ∀ hL : 1 ≤ L,
    (letI := P.normedGroup; ∀ (S : Finset G) (j : S),∑ i : S,scoreKernel (L^2) i j ≤ Real.exp (c*(L^2))) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℝ, ∀ hn : 1 ≤ n, ∀ J : ℕ, ∀ hJ : dyadicRadius L n J ≤ 1/32,
    letI := P.normedGroup
    let p := CurvatureParameters.ofScore P c L n hL (zero_lt_one.trans_le hn) η hη0 hη1 J hJ
    ∀ {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ), Monotone v →
      ∀ τ : Set.Icc (0:ℝ) 1, ∀ l : List (Fin d→ℝ), l.length=k → (∀ x∈l,x∈Set.range (@chartMotionDirection d)) →
      ∀ a u : Option (Fin d→ℝ), (∀ x∈a,x∈Set.range (@chartMotionDirection d)) → (∀ x∈u,x∈Set.range (@chartMotionDirection d)) →
        |directionalJets l (fun v=>p.directionalPair b v τ a u) v| ≤ C*n^q := by
  obtain ⟨q,h⟩ := scoreConnection_directionalPairJet_global P c k
  exact ⟨q,h η hη0 hη1⟩


theorem scoreConnection_polynomialRegularity_uniform (P : Group.Generators G A) (c η : ℝ)
    (hη0 : 0 < η) (hη1 : η ≤ 1/1000) (k : ℕ) :
    ∃ q : ℕ, ∀ L : ℝ, ∀ hL : 1 ≤ L,
    (letI := P.normedGroup; ∀ (S : Finset G) (j : S),∑ i : S,scoreKernel (L^2) i j ≤ Real.exp (c*(L^2))) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℝ, ∀ hn : 1 ≤ n, ∀ J : ℕ, ∀ hJ : dyadicRadius L n J ≤ 1/32,
    letI := P.normedGroup
    let p := CurvatureParameters.ofScore P c L n hL (zero_lt_one.trans_le hn) η hη0 hη1 J hJ
    p.connectionDerivativeBound k (C*n^q) ∧ p.connectionMotionDerivativeBound k (C*n^q) := by
  obtain ⟨q,hq⟩ := scoreConnection_directionalPairJet_uniform P c η hη0 hη1 k
  refine ⟨q,fun L hL hrow=>?_⟩
  obtain ⟨D,hD,h⟩ := hq L hL hrow
  refine ⟨2*D,by positivity,?_⟩
  intro n hn J hJ
  let := P.normedGroup
  let p := CurvatureParameters.ofScore P c L n hL (zero_lt_one.trans_le hn) η hη0 hη1 J hJ
  have hC : 0 ≤ D*n^q := by positivity
  change p.connectionDerivativeBound k ((2*D)*n^q) ∧ p.connectionMotionDerivativeBound k ((2*D)*n^q)
  rw [mul_assoc]
  exact ⟨p.connectionDerivativeBound_ofPair k _ hC (h n hn J hJ),p.connectionMotionDerivativeBound_ofPair k _ hC (h n hn J hJ)⟩



namespace PathCalculus

theorem coordinateDerivatives_exp_normalized_bound (s : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (f : (ℤ→ℝ)→ℝ) (_hf : Gr.CD ∞ f) (v : ℤ→ℝ) (M : ℝ),
      1 ≤ M → (∀ l : List ℤ, 0 < l.length → l.length ≤ s → |formCoordinateDerivs l f v| ≤ M) →
      ∀ l : List ℤ, l.length ≤ s →
      |formCoordinateDerivs l (fun w=>Real.exp (f w)) v| ≤ Real.exp (f v)*K*M^s := by
  induction s with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro f hf v M hM h l hl
    have he : l=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst l
    simp [formCoordinateDerivs,abs_of_nonneg (Real.exp_nonneg _)]
  | succ s ih =>
    obtain ⟨K,hK,ih⟩ := ih
    let D := (2:ℝ)^s*K
    have hDK : K ≤ D := le_mul_of_one_le_left (zero_le_one.trans hK) (one_le_pow₀ (by norm_num))
    refine ⟨D,hK.trans hDK,?_⟩
    intro f hf v M hM h l hl
    let E := Real.exp (f v)*K*M^s
    have hE : 0 ≤ E := by unfold E; positivity
    have hsmall (r : List ℤ) (hr : r.length ≤ s) : |formCoordinateDerivs r (fun w=>Real.exp (f w)) v| ≤ E :=
      ih f hf v M hM (fun q hq hqs=>h q hq (by omega)) r hr
    by_cases hs : l.length ≤ s
    · exact (hsmall l hs).trans (by
        unfold E D
        have hpow : M^s ≤ M^(s+1) := pow_le_pow_right₀ hM (by omega)
        calc
          Real.exp (f v)*K*M^s ≤ Real.exp (f v)*K*M^(s+1) := mul_le_mul_of_nonneg_left hpow (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDK (Real.exp_nonneg _)) (by positivity))
    · induction l using List.reverseRecOn with
      | nil => simp at hs
      | append_singleton l i _ =>
        rw [coordinateDerivatives_append]
        have he : formCoordinateDerivs [i] (fun w=>Real.exp (f w)) =
            fun w=>Gr.pd i f w*Real.exp (f w) := by
          funext w
          simpa [formCoordinateDerivs,Gr.pd,mul_comm] using ((hf.hasDerivAt (by simp) i w).exp).deriv
        rw [he]
        have hl' : l.length=s := by simp at hl hs; omega
        have hb := coordinateDerivatives_product_bound l (Gr.pd i f) (fun w=>Real.exp (f w)) (hf.pd (by simp) i)
          (Gr.CD.comp Real.contDiff_exp hf) v M E (zero_le_one.trans hM) hE (by
            intro r hr
            refine ⟨?_,hsmall r (by omega)⟩
            have H := h (r++[i]) (by simp) (by simp; omega)
            simpa [coordinateDerivatives_append,formCoordinateDerivs] using H)
        rw [hl'] at hb
        exact hb.trans_eq (by unfold E D; rw [pow_succ]; ring)

end PathCalculus

theorem derivativeFactor_absorption (q : ℕ) (C D ε : ℝ) (hC : 0 ≤ C) (_hD : 0 ≤ D) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      C*(1+(n:ℝ)+(m:ℝ))^q*Real.exp (D*(n:ℝ)^(1/4:ℝ)) ≤
        Real.exp (ε*n)*((2:ℝ)^q)^m := by
  have ht : Tendsto (fun n : ℕ=>(n:ℝ)^(3/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/4)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 1,ht.eventually (eventually_ge_atTop (2*D/ε)),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (C*2^q*(q+1).factorial/(ε/2)^(q+1)))] with n hn hsub hpoly
  intro m
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 := (zero_lt_one.trans_le hn1)
  have hsub' : D*(n:ℝ)^(1/4:ℝ) ≤ ε/2*n := by
    have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hsub) (Real.rpow_nonneg hn0.le (1/4:ℝ))
    have he : (n:ℝ)^(3/4:ℝ)*ε*(n:ℝ)^(1/4:ℝ)=ε*n := by
      rw [mul_comm _ ε,mul_assoc,←Real.rpow_add hn0]
      norm_num
    rw [he] at hh
    linarith
  have hm : 1+(m:ℝ) ≤ (2:ℝ)^m := by
    have h : 1+m ≤ (2:ℕ)^m := by have := m.lt_two_pow_self; omega
    exact_mod_cast h
  have hnm : 1+(n:ℝ)+(m:ℝ) ≤ (2*(n:ℝ))*2^m := by
    calc _ ≤ (1+(n:ℝ))*(1+(m:ℝ)) := by nlinarith [mul_nonneg hn0.le (Nat.cast_nonneg (α:=ℝ) m)]
      _ ≤ _ := mul_le_mul (by linarith) hm (by positivity) (by positivity)
  have hbase : C*(2*(n:ℝ))^q ≤ Real.exp (ε/2*n) := by
    have hp : 0 < (ε/2)^(q+1) := by positivity
    have h := (div_le_iff₀ hp).mp hpoly
    have hfac : (0:ℝ)<(q+1).factorial := by positivity
    have H := Real.pow_div_factorial_le_exp (x:=ε/2*n) (by positivity) (q+1)
    apply le_trans _ H
    apply (le_div_iff₀ hfac).mpr
    rw [mul_pow,mul_pow,pow_succ ((n:ℝ))]
    nlinarith [mul_le_mul_of_nonneg_right h (pow_nonneg hn0.le q)]
  calc
    _ ≤ C*((2*(n:ℝ))*2^m)^q*Real.exp (D*(n:ℝ)^(1/4:ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnm _) hC) (Real.exp_nonneg _)
    _=C*(2*(n:ℝ))^q*Real.exp (D*(n:ℝ)^(1/4:ℝ))*((2:ℝ)^q)^m := by rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm m q]; ring
    _ ≤ Real.exp (ε/2*n)*Real.exp (ε/2*n)*((2:ℝ)^q)^m :=
      mul_le_mul_of_nonneg_right (mul_le_mul hbase (Real.exp_le_exp.mpr hsub') (Real.exp_nonneg _) (Real.exp_nonneg _)) (by positivity)
    _=_ := by rw [←Real.exp_add]; congr 2; ring

namespace CurvatureParameters

variable {H : Type*} [Group H] [PseudoMetricSpace H] [DecidableEq H] [MeasurableSpace H] [MeasurableSingletonClass H]

omit [MeasurableSpace H] [MeasurableSingletonClass H] in
theorem connectionDerivativeBound_mono (p : CurvatureParameters H) (k : ℕ) {B C : ℝ} (h : B ≤ C)
    (hb : p.connectionDerivativeBound k B) : p.connectionDerivativeBound k C := by
  intro τ d b v hv I l hl
  exact ⟨(hb τ d b v hv I l hl).1.trans h,(hb τ d b v hv I l hl).2.trans h⟩

omit [MeasurableSpace H] [MeasurableSingletonClass H] in
theorem connectionMotionDerivativeBound_mono (p : CurvatureParameters H) (k : ℕ) {B C : ℝ} (h : B ≤ C)
    (hb : p.connectionMotionDerivativeBound k B) : p.connectionMotionDerivativeBound k C := by
  intro τ d b v hv u hu I l hl
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hb τ d b v hv u hu I l hl
  exact ⟨h₁.trans h,h₂.trans h,h₃.trans h,h₄.trans h⟩

end CurvatureParameters

theorem scoreConnection_derivativesAtMost_uniform (P : Group.Generators G A) (c η : ℝ)
    (hη0 : 0 < η) (hη1 : η ≤ 1/1000) (s : ℕ) :
    ∃ q : ℕ, ∀ L : ℝ, ∀ hL : 1 ≤ L,
    (letI := P.normedGroup; ∀ (S : Finset G) (j : S),∑ i : S,scoreKernel (L^2) i j ≤ Real.exp (c*(L^2))) →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℝ, ∀ hn : 1 ≤ n, ∀ J : ℕ, ∀ hJ : dyadicRadius L n J ≤ 1/32,
    letI := P.normedGroup
    let p := CurvatureParameters.ofScore P c L n hL (zero_lt_one.trans_le hn) η hη0 hη1 J hJ
    ∀ k ≤ s, p.connectionDerivativeBound k (C*n^q) ∧ p.connectionMotionDerivativeBound k (C*n^q) := by
  induction s with
  | zero =>
    obtain ⟨q,hq⟩ := scoreConnection_polynomialRegularity_uniform P c η hη0 hη1 0
    refine ⟨q,fun L hL hrow=>?_⟩
    obtain ⟨C,hC,h⟩ := hq L hL hrow
    refine ⟨1+C,by linarith,?_⟩
    intro n hn J hJ
    let := P.normedGroup
    let p := CurvatureParameters.ofScore P c L n hL (zero_lt_one.trans_le hn) η hη0 hη1 J hJ
    change ∀ k ≤ 0,p.connectionDerivativeBound k ((1+C)*n^q) ∧ p.connectionMotionDerivativeBound k ((1+C)*n^q)
    intro k hk
    have he : k=0 := by omega
    subst k
    have hb := h n hn J hJ
    have hm : C*n^q ≤ (1+C)*n^q := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact ⟨p.connectionDerivativeBound_mono 0 hm hb.1,p.connectionMotionDerivativeBound_mono 0 hm hb.2⟩
  | succ s ih =>
    obtain ⟨q,hq⟩ := ih
    obtain ⟨r,hr⟩ := scoreConnection_polynomialRegularity_uniform P c η hη0 hη1 (s+1)
    refine ⟨q+r,fun L hL hrow=>?_⟩
    obtain ⟨C,hC,h⟩ := hq L hL hrow
    obtain ⟨D,hD,h'⟩ := hr L hL hrow
    refine ⟨C+D,by linarith,?_⟩
    intro n hn J hJ
    let := P.normedGroup
    let p := CurvatureParameters.ofScore P c L n hL (zero_lt_one.trans_le hn) η hη0 hη1 J hJ
    change ∀ k ≤ s+1,p.connectionDerivativeBound k ((C+D)*n^(q+r)) ∧ p.connectionMotionDerivativeBound k ((C+D)*n^(q+r))
    intro k hk
    by_cases hs : k ≤ s
    · have hb := h n hn J hJ k hs
      have hm : C*n^q ≤ (C+D)*n^(q+r) := mul_le_mul (by linarith) (pow_le_pow_right₀ hn (by omega)) (by positivity) (by positivity)
      exact ⟨p.connectionDerivativeBound_mono k hm hb.1,p.connectionMotionDerivativeBound_mono k hm hb.2⟩
    · have he : k=s+1 := by omega
      subst k
      have hb := h' n hn J hJ
      have hm : D*n^r ≤ (C+D)*n^(q+r) := mul_le_mul (by linarith) (pow_le_pow_right₀ hn (by omega)) (by positivity) (by positivity)
      exact ⟨p.connectionDerivativeBound_mono (s+1) hm hb.1,p.connectionMotionDerivativeBound_mono (s+1) hm hb.2⟩

namespace CurvatureParameters

variable {H : Type*} [Group H] [PseudoMetricSpace H] [DecidableEq H] [MeasurableSpace H] [MeasurableSingletonClass H]

omit [MeasurableSpace H] [MeasurableSingletonClass H] in
theorem derivativeFactors_interval_log (p : CurvatureParameters H) (T M : ℝ) (_hT : 0 ≤ T) (hM : 1 ≤ M) (s : ℕ)
    (h : ∀ k ≤ s,p.connectionMotionDerivativeBound k M) :
    ∀ τ d labels (v : Fin d→ℝ), validCutCoordinates v →
      ∀ u : ℝ≥0, (u:ℝ) ≤ T → ∀ I (l : List ℤ), l.length ≤ s →
      let c := pulledConnectionCoeff (chartAxes d) (d:ℤ) ((p.connection τ).coeff (d+1) (Fin.snoc labels 1))
      let w := Function.update (cutCoordinates v) (d:ℤ) (u:ℝ)
      |formCoordinateDerivs l (logarithmicTransport (d:ℤ) c) w| ≤ M*max 1 T ∧
      |formCoordinateDerivs l (fun z=>curvatureIntegral (d:ℤ) c z I) w| ≤ M*max 1 T := by
  intro τ d labels v hv u hu I l hl
  let j : ℤ := d
  let a := (p.connection τ).coeff (d+1) (Fin.snoc labels 1)
  let c := pulledConnectionCoeff (chartAxes d) j a
  let θ := (p.connection τ).form (d+1) (Fin.snoc labels 1)
  let w := Function.update (cutCoordinates v) j (u:ℝ)
  have hθ : Gr.GCD ∞ θ := Gr.GCD.oneForm ((p.connection τ).smooth _ _)
  have hΩ : Gr.GCD ∞ (Gr.d θ) := hθ.d (by simp)
  have hw : w j=(u:ℝ) := Function.update_self _ _ _
  constructor
  · unfold logarithmicTransport
    have he : (fun z=>c z j)=fun z=>motionVertical (chartAxes d) j θ z ∅ :=
      funext fun z=>pulledConnectionCoeff_vertical _ _ _ _
    rw [he]
    apply formCoordinateDerivs_timeIntegral_bound j l _ (motion_vertical_smooth _ _ hθ ∅) w (by rw [hw]; exact NNReal.coe_nonneg u) T M (by rw [hw]; exact hu) (by linarith)
    intro r hr t ht
    change |formCoordinateDerivs r (fun z=>motionVertical (chartAxes d) j θ z ∅) (Function.update w j t)| ≤ M
    rw [show Function.update w j t=Function.update (cutCoordinates v) j t by simp [w]]
    exact (h r.length (hr.trans hl) τ d labels v hv t ht.1 ∅ r rfl).2.1
  · have he : curvatureIntegral j c=integrateForm j (motionVertical (chartAxes d) j (Gr.d θ)) :=
      curvatureIntegral_motionVertical _ _ a ((p.connection τ).smooth _ _)
    change |formCoordinateDerivs l (fun z=>curvatureIntegral j c z I) w| ≤ _
    rw [he]
    change |formCoordinateDerivs l (timeIntegral j (fun z=>motionVertical (chartAxes d) j (Gr.d θ) z I)) w| ≤ _
    apply formCoordinateDerivs_timeIntegral_bound j l _ (motion_vertical_smooth _ _ hΩ I) w (by rw [hw]; exact NNReal.coe_nonneg u) T M (by rw [hw]; exact hu) (by linarith)
    intro r hr t ht
    rw [show Function.update w j t=Function.update (cutCoordinates v) j t by simp [w]]
    exact (h r.length (hr.trans hl) τ d labels v hv t ht.1 I r rfl).2.2.2

omit [MeasurableSpace H] [MeasurableSingletonClass H] in
theorem derivativeFactors_interval_normalized (p : CurvatureParameters H) (T M : ℝ) (hT : 0 ≤ T) (hM : 1 ≤ M) (s : ℕ)
    (h : ∀ k ≤ s,p.connectionMotionDerivativeBound k M) :
    ∃ K : ℝ,1 ≤ K ∧
    ∀ τ d labels (v : Fin d→ℝ), validCutCoordinates v →
      ∀ u : ℝ≥0, (u:ℝ) ≤ T → ∀ l : List ℤ, l.length ≤ s →
      let c := pulledConnectionCoeff (chartAxes d) (d:ℤ) ((p.connection τ).coeff (d+1) (Fin.snoc labels 1))
      let w := Function.update (cutCoordinates v) (d:ℤ) (u:ℝ)
      |formCoordinateDerivs l (transportWeight (d:ℤ) c) w| / transportWeight (d:ℤ) c w ≤ K*(M*max 1 T)^s := by
  obtain ⟨K,hK,hExp⟩ := coordinateDerivatives_exp_normalized_bound s
  refine ⟨K,hK,?_⟩
  intro τ d labels v hv u hu l hl
  let c := pulledConnectionCoeff (chartAxes d) (d:ℤ) ((p.connection τ).coeff (d+1) (Fin.snoc labels 1))
  let w := Function.update (cutCoordinates v) (d:ℤ) (u:ℝ)
  have hlog : Gr.CD ∞ (logarithmicTransport (d:ℤ) c) :=
    cd_timeIntegral _ (pulledConnectionCoeff_smooth _ _ _ ((p.connection τ).smooth _ _) _)
  have hA : 1 ≤ M*max 1 T := one_le_mul_of_one_le_of_one_le hM (le_max_left _ _)
  have hnorm := hExp _ hlog w (M*max 1 T) hA
    (fun r hr hrs=>(p.derivativeFactors_interval_log T M hT hM s h τ d labels v hv u hu ∅ r hrs).1) l hl
  change |formCoordinateDerivs l (fun z=>Real.exp (logarithmicTransport (d:ℤ) c z)) w| /
    Real.exp (logarithmicTransport (d:ℤ) c w) ≤ _
  exact (div_le_iff₀ (Real.exp_pos _)).mpr (hnorm.trans_eq (by ring))

end CurvatureParameters

theorem scoreConnection_derivativeFactors_polynomial (P : Group.Generators G A) (c η T : ℝ)
    (hη0 : 0 < η) (hη1 : η ≤ 1/1000) (hT : 0 ≤ T) (s : ℕ) :
    ∃ Q : ℕ, ∀ L : ℝ, ∀ hL : 1 ≤ L,
    (letI := P.normedGroup; ∀ (S : Finset G) (j : S),∑ i : S,scoreKernel (L^2) i j ≤ Real.exp (c*(L^2))) →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℝ, ∀ hn : 1 ≤ n, ∀ J : ℕ, ∀ hJ : dyadicRadius L n J ≤ 1/32,
    letI := P.normedGroup
    let p := CurvatureParameters.ofScore P c L n hL (zero_lt_one.trans_le hn) η hη0 hη1 J hJ
    (∀ k ≤ s,p.connectionDerivativeBound k (C*n^Q) ∧ p.connectionMotionDerivativeBound k (C*n^Q)) ∧
    ∀ τ d labels (v : Fin d→ℝ), validCutCoordinates v →
      ∀ u : ℝ≥0, (u:ℝ) ≤ T → ∀ I (l : List ℤ), l.length ≤ s →
      let a := pulledConnectionCoeff (chartAxes d) (d:ℤ) ((p.connection τ).coeff (d+1) (Fin.snoc labels 1))
      let w := Function.update (cutCoordinates v) (d:ℤ) (u:ℝ)
      |formCoordinateDerivs l (logarithmicTransport (d:ℤ) a) w| ≤ C*n^Q ∧
      |formCoordinateDerivs l (fun z=>curvatureIntegral (d:ℤ) a z I) w| ≤ C*n^Q ∧
      |formCoordinateDerivs l (transportWeight (d:ℤ) a) w|/transportWeight (d:ℤ) a w ≤ C*n^Q := by
  obtain ⟨q,hq⟩ := scoreConnection_derivativesAtMost_uniform P c η hη0 hη1 s
  obtain ⟨K,hK,hExp⟩ := coordinateDerivatives_exp_normalized_bound s
  refine ⟨q*(s+1),fun L hL hrow=>?_⟩
  obtain ⟨D,hD,hbound⟩ := hq L hL hrow
  let E := D*max 1 T
  let C := 1+D+E+K*E^s
  have hE : 1 ≤ E := one_le_mul_of_one_le_of_one_le hD (le_max_left _ _)
  have hC : 1 ≤ C := by unfold C; linarith [show 0 ≤ K*E^s by positivity]
  refine ⟨C,hC,?_⟩
  intro n hn J hJ
  let := P.normedGroup
  let p := CurvatureParameters.ofScore P c L n hL (zero_lt_one.trans_le hn) η hη0 hη1 J hJ
  let M := D*n^q
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hn)
  have hMbound : ∀ k ≤ s,p.connectionDerivativeBound k M ∧ p.connectionMotionDerivativeBound k M := hbound n hn J hJ
  have hp : q ≤ q*(s+1) := by rw [Nat.mul_succ]; omega
  have hm : M ≤ C*n^(q*(s+1)) := mul_le_mul (by unfold C; linarith [show 0 ≤ K*E^s by positivity]) (pow_le_pow_right₀ hn hp) (by positivity) (by positivity)
  have hlogB : M*max 1 T ≤ C*n^(q*(s+1)) := by
    rw [show M*max 1 T=E*n^q by unfold M E; ring]
    exact mul_le_mul (by unfold C; linarith [show 0 ≤ K*E^s by positivity]) (pow_le_pow_right₀ hn hp) (by positivity) (by positivity)
  have hnormB : K*(M*max 1 T)^s ≤ C*n^(q*(s+1)) := by
    rw [show M*max 1 T=E*n^q by unfold M E; ring,mul_pow,←pow_mul,←mul_assoc]
    apply mul_le_mul (by unfold C; linarith) (pow_le_pow_right₀ hn (by rw [Nat.mul_succ]; omega)) (by positivity) (by positivity)
  constructor
  · intro k hk
    exact ⟨p.connectionDerivativeBound_mono k hm (hMbound k hk).1,p.connectionMotionDerivativeBound_mono k hm (hMbound k hk).2⟩
  · intro τ d labels v hv u hu I l hl
    let a := pulledConnectionCoeff (chartAxes d) (d:ℤ) ((p.connection τ).coeff (d+1) (Fin.snoc labels 1))
    let w := Function.update (cutCoordinates v) (d:ℤ) (u:ℝ)
    have hlog := p.derivativeFactors_interval_log T M hT hM s (fun k hk=>(hMbound k hk).2) τ d labels v hv u hu I l hl
    have hcd : Gr.CD ∞ (logarithmicTransport (d:ℤ) a) :=
      cd_timeIntegral _ (pulledConnectionCoeff_smooth _ _ _ ((p.connection τ).smooth _ _) _)
    have hA : 1 ≤ M*max 1 T := one_le_mul_of_one_le_of_one_le hM (le_max_left _ _)
    have hnorm := hExp _ hcd w (M*max 1 T) hA
      (fun r hr hrs=>(p.derivativeFactors_interval_log T M hT hM s (fun k hk=>(hMbound k hk).2) τ d labels v hv u hu ∅ r hrs).1) l hl
    refine ⟨hlog.1.trans hlogB,hlog.2.trans hlogB,?_⟩
    change |formCoordinateDerivs l (fun z=>Real.exp (logarithmicTransport (d:ℤ) a z)) w| /
      Real.exp (logarithmicTransport (d:ℤ) a w) ≤ _
    exact ((div_le_iff₀ (Real.exp_pos _)).mpr (hnorm.trans_eq (by ring))).trans hnormB

namespace PathCalculus

open Function

theorem prefixTimeMatrix_initial_column (n r : ℕ) (i j : ℤ) (hi : i∈chartAxes n) :
    prefixTimeMatrix n r j i=prefixTimeDelta j i := by
  have hi' := Finset.mem_Ico.mp hi
  unfold prefixTimeMatrix
  by_cases hr : r=0
  · simp [hr]
  · rw [ite_eq_right hr]
    have h₁ : ((n+r:ℕ):ℤ) ≠ i := by omega
    have h₂ : (n:ℤ)+(r:ℤ)-1 ≠ i := by omega
    by_cases hj : j=((n+r:ℕ):ℤ)
    · subst j
      simp [prefixTimeDelta,h₂]
    · rw [ite_eq_right hj]
      by_cases hj' : j<(n:ℤ)
      · simp [hj',prefixTimeDelta,h₂]
      · rw [ite_eq_right hj']
        have hj₁ : j≠i := by omega
        by_cases hj'' : j=(n:ℤ)
        · simp [hj'',prefixTimeDelta,h₂,show (n:ℤ)≠i by omega]
        · have hj₂ : j-1≠i := by omega
          simp [hj'',prefixTimeDelta,h₂,hj₁,hj₂]

theorem pd_prefixTimeMatrix_initial (n r m N : ℕ) (hN : n ≤ N) (_hm : n ≤ n+m) (f : (ℤ→ℝ)→ℝ)
    (hf : Gr.CD 1 f) (hdep : DependsOnAxes (chartAxes N) f) (v : ℤ→ℝ)
    (i : ℤ) (hi : i∈chartAxes n) :
    Gr.pd i (f ∘ linearCoordinates (chartAxes (n+m)) (prefixTimeMatrix n r)) v =
      Gr.pd i f (linearCoordinates (chartAxes (n+m)) (prefixTimeMatrix n r) v) := by
  have hi' := Finset.mem_Ico.mp hi
  have hT : i∈chartAxes (n+m) := Finset.mem_Ico.mpr ⟨hi'.1,by omega⟩
  have hS : i∈chartAxes N := Finset.mem_Ico.mpr ⟨hi'.1,by omega⟩
  rw [pd_linearCoordinates _ _ _ _ hf hdep]
  simp only [ite_eq_left hT]
  simp_rw [prefixTimeMatrix_initial_column n r i _ hi,prefixTimeDelta,ite_mul,one_mul,zero_mul]
  simp [Finset.sum_ite_eq',hS]

theorem formCoordinateDerivs_prefixTimeMatrix_initial (n r m N : ℕ) (hN : n ≤ N)
    (f : (ℤ→ℝ)→ℝ) (hf : Gr.CD ∞ f) (hdep : DependsOnAxes (chartAxes N) f)
    (l : List ℤ) (hl : ∀ i∈l,i∈chartAxes n) (v : ℤ→ℝ) :
    formCoordinateDerivs l (f ∘ linearCoordinates (chartAxes (n+m)) (prefixTimeMatrix n r)) v =
      formCoordinateDerivs l f (linearCoordinates (chartAxes (n+m)) (prefixTimeMatrix n r) v) := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    rw [formCoordinateDerivs,show formCoordinateDerivs l (f ∘ linearCoordinates (chartAxes (n+m)) (prefixTimeMatrix n r)) =
      formCoordinateDerivs l f ∘ linearCoordinates (chartAxes (n+m)) (prefixTimeMatrix n r) from
        funext (ih (fun j hj=>hl j (by simp [hj])))]
    exact pd_prefixTimeMatrix_initial n r m N hN (by omega) _ ((form_coordinate_derivs_smooth l _ hf).of_le (by simp))
      (formCoordinateDerivs_dependsOn _ l _ hdep) v i (hl i (by simp))

theorem coordinateDerivatives_exp_sum_normalized_bound (s : ℕ) :
    ∃ K : ℝ,1 ≤ K ∧ ∀ (m : ℕ) (f : Fin m→(ℤ→ℝ)→ℝ) (_hf : ∀ a,Gr.CD ∞ (f a)) (v : ℤ→ℝ) (B : ℝ),
      1 ≤ B → (∀ a (r : List ℤ),0 < r.length → r.length ≤ s → |formCoordinateDerivs r (f a) v| ≤ B) →
      ∀ l : List ℤ,l.length ≤ s →
      |formCoordinateDerivs l (fun w=>∏ a,Real.exp (f a w)) v| /
        (∏ a,Real.exp (f a v)) ≤ K*((1+(m:ℝ))*B)^s := by
  obtain ⟨K,hK,h⟩ := coordinateDerivatives_exp_normalized_bound s
  refine ⟨K,hK,?_⟩
  intro m f hf v B hB hb l hl
  let F (w : ℤ→ℝ) := ∑ a,f a w
  have hF : Gr.CD ∞ F := Gr.CD.sum fun a _=>hf a
  have hM : 1 ≤ (1+(m:ℝ))*B := one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α:=ℝ) m]) hB
  have hbound (r : List ℤ) (hr : 0 < r.length) (hrs : r.length ≤ s) :
      |formCoordinateDerivs r F v| ≤ (1+(m:ℝ))*B := by
    unfold F
    rw [coordinateDerivatives_sum _ _ _ (fun a _=>hf a)]
    calc _ ≤ ∑ a : Fin m,|formCoordinateDerivs r (f a) v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin m,B := Finset.sum_le_sum fun a _=>hb a r hr hrs
      _=(m:ℝ)*B := by simp [nsmul_eq_mul]
      _ ≤ _ := by gcongr; linarith
  have hnorm := h F hF v _ hM hbound l hl
  have he : (fun w=>∏ a,Real.exp (f a w))=fun w=>Real.exp (F w) := by
    funext w
    exact (Real.exp_sum _ _).symm
  rw [he,show (∏ a,Real.exp (f a v))=Real.exp (F v) from congrFun he v]
  change |formCoordinateDerivs l (fun w=>Real.exp (F w)) v|/Real.exp (F v) ≤ _
  exact (div_le_iff₀ (Real.exp_pos _)).mpr (hnorm.trans_eq (by ring))

end PathCalculus

namespace CurvatureParameters

variable {H : Type*} [Group H] [PseudoMetricSpace H] [DecidableEq H] [MeasurableSpace H] [MeasurableSingletonClass H]

def absolutePrefixLog (p : CurvatureParameters H) (τ : Set.Icc (0:ℝ) 1) (n r m : ℕ)
    (labels : Fin (n+r+1)→H) (v : ℤ→ℝ) : ℝ :=
  logarithmicTransport ((n+r:ℕ):ℤ)
    (pulledConnectionCoeff (chartAxes (n+r)) ((n+r:ℕ):ℤ) ((p.connection τ).coeff (n+r+1) (Fin.snoc labels 1)))
    (linearCoordinates (chartAxes (n+m)) (prefixTimeMatrix n r) v)

omit [MeasurableSpace H] [MeasurableSingletonClass H] in
theorem prefixLog_finiteDependence (p : CurvatureParameters H) (τ : Set.Icc (0:ℝ) 1) (d : ℕ)
    (labels : Fin (d+1)→H) :
    DependsOnAxes (chartAxes (d+1))
      (logarithmicTransport (d:ℤ) (pulledConnectionCoeff (chartAxes d) (d:ℤ) ((p.connection τ).coeff (d+1) (Fin.snoc labels 1)))) := by
  let c := (p.connection τ).coeff (d+1) (Fin.snoc labels 1)
  have hc (i : ℤ) : DependsOnAxes (insert (d:ℤ) (chartAxes d)) (fun v=>c v i) := by
    rw [←chartAxes_succ]
    intro v w he
    simpa [c,ChartConnection.form] using congrArg (fun g : Gr ℝ=>g {i}) (p.connection_finiteDependence τ (d+1) (Fin.snoc labels 1) v w he)
  unfold logarithmicTransport
  rw [chartAxes_succ]
  exact (pulledConnectionCoeff_dependsOn c hc _).timeIntegral (Finset.mem_insert_self _ _)

omit [MeasurableSpace H] [MeasurableSingletonClass H] in
theorem absolutePrefixLog_smooth (p : CurvatureParameters H) (τ : Set.Icc (0:ℝ) 1) (n r m : ℕ)
    (labels : Fin (n+r+1)→H) : Gr.CD ∞ (p.absolutePrefixLog τ n r m labels) := by
  exact linearCoordinates_smooth _ _ _ _ (cd_timeIntegral _ (pulledConnectionCoeff_smooth _ _ _ ((p.connection τ).smooth _ _) _))
    (p.prefixLog_finiteDependence τ _ labels)

omit [MeasurableSpace H] [MeasurableSingletonClass H] in
theorem absolutePrefixLog_initial_derivs_bound (p : CurvatureParameters H) (T M : ℝ)
    (hT : 0 ≤ T) (hM : 1 ≤ M) (s : ℕ) (h : ∀ k ≤ s,p.connectionMotionDerivativeBound k M)
    (τ : Set.Icc (0:ℝ) 1) (n r m : ℕ) (hr : r < m) (labels : Fin (n+r+1)→H)
    (v : ℤ→ℝ) (hv : absoluteChronological n m v) (ht : AbsoluteTimeLimit n m v T)
    (l : List ℤ) (hl : l.length ≤ s) (haxes : ∀ i∈l,i∈chartAxes n) :
    |formCoordinateDerivs l (p.absolutePrefixLog τ n r m labels) v| ≤ M*max 1 T := by
  let w := concatMotionCuts n r (shearCoordinates (inverseShears (cumulativeShears n m)) v)
  let z : Fin (n+r)→ℝ := fun i=>w i.val
  have hz : validCutCoordinates z := prefixAbsoluteCuts_valid n r m hr.le v hv
  let c := pulledConnectionCoeff (chartAxes (n+r)) ((n+r:ℕ):ℤ) ((p.connection τ).coeff (n+r+1) (Fin.snoc labels 1))
  let f := logarithmicTransport ((n+r:ℕ):ℤ) c
  have hdep : DependsOnAxes (chartAxes (n+r+1)) f := p.prefixLog_finiteDependence τ _ labels
  have hf : Gr.CD ∞ f := cd_timeIntegral _ (pulledConnectionCoeff_smooth _ _ _ ((p.connection τ).smooth _ _) _)
  change |formCoordinateDerivs l (f ∘ linearCoordinates (chartAxes (n+m)) (prefixTimeMatrix n r)) v| ≤ _
  rw [formCoordinateDerivs_prefixTimeMatrix_initial n r m (n+r+1) (by omega) f hf hdep l haxes]
  have hu := prefixAbsoluteCuts_duration n r m hr v T hv ht
  let u : ℝ≥0 := ⟨w (n+r:ℕ),hu.1⟩
  let w' := Function.update (cutCoordinates z) ((n+r:ℕ):ℤ) (u:ℝ)
  have he (i : ℤ) (hi : i∈chartAxes (n+r)) : w i=cutCoordinates z i := by
    have hi' := Finset.mem_Ico.mp hi
    let j : Fin (n+r) := ⟨i.toNat,by omega⟩
    have hj : i=(j.val:ℤ) := by dsimp [j]; omega
    rw [hj,cutCoordinates_axis]
  rw [(formCoordinateDerivs_dependsOn _ l _ hdep) _ w' (by
    intro i hi
    rw [chartAxes_succ] at hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · rw [prefixTimeMatrix_next n r m hr]
      change w ((n+r:ℕ):ℤ)=Function.update (cutCoordinates z) ((n+r:ℕ):ℤ) (u:ℝ) ((n+r:ℕ):ℤ)
      rw [Function.update_self]; rfl
    · rw [prefixTimeMatrix_coordinates n r m hr.le _ _ hi]
      unfold w'
      rw [Function.update_of_ne (by have := Finset.mem_Ico.mp hi; omega)]
      exact he i hi)]
  exact (p.derivativeFactors_interval_log T M hT hM s h τ (n+r) labels z hz u hu.2 ∅ l hl).1

end CurvatureParameters

namespace PathCalculus

open Function

def freezeOutside (S : Finset ℤ) (v w : ℤ→ℝ) (i : ℤ) : ℝ := if i∈S then w i else v i

theorem freezeOutside_self (S : Finset ℤ) (v : ℤ→ℝ) : freezeOutside S v v=v := by
  funext i; simp [freezeOutside]

theorem freezeOutside_smooth (S : Finset ℤ) (v : ℤ→ℝ) (f : (ℤ→ℝ)→ℝ) (hf : Gr.CD ∞ f) :
    Gr.CD ∞ (f ∘ freezeOutside S v) := by
  intro T w
  apply hf.contDiff_comp (γ:=fun z : T→ℝ=>freezeOutside S v (updateFinset w T z)) T (freezeOutside S v w)
  · intro z i hi
    simp [freezeOutside,updateFinset,hi]
  · intro i hi
    unfold freezeOutside
    split_ifs
    · exact Gr.contDiff_updateFinset_apply _ _ _
    · exact contDiff_const

theorem freezeOutside_pd (S : Finset ℤ) (v : ℤ→ℝ) (i : ℤ) (hi : i∈S) (f : (ℤ→ℝ)→ℝ) :
    Gr.pd i (f ∘ freezeOutside S v) = Gr.pd i f ∘ freezeOutside S v := by
  funext w
  unfold Gr.pd
  simp only [Function.comp_apply,freezeOutside,hi,ite_true]
  congr 1
  funext t
  congr 1
  funext j
  by_cases hj : j=i
  · subst j; simp [freezeOutside,hi]
  · simp [freezeOutside,Function.update_of_ne hj]

theorem freezeOutside_derivs (S : Finset ℤ) (v : ℤ→ℝ) (f : (ℤ→ℝ)→ℝ) (l : List ℤ)
    (hl : ∀ i∈l,i∈S) :
    formCoordinateDerivs l (f ∘ freezeOutside S v) =
      formCoordinateDerivs l f ∘ freezeOutside S v := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [formCoordinateDerivs,ih (fun j hj=>hl j (by simp [hj])),freezeOutside_pd S v i (hl i (by simp))]
    rfl

theorem coordinateDerivatives_exp_sum_normalized_onAxes (s : ℕ) :
    ∃ K : ℝ,1 ≤ K ∧ ∀ (m : ℕ) (f : Fin m→(ℤ→ℝ)→ℝ) (_hf : ∀ a,Gr.CD ∞ (f a))
      (S : Finset ℤ) (v : ℤ→ℝ) (B : ℝ),
      1 ≤ B → (∀ a (r : List ℤ),0 < r.length → r.length ≤ s → (∀ i∈r,i∈S) → |formCoordinateDerivs r (f a) v| ≤ B) →
      ∀ l : List ℤ,l.length ≤ s → (∀ i∈l,i∈S) →
      |formCoordinateDerivs l (fun w=>∏ a,Real.exp (f a w)) v| /
        (∏ a,Real.exp (f a v)) ≤ K*((1+(m:ℝ))*B)^s := by
  obtain ⟨K,hK,h⟩ := coordinateDerivatives_exp_sum_normalized_bound s
  refine ⟨K,hK,?_⟩
  intro m f hf S v B hB hb l hl hlS
  let g (a : Fin m) := f a ∘ freezeOutside S v
  have hg (a : Fin m) : Gr.CD ∞ (g a) := freezeOutside_smooth S v _ (hf a)
  have hbound (a : Fin m) (r : List ℤ) (hr : 0 < r.length) (hrs : r.length ≤ s) :
      |formCoordinateDerivs r (g a) v| ≤ B := by
    by_cases hS : ∀ i∈r,i∈S
    · rw [show g a=f a ∘ freezeOutside S v from rfl,freezeOutside_derivs S v _ r hS]
      simpa only [Function.comp_apply,freezeOutside_self] using hb a r hr hrs hS
    · have hdep : DependsOnAxes S (g a) := by
        intro w w' hw
        change f a (freezeOutside S v w)=f a (freezeOutside S v w')
        congr 1
        funext i
        by_cases hi : i∈S
        · simp [freezeOutside,hi,hw i hi]
        · simp [freezeOutside,hi]
      have he : ∃ i∈r,i∉S := by push Not at hS; exact hS
      rw [formCoordinateDerivs_zero_outside _ _ _ hdep he,abs_zero]
      exact zero_le_one.trans hB
  have hn := h m g hg v B hB hbound l hl
  have he : (fun w=>∏ a,Real.exp (g a w))=(fun w=>∏ a,Real.exp (f a w)) ∘ freezeOutside S v := rfl
  rw [he,freezeOutside_derivs S v _ l hlS,Function.comp_apply,freezeOutside_self] at hn
  simpa only [g,Function.comp_apply,freezeOutside_self] using hn

end PathCalculus

namespace CurvatureParameters

variable {H : Type*} [Group H] [PseudoMetricSpace H] [DecidableEq H]

theorem absolutePrefixLog_eq_actual (p : CurvatureParameters H) (τ : Set.Icc (0:ℝ) 1) (n r m : ℕ)
    (hr : r < m) (labels : Fin (n+r+1)→H) (v : ℤ→ℝ) :
    p.absolutePrefixLog τ n r m labels v =
      logarithmicTransport ((n+r:ℕ):ℤ)
        (pulledConnectionCoeff (chartAxes (n+r)) ((n+r:ℕ):ℤ) ((p.connection τ).coeff (n+r+1) (Fin.snoc labels 1)))
        (concatMotionCuts n r (shearCoordinates (inverseShears (cumulativeShears n m)) v)) := by
  unfold absolutePrefixLog
  apply p.prefixLog_finiteDependence
  intro i hi
  rw [chartAxes_succ] at hi
  rcases Finset.mem_insert.mp hi with rfl|hi
  · exact prefixTimeMatrix_next n r m hr v
  · exact prefixTimeMatrix_coordinates n r m hr.le v i hi

theorem absolutePrefixTransport_normalized_derivs (s : ℕ) :
    ∃ K : ℝ,1 ≤ K ∧ ∀ (p : CurvatureParameters H) (T M : ℝ) (_hT : 0 ≤ T) (_hM : 1 ≤ M)
    (_h : ∀ k ≤ s,p.connectionMotionDerivativeBound k M)
    (τ : Set.Icc (0:ℝ) 1) (n m : ℕ) (labels : (a : Fin m)→Fin (n+a.val+1)→H)
    (v : ℤ→ℝ), absoluteChronological n m v → AbsoluteTimeLimit n m v T →
    ∀ (l : List ℤ), l.length ≤ s → (∀ i∈l,i∈chartAxes n) →
    |formCoordinateDerivs l (fun w=>∏ a,Real.exp (p.absolutePrefixLog τ n a.val m (labels a) w)) v| /
      (∏ a,Real.exp (p.absolutePrefixLog τ n a.val m (labels a) v)) ≤
      K*((1+(m:ℝ))*(M*max 1 T))^s := by
  obtain ⟨K,hK,hbound⟩ := coordinateDerivatives_exp_sum_normalized_onAxes s
  refine ⟨K,hK,?_⟩
  intro p T M hT hM h τ n m labels v hv ht l hl haxes
  let f (a : Fin m) := p.absolutePrefixLog τ n a.val m (labels a)
  have hA : 1 ≤ M*max 1 T := one_le_mul_of_one_le_of_one_le hM (le_max_left _ _)
  exact hbound m f (fun a=>p.absolutePrefixLog_smooth τ n a.val m (labels a)) (chartAxes n) v _ hA
    (fun a r hr hrs ha=>p.absolutePrefixLog_initial_derivs_bound T M hT hM s h τ n a.val m a.isLt (labels a) v hv ht r hrs ha) l hl haxes

end CurvatureParameters

theorem scoreConnection_absoluteJets_uniform (P : Group.Generators G A) (c η : ℝ)
    (hη0 : 0 < η) (hη1 : η ≤ 1/1000) (k : ℕ) :
    ∃ q : ℕ, ∀ L : ℝ, ∀ hL : 1 ≤ L,
    (letI := P.normedGroup; ∀ (S : Finset G) (j : S),∑ i : S,scoreKernel (L^2) i j ≤ Real.exp (c*(L^2))) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℝ, ∀ hn : 1 ≤ n, ∀ J : ℕ, ∀ hJ : dyadicRadius L n J ≤ 1/32,
    letI := P.normedGroup
    let p := CurvatureParameters.ofScore P c L n hL (zero_lt_one.trans_le hn) η hη0 hη1 J hJ
    ∀ {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ), Monotone v →
      ∀ τ : Set.Icc (0:ℝ) 1, ∀ l : List (Fin d→ℝ), l.length=k →
        (∀ x∈l,x∈Set.range (@chartMotionDirection d)) → ∀ I : Finset ℤ,
        |directionalJets l (fun v=>(p.connection τ).form d b (cutCoordinates v) I) v| ≤ C*n^q ∧
        |directionalJets l (fun v=>Gr.d ((p.connection τ).form d b) (cutCoordinates v) I) v| ≤ C*n^q ∧
        |directionalJets l (fun v=>-(Gr.interior (chartAxes d) ((p.connection τ).form d b (cutCoordinates v))) I) v| ≤ C*n^q ∧
        |directionalJets l (fun v=>-(Gr.interior (chartAxes d) (Gr.d ((p.connection τ).form d b) (cutCoordinates v))) I) v| ≤ C*n^q := by
  obtain ⟨q,h⟩ := scoreConnection_directionalPairJet_uniform P c η hη0 hη1 k
  refine ⟨q,fun L hL hrow=>?_⟩
  obtain ⟨D,hD,h⟩ := h L hL hrow
  refine ⟨2*D,by positivity,?_⟩
  intro n hn J hJ
  let := P.normedGroup
  let p := CurvatureParameters.ofScore P c L n hL (zero_lt_one.trans_le hn) η hη0 hη1 J hJ
  change ∀ {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ), Monotone v →
      ∀ τ : Set.Icc (0:ℝ) 1, ∀ l : List (Fin d→ℝ), l.length=k →
        (∀ x∈l,x∈Set.range (@chartMotionDirection d)) → ∀ I : Finset ℤ,
        |directionalJets l (fun v=>(p.connection τ).form d b (cutCoordinates v) I) v| ≤ (2*D)*n^q ∧
        |directionalJets l (fun v=>Gr.d ((p.connection τ).form d b) (cutCoordinates v) I) v| ≤ (2*D)*n^q ∧
        |directionalJets l (fun v=>-(Gr.interior (chartAxes d) ((p.connection τ).form d b (cutCoordinates v))) I) v| ≤ (2*D)*n^q ∧
        |directionalJets l (fun v=>-(Gr.interior (chartAxes d) (Gr.d ((p.connection τ).form d b) (cutCoordinates v))) I) v| ≤ (2*D)*n^q
  intro d b v hv τ l hl hdir I
  have hC : 0 ≤ D*n^q := by positivity
  have hh := h n hn J hJ b v hv τ l hl hdir
  rw [mul_assoc]
  exact ⟨p.directionalPair_formJet_bound _ hC b v τ l hh I,p.directionalPair_curvatureJet_bound _ hC b v τ l hh I,
    p.directionalPair_motionThetaJet_bound _ hC b v τ l hh I,p.directionalPair_motionCurvatureJet_bound _ hC b v τ l hh I⟩

namespace PathCalculus

open Function

theorem pd_affineCutMap {d : ℕ} (γ : (ℤ→ℝ)→(Fin d→ℝ)) (a : ℤ→Fin d→ℝ)
    (f : (Fin d→ℝ)→ℝ) (hf : Differentiable ℝ f) (i : ℤ)
    (hγ : ∀ w q,γ (Function.update w i q)=γ w+(q-w i)•a i) (w : ℤ→ℝ) :
    Gr.pd i (f ∘ γ) w=fderiv ℝ f (γ w) (a i) := by
  have hline : HasDerivAt (fun q=>γ (Function.update w i q)) (a i) (w i) := by
    have h := (hasDerivAt_const (w i) (γ w)).add (((hasDerivAt_id (w i)).sub_const (w i)).smul_const (a i))
    simp only [id_eq,one_smul,zero_add] at h
    have he : ((fun _ : ℝ=>γ w)+fun q=>(q-w i)•a i) = fun q=>γ (Function.update w i q) :=
      funext fun q=>(hγ w q).symm
    rwa [he] at h
  exact ((hf (γ w)).hasFDerivAt.comp_hasDerivAt_of_eq (w i) hline (by simp)).deriv

theorem formCoordinateDerivs_affineCutMap {d : ℕ} (γ : (ℤ→ℝ)→(Fin d→ℝ)) (a : ℤ→Fin d→ℝ)
    (S : Finset ℤ) (hγ : ∀ i∈S,∀ w q,γ (Function.update w i q)=γ w+(q-w i)•a i)
    (f : (Fin d→ℝ)→ℝ) (hf : ContDiff ℝ ∞ f) (l : List ℤ) (hl : ∀ i∈l,i∈S) (w : ℤ→ℝ) :
    formCoordinateDerivs l (f ∘ γ) w=directionalJets (l.reverse.map a) f (γ w) := by
  induction l generalizing w with
  | nil => rfl
  | cons i l ih =>
    let g := directionalJets (l.reverse.map a) f
    have hg : Differentiable ℝ g := (directionalJets_smooth _ _ hf).differentiable (by simp)
    rw [formCoordinateDerivs,show formCoordinateDerivs l (f ∘ γ)=g ∘ γ from
      funext (ih (fun j hj=>hl j (by simp [hj]))),pd_affineCutMap γ a g hg i (hγ i (hl i (by simp)))]
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,directionalJets_append]
    rfl

theorem formCoordinateDerivs_timeIntegral_other (j : ℤ) (l : List ℤ)
    (hl : ∀ i∈l,i≠j) (f : (ℤ→ℝ)→ℝ) (hf : Gr.CD ∞ f) :
    formCoordinateDerivs l (timeIntegral j f)=timeIntegral j (formCoordinateDerivs l f) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [formCoordinateDerivs,ih (fun k hk=>hl k (by simp [hk]))]
    exact funext (pd_timeIntegral_other j (hl i (by simp)) ((form_coordinate_derivs_smooth l f hf).of_le (by simp)))

end PathCalculus

namespace CurvatureParameters

variable {H : Type*} [Group H] [PseudoMetricSpace H] [DecidableEq H]

def directionalJetBound (p : CurvatureParameters H) (k : ℕ) (B : ℝ) : Prop :=
  ∀ {d : ℕ} (b : Fin (d+1)→H) (v : Fin d→ℝ), Monotone v →
    ∀ τ : Set.Icc (0:ℝ) 1, ∀ l : List (Fin d→ℝ), l.length=k → (∀ x∈l,x∈Set.range (@chartMotionDirection d)) →
      ∀ a u : Option (Fin d→ℝ), (∀ x∈a,x∈Set.range (@chartMotionDirection d)) →
        (∀ x∈u,x∈Set.range (@chartMotionDirection d)) →
        |directionalJets l (fun v=>p.directionalPair b v τ a u) v| ≤ B

omit [Group H] in
theorem directionalJetBound_mono (p : CurvatureParameters H) (k : ℕ) {B C : ℝ} (h : B ≤ C)
    (hb : p.directionalJetBound k B) : p.directionalJetBound k C := fun {_d} b v hv τ l hl hd a u ha hu=>
      (hb b v hv τ l hl hd a u ha hu).trans h

end CurvatureParameters

omit [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem scoreConnection_directionalPairJetAtMost_global (P : Group.Generators G A) (c : ℝ) (s : ℕ) :
    ∃ e : ℕ, ∀ η : ℝ, ∀ hη0 : 0 < η, ∀ hη1 : η ≤ 1/1000, ∀ L : ℝ, ∀ hL : 1 ≤ L,
    (letI := P.normedGroup; ∀ (S : Finset G) (j : S),∑ i : S,scoreKernel (L^2) i j ≤ Real.exp (c*(L^2))) →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℝ, ∀ hn : 1 ≤ n, ∀ J : ℕ, ∀ hJ : dyadicRadius L n J ≤ 1/32,
    letI := P.normedGroup
    let p := CurvatureParameters.ofScore P c L n hL (zero_lt_one.trans_le hn) η hη0 hη1 J hJ
    ∀ k ≤ s,p.directionalJetBound k (C*n^e) := by
  induction s with
  | zero =>
    obtain ⟨e,h⟩ := scoreConnection_directionalPairJet_global P c 0
    refine ⟨e,fun η hη0 hη1 L hL hrow=>?_⟩
    obtain ⟨D,hD,h⟩ := h η hη0 hη1 L hL hrow
    refine ⟨1+D,by linarith,?_⟩
    intro n hn J hJ
    let := P.normedGroup
    let p := CurvatureParameters.ofScore P c L n hL (zero_lt_one.trans_le hn) η hη0 hη1 J hJ
    change ∀ k ≤ 0,p.directionalJetBound k ((1+D)*n^e)
    intro k hk
    have he : k=0 := by omega
    subst k
    have hb : p.directionalJetBound 0 (D*n^e) := h n hn J hJ
    have hm : D*n^e ≤ (1+D)*n^e := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    apply p.directionalJetBound_mono 0 hm
    exact fun {d}=>@hb d
  | succ s ih =>
    obtain ⟨e,h⟩ := ih
    obtain ⟨f,h'⟩ := scoreConnection_directionalPairJet_global P c (s+1)
    refine ⟨e+f,fun η hη0 hη1 L hL hrow=>?_⟩
    obtain ⟨C,hC,h⟩ := h η hη0 hη1 L hL hrow
    obtain ⟨D,hD,h'⟩ := h' η hη0 hη1 L hL hrow
    refine ⟨C+D,by linarith,?_⟩
    intro n hn J hJ
    let := P.normedGroup
    let p := CurvatureParameters.ofScore P c L n hL (zero_lt_one.trans_le hn) η hη0 hη1 J hJ
    change ∀ k ≤ s+1,p.directionalJetBound k ((C+D)*n^(e+f))
    intro k hk
    by_cases hs : k ≤ s
    · apply p.directionalJetBound_mono k _ (h n hn J hJ k hs)
      exact mul_le_mul (by linarith) (pow_le_pow_right₀ hn (by omega)) (by positivity) (by positivity)
    · have he : k=s+1 := by omega
      subst k
      have hb : p.directionalJetBound (s+1) (D*n^f) := h' n hn J hJ
      apply p.directionalJetBound_mono (s+1) _ hb
      exact mul_le_mul (by linarith) (pow_le_pow_right₀ hn (by omega)) (by positivity) (by positivity)

theorem connectionJet_subexponential (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) (e s : ℕ) :
    ∀ᶠ n : ℕ in atTop,(1+2*C*(n:ℝ)^e)^s ≤ Real.exp (ε*n) := by
  filter_upwards [eventually_ge_atTop 1,derivativeFactor_absorption (e*s) ((1+2*C)^s) 0 ε
    (by positivity) (by norm_num) hε] with n hn hb
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have hpow : (n:ℝ)^e ≤ (1+(n:ℝ))^e := pow_le_pow_left₀ (by positivity) (by linarith) _
  have hbase : 1+2*C*(n:ℝ)^e ≤ (1+2*C)*(1+(n:ℝ))^e := by
    rw [add_mul,one_mul]
    apply add_le_add (one_le_pow₀ (by linarith))
      (mul_le_mul_of_nonneg_left hpow (by positivity))
  refine (pow_le_pow_left₀ (by positivity) hbase s).trans ?_
  rw [mul_pow,←pow_mul]
  simpa using hb 0

end
end Novikov
