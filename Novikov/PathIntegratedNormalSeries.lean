module

public import Novikov.PathIntegratedNormalForm

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open IntegratedWords Set MeasureTheory
open scoped NNReal ContDiff BigOperators

abbrev IntegratedExpansionFamily (s : RawSeries) :=
  ∀ m, {q : IntegratedWord m // q∈s m} → List SignedIntegratedWord

def expandedLayer (s : RawSeries) (E : IntegratedExpansionFamily s) (m : ℕ) :
    List SignedIntegratedWord := (s m).attach.flatMap (E m)

def signedIntegratedCast (m : ℕ) (q : SignedIntegratedWord) : Option (IntegratedWord m) :=
  if h : q.2.1=m then
    let W := q.2.2.cast h
    some {W with multiplier := fun u => q.1 * W.multiplier u}
  else none

def normalizedLayer (s : RawSeries) (E : IntegratedExpansionFamily s) (m k : ℕ) : List (IntegratedWord k) :=
  (expandedLayer s E m).filterMap (signedIntegratedCast k)

def normalizedRaw (s : RawSeries) (E : IntegratedExpansionFamily s) (c : ℕ) : RawSeries :=
  fun k => (Finset.range (c+1)).toList.flatMap fun d=>normalizedLayer s E (k+d) k

theorem normalizedRaw_mem {s : RawSeries} {E : IntegratedExpansionFamily s} {c k : ℕ}
    {z : IntegratedWord k} (hz : z∈normalizedRaw s E c k) :
    ∃ (d : ℕ) (_hd : d≤c) (q : {q : IntegratedWord (k+d) // q∈s (k+d)})
      (r : SignedIntegratedWord) (_hr : r∈E (k+d) q) (he : r.2.1=k),
        z={r.2.2.cast he with multiplier := fun u=>r.1*(r.2.2.cast he).multiplier u} := by
  obtain ⟨d,hd,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨r,hr,he⟩ := List.mem_filterMap.mp hz
  obtain ⟨q,_,hr⟩ := List.mem_flatMap.mp hr
  by_cases hek : r.2.1=k
  · refine ⟨d,by have := Finset.mem_range.mp (Finset.mem_toList.mp hd); omega,q,r,hr,hek,?_⟩
    have hh := Option.some.inj (by simpa [signedIntegratedCast,hek] using he :
      some {r.2.2.cast hek with multiplier := fun u=>r.1*(r.2.2.cast hek).multiplier u}=some z)
    exact hh.symm
  · simp [signedIntegratedCast,hek] at he

private theorem coordDerivs_normalMul {m : ℕ} (a : ℝ) (f : Times m→ℝ) (l : List (Fin m)) (u : Times m) :
    coordDerivs l (fun v=>a*f v) u=a*coordDerivs l f u := by
  induction l generalizing u with
  | nil => rfl
  | cons i l ih =>
    unfold coordDerivs coordDeriv
    simp_rw [ih,derivWithin_const_mul_field]

theorem integrated_expansion_length_bound {m c : ℕ} (q : IntegratedWord m) (hq : SyntaxBound c q.word) :
    (1+3*q.word.length^2)^(integratedDifferentials q.word+1) ≤ ((2^(2*c+4))^(c+1))^(m+1) := by
  have hlen := (syntaxBound_length hq).trans_eq (by rw [q.length_eq])
  have hd := (integratedDifferentials_le q.word).trans hq.1
  let x := q.word.length
  have hx : x≤2*m+c := hlen
  have hX : x+1≤2^(x+1) := Nat.lt_two_pow_self.le
  have h : 1+3*x^2≤2^(2*x+4) := by
    calc
      1+3*x^2≤4*(x+1)^2 := by nlinarith
      _ ≤ 4*(2^(x+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hX _)
      _ = 2^(2*x+4) := by
        rw [← pow_mul,show 4=2^2 by decide,← pow_add]
        congr 1
        omega
  calc
    _ ≤ (2^(2*x+4))^(integratedDifferentials q.word+1) := Nat.pow_le_pow_left h _
    _ ≤ (2^(2*x+4))^(c+1) := Nat.pow_le_pow_right (by positivity) (by omega)
    _ = 2^((2*x+4)*(c+1)) := (pow_mul _ _ _).symm
    _ ≤ 2^((2*c+4)*(c+1)*(m+1)) := by
      apply Nat.pow_le_pow_right (by decide)
      have he : 2*x+4≤(2*c+4)*(m+1) := by nlinarith [Nat.zero_le (c*m)]
      simpa only [mul_assoc,mul_comm (m+1) (c+1)] using Nat.mul_le_mul_right (c+1) he
    _ = _ := by simp only [pow_mul]

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open IntegratedWords Set MeasureTheory
open scoped NNReal ContDiff BigOperators

theorem normalizedRaw_admissible {s : RawSeries} (E : IntegratedExpansionFamily s)
    (T : ℝ) (c : ℕ) (C : ℕ→ℝ) (hT : 0≤T) (hC : ∀ j,0≤C j)
    (hcount : ∀ m j,((s m).length:ℝ)≤(C j)^(m+1))
    (hword : ∀ m q, q∈s m → SyntaxBound c q.word ∧ ContDiffOn ℝ ∞ q.multiplier (orthant m) ∧
      (∀ u ∈ orthant m, T < totalTime u → q.multiplier u=0) ∧
      ∀ l u,u∈orthant m→|coordDerivs l q.multiplier u|≤(C l.length)^(m+1))
    (hE : ∀ m q, IsIntegratedExpansion ⟨m,q.1⟩ (E m q) ∧
      (E m q).length≤(1+3*q.1.word.length^2)^(integratedDifferentials q.1.word+1)) :
    IsAdmissible (normalizedRaw s E c) := by
  let P : ℕ := (2^(2*c+4))^(c+1)
  let B := fun j : ℕ=>(1:ℝ)+∑ r∈Finset.range (j+c+1),C r
  let F := fun j=>(c+1:ℝ)*((P:ℝ)*B j)^(c+1)
  have hP : (1:ℝ)≤P := by exact_mod_cast (Nat.succ_le_of_lt (show 0 < P by unfold P; positivity))
  have hB (j : ℕ) : 1≤B j := by
    have he : 0≤∑ r∈Finset.range (j+c+1),C r := Finset.sum_nonneg (fun r _=>hC r)
    dsimp [B]
    linarith
  have hBC {r j : ℕ} (hr : r≤j+c) : C r≤B j := by
    have hr' : r∈Finset.range (j+c+1) := Finset.mem_range.mpr (by omega)
    have he := Finset.single_le_sum (f:=C) (fun i _=>hC i) hr'
    dsimp [B]
    linarith
  have hPB (j : ℕ) : 1≤(P:ℝ)*B j := one_le_mul_of_one_le_of_one_le hP (hB j)
  have hc₁ : (1:ℝ)≤c+1 := by linarith [Nat.cast_nonneg (α:=ℝ) c]
  have hF (j : ℕ) : 1≤F j := one_le_mul_of_one_le_of_one_le hc₁ (one_le_pow₀ (hPB j))
  have hbound (m : ℕ) : (expandedLayer s E m).length≤(s m).length*P^(m+1) := by
    unfold expandedLayer
    simpa using List_flatMap_bound ((s m).attach) (E m) (P^(m+1))
      (fun q _=>(hE m q).2.trans (integrated_expansion_length_bound q.1 (hword m q.1 q.2).1))
  refine ⟨T,c+c,F,hT,fun j=>zero_le_one.trans (hF j),?_,?_⟩
  · intro k j
    have HC (d : ℕ) (hd : d∈(Finset.range (c+1)).toList) :
        ((normalizedLayer s E (k+d) k).length:ℝ)≤(((P:ℝ)*B j)^(c+1))^(k+1) := by
      have hd' := Finset.mem_range.mp (Finset.mem_toList.mp hd)
      have hn : k+d+1≤(c+1)*(k+1) := by nlinarith [Nat.zero_le (c*k)]
      have he : (normalizedLayer s E (k+d) k).length≤(expandedLayer s E (k+d)).length :=
        List.length_filterMap_le _ _
      calc
        _ ≤ ((s (k+d)).length:ℝ)*(P:ℝ)^(k+d+1) := by exact_mod_cast (he.trans (hbound (k+d)))
        _ ≤ ((P:ℝ)*B j)^(k+d+1) := by
          rw [mul_pow,mul_comm ((P:ℝ)^_)]
          gcongr
          exact (hcount (k+d) j).trans (pow_le_pow_left₀ (hC j) (hBC (by omega : j≤j+c)) _)
        _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ (hPB j) hn
    have he := List_flatMap_bound_real (Finset.range (c+1)).toList (fun d=>normalizedLayer s E (k+d) k) _ HC
    simp only [normalizedRaw,Finset.length_toList,Finset.card_range] at he ⊢
    apply he.trans
    change _ ≤ (((c:ℝ)+1)*((P:ℝ)*B j)^(c+1))^(k+1)
    rw [Nat.cast_add,Nat.cast_one,mul_pow ((c:ℝ)+1) (((P:ℝ)*B j)^(c+1))]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hc₁ (Nat.succ_ne_zero k))
      (pow_nonneg (pow_nonneg (zero_le_one.trans (hPB j)) _) _)
  · intro k z hz
    obtain ⟨d,hd,q,r,hr,he,rfl⟩ := normalizedRaw_mem hz
    obtain ⟨hs,_,hchange⟩ := (hE (k+d) q).1 r hr
    obtain ⟨hsyntax,hsmooth,hsupp,hder⟩ := hword (k+d) q.1 q.2
    rcases r with ⟨a,⟨j,r⟩⟩
    dsimp only at he
    subst j
    simp only [IntegratedWord.cast]
    obtain ⟨hcE,hcW⟩ := hsyntax
    have hD := (integratedDifferentials_le q.1.word).trans hcE
    have hb : integratedDifferentials q.1.word-integratedDifferentials r.word≤c := by omega
    have hchange' : MultiplierChange ⟨k+d,q.1⟩ ⟨k,r⟩ c := hchange.multiplier.weaken hb
    refine ⟨⟨hchange.exceptions_le.trans (hcE.trans (by omega)),?_⟩,
      contDiffOn_const.mul (hchange'.smooth hsmooth),?_,?_⟩
    · have hw := hchange.weight_le
      have hm := q.1.length_eq
      have hr := r.length_eq
      dsimp only at hw
      omega
    · intro u hu ht
      rw [hchange'.totalSupport T hsupp u hu ht,mul_zero]
    · intro L u hu
      obtain ⟨K,v,hv,hK,_,he⟩ := hchange'.coordinates L u hu
      change coordDerivs L r.multiplier u=coordDerivs K q.1.multiplier v at he
      rw [coordDerivs_normalMul,he,abs_mul]
      have ha : |a|=1 := by rcases hs with hs|hs <;> change a=_ at hs <;> simp [hs]
      rw [ha,one_mul]
      have hm : k+d+1≤(c+1)*(k+1) := by nlinarith [Nat.zero_le (c*k)]
      have hBF : (B L.length)^(c+1)≤F L.length := by
        dsimp [F]
        have h0 : 0≤B L.length := zero_le_one.trans (hB _)
        exact (pow_le_pow_left₀ h0
          (le_mul_of_one_le_left h0 hP) _).trans
          (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans (hPB _)) _) hc₁)
      calc
        _ ≤ (C K.length)^(k+d+1) := hder K v hv
        _ ≤ (B L.length)^(k+d+1) := pow_le_pow_left₀ (hC _) (hBC hK) _
        _ ≤ ((B L.length)^(c+1))^(k+1) := by rw [← pow_mul]; exact pow_le_pow_right₀ (hB _) hm
        _ ≤ _ := pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans (hB _)) _) hBF _

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open IntegratedWords Set MeasureTheory
open scoped NNReal ContDiff BigOperators

variable {G A : Type*} [Group G] [Countable G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
local instance instRealIntegratedNormalSeries : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

omit [Countable G] [CompleteSpace A] in
private theorem evaluate_signedFilter {m : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (x y : ChartTestValue G) (h : G) (L : List SignedIntegratedWord) :
    ((L.filterMap (signedIntegratedCast m)).map fun q=>evaluateIntegratedWord C α p q x y h).sum =
      evalSignedWords (evalGradedWord C α p x y h) (L.filter (fun q=>q.2.1=m)) := by
  induction L with
  | nil => rfl
  | cons r L ih =>
    rcases r with ⟨a,⟨k,q⟩⟩
    by_cases he : k=m
    · subst k
      simp only [List.filterMap_cons,signedIntegratedCast,dite_eq_left,IntegratedWord.cast,eq_self,
        List.filter_cons,List.map_cons,List.sum_cons,evalSignedWords]
      have hv : evaluateIntegratedWord C α p {q with multiplier:=fun u=>a*q.multiplier u} x y h =
          a•evaluateIntegratedWord C α p q x y h := by
        simp only [evaluateIntegratedWord_eq,mul_smul,integral_smul]
      change evaluateIntegratedWord C α p {q with multiplier:=fun u=>a*q.multiplier u} x y h+_ =
        a•evaluateIntegratedWord C α p q x y h+_
      rw [hv,ih]
      rfl
    · simp [signedIntegratedCast,he,evalSignedWords] at * 
      exact ih

private theorem expandedLayer_eval (s : RawSeries) (E : IntegratedExpansionFamily s)
    (hE : ∀ m q, SameIntegratedEvaluation ⟨m,q.1⟩ (E m q) G A)
    (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (hp : p*p=p) (x y : ChartTestValue G) (h : G) (m : ℕ) :
    evalSignedWords (evalGradedWord (R.connection τ) α p x y h) (expandedLayer s E m) =
      ((s m).map fun q=>evaluateIntegratedWord (R.connection τ) α p q x y h).sum := by
  let F := evalGradedWord (R.connection τ) α p x y h
  have he (l : List {q : IntegratedWord m // q∈s m}) :
      evalSignedWords F (l.flatMap (E m))=(l.map fun q=>F ⟨m,q.1⟩).sum := by
    induction l with
    | nil => rfl
    | cons q l ih =>
      have hf : F ⟨m,q.1⟩=evalSignedWords F (E m q) := hE m q R τ α p hp x y h
      simp only [List.flatMap_cons,List.map_cons,List.sum_cons,evalSignedWords_append,ih,hf]
  rw [expandedLayer,he]
  rw [List.attach_map_val (f:=fun q=>F ⟨m,q⟩)]
  rfl

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open IntegratedWords Set MeasureTheory
open scoped NNReal ContDiff BigOperators

def evaluateLengthBlock {A : Type*} [AddMonoid A] [SMul ℝ A] (F : GradedWord→A)
    (L : List SignedIntegratedWord) (m d : ℕ) : A :=
  if d ≤ m then evalSignedWords F (L.filter (fun q=>q.2.1=m-d)) else 0

theorem evaluateLengthBlock_sum {A : Type*} [AddCommMonoid A] [SMul ℝ A] (F : GradedWord→A)
    (L : List SignedIntegratedWord) (m c : ℕ)
    (hL : ∀ q∈L, q.2.1 ≤ m ∧ m ≤ q.2.1+c) :
    ∑ d∈Finset.range (c+1),evaluateLengthBlock F L m d = evalSignedWords F L := by
  induction L with
  | nil => simp [evaluateLengthBlock,evalSignedWords]
  | cons q L ih =>
    have hq := hL q (List.mem_cons_self ..)
    have hsub := ih (fun r hr=>hL r (List.mem_cons_of_mem _ hr))
    let a := m-q.2.1
    have ha : a∈Finset.range (c+1) := Finset.mem_range.mpr (by dsimp [a]; omega)
    have he (d : ℕ) :
        evaluateLengthBlock F (q::L) m d = (if d=a then q.1•F q.2 else 0)+evaluateLengthBlock F L m d := by
      by_cases hd : d ≤ m
      · have hh : q.2.1=m-d ↔ d=a := by dsimp [a]; omega
        by_cases h : d=a
        · simp only [evaluateLengthBlock,ite_eq_left hd,ite_eq_left h,List.filter_cons,hh.mpr h,
            eq_self,decide_true,ite_true,evalSignedWords,List.map_cons,List.sum_cons]
        · simp [evaluateLengthBlock,hd,mt hh.mp h,h,evalSignedWords]
      · have hh : d≠a := by dsimp [a]; omega
        simp [evaluateLengthBlock,hd,hh]
    simp_rw [he]
    rw [Finset.sum_add_distrib,hsub,Finset.sum_ite_eq',ite_eq_left ha]
    rfl

variable {G A : Type*} [Group G] [Countable G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
local instance instRealIntegratedNormalBlock : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
private theorem normalizedLayer_normBound (s : RawSeries) (E : IntegratedExpansionFamily s) (c k d : ℕ)
    (hd : d∈Finset.range (c+1)) (F : IntegratedWord k→A) :
    ((normalizedLayer s E (k+d) k).map fun q=>‖F q‖).sum ≤
      ((normalizedRaw s E c k).map fun q=>‖F q‖).sum := by
  unfold normalizedRaw
  have hd' : d∈(Finset.range (c+1)).toList := Finset.mem_toList.mpr hd
  clear hd
  generalize (Finset.range (c+1)).toList = V at *
  induction V with
  | nil => simp at hd'
  | cons r l ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append]
    have hn (L : List (IntegratedWord k)) : 0≤(L.map fun q=>‖F q‖).sum := by
      exact List.sum_nonneg (fun x hx=>by obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx; positivity)
    rcases List.mem_cons.mp hd' with rfl|hd
    · exact le_add_of_nonneg_right (hn _)
    · exact (ih hd).trans (le_add_of_nonneg_left (hn _))

omit [Countable G] [CompleteSpace A] in
private theorem normalizedRaw_evalLayer (s : RawSeries) (E : IntegratedExpansionFamily s) (c k : ℕ)
    (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (x y : ChartTestValue G) (h : G) :
    ((normalizedRaw s E c k).map fun q=>evaluateIntegratedWord C α p q x y h).sum =
      ∑ d∈Finset.range (c+1),
        evaluateLengthBlock (evalGradedWord C α p x y h) (expandedLayer s E (k+d)) (k+d) d := by
  unfold normalizedRaw
  have h (l : List ℕ) : ((l.flatMap fun d=>normalizedLayer s E (k+d) k).map
      fun q=>evaluateIntegratedWord C α p q x y h).sum =
      (l.map fun d=>evaluateLengthBlock (evalGradedWord C α p x y h) (expandedLayer s E (k+d)) (k+d) d).sum := by
    induction l with
    | nil => rfl
    | cons d l ih =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]
      congr 1
      unfold evaluateLengthBlock normalizedLayer
      rw [ite_eq_left (show d ≤ k+d by omega),Nat.add_sub_cancel]
      exact evaluate_signedFilter C α p x y h _
  rw [h]
  exact Finset.sum_map_toList _ _

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open IntegratedWords Set MeasureTheory
open scoped NNReal ContDiff BigOperators

variable {G A : Type*} [Group G] [Countable G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
local instance instRealIntegratedNormalReindex : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

theorem normalizedRaw_equal (s : RawSeries) (E : IntegratedExpansionFamily s) (c : ℕ)
    (hE : ∀ m q, SameIntegratedEvaluation ⟨m,q.1⟩ (E m q) G A)
    (hB : ∀ m q, q∈expandedLayer s E m → q.2.1 ≤ m ∧ m ≤ q.2.1+c)
    (hadm : IsAdmissible (normalizedRaw s E c))
    (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (hp : p*p=p) (x y : ChartTestValue G) (h : G) :
    evaluateSeries (R.connection τ) α p s x y h =
      evaluateSeries (R.connection τ) α p (normalizedRaw s E c) x y h := by
  let C := R.connection τ
  let F := evalGradedWord C α p x y h
  let B := fun (m d : ℕ)=>evaluateLengthBlock F (expandedLayer s E m) m d
  have hs (d : ℕ) (hd : d∈Finset.range (c+1)) : Summable (fun k=>B (k+d) d) := by
    have he (k : ℕ) : B (k+d) d =
        ((normalizedLayer s E (k+d) k).map fun q=>evaluateIntegratedWord C α p q x y h).sum := by
      unfold B evaluateLengthBlock
      rw [ite_eq_left (show d ≤ k+d by omega),Nat.add_sub_cancel]
      exact (evaluate_signedFilter C α p x y h _).symm
    have hsum := regular_general_series_absoluteSummable R τ α p x y h ⟨normalizedRaw s E c,hadm⟩
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ hsum
    intro k
    rw [he]
    have hnorm (l : List (IntegratedWord k)) :
        ‖(l.map fun q=>evaluateIntegratedWord C α p q x y h).sum‖ ≤
          (l.map fun q=>‖evaluateIntegratedWord C α p q x y h‖).sum := by
      induction l with
      | nil => simp
      | cons q l ih =>
        simp only [List.map_cons,List.sum_cons]
        exact (norm_add_le _ _).trans (add_le_add_right ih _)
    exact (hnorm _).trans
      (by simpa only [List.map_map,Function.comp_def] using
        normalizedLayer_normBound s E c k d hd (fun q=>evaluateIntegratedWord C α p q x y h))
  have hs' (d : ℕ) (hd : d∈Finset.range (c+1)) : Summable (fun m=>B m d) :=
    (summable_nat_add_iff d).mp (hs d hd)
  have hshift (d : ℕ) (hd : d∈Finset.range (c+1)) : (∑' m,B m d)=∑' k,B (k+d) d := by
    have hz : ∑ m∈Finset.range d,B m d=0 := Finset.sum_eq_zero fun m hm=>by
      have hm' := Finset.mem_range.mp hm
      have hdm : ¬ d ≤ m := by omega
      simp [B,evaluateLengthBlock,hdm]
    have he := (hs' d hd).sum_add_tsum_nat_add d
    change (∑ m∈Finset.range d,B m d)+(∑' k,B (k+d) d)=∑' m,B m d at he
    rw [hz,zero_add] at he
    exact he.symm
  unfold evaluateSeries
  calc
    _ = ∑' m, evalSignedWords F (expandedLayer s E m) := by
      apply tsum_congr
      intro m
      exact (expandedLayer_eval s E hE R τ α p hp x y h m).symm
    _ = ∑' m,∑ d∈Finset.range (c+1),B m d := by
      apply tsum_congr
      intro m
      exact (evaluateLengthBlock_sum F _ m c (hB m)).symm
    _ = ∑ d∈Finset.range (c+1),∑' m,B m d := Summable.tsum_finsetSum hs'
    _ = ∑ d∈Finset.range (c+1),∑' k,B (k+d) d := Finset.sum_congr rfl hshift
    _ = ∑' k,∑ d∈Finset.range (c+1),B (k+d) d := (Summable.tsum_finsetSum hs).symm
    _ = _ := by
      apply tsum_congr
      intro k
      exact (normalizedRaw_evalLayer s E c k C α p x y h).symm

theorem admissible_normal_form (s : AdmissibleSeries) :
    ∃ z : AdmissibleSeries,
      (∀ m q, q∈z.1 m → IntegratedNormal q.word) ∧
      (∀ side T, HasSideSupport s.1 side T → HasSideSupport z.1 side T) ∧
      ∀ (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
        (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α), p*p=p →
        ∀ (x y : ChartTestValue G) (h : G),
          evaluateSeries (R.connection τ) α p s.1 x y h =
            evaluateSeries (R.connection τ) α p z.1 x y h := by
  classical
  obtain ⟨T,c,C,hT,hC,hcount,hword⟩ := s.2
  have he (m : ℕ) (q : {q : IntegratedWord m // q∈s.1 m}) :
      ∃ L : List SignedIntegratedWord, IsIntegratedExpansion ⟨m,q.1⟩ L ∧ SameIntegratedEvaluation ⟨m,q.1⟩ L G A ∧
        L.length≤(1+3*q.1.word.length^2)^(integratedDifferentials q.1.word+1) :=
    quantitative_integrated_normal_form ⟨m,q.1⟩ T hT (hword m q.1 q.2).2.1 (hword m q.1 q.2).2.2.1
  choose E hEN hEE hEC using he
  have ha := normalizedRaw_admissible E T c C hT hC hcount hword (fun m q=>⟨hEN m q,hEC m q⟩)
  refine ⟨⟨normalizedRaw s.1 E c,ha⟩,?_,?_,?_⟩
  · intro m q hq
    obtain ⟨d,_,z,r,hr,he,rfl⟩ := normalizedRaw_mem hq
    obtain ⟨_,hn,_⟩ := hEN (m+d) z r hr
    rcases r with ⟨a,⟨k,r⟩⟩
    dsimp only at he
    subst k
    exact hn
  · intro side T₀ hs m q hq
    obtain ⟨d,_,z,r,hr,he,rfl⟩ := normalizedRaw_mem hq
    obtain ⟨_,_,hb⟩ := hEN (m+d) z r hr
    rcases r with ⟨a,⟨k,r⟩⟩
    dsimp only at he
    subst k
    intro u hu ht
    change a*r.multiplier u=0
    rw [hb.multiplier.sideSupport side T₀ (hs _ z.1 z.2) u hu ht,mul_zero]
  · apply normalizedRaw_equal s.1 E c hEE _ ha
    intro m r hr
    obtain ⟨z,_,hz⟩ := List.mem_flatMap.mp hr
    obtain ⟨_,_,hb⟩ := hEN m z r hz
    refine ⟨hb.intervals_le,?_⟩
    have hd := (integratedDifferentials_le z.1.word).trans (hword m z.1 z.2).1.1
    have hf := hb.face_budget
    change m+integratedDifferentials r.2.2.word≤r.2.1+integratedDifferentials z.1.word at hf
    omega

end Novikov.PathCalculus
