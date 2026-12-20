module

public import Novikov.Substitution

@[expose] public section

noncomputable section

namespace Novikov.IntegratedWords

open Novikov.Formal Novikov.Formal.Ser Novikov.PathCalculus OperatorDerivation
open scoped BigOperators

def d0Replacement (a : OperatorLetter) : List (ℝ × OperatorWord) :=
  match a.kind with
  | .H => [(1,[⟨.Y,a.side⟩])]
  | .Y => [(1,[⟨.O,.x⟩,⟨.H,a.side⟩]),(-1,[⟨.H,a.side⟩,⟨.O,.x⟩]),
      (1,[⟨.O,.y⟩,⟨.H,a.side⟩]),(-1,[⟨.H,a.side⟩,⟨.O,.y⟩])]
  | _ => []

def d1Replacement (a : OperatorLetter) : List (ℝ × OperatorWord) :=
  match a.kind with
  | .H => [(-1,[])]
  | _ => []

def signedReplacements (r : OperatorLetter→List (ℝ × OperatorWord)) : OperatorWord→List (ℝ × OperatorWord)
  | [] => []
  | a::w => (r a).map (fun q => (q.1,q.2++w)) ++
    (signedReplacements r w).map (fun q => (Novikov.IntegratedWords.paritySign a*q.1,a::q.2))

def replacementEval (L : List (ℝ × OperatorWord)) : OperatorAlgebra :=
  (L.map fun q => q.1 • operatorWordOf q.2).sum

theorem d0Replacement_eval (a : OperatorLetter) : replacementEval (d0Replacement a) = d0Gen a := by
  rcases a with ⟨k,s⟩
  cases k <;> simp [d0Replacement,replacementEval,d0Gen,opGen,operatorWordOf,oTotal,add_mul,mul_add,sub_eq_add_neg] ; abel

theorem d1Replacement_eval (a : OperatorLetter) : replacementEval (d1Replacement a) = d1Gen a := by
  rcases a with ⟨k,s⟩
  cases k <;> simp [d1Replacement,replacementEval,d1Gen,operatorWordOf]

theorem paritySign_opGen (a : OperatorLetter) :
    opParity (FreeAlgebra.ι ℝ a) = Novikov.IntegratedWords.paritySign a • FreeAlgebra.ι ℝ a := by
  rcases a with ⟨k,s⟩
  cases k <;> simp [opParity,opParityGen,Novikov.IntegratedWords.paritySign]

theorem replacementEval_appendRight (L : List (ℝ×OperatorWord)) (w : OperatorWord) :
    replacementEval (L.map fun q => (q.1,q.2++w)) = replacementEval L * operatorWordOf w := by
  induction L with
  | nil => simp [replacementEval]
  | cons q L ih =>
    simp only [replacementEval,List.map_cons,List.sum_cons,operatorWordOf_append,add_mul,smul_mul_assoc] at *
    rw [ih]

theorem replacementEval_consLeft (a : OperatorLetter) (L : List (ℝ×OperatorWord)) :
    replacementEval (L.map fun q => (Novikov.IntegratedWords.paritySign a*q.1,a::q.2)) =
      (Novikov.IntegratedWords.paritySign a • FreeAlgebra.ι ℝ a) * replacementEval L := by
  induction L with
  | nil => simp [replacementEval]
  | cons q L ih =>
    simp only [replacementEval,List.map_cons,List.sum_cons,operatorWordOf_cons,mul_add,smul_mul_smul_comm] at *
    rw [ih]

theorem signedReplacements_eval (r : OperatorLetter→List (ℝ×OperatorWord)) (w : OperatorWord) :
    replacementEval (signedReplacements r w) = opDer (fun a => replacementEval (r a)) (operatorWordOf w) := by
  induction w with
  | nil => simp [signedReplacements,replacementEval,operatorWordOf,opDer_one]
  | cons a w ih =>
    rw [signedReplacements]
    change replacementEval (_++_) = _
    have he (L M : List (ℝ×OperatorWord)) : replacementEval (L++M) = replacementEval L+replacementEval M := by simp [replacementEval]
    rw [he,replacementEval_appendRight,replacementEval_consLeft,ih,operatorWordOf_cons,opDer_mul,opDer_gen,paritySign_opGen]

theorem d0Replacement_spec (a : OperatorLetter) (q : ℝ×OperatorWord) (hq : q∈d0Replacement a) :
    wordIntervals q.2 = a.kind.intervalCount ∧ wordWeight q.2 = a.kind.weight+1 ∧
      wordExceptions q.2 = a.kind.exceptional ∧ |q.1|=1 := by
  rcases a with ⟨k,s⟩
  cases k <;> simp [d0Replacement] at hq <;> rcases hq with rfl|rfl|rfl|rfl <;>
    simp [wordIntervals,wordWeight,wordExceptions,OperatorKind.intervalCount,OperatorKind.weight,OperatorKind.exceptional]

theorem d1Replacement_spec (a : OperatorLetter) (q : ℝ×OperatorWord) (hq : q∈d1Replacement a) :
    wordIntervals q.2+1 = a.kind.intervalCount ∧ wordWeight q.2 = a.kind.weight ∧
      wordExceptions q.2 = a.kind.exceptional ∧ |q.1|=1 := by
  rcases a with ⟨k,s⟩
  cases k <;> simp [d1Replacement] at hq
  subst q
  simp [wordIntervals,wordWeight,wordExceptions,OperatorKind.intervalCount,OperatorKind.weight,OperatorKind.exceptional]

theorem signedReplacements_spec (r : OperatorLetter→List (ℝ×OperatorWord)) (i d : ℕ)
    (hr : ∀ a q, q∈r a →
      wordIntervals q.2+i = a.kind.intervalCount ∧ wordWeight q.2 = a.kind.weight+d ∧
      wordExceptions q.2 = a.kind.exceptional ∧ |q.1|=1)
    (w : OperatorWord) (q : ℝ×OperatorWord) (hq : q∈signedReplacements r w) :
    wordIntervals q.2+i=wordIntervals w ∧ wordWeight q.2=wordWeight w+d ∧
      wordExceptions q.2=wordExceptions w ∧ |q.1|=1 := by
  induction w generalizing q with
  | nil => simp [signedReplacements] at hq
  | cons a w ih =>
    rcases List.mem_append.mp hq with hq|hq
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
      obtain ⟨hI,hW,hE,hS⟩ := hr a b hb
      simp only [wordIntervals_append,wordWeight_append,wordExceptions_append]
      change _ + _ + i = a.kind.intervalCount + wordIntervals w ∧ _ + _ = a.kind.weight + wordWeight w + d ∧ _ + _ = a.kind.exceptional + wordExceptions w ∧ _
      exact ⟨by omega,by omega,by omega,hS⟩
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
      obtain ⟨hI,hW,hE,hS⟩ := ih b hb
      have hs : |Novikov.IntegratedWords.paritySign a|=1 := by rcases a with ⟨k,s⟩; cases k <;> simp [Novikov.IntegratedWords.paritySign]
      change a.kind.intervalCount + wordIntervals b.2 + i = a.kind.intervalCount + wordIntervals w ∧
        a.kind.weight + wordWeight b.2 = a.kind.weight + wordWeight w + d ∧
        a.kind.exceptional + wordExceptions b.2 = a.kind.exceptional + wordExceptions w ∧ |Novikov.IntegratedWords.paritySign a * b.1| = 1
      exact ⟨by omega,by omega,by omega,by rw [abs_mul,hs,hS,mul_one]⟩

theorem signedReplacements_length (r : OperatorLetter→List (ℝ×OperatorWord)) (b : ℕ)
    (hr : ∀ a, (r a).length ≤ b) (w : OperatorWord) :
    (signedReplacements r w).length ≤ b*w.length := by
  induction w with
  | nil => simp [signedReplacements]
  | cons a w ih =>
    simp only [signedReplacements,List.length_append,List.length_map,List.length_cons,Nat.mul_add,Nat.mul_one]
    have hh := hr a
    omega

def d0DerivativeWord {m : ℕ} (q : IntegratedWord m)
    (r : {r // r∈signedReplacements d0Replacement q.word}) : IntegratedWord m where
  word := r.1.2
  length_eq := by
    have h := signedReplacements_spec _ 0 1 (fun a r h => by simpa using d0Replacement_spec a r h) q.word r.1 r.property
    simpa [q.length_eq] using h.1
  multiplier := fun v => q.multiplier 0 * r.1.1 * cutoff (totalTime v)

def d1DerivativeWord {m : ℕ} (q : IntegratedWord (m+1))
    (r : {r // r∈signedReplacements d1Replacement q.word}) : IntegratedWord m where
  word := r.1.2
  length_eq := by
    have h := signedReplacements_spec _ 1 0 (fun a r h => by simpa using d1Replacement_spec a r h) q.word r.1 r.property
    have hI := h.1
    have hq := q.length_eq
    omega
  multiplier := fun v => q.multiplier 0 * r.1.1 * cutoff (totalTime v)

def d0DerivativeRaw (s : RawSeries) : RawSeries := fun m =>
  (s m).flatMap fun q => (signedReplacements d0Replacement q.word).attach.map (d0DerivativeWord q)

def d1DerivativeRaw (s : RawSeries) : RawSeries := fun m =>
  (s (m+1)).flatMap fun q => (signedReplacements d1Replacement q.word).attach.map (d1DerivativeWord q)

theorem coeffEval_d0DerivativeWord {m : ℕ} (q : IntegratedWord m) (u : Times m) :
    coeffEval ((signedReplacements d0Replacement q.word).attach.map (d0DerivativeWord q)) u =
      cutoff (totalTime u) • (q.multiplier 0 • d0 (operatorWordOf q.word)) := by
  simp only [coeffEval,List.map_map,Function.comp_def,d0DerivativeWord]
  rw [List.attach_map_val (f := fun r : ℝ × OperatorWord => (q.multiplier 0 * r.1 * cutoff (totalTime u)) • operatorWordOf r.2)]
  have he := signedReplacements_eval d0Replacement q.word
  rw [show (fun a => replacementEval (d0Replacement a)) = d0Gen from funext d0Replacement_eval] at he
  rw [← he]
  simp only [replacementEval,List.smul_sum,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  simp only [smul_smul]
  congr 1
  ring

theorem coeffEval_d1DerivativeWord {m : ℕ} (q : IntegratedWord (m+1)) (u : Times m) :
    coeffEval ((signedReplacements d1Replacement q.word).attach.map (d1DerivativeWord q)) u =
      cutoff (totalTime u) • (q.multiplier 0 • d1 (operatorWordOf q.word)) := by
  simp only [coeffEval,List.map_map,Function.comp_def,d1DerivativeWord]
  rw [List.attach_map_val (f := fun r : ℝ × OperatorWord => (q.multiplier 0 * r.1 * cutoff (totalTime u)) • operatorWordOf r.2)]
  have he := signedReplacements_eval d1Replacement q.word
  rw [show (fun a => replacementEval (d1Replacement a)) = d1Gen from funext d1Replacement_eval] at he
  rw [← he]
  simp only [replacementEval,List.smul_sum,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  simp only [smul_smul]
  congr 1
  ring

theorem coeffEval_d0DerivativeRaw (s : RawSeries) (m : ℕ) (u : Times m) :
    coeffEval (d0DerivativeRaw s m) u = cutoff (totalTime u) • d0 (coeffEval (s m) 0) := by
  unfold d0DerivativeRaw
  induction s m with
  | nil => simp [coeffEval]
  | cons a w ih =>
    rw [List.flatMap_cons,coeffEval_append,coeffEval_d0DerivativeWord,ih]
    simp [coeffEval,smul_add,map_add,map_smul]

theorem coeffEval_d1DerivativeRaw (s : RawSeries) (m : ℕ) (u : Times m) :
    coeffEval (d1DerivativeRaw s m) u = cutoff (totalTime u) • d1 (coeffEval (s (m+1)) 0) := by
  unfold d1DerivativeRaw
  induction s (m+1) with
  | nil => simp [coeffEval]
  | cons a w ih =>
    rw [List.flatMap_cons,coeffEval_append,coeffEval_d1DerivativeWord,ih]
    simp [coeffEval,smul_add,map_add,map_smul]

theorem coeffEval_Achi_derivative (a : Ser) (ha : SeriesBound a 2) (hD : SeriesBound (D a) 2)
    (m : ℕ) (u : Times m) :
    coeffEval (sumRaw (d0DerivativeRaw (Achi a ha)) (d1DerivativeRaw (Achi a ha)) m) u =
      coeffEval (Achi (D a) hD m) u := by
  rw [sumRaw,coeffEval_append,coeffEval_d0DerivativeRaw,coeffEval_d1DerivativeRaw,
    coeffEval_Achi,coeffEval_Achi,coeffEval_Achi,← smul_add,derivation_coeff_subst]
  simp [totalTime,cutoff_one (by norm_num : (0:ℝ) ≤ 6)]

theorem d0Replacement_length (a : OperatorLetter) : (d0Replacement a).length ≤ 4 := by
  rcases a with ⟨k,s⟩
  cases k <;> cases s <;> decide

theorem d1Replacement_length (a : OperatorLetter) : (d1Replacement a).length ≤ 4 := by
  rcases a with ⟨k,s⟩
  cases k <;> cases s <;> decide

theorem derivative_count_bound (m : ℕ) : 64^(m+2) * (4*(2*(m+1)+2)) ≤ 268435456^(m+1) := by
  calc
    _ ≤ 4096^(m+1) * 65536^(m+1) := by
      apply Nat.mul_le_mul
      · calc 64^(m+2) ≤ 64^(2*(m+1)) := Nat.pow_le_pow_right (by decide) (by omega)
             _ = 4096^(m+1) := by rw [pow_mul]; norm_num
      · calc 4*(2*(m+1)+2) ≤ 16*(m+1) := by omega
             _ ≤ 2^(16*(m+1)) := Nat.lt_two_pow_self.le
             _ = 65536^(m+1) := by rw [pow_mul]; norm_num
    _ = _ := by rw [← mul_pow]; norm_num

theorem d0DerivativeRaw_count (s : RawSeries) (hs : Controlled s) (m : ℕ) :
    (d0DerivativeRaw s m).length ≤ 268435456^(m+1) := by
  unfold d0DerivativeRaw
  have he := List_flatMap_bound (s m) (fun q => (signedReplacements d0Replacement q.word).attach.map (d0DerivativeWord q))
    (4*(2*(m+1)+2)) (by
      intro q hq
      rw [List.length_map,List.length_attach]
      refine (signedReplacements_length d0Replacement 4 d0Replacement_length q.word).trans (Nat.mul_le_mul_left _ ?_)
      have hh := syntaxBound_length (hs.2 m q hq).1
      rw [q.length_eq] at hh
      omega)
  exact he.trans ((Nat.mul_le_mul_right _ ((hs.1 m).trans (Nat.pow_le_pow_right (by decide) (by omega)))).trans (derivative_count_bound m))

theorem d1DerivativeRaw_count (s : RawSeries) (hs : Controlled s) (m : ℕ) :
    (d1DerivativeRaw s m).length ≤ 268435456^(m+1) := by
  unfold d1DerivativeRaw
  have he := List_flatMap_bound (s (m+1)) (fun q => (signedReplacements d1Replacement q.word).attach.map (d1DerivativeWord q))
    (4*(2*(m+1)+2)) (by
      intro q hq
      rw [List.length_map,List.length_attach]
      exact (signedReplacements_length d1Replacement 4 d1Replacement_length q.word).trans
        (Nat.mul_le_mul_left _ (by simpa [q.length_eq] using syntaxBound_length (hs.2 _ q hq).1)))
  exact he.trans ((Nat.mul_le_mul_right _ (hs.1 (m+1))).trans (derivative_count_bound m))

theorem d0DerivativeRaw_certificate (s : RawSeries) (hs : Controlled s) :
    PolyCertificate (d0DerivativeRaw s) 7 3 1 0 268435456 := by
  refine ⟨by norm_num,by norm_num,fun m => by exact_mod_cast d0DerivativeRaw_count s hs m,?_⟩
  intro m q hq
  obtain ⟨b,hb,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  obtain ⟨hI,hW,hE,hC⟩ := signedReplacements_spec _ 0 1 (fun a r h => by simpa using d0Replacement_spec a r h) b.word r.1 r.property
  obtain ⟨hB,hc⟩ := hs.2 m b hb
  refine ⟨?_,?_,[(b.multiplier 0*r.1.1,[cutoffFactor Finset.univ 0])],?_,?_,?_⟩
  · unfold SyntaxBound at *
    simp [d0DerivativeWord,hW,hE]
    omega
  · intro u hu ht
    simp [d0DerivativeWord,cutoff_zero ht.le]
  · funext u
    simp [d0DerivativeWord,evalPoly,evalFactors,Factor.eval,cutoffFactor,Profile.fn,maskSum,totalTime]
  · simp [PolyShape,cutoffFactor]
  · simp [polyCost,abs_mul,hC]
    exact hc.trans (by calc (16:ℝ)^m ≤ 268435456^m := pow_le_pow_left₀ (by norm_num) (by norm_num) _
                            _ ≤ 268435456^(m+1) := pow_le_pow_right₀ (by norm_num) (by omega))

theorem d1DerivativeRaw_certificate (s : RawSeries) (hs : Controlled s) :
    PolyCertificate (d1DerivativeRaw s) 7 3 1 0 268435456 := by
  refine ⟨by norm_num,by norm_num,fun m => by exact_mod_cast d1DerivativeRaw_count s hs m,?_⟩
  intro m q hq
  obtain ⟨b,hb,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  obtain ⟨hI,hW,hE,hC⟩ := signedReplacements_spec _ 1 0 (fun a r h => by simpa using d1Replacement_spec a r h) b.word r.1 r.property
  obtain ⟨hB,hc⟩ := hs.2 (m+1) b hb
  refine ⟨?_,?_,[(b.multiplier 0*r.1.1,[cutoffFactor Finset.univ 0])],?_,?_,?_⟩
  · unfold SyntaxBound at *
    simp [d1DerivativeWord,hW,hE]
    omega
  · intro u hu ht
    simp [d1DerivativeWord,cutoff_zero ht.le]
  · funext u
    simp [d1DerivativeWord,evalPoly,evalFactors,Factor.eval,cutoffFactor,Profile.fn,maskSum,totalTime]
  · simp [PolyShape,cutoffFactor]
  · simp [polyCost,abs_mul,hC]
    exact hc.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)

end Novikov.IntegratedWords
