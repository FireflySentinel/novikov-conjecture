module

public import Novikov.PathExtract

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function

def shearForm (i j : ℤ) (c : ℝ) (f : Gr ℝ) : Gr ℝ := f + c • (Gr.dv j * Gr.ins i f)

private theorem ins_self (i : ℤ) (f : Gr ℝ) : Gr.ins i (Gr.ins i f) = 0 := by
  ext I
  by_cases h : i ∈ I <;> simp [Gr.ins_apply,h]

private theorem dv_ins_dv_zero (i j : ℤ) (f : Gr ℝ) : Gr.dv j * Gr.ins i f * Gr.dv j = 0 := by
  rw [mul_assoc,show Gr.ins i f * Gr.dv j = Gr.dv j * Gr.bar (Gr.ins i f) by rw [Gr.dv_mul,Gr.bar_bar],← mul_assoc,Gr.dv_mul_self,zero_mul]

theorem shearForm_mul (i j : ℤ) (c : ℝ) (f g : Gr ℝ) : shearForm i j c (f*g) = shearForm i j c f * shearForm i j c g := by
  unfold shearForm
  rw [Gr.ins_mul,mul_add,smul_add]
  simp only [add_mul,mul_add,mul_assoc,smul_mul_assoc,mul_smul_comm]
  rw [← mul_assoc f,show f * Gr.dv j = Gr.dv j * Gr.bar f by rw [Gr.dv_mul,Gr.bar_bar],mul_assoc]
  rw [show Gr.dv j * (Gr.ins i f * (Gr.dv j * Gr.ins i g)) = 0 by
    rw [← mul_assoc (Gr.ins i f),← mul_assoc (Gr.dv j),← mul_assoc (Gr.dv j),dv_ins_dv_zero,zero_mul],smul_zero,add_zero]
  abel

theorem shearForm_one (i j : ℤ) (c : ℝ) : shearForm i j c 1 = 1 := by
  simp [shearForm,show Gr.ins i (1:Gr ℝ)=0 by rw [Gr.one_eq_scalar,Gr.ins_scalar]]

theorem shearForm_inverse (i j : ℤ) (hij : i≠j) (c : ℝ) (f : Gr ℝ) :
    shearForm i j (-c) (shearForm i j c f) = f := by
  have h : Gr.ins i (Gr.dv j * Gr.ins i f) = 0 := by
    rw [Gr.ins_mul,Gr.ins_dv,ite_eq_right hij,zero_mul,ins_self,mul_zero,zero_add]
  have hsmul (g : Gr ℝ) : Gr.ins i (c • g) = c • Gr.ins i g := by
    ext I; by_cases hi : i ∈ I <;> simp [Gr.ins_apply,Gr.smul_apply,hi]; ring
  unfold shearForm
  rw [map_add,hsmul,h,smul_zero,add_zero,neg_smul]
  abel

def shearCuts (i j : ℤ) (c : ℝ) (v : ℤ → ℝ) : ℤ → ℝ := update v i (v i + c*v j)

def shearPullback (i j : ℤ) (c : ℝ) (f : LocalForm) : LocalForm := fun v => shearForm i j c (f (shearCuts i j c v))

theorem shearPullback_mul (i j : ℤ) (c : ℝ) (f g : LocalForm) :
    shearPullback i j c (f*g) = shearPullback i j c f * shearPullback i j c g := by
  funext v; exact shearForm_mul i j c _ _

theorem shearPullback_inverse (i j : ℤ) (hij : i≠j) (c : ℝ) (f : LocalForm) :
    shearPullback i j (-c) (shearPullback i j c f) = f := by
  funext v
  unfold shearPullback
  rw [shearForm_inverse i j hij]
  congr 1
  unfold shearCuts
  simp only [update_self,update_of_ne (Ne.symm hij),update_idem]
  have hh : v i + (-c)*v j + c*v j = v i := by ring
  rw [hh,update_eq_self]

def monomialSupBound (f : Gr ℝ) (k : ℕ) (D : ℝ) : Prop := ∀ I : Finset ℤ, I.card=k → |f I| ≤ D

theorem shearForm_coefficient_bound (i j : ℤ) (c : ℝ) {f : Gr ℝ} {k : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (h : monomialSupBound f k D) : monomialSupBound (shearForm i j c f) k ((1+|c|)*D) := by
  intro I hI
  unfold shearForm
  simp only [Gr.add_apply,Gr.smul_apply,smul_eq_mul]
  have hh : |(Gr.dv j * Gr.ins i f : Gr ℝ) I| ≤ D := by
    rw [Gr.dv_mul_apply]
    by_cases hj : j ∈ I
    · simp only [hj,ite_true,abs_zsmul]
      rw [Gr.ins_apply]
      by_cases hi : i ∈ I.erase j
      · simpa [hi] using hD
      · simp only [hi,ite_false,abs_zsmul]
        have hc : (insert i (I.erase j)).card = k := by rw [Finset.card_insert_of_notMem hi, Finset.card_erase_of_mem hj, hI]; have := Finset.card_pos.mpr ⟨j,hj⟩; omega
        simpa using h _ hc
    · simpa [hj] using hD
  calc
    |f I + c * (Gr.dv j * Gr.ins i f : Gr ℝ) I| ≤ |f I| + |c * (Gr.dv j * Gr.ins i f : Gr ℝ) I| := abs_add_le ..
    _ ≤ D + |c| * D := by rw [abs_mul]; exact add_le_add (h I hI) (mul_le_mul_of_nonneg_left hh (abs_nonneg _))
    _ = _ := by ring

def shearSequence (l : List (ℤ × ℤ × ℝ)) (f : LocalForm) : LocalForm := l.foldr (fun a f => shearPullback a.1 a.2.1 a.2.2 f) f

def shearCoordinates (l : List (ℤ × ℤ × ℝ)) (v : ℤ → ℝ) : ℤ → ℝ := l.foldl (fun v a => shearCuts a.1 a.2.1 a.2.2 v) v

theorem shearSequence_coefficient_bound (l : List (ℤ × ℤ × ℝ)) (f : LocalForm) (v : ℤ → ℝ) (k : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (h : monomialSupBound (f (shearCoordinates l v)) k D) :
    monomialSupBound (shearSequence l f v) k ((l.map fun a => 1+|a.2.2|).prod * D) := by
  induction l generalizing v with
  | nil => simpa [shearSequence,shearCoordinates] using h
  | cons a l ih =>
    have h₁ : monomialSupBound (shearSequence l f (shearCuts a.1 a.2.1 a.2.2 v)) k ((l.map fun a => 1+|a.2.2|).prod * D) := ih _ h
    have h₂ := shearForm_coefficient_bound a.1 a.2.1 a.2.2 (mul_nonneg (List.prod_nonneg (fun x hx => by obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx; positivity)) hD) h₁
    simpa [shearSequence,shearPullback,mul_assoc] using h₂

theorem shearSequence_append (l r : List (ℤ × ℤ × ℝ)) (f : LocalForm) :
    shearSequence (l++r) f = shearSequence l (shearSequence r f) := by
  simp [shearSequence]

theorem shearCoordinates_append (l r : List (ℤ × ℤ × ℝ)) (v : ℤ → ℝ) :
    shearCoordinates (l++r) v = shearCoordinates r (shearCoordinates l v) := by
  simp [shearCoordinates]

theorem shearSequence_mul (l : List (ℤ × ℤ × ℝ)) (f g : LocalForm) :
    shearSequence l (f*g) = shearSequence l f * shearSequence l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [shearSequence,List.foldr_cons] at ih ⊢
                   rw [ih,shearPullback_mul]

def inverseShears (l : List (ℤ × ℤ × ℝ)) : List (ℤ × ℤ × ℝ) :=
    l.reverse.map (fun a => (a.1,a.2.1,-a.2.2))

theorem shearSequence_inverse (l : List (ℤ × ℤ × ℝ)) (h : ∀ a ∈ l, a.1 ≠ a.2.1) (f : LocalForm) :
    shearSequence l (shearSequence (inverseShears l) f) = f := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rw [show inverseShears (a::l) = inverseShears l ++ [(a.1,a.2.1,-a.2.2)] by simp [inverseShears]]
    rw [shearSequence_append]
    change shearPullback a.1 a.2.1 a.2.2 (shearSequence l (shearSequence (inverseShears l) (shearPullback a.1 a.2.1 (-a.2.2) f))) = f
    rw [ih (fun b hb => h b (List.mem_cons_of_mem a hb))]
    simpa using shearPullback_inverse a.1 a.2.1 (h a (by simp)) (-a.2.2) f

def cumulativeShears (n : ℤ) : ℕ → List (ℤ × ℤ × ℝ)
  | 0 => []
  | 1 => []
  | m+2 => cumulativeShears n (m+1) ++ [(n+(m:ℤ)+1,n+(m:ℤ),1)]

theorem cumulativeShears_valid (n : ℤ) (m : ℕ) : ∀ a ∈ cumulativeShears n m, a.1 ≠ a.2.1 := by
  induction m using Nat.twoStepInduction with
  | zero => simp [cumulativeShears]
  | one => simp [cumulativeShears]
  | more m _ ih =>
    intro a ha
    simp only [cumulativeShears,List.mem_append,List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact ih a ha
    · simp

theorem cumulativeShears_length (n : ℤ) (m : ℕ) : (cumulativeShears n m).length = m-1 := by
  induction m using Nat.twoStepInduction with
  | zero => simp [cumulativeShears]
  | one => simp [cumulativeShears]
  | more m _ ih => simp [cumulativeShears,ih]

theorem cumulativeShears_factor (n : ℤ) (m : ℕ) :
    ((cumulativeShears n m).map fun a => 1+|a.2.2|).prod = (2:ℝ)^(m-1) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [cumulativeShears]
  | one => simp [cumulativeShears]
  | more m _ ih =>
    simp only [cumulativeShears,List.map_append,List.map_cons,List.map_nil,List.prod_append,List.prod_cons,List.prod_nil,abs_one,mul_one,ih]
    rw [show m+2-1 = (m+1-1)+1 by omega,pow_succ]
    norm_num

theorem cumulativeShears_coordinates (n : ℤ) (m : ℕ) (v : ℤ → ℝ) (i : ℤ) :
    shearCoordinates (cumulativeShears n m) v i =
      if n ≤ i ∧ i < n+(m:ℤ) then ∑ r ∈ Finset.range ((i-n).toNat+1), v (n+(r:ℤ)) else v i := by
  induction m using Nat.twoStepInduction generalizing i with
  | zero => simp [cumulativeShears,shearCoordinates]
  | one =>
    simp only [cumulativeShears,shearCoordinates,List.foldl_nil]
    split_ifs with h
    · have hi : i=n := by omega
      subst i; simp
    · rfl
  | more m _ ih =>
    rw [cumulativeShears,shearCoordinates_append]
    change shearCuts (n+(m:ℤ)+1) (n+(m:ℤ)) 1 (shearCoordinates (cumulativeShears n (m+1)) v) i = _
    unfold shearCuts
    by_cases hi : i=n+(m:ℤ)+1
    · subst i
      rw [update_self,ih,ih]
      have h₁ : ¬(n≤n+(m:ℤ)+1 ∧ n+(m:ℤ)+1<n+((m+1:ℕ):ℤ)) := by omega
      have h₂ : n≤n+(m:ℤ) ∧ n+(m:ℤ)<n+((m+1:ℕ):ℤ) := by omega
      have h₃ : n≤n+(m:ℤ)+1 ∧ n+(m:ℤ)+1<n+((m+2:ℕ):ℤ) := by omega
      rw [ite_eq_right h₁,ite_eq_left h₂,ite_eq_left h₃,one_mul]
      rw [show (n+(m:ℤ)+1-n).toNat+1 = m+2 by omega,show (n+(m:ℤ)-n).toNat+1 = m+1 by omega,Finset.sum_range_succ _ (m+1)]
      push_cast
      ring_nf
    · rw [update_of_ne hi,ih]
      by_cases h : n ≤ i ∧ i < n+((m+1:ℕ):ℤ)
      · rw [ite_eq_left h,ite_eq_left (show n ≤ i ∧ i < n+((m+2:ℕ):ℤ) by omega)]
      · rw [ite_eq_right h,ite_eq_right (show ¬(n ≤ i ∧ i < n+((m+2:ℕ):ℤ)) by omega)]

def absoluteTimeForm (n : ℤ) (m : ℕ) (f : LocalForm) : LocalForm :=
    shearSequence (inverseShears (cumulativeShears n m)) f

theorem absoluteTimeForm_relative (n : ℤ) (m : ℕ) (f : LocalForm) :
    shearSequence (cumulativeShears n m) (absoluteTimeForm n m f) = f :=
  shearSequence_inverse _ (cumulativeShears_valid n m) f

theorem absoluteTimeForm_mul (n : ℤ) (m : ℕ) (f g : LocalForm) :
    absoluteTimeForm n m (f*g) = absoluteTimeForm n m f * absoluteTimeForm n m g :=
  shearSequence_mul _ _ _

theorem relativeTime_coefficient_bound (n : ℤ) (m k : ℕ) (v : ℤ → ℝ) (f : LocalForm) (D : ℝ) (hD : 0≤D)
    (h : monomialSupBound (absoluteTimeForm n m f (shearCoordinates (cumulativeShears n m) v)) k D) :
    monomialSupBound (f v) k ((2:ℝ)^(m-1)*D) := by
  rw [← absoluteTimeForm_relative n m f]
  simpa [cumulativeShears_factor] using shearSequence_coefficient_bound (cumulativeShears n m) (absoluteTimeForm n m f) v k D hD h

end Novikov.PathCalculus
