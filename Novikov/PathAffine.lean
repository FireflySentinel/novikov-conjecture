module

public import Novikov.PathShear
public import Novikov.PathEvaluation

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped BigOperators

def monomialForm (I : Finset ℤ) : Gr ℝ := ⟨fun J => if J=I then 1 else 0⟩

@[simp] theorem monomialForm_apply (I J : Finset ℤ) : monomialForm I J = if J=I then 1 else 0 := rfl

theorem monomialForm_empty : monomialForm ∅ = 1 := by ext I; simp [Gr.one_apply]

theorem monomialForm_insert_min (i : ℤ) (I : Finset ℤ) (hi : ∀ j  ∈  I, i  <  j) :
    monomialForm (insert i I) = Gr.dv i * monomialForm I := by
  have hin : i ∉ I := fun h => lt_irrefl i (hi i h)
  ext J
  rw [Gr.dv_mul_apply,monomialForm_apply]
  by_cases h : J = insert i I
  · subst J
    rw [ite_eq_left rfl,ite_eq_left (Finset.mem_insert_self _ _),Finset.erase_insert hin,monomialForm_apply,ite_eq_left rfl]
    have hz : (insert i I).filter (·   <   i) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact lt_irrefl _
      · exact not_lt_of_gt (hi j hj)
    rw [hz]; simp
  · rw [ite_eq_right h]
    by_cases hj : i  ∈  J
    · rw [ite_eq_left hj,monomialForm_apply]
      rw [ite_eq_right (fun e => h (by rw [← e,Finset.insert_erase hj])),smul_zero]
    · simp [hj]

def supportedOn (S : Finset ℤ) (f : Gr ℝ) : Prop := ∀ I : Finset ℤ, ¬ I ⊆ S → f I = 0

namespace supportedOn

theorem add {S : Finset ℤ} {f g : Gr ℝ} (hf : supportedOn S f) (hg : supportedOn S g) :
    supportedOn S (f+g) := by intro I hi; simp [hf I hi,hg I hi]

theorem neg {S : Finset ℤ} {f : Gr ℝ} (hf : supportedOn S f) :
    supportedOn S (-f) := by intro I hi; simp [hf I hi]

theorem mul {S : Finset ℤ} {f g : Gr ℝ} (hf : supportedOn S f) (hg : supportedOn S g) :
    supportedOn S (f*g) := by
  intro I hi
  rw [Gr.mul_apply]
  apply Finset.sum_eq_zero
  intro J hJ
  have hs := Finset.mem_powerset.mp hJ
  by_cases h : J⊆S
  · have hn : ¬(I\J)⊆S := by
      intro hn; apply hi; intro i hi
      by_cases hk : i∈J
      · exact h hk
      · exact hn (Finset.mem_sdiff.mpr ⟨hi,hk⟩)
    simp [hg _ hn]
  · simp [hf _ h]

theorem scalar (S : Finset ℤ) (a : ℝ) : supportedOn S (Gr.scalar a) := by
  intro I hi
  rw [Gr.scalar_apply,ite_eq_right (fun e => hi (by simp [e]))]

theorem zero (S : Finset ℤ) : supportedOn S (0 : Gr ℝ) := by intro I _; rfl

theorem dv {S : Finset ℤ} {i : ℤ} (hi : i∈S) : supportedOn S (Gr.dv i) := by
  intro I hI
  rw [Gr.dv_apply,ite_eq_right (fun h => hI (by simp [h,hi]))]

theorem sum {α : Type*} (T : Finset α) (f : α→Gr ℝ) (S : Finset ℤ)
    (h : ∀ x∈T,supportedOn S (f x)) : supportedOn S (∑ x ∈ T, f x) := by
  intro I hi
  rw [Gr.sum_apply]
  exact Finset.sum_eq_zero (fun x hx => h x hx I hi)

end supportedOn

theorem supportedOn_expansion (S : Finset ℤ) (f : Gr ℝ) (hf : supportedOn S f) :
    f = ∑ I  ∈  S.powerset, Gr.scalar (f I) * monomialForm I := by
  ext J
  simp only [Gr.sum_apply,Gr.scalar_mul_apply,monomialForm_apply,mul_ite,mul_one,mul_zero]
  by_cases h : J ⊆ S
  · rw [Finset.sum_eq_single J]
    · simp
    · intro I _ hI; simp [hI.symm]
    · intro hJ; exact False.elim (hJ (Finset.mem_powerset.mpr h))
  · rw [hf J h]
    symm; apply Finset.sum_eq_zero
    intro I hI
    apply ite_eq_right
    intro he
    exact h (he ▸ Finset.mem_powerset.mp hI)

theorem ringHom_ext_supported (S : Finset ℤ) (φ ψ : Gr ℝ →+* Gr ℝ)
    (hs : ∀ a, φ (Gr.scalar a) = ψ (Gr.scalar a)) (hv : ∀ i  ∈  S, φ (Gr.dv i) = ψ (Gr.dv i))
    (f : Gr ℝ) (hf : supportedOn S f) : φ f = ψ f := by
  have hh (I : Finset ℤ) (hI : I ⊆ S) : φ (monomialForm I) = ψ (monomialForm I) := by
    induction I using Finset.induction_on_min with
    | empty => rw [monomialForm_empty,map_one,map_one]
    | insert i I hlt ih =>
      rw [monomialForm_insert_min i I hlt,map_mul,map_mul,hv i (hI (Finset.mem_insert_self _ _)),ih (fun j hj => hI (Finset.mem_insert_of_mem hj))]
  rw [supportedOn_expansion S f hf,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro I hI
  rw [map_mul,map_mul,hs,hh I (Finset.mem_powerset.mp hI)]

def motionFormHom (S : Finset ℤ) (j : ℤ) : Gr ℝ →+* Gr ℝ where
  toFun f := Gr.omitAxis j f + Gr.dv j * Gr.omitAxis j (-Gr.interior (insert j S) f)
  map_one' := by
    rw [Gr.interior_one,neg_zero]
    have hz : Gr.omitAxis j (0:Gr ℝ)=0 := by ext I; simp [Gr.omitAxis_apply]
    rw [hz,mul_zero,add_zero]
    ext I; by_cases hi : j ∈ I
    · simp [Gr.omitAxis_apply,hi,Gr.one_apply,show I  ≠  ∅ from Finset.ne_empty_of_mem hi]
    · simp [Gr.omitAxis_apply,hi]
  map_mul' f g := by
    exact motion_pullback_mul S j (fun _ => f) (fun _ => g) (fun _ => 0)
  map_zero' := by
    rw [map_zero,neg_zero]
    simp [show Gr.omitAxis j (0:Gr ℝ)=0 by ext I; simp [Gr.omitAxis_apply]]
  map_add' f g := by
    rw [map_add,neg_add,omitAxis_add,omitAxis_add,mul_add]
    abel

theorem motionPullback_eval (S : Finset ℤ) (j : ℤ) (f : LocalForm) (v : ℤ → ℝ) :
    motionPullback S j f v = motionFormHom S j (f (moveCuts S j v)) := rfl

theorem motionFormHom_scalar (S : Finset ℤ) (j : ℤ) (a : ℝ) :
    motionFormHom S j (Gr.scalar a) = Gr.scalar a := by
  change Gr.omitAxis j (Gr.scalar a) + Gr.dv j * Gr.omitAxis j (-Gr.interior (insert j S) (Gr.scalar a)) = _
  simp only [Gr.interior_scalar,neg_zero]
  have hz : Gr.omitAxis j (0:Gr ℝ)=0 := by ext I; simp [Gr.omitAxis_apply]
  rw [hz,mul_zero,add_zero]
  ext I; by_cases hi : j ∈ I
  · simp [Gr.omitAxis_apply,hi,Gr.scalar_apply,show I  ≠  ∅ from Finset.ne_empty_of_mem hi]
  · simp [Gr.omitAxis_apply,hi]

theorem motionFormHom_dv (S : Finset ℤ) (j i : ℤ) :
    motionFormHom S j (Gr.dv i) =
      if i=j then -Gr.dv j else if i ∈ S then Gr.dv i - Gr.dv j else Gr.dv i := by
  change Gr.omitAxis j (Gr.dv i : Gr ℝ) + Gr.dv j * Gr.omitAxis j (-Gr.interior (insert j S) (Gr.dv i)) = _
  have h₁ : Gr.omitAxis j (Gr.dv i : Gr ℝ) = if i=j then 0 else Gr.dv i := by
    ext I
    by_cases h : i=j
    · subst i; by_cases hi : j ∈ I   <;> simp [Gr.omitAxis_apply,hi,Gr.dv_apply]
      exact fun e => hi (by simp [e])
    · by_cases hi : j ∈ I
      · simp [Gr.omitAxis_apply,hi,h,Gr.dv_apply,show I  ≠  {i} from fun e => h (show j=i from by simpa [e] using hi).symm]
      · simp [Gr.omitAxis_apply,hi,h]
  have h₂ : Gr.interior (insert j S) (Gr.dv i : Gr ℝ) = if i ∈ insert j S then 1 else 0 := Gr.interior_dv _ _
  have hzero : Gr.omitAxis j (0:Gr ℝ)=0 := by ext I; simp [Gr.omitAxis_apply]
  have hone : Gr.omitAxis j (1:Gr ℝ)=1 := by ext I; by_cases hi : j ∈ I
      <;> simp [Gr.omitAxis_apply,hi,Gr.one_apply,show j ∈ I → I  ≠  ∅ from Finset.ne_empty_of_mem]
  have hneg (f : Gr ℝ) : Gr.omitAxis j (-f) = -Gr.omitAxis j f := by
    ext I; by_cases hi : j ∈ I  <;> simp [Gr.omitAxis_apply,hi]
  rw [h₁,h₂]
  by_cases hij : i=j
  · subst i; simp [hneg,hone]
  · by_cases hi : i ∈ S   <;> simp [hij,hi,hneg,hone,hzero,sub_eq_add_neg]

def shearFormHom (i j : ℤ) (c : ℝ) : Gr ℝ →+* Gr ℝ where
  toFun := shearForm i j c
  map_one' := shearForm_one i j c
  map_mul' := shearForm_mul i j c
  map_zero' := by simp [shearForm]
  map_add' f g := by simp [shearForm,map_add,mul_add,smul_add]; abel

theorem shearFormHom_scalar (i j : ℤ) (c a : ℝ) : shearFormHom i j c (Gr.scalar a) = Gr.scalar a := by
  change shearForm i j c (Gr.scalar a) = _
  simp [shearForm,Gr.ins_scalar]

theorem shearFormHom_dv (i j k : ℤ) (c : ℝ) :
    shearFormHom i j c (Gr.dv k) = Gr.dv k + if i=k then c • Gr.dv j else 0 := by
  change shearForm i j c (Gr.dv k) = _
  simp [shearForm,Gr.ins_dv,mul_ite]

def concatMotionCuts (n : ℕ) : ℕ → (ℤ → ℝ) → (ℤ → ℝ)
  | 0,v => v
  | m+1,v => moveCuts (chartAxes (n+m)) (n+m:ℕ) (concatMotionCuts n m v)

def concatMotionForms (n : ℕ) : ℕ → (Gr ℝ →+* Gr ℝ)
  | 0 => RingHom.id _
  | m+1 => (concatMotionForms n m).comp (motionFormHom (chartAxes (n+m)) (n+m:ℕ))

def concatMotionPullback (n : ℕ) (m : ℕ) (f : LocalForm) : LocalForm :=
    fun v => concatMotionForms n m (f (concatMotionCuts n m v))

theorem concatMotionPullback_succ (n m : ℕ) (f : LocalForm) :
    concatMotionPullback n (m+1) f =
      concatMotionPullback n m (motionPullback (chartAxes (n+m)) (n+m:ℕ) f) := rfl

theorem concatMotionForms_scalar (n m : ℕ) (a : ℝ) :
    concatMotionForms n m (Gr.scalar a) = Gr.scalar a := by
  induction m with
  | zero => rfl
  | succ m ih => simp [concatMotionForms,motionFormHom_scalar,ih]

def timeAxisSum (n m : ℕ) (i : ℤ) : Gr ℝ :=
    ∑ r  ∈  Finset.range m, if i  ≤  (n+r:ℕ) then Gr.dv (n+r:ℕ) else 0

theorem concatMotionForms_dv (n m : ℕ) (i : ℤ) (hi0 : 0   ≤   i) :
    concatMotionForms n m (Gr.dv i) =
      (if (n:ℤ)  ≤  i   ∧   i  <  (n+m:ℕ) then 0 else Gr.dv i) - timeAxisSum n m (max i (n:ℤ)) := by
  induction m generalizing i with
  | zero => simp [concatMotionForms,timeAxisSum]
  | succ m ih =>
    simp only [concatMotionForms,RingHom.comp_apply,motionFormHom_dv]
    rw [show timeAxisSum n (m+1) (max i (n:ℤ)) =
      timeAxisSum n m (max i (n:ℤ)) + if max i (n:ℤ)  ≤  (n+m:ℕ) then Gr.dv (n+m:ℕ) else 0 by
      simp [timeAxisSum,Finset.sum_range_succ]]
    have hcur : concatMotionForms n m (Gr.dv (n+m:ℕ)) = Gr.dv (n+m:ℕ) := by
      have hsum : timeAxisSum n m (max ((n+m:ℕ):ℤ) (n:ℤ))=0 := by
        unfold timeAxisSum; apply Finset.sum_eq_zero; intro r hr
        have : r  <  m := Finset.mem_range.mp hr
        rw [ite_eq_right (by push Not; omega)]
      have hneg : ¬((n:ℤ)  ≤  ((n+m:ℕ):ℤ)   ∧   ((n+m:ℕ):ℤ)  <  (n+m:ℕ)) := by simp
      have q := ih ((n+m:ℕ):ℤ) (by omega)
      rw [ite_eq_right hneg,hsum,sub_zero] at q
      exact q
    by_cases he : i=((n+m:ℕ):ℤ)
    · subst i
      rw [ite_eq_left rfl,map_neg,hcur]
      have hsum : timeAxisSum n m (max ((n+m:ℕ):ℤ) (n:ℤ))=0 := by
        unfold timeAxisSum; apply Finset.sum_eq_zero; intro r hr
        have : r  <  m := Finset.mem_range.mp hr
        rw [ite_eq_right (by push Not; omega)]
      rw [ite_eq_left (show (n:ℤ)  ≤  ((n+m:ℕ):ℤ)  ∧  ((n+m:ℕ):ℤ)  <  ((n+(m+1):ℕ):ℤ) by omega),hsum,ite_eq_left (show max ((n+m:ℕ):ℤ) (n:ℤ)  ≤  ((n+m:ℕ):ℤ) by omega)]
      simp
    · rw [ite_eq_right he]
      by_cases hS : i ∈ chartAxes (n+m)
      · rw [ite_eq_left hS,map_sub,ih i hi0,hcur]
        have hi := Finset.mem_Ico.mp hS
        have ha : max i (n:ℤ)   ≤   ((n+m:ℕ):ℤ) := by omega
        rw [ite_eq_left ha]
        have hh : ((n:ℤ)  ≤  i   ∧   i  <  ((n+m:ℕ):ℤ)) ↔ ((n:ℤ)  ≤  i   ∧   i  <  ((n+(m+1):ℕ):ℤ)) := by omega
        by_cases hh0 : (n:ℤ)  ≤  i  ∧  i  <  ((n+m:ℕ):ℤ)
        · rw [ite_eq_left hh0,ite_eq_left (hh.mp hh0)]; abel
        · rw [ite_eq_right hh0,ite_eq_right (fun h => hh0 (hh.mpr h))]; abel
      · rw [ite_eq_right hS,ih i hi0]
        have hi : ¬(0  ≤  i   ∧   i  <  ((n+m:ℕ):ℤ)) := by simpa [chartAxes] using hS
        have hneg : ¬((n:ℤ)  ≤  i   ∧   i  <  ((n+m:ℕ):ℤ)) := by omega
        have hneg' : ¬((n:ℤ)  ≤  i   ∧   i  <  ((n+(m+1):ℕ):ℤ)) := by omega
        rw [ite_eq_right hneg,ite_eq_right hneg']
        have hb : ¬(max i (n:ℤ)   ≤   ((n+m:ℕ):ℤ)) := by omega
        rw [ite_eq_right hb,add_zero]

def shearSequenceHom (l : List (ℤ × ℤ × ℝ)) : Gr ℝ →+* Gr ℝ :=
    l.foldr (fun a r => (shearFormHom a.1 a.2.1 a.2.2).comp r) (RingHom.id _)

theorem shearSequence_eval (l : List (ℤ × ℤ × ℝ)) (f : LocalForm) (v : ℤ → ℝ) :
    shearSequence l f v = shearSequenceHom l (f (shearCoordinates l v)) := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih =>
    change shearForm a.1 a.2.1 a.2.2 (shearSequence l f (shearCuts a.1 a.2.1 a.2.2 v)) = _
    rw [ih]
    rfl

theorem shearSequenceHom_scalar (l : List (ℤ × ℤ × ℝ)) (a : ℝ) :
    shearSequenceHom l (Gr.scalar a) = Gr.scalar a := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    change shearFormHom b.1 b.2.1 b.2.2 (shearSequenceHom l (Gr.scalar a)) = _
    rw [ih,shearFormHom_scalar]

def inverseCumulativeHom (n : ℤ) (m : ℕ) : Gr ℝ →+* Gr ℝ :=
    shearSequenceHom (inverseShears (cumulativeShears n m))

theorem inverseCumulativeHom_step (n : ℤ) (m : ℕ) :
    inverseCumulativeHom n (m+2) = (shearFormHom (n+(m:ℤ)+1) (n+(m:ℤ)) (-1)).comp
      (inverseCumulativeHom n (m+1)) := by
  simp [inverseCumulativeHom,cumulativeShears,inverseShears,shearSequenceHom]

theorem inverseCumulativeHom_dv (n : ℤ) (m : ℕ) (i : ℤ) :
    inverseCumulativeHom n m (Gr.dv i) =
      if n  <  i  ∧  i  <  n+(m:ℤ) then Gr.dv i - Gr.dv (i-1) else Gr.dv i := by
  induction m using Nat.twoStepInduction with
  | zero =>
    have h : ¬(n  <  i  ∧  i  <  n+(0:ℤ)) := by omega
    simp [inverseCumulativeHom,cumulativeShears,inverseShears,shearSequenceHom]
    intro h₁ h₂; omega
  | one =>
    simp [inverseCumulativeHom,cumulativeShears,inverseShears,shearSequenceHom]
  | more m _ ih =>
    rw [inverseCumulativeHom_step,RingHom.comp_apply,ih]
    by_cases he : i=n+(m:ℤ)+1
    · subst i
      rw [ite_eq_right (show ¬(n  <  n+(m:ℤ)+1  ∧  n+(m:ℤ)+1  <  n+((m+1:ℕ):ℤ)) by omega),shearFormHom_dv,
        ite_eq_left rfl,ite_eq_left (show n  <  n+(m:ℤ)+1  ∧  n+(m:ℤ)+1  <  n+((m+2:ℕ):ℤ) by omega)]
      simp [sub_eq_add_neg]
    · by_cases h : n  <  i  ∧  i  <  n+((m+1:ℕ):ℤ)
      · rw [ite_eq_left h,map_sub,shearFormHom_dv,shearFormHom_dv]
        rw [ite_eq_right (Ne.symm he),ite_eq_right (show n+(m:ℤ)+1  ≠  i-1 by omega),
          ite_eq_left (show n  <  i  ∧  i  <  n+((m+2:ℕ):ℤ) by omega)]
        simp
      · rw [ite_eq_right h,shearFormHom_dv,ite_eq_right (Ne.symm he),
          ite_eq_right (show ¬(n  <  i  ∧  i  <  n+((m+2:ℕ):ℤ)) by omega)]
        simp

theorem inverseCumulativeHom_scalar (n : ℤ) (m : ℕ) (a : ℝ) :
    inverseCumulativeHom n m (Gr.scalar a) = Gr.scalar a :=
  shearSequenceHom_scalar _ _

theorem inverseCumulativeHom_timeAxisSum (n m : ℕ) (i : ℤ) (hn : (n:ℤ)  ≤  i) (hm : i  <  ((n+m:ℕ):ℤ)) :
    inverseCumulativeHom n m (timeAxisSum n m i) =
      Gr.dv (((n+m:ℕ):ℤ)-1) - (if i=(n:ℤ) then 0 else Gr.dv (i-1)) := by
  unfold timeAxisSum
  simp only [map_sum]
  let k := (i-(n:ℤ)).toNat
  have hk : k  <  m := by dsimp [k]; omega
  have he : ((n+k:ℕ):ℤ)=i := by dsimp [k]; omega
  have hr (r : ℕ) (hr : r  <  m) :
      inverseCumulativeHom (n:ℤ) m (if i  ≤  ((n+r:ℕ):ℤ) then Gr.dv (n+r:ℕ) else 0) =
      if k  ≤  r then (if r = 0 then Gr.dv (n:ℤ) else Gr.dv (n+r:ℕ)-Gr.dv (((n+r:ℕ):ℤ)-1)) else 0 := by
    by_cases h : k  ≤  r
    · rw [ite_eq_left h,ite_eq_left (show i  ≤  ((n+r:ℕ):ℤ) by omega),inverseCumulativeHom_dv]
      by_cases h0 : r = 0
      · subst r; simp
      · rw [ite_eq_right h0,ite_eq_left (show (n:ℤ)  <  ((n+r:ℕ):ℤ)  ∧  ((n+r:ℕ):ℤ)  <  (n:ℤ)+(m:ℤ) by omega)]
    · rw [ite_eq_right h,ite_eq_right (show ¬i  ≤  ((n+r:ℕ):ℤ) by omega),map_zero]
  rw [Finset.sum_congr rfl (fun r hr' => hr r (Finset.mem_range.mp hr'))]
  have htel (m : ℕ) (hm : k  <  m) :
      (∑ r ∈ Finset.range m, if k  ≤  r then (if r = 0 then (Gr.dv (n:ℤ):Gr ℝ) else Gr.dv (n+r:ℕ)-Gr.dv (((n+r:ℕ):ℤ)-1)) else 0) =
        Gr.dv (((n+m:ℕ):ℤ)-1) - (if k = 0 then 0 else Gr.dv (((n+k:ℕ):ℤ)-1)) := by
    induction m with
    | zero => omega
    | succ m ih =>
      rw [Finset.sum_range_succ]
      by_cases hm' : k  <  m
      · rw [ih hm',ite_eq_left (show k  ≤  m by omega),ite_eq_right (show m  ≠  0 by omega)]
        have h₁ : ((n+(m+1):ℕ):ℤ)-1 = ((n+m:ℕ):ℤ) := by omega
        rw [h₁]; abel
      · have he' : k=m := by omega
        have hz : (∑ r ∈ Finset.range m, if k  ≤  r then (if r = 0 then (Gr.dv (n:ℤ):Gr ℝ) else Gr.dv (n+r:ℕ)-Gr.dv (((n+r:ℕ):ℤ)-1)) else 0)=0 := by
          apply Finset.sum_eq_zero
          intro r hr
          rw [ite_eq_right (show ¬k  ≤  r from by have := Finset.mem_range.mp hr; omega)]
        rw [hz,zero_add,he',ite_eq_left le_rfl]
        have h₁ : ((n+(m+1):ℕ):ℤ)-1 = ((n+m:ℕ):ℤ) := by omega
        rw [h₁]
        by_cases h0 : m=0
        · simp [h0]
        · rw [ite_eq_right h0,ite_eq_right h0]
  rw [htel m hk,he]
  by_cases h : k = 0
  · have hi : i=(n:ℤ) := by omega
    simp [h,hi]
  · have hi : i  ≠  (n:ℤ) := by omega
    simp [h,hi]

def absoluteMotionHom (n m : ℕ) : Gr ℝ →+* Gr ℝ :=
    (inverseCumulativeHom n m).comp (concatMotionForms n m)

theorem absoluteMotionHom_dv (n m : ℕ) (i : ℤ) (hm : 0  <  m) (hi : i ∈ chartAxes (n+m)) :
    absoluteMotionHom n m (Gr.dv i) =
      (if i  <  (n:ℤ) then Gr.dv i else if i=(n:ℤ) then 0 else Gr.dv (i-1)) -
      Gr.dv (((n+m:ℕ):ℤ)-1) := by
  have hi' := Finset.mem_Ico.mp hi
  unfold absoluteMotionHom
  rw [RingHom.comp_apply,concatMotionForms_dv n m i hi'.1,map_sub]
  by_cases hn : i  <  (n:ℤ)
  · rw [ite_eq_right (show ¬((n:ℤ)  ≤  i  ∧  i  <  ((n+m:ℕ):ℤ)) by omega),inverseCumulativeHom_dv,
      ite_eq_right (show ¬((n:ℤ)  <  i  ∧  i  <  (n:ℤ)+(m:ℤ)) by omega),max_eq_right hn.le,
      inverseCumulativeHom_timeAxisSum n m _ le_rfl (by omega),ite_eq_left rfl,sub_zero,ite_eq_left hn]
  · rw [ite_eq_left (show (n:ℤ)  ≤  i  ∧  i  <  ((n+m:ℕ):ℤ) by omega),map_zero,max_eq_left (by omega),
      inverseCumulativeHom_timeAxisSum n m _ (by omega) hi'.2,ite_eq_right hn]
    split_ifs  <;> abel

theorem absoluteMotionHom_scalar (n m : ℕ) (a : ℝ) :
    absoluteMotionHom n m (Gr.scalar a) = Gr.scalar a := by
  simp [absoluteMotionHom,concatMotionForms_scalar,inverseCumulativeHom_scalar]

theorem absoluteTimeForm_concatMotion (n m : ℕ) (f : LocalForm) (v : ℤ → ℝ) :
    absoluteTimeForm n m (concatMotionPullback n m f) v =
      absoluteMotionHom n m (f (concatMotionCuts n m (shearCoordinates (inverseShears (cumulativeShears n m)) v))) := by
  rw [absoluteTimeForm,shearSequence_eval]
  rfl

theorem concatMotionCuts_formula (n m : ℕ) (v : ℤ → ℝ) (i : ℤ) (hi : 0  ≤  i) :
    concatMotionCuts n m v i =
      (if (n:ℤ)  ≤  i  ∧  i  <  ((n+m:ℕ):ℤ) then 0 else v i) -
        ∑ r ∈ Finset.range m, if i  ≤  ((n+r:ℕ):ℤ) then v (n+r:ℕ) else 0 := by
  induction m generalizing i with
  | zero => simp [concatMotionCuts]
  | succ m ih =>
    rw [concatMotionCuts,moveCuts,Finset.sum_range_succ]
    have hcur : concatMotionCuts n m v (n+m:ℕ) = v (n+m:ℕ) := by
      rw [ih _ (by omega),ite_eq_right (by simp)]
      have hsum : (∑ r ∈ Finset.range m, if ((n+m:ℕ):ℤ)  ≤  ((n+r:ℕ):ℤ) then v (n+r:ℕ) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro r hr
        rw [ite_eq_right (by have := Finset.mem_range.mp hr; omega)]
      rw [hsum,sub_zero]
    rw [hcur]
    by_cases he : i=((n+m:ℕ):ℤ)
    · subst i
      rw [ite_eq_left rfl,ite_eq_left (by omega),ite_eq_left le_rfl]
      have hsum : (∑ r ∈ Finset.range m, if ((n+m:ℕ):ℤ)  ≤  ((n+r:ℕ):ℤ) then v (n+r:ℕ) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro r hr
        rw [ite_eq_right (by have := Finset.mem_range.mp hr; omega)]
      rw [hsum,zero_add,zero_sub]
    · rw [ite_eq_right he]
      by_cases hS : i ∈ chartAxes (n+m)
      · rw [ite_eq_left hS,ih i hi,ite_eq_left (show i  ≤  ((n+m:ℕ):ℤ) by have := Finset.mem_Ico.mp hS; omega)]
        have hh : ((n:ℤ)  ≤  i  ∧  i  <  ((n+m:ℕ):ℤ)) ↔ ((n:ℤ)  ≤  i  ∧  i  <  ((n+(m+1):ℕ):ℤ)) := by omega
        by_cases h : (n:ℤ)  ≤  i  ∧  i  <  ((n+m:ℕ):ℤ)
        · rw [ite_eq_left h,ite_eq_left (hh.mp h)]; ring
        · rw [ite_eq_right h,ite_eq_right (fun h' => h (hh.mpr h'))]; ring
      · rw [ite_eq_right hS,ih i hi]
        have hS' : ¬((0:ℤ)  ≤  i  ∧  i  <  ((n+m:ℕ):ℤ)) := by simpa [chartAxes] using hS
        rw [ite_eq_right (show ¬((n:ℤ)  ≤  i  ∧  i  <  ((n+m:ℕ):ℤ)) by omega),
          ite_eq_right (show ¬((n:ℤ)  ≤  i  ∧  i  <  ((n+(m+1):ℕ):ℤ)) by omega),
          ite_eq_right (show ¬i  ≤  ((n+m:ℕ):ℤ) by omega),add_zero]

theorem inverseCumulativeCoordinates (n : ℤ) (m : ℕ) (v : ℤ → ℝ) (i : ℤ) :
    shearCoordinates (inverseShears (cumulativeShears n m)) v i =
      if n  <  i  ∧  i  <  n+(m:ℤ) then v i-v (i-1) else v i := by
  induction m using Nat.twoStepInduction generalizing v with
  | zero =>
    simp [inverseShears,cumulativeShears,shearCoordinates]
    intro h h'; omega
  | one =>
    simp [inverseShears,cumulativeShears,shearCoordinates]
  | more m _ ih =>
    rw [show inverseShears (cumulativeShears n (m+2)) =
      [(n+(m:ℤ)+1,n+(m:ℤ),-1)] ++ inverseShears (cumulativeShears n (m+1)) by
      simp [inverseShears,cumulativeShears],shearCoordinates_append]
    change shearCoordinates (inverseShears (cumulativeShears n (m+1))) (shearCuts (n+(m:ℤ)+1) (n+(m:ℤ)) (-1) v) i = _
    rw [ih]
    by_cases he : i=n+(m:ℤ)+1
    · subst i
      rw [ite_eq_right (show ¬(n  <  n+(m:ℤ)+1  ∧  n+(m:ℤ)+1  <  n+((m+1:ℕ):ℤ)) by omega),
        ite_eq_left (show n  <  n+(m:ℤ)+1  ∧  n+(m:ℤ)+1  <  n+((m+2:ℕ):ℤ) by omega)]
      simp [shearCuts,sub_eq_add_neg]
    · by_cases h : n  <  i  ∧  i  <  n+((m+1:ℕ):ℤ)
      · rw [ite_eq_left h,ite_eq_left (show n  <  i  ∧  i  <  n+((m+2:ℕ):ℤ) by omega)]
        simp [shearCuts,he,show i-1 ≠ n+(m:ℤ)+1 by omega]
      · rw [ite_eq_right h,ite_eq_right (show ¬(n  <  i  ∧  i  <  n+((m+2:ℕ):ℤ)) by omega)]
        simp [shearCuts,he]

theorem inverseCumulativeCoordinates_sum (n m : ℕ) (v : ℤ → ℝ) (i : ℤ)
    (hn : (n:ℤ) ≤ i) (hm : i < ((n+m:ℕ):ℤ)) :
    (∑ r ∈ Finset.range m, if i ≤ ((n+r:ℕ):ℤ) then shearCoordinates (inverseShears (cumulativeShears n m)) v (n+r:ℕ) else 0) =
      v (((n+m:ℕ):ℤ)-1) - (if i=(n:ℤ) then 0 else v (i-1)) := by
  let k := (i-(n:ℤ)).toNat
  have hk : k < m := by dsimp [k]; omega
  have he : ((n+k:ℕ):ℤ)=i := by dsimp [k]; omega
  have hr (r : ℕ) (hr : r < m) :
      (if i ≤ ((n+r:ℕ):ℤ) then shearCoordinates (inverseShears (cumulativeShears n m)) v (n+r:ℕ) else 0) =
        if k ≤ r then (if r=0 then v (n:ℤ) else v (n+r:ℕ)-v (((n+r:ℕ):ℤ)-1)) else 0 := by
    by_cases h : k ≤ r
    · rw [ite_eq_left h,ite_eq_left (show i ≤ ((n+r:ℕ):ℤ) by omega),inverseCumulativeCoordinates]
      by_cases h0 : r=0
      · subst r; simp
      · rw [ite_eq_right h0,ite_eq_left (show (n:ℤ) < ((n+r:ℕ):ℤ)  ∧  ((n+r:ℕ):ℤ) < (n:ℤ)+(m:ℤ) by omega)]
    · rw [ite_eq_right h,ite_eq_right (show ¬i ≤ ((n+r:ℕ):ℤ) by omega)]
  rw [Finset.sum_congr rfl (fun r hr' => hr r (Finset.mem_range.mp hr'))]
  have htel (m : ℕ) (hm : k < m) :
      (∑ r ∈ Finset.range m, if k ≤ r then (if r=0 then v (n:ℤ) else v (n+r:ℕ)-v (((n+r:ℕ):ℤ)-1)) else 0) =
        v (((n+m:ℕ):ℤ)-1) - (if k=0 then 0 else v (((n+k:ℕ):ℤ)-1)) := by
    induction m with
    | zero => omega
    | succ m ih =>
      rw [Finset.sum_range_succ]
      by_cases hm' : k < m
      · rw [ih hm',ite_eq_left (show k ≤ m by omega),ite_eq_right (show m ≠ 0 by omega)]
        have h₁ : ((n+(m+1):ℕ):ℤ)-1 = ((n+m:ℕ):ℤ) := by omega
        rw [h₁]; ring
      · have he' : k=m := by omega
        have hz : (∑ r ∈ Finset.range m, if k ≤ r then (if r=0 then v (n:ℤ) else v (n+r:ℕ)-v (((n+r:ℕ):ℤ)-1)) else 0)=0 := by
          apply Finset.sum_eq_zero
          intro r hr
          rw [ite_eq_right (show ¬k ≤ r from by have := Finset.mem_range.mp hr; omega)]
        rw [hz,zero_add,he',ite_eq_left le_rfl]
        have h₁ : ((n+(m+1):ℕ):ℤ)-1 = ((n+m:ℕ):ℤ) := by omega
        rw [h₁]
        by_cases h0 : m=0
        · simp [h0]
        · rw [ite_eq_right h0,ite_eq_right h0]
  rw [htel m hk,he]
  by_cases h : k=0
  · have hi : i=(n:ℤ) := by omega
    simp [h,hi]
  · have hi : i ≠ (n:ℤ) := by omega
    simp [h,hi]

theorem absoluteMotionCuts_formula (n m : ℕ) (v : ℤ → ℝ) (i : ℤ) (hm : 0  <  m)
    (hi : i ∈ chartAxes (n+m)) :
    concatMotionCuts n m (shearCoordinates (inverseShears (cumulativeShears n m)) v) i =
      (if i  <  (n:ℤ) then v i else if i=(n:ℤ) then 0 else v (i-1)) - v (((n+m:ℕ):ℤ)-1) := by
  have hi' := Finset.mem_Ico.mp hi
  rw [concatMotionCuts_formula n m _ i hi'.1]
  by_cases hn : i  <  (n:ℤ)
  · rw [ite_eq_right (show ¬((n:ℤ) ≤ i  ∧  i < ((n+m:ℕ):ℤ)) by omega),inverseCumulativeCoordinates,
      ite_eq_right (show ¬((n:ℤ) < i  ∧  i < (n:ℤ)+(m:ℤ)) by omega),ite_eq_left hn]
    have he : (∑ r ∈ Finset.range m, if i ≤ ((n+r:ℕ):ℤ) then shearCoordinates (inverseShears (cumulativeShears n m)) v (n+r:ℕ) else 0) =
      ∑ r ∈ Finset.range m, if (n:ℤ) ≤ ((n+r:ℕ):ℤ) then shearCoordinates (inverseShears (cumulativeShears n m)) v (n+r:ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      rw [ite_eq_left (by omega),ite_eq_left (by omega)]
    rw [he,inverseCumulativeCoordinates_sum n m v _ le_rfl (by omega),ite_eq_left rfl,sub_zero]
  · rw [ite_eq_left (show (n:ℤ) ≤ i  ∧  i < ((n+m:ℕ):ℤ) by omega),
      inverseCumulativeCoordinates_sum n m v i (by omega) hi'.2,ite_eq_right hn]
    split_ifs  <;> ring

end Novikov.PathCalculus
