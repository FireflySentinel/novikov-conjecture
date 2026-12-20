module

public import Novikov.SlotEvaluation

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Novikov.IntegratedWords Novikov.Formal Novikov.Formal.Ser MeasureTheory
open scoped BigOperators

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

local instance instNormedAlgebraRealCutWordEvaluation : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

omit [CompleteSpace A] in
theorem evaluateIntegratedWord_scalar {m : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (q : IntegratedWord m) (a : ℝ) (x y : ChartTestValue G) (h : G) :
    evaluateIntegratedWord C α p {q with multiplier := fun u=> a*q.multiplier u} x y h =
      a • evaluateIntegratedWord C α p q x y h := by
  unfold evaluateIntegratedWord
  have he (u : Times m) : ∑' g : Fin (m+1)→G, evaluateTerm C α p {q with multiplier := fun u=>a*q.multiplier u} u g x y h =
      ∑' g : Fin (m+1)→G,evaluateTerm C α p q u g x y h := rfl
  simp_rw [he]
  simp only [Complex.ofReal_mul,mul_smul]
  rw [integral_smul]
  rfl

def evalCutWord (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (r : ℝ×OperatorWord) (x y : ChartTestValue G) (h : G) : A :=
  r.1 • evaluateIntegratedWord C α p (cutoffIntegratedWord r.2 rfl) x y h

def evalDerivCutWord (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (r : ℝ×OperatorWord) (x y : ChartTestValue G) (h : G) : A :=
  r.1 • evaluateIntegratedWord C α p (cutoffDerivativeWord r.2 rfl) x y h

omit [CompleteSpace A] in
theorem evalCutWord_eq {m : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (r : ℝ×OperatorWord) (hr : wordIntervals r.2=m) (x y : ChartTestValue G) (h : G) :
    evalCutWord C α p r x y h = r.1 • evaluateIntegratedWord C α p (cutoffIntegratedWord r.2 hr) x y h := by subst m; rfl

omit [CompleteSpace A] in
theorem evalDerivCutWord_eq {m : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (r : ℝ×OperatorWord) (hr : wordIntervals r.2=m) (x y : ChartTestValue G) (h : G) :
    evalDerivCutWord C α p r x y h = r.1 • evaluateIntegratedWord C α p (cutoffDerivativeWord r.2 hr) x y h := by subst m; rfl

omit [CompleteSpace A] in
theorem evaluate_d0DerivativeWord {m : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (q : IntegratedWord m) (r : {r // r∈signedReplacements d0Replacement q.word})
    (x y : ChartTestValue G) (h : G) :
    evaluateIntegratedWord C α p (d0DerivativeWord q r) x y h =
      q.multiplier 0 • evalCutWord C α p r.1 x y h := by
  have hr : wordIntervals r.1.2=m := (d0DerivativeWord q r).length_eq
  rw [evalCutWord_eq C α p r.1 hr]
  rw [← mul_smul,← evaluateIntegratedWord_scalar]
  rfl

omit [CompleteSpace A] in
theorem evaluate_d1DerivativeWord {m : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (q : IntegratedWord (m+1)) (r : {r // r∈signedReplacements d1Replacement q.word})
    (x y : ChartTestValue G) (h : G) :
    evaluateIntegratedWord C α p (d1DerivativeWord q r) x y h =
      q.multiplier 0 • evalCutWord C α p r.1 x y h := by
  have hr : wordIntervals r.1.2=m := (d1DerivativeWord q r).length_eq
  rw [evalCutWord_eq C α p r.1 hr]
  rw [← mul_smul,← evaluateIntegratedWord_scalar]
  rfl

omit [CompleteSpace A] in
theorem evaluate_derivativeErrorWord {m : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (q : IntegratedWord m) (r : {r // r∈replacements q.word})
    (x y : ChartTestValue G) (h : G) :
    evaluateIntegratedWord C α p (derivativeErrorWord q r) x y h =
      q.multiplier 0 • evalDerivCutWord C α p r.1 x y h := by
  have hr : wordIntervals r.1.2=m := (derivativeErrorWord q r).length_eq
  rw [evalDerivCutWord_eq C α p r.1 hr]
  rw [← mul_smul,← evaluateIntegratedWord_scalar]
  rfl

omit [CompleteSpace A] in
theorem evaluate_cutoff_canonical {m : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (w : OperatorWord) (hw : wordIntervals w=m) (x y : ChartTestValue G) (h : G) :
    evaluateIntegratedWord C α p (cutoffIntegratedWord w hw) x y h =
      evaluateIntegratedWord C α p (cutoffIntegratedWord w rfl) x y h := by subst m; rfl

omit [CompleteSpace A] in
theorem evaluate_derivCutoff_canonical {m : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (w : OperatorWord) (hw : wordIntervals w=m) (x y : ChartTestValue G) (h : G) :
    evaluateIntegratedWord C α p (cutoffDerivativeWord w hw) x y h =
      evaluateIntegratedWord C α p (cutoffDerivativeWord w rfl) x y h := by subst m; rfl

variable [Countable G]

def slotNormalValue (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (a : WordSlot) (x y : ChartTestValue G) (h : G) : A :=
  ((a.replace d0Replacement).map fun r => evalCutWord C α p r x y h).sum +
  ((a.replace d1Replacement).map fun r => evalCutWord C α p r x y h).sum +
  ((a.replace (fun q => (replacement q).map (fun r => (r.1,[r.2])))).map fun r => evalDerivCutWord C α p r x y h).sum

omit [CompleteSpace A] [Countable G] in
theorem slotNormalValue_H (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (a : WordSlot) (ha : a.letter.kind=.H) (x y : ChartTestValue G) (h : G) :
    slotNormalValue C α p a x y h =
      a.sign • (evaluateIntegratedWord C α p (cutoffIntegratedWord (slotIntervalWord a .Y) rfl) x y h -
        evaluateIntegratedWord C α p (cutoffIntegratedWord (a.leftWord++a.rightWord) rfl) x y h -
        evaluateIntegratedWord C α p (cutoffDerivativeWord (slotIntervalWord a .K) rfl) x y h) := by
  have hY : a.replace d0Replacement = [(a.sign,slotIntervalWord a .Y)] := by
    simp [WordSlot.replace,d0Replacement,ha,slotIntervalWord,intervalOperatorKind]
  have hE : a.replace d1Replacement = [(-a.sign,a.leftWord++a.rightWord)] := by simp [WordSlot.replace,d1Replacement,ha]
  have hK : a.replace (fun q => (replacement q).map (fun r => (r.1,[r.2]))) = [(-a.sign,slotIntervalWord a .K)] := by
    simp [WordSlot.replace,replacement,ha,slotIntervalWord,intervalOperatorKind]
  rw [slotNormalValue,hY,hE,hK]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,evalCutWord,evalDerivCutWord]
  have hcalc (c : ℝ) (u v w : A) : c•u+(-c)•v+(-c)•w = c•(u-v-w) := by module
  exact hcalc _ _ _ _


omit [CompleteSpace A] [Countable G] in
theorem slotNormalValue_Y (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (a : WordSlot) (ha : a.letter.kind=.Y) (x y : ChartTestValue G) (h : G) :
    let q := fun (k : Side) (b : Bool) => cutoffIntegratedWord (slotCurvatureWord a k b) rfl
    slotNormalValue C α p a x y h =
      a.sign • ((evaluateIntegratedWord C α p (q .x true) x y h-evaluateIntegratedWord C α p (q .x false) x y h)+
        (evaluateIntegratedWord C α p (q .y true) x y h-evaluateIntegratedWord C α p (q .y false) x y h)+
        ((if a.letter.side=.x then -1 else 1) : ℝ) • evaluateIntegratedWord C α p (cutoffDerivativeWord (slotIntervalWord a .L) rfl) x y h) := by
  dsimp only
  let c : ℝ := if a.letter.side=.x then -1 else 1
  have hY : a.replace d0Replacement = [(a.sign,slotCurvatureWord a .x true),(-a.sign,slotCurvatureWord a .x false),
      (a.sign,slotCurvatureWord a .y true),(-a.sign,slotCurvatureWord a .y false)] := by
    simp [WordSlot.replace,d0Replacement,ha,slotCurvatureWord]
  have hE : a.replace d1Replacement = [] := by simp [WordSlot.replace,d1Replacement,ha]
  have hL : a.replace (fun q => (replacement q).map (fun r => (r.1,[r.2]))) = [(a.sign*c,slotIntervalWord a .L)] := by
    simp [WordSlot.replace,replacement,ha,slotIntervalWord,intervalOperatorKind,c]
  rw [slotNormalValue,hY,hE,hL]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,evalCutWord,evalDerivCutWord]
  have hcalc (r c : ℝ) (u v w z t : A) : r•u+((-r)•v+(r•w+(-r)•z))+(r*c)•t =
      r•((u-v)+(w-z)+c•t) := by module
  exact hcalc _ _ _ _ _ _ _


omit [CompleteSpace A] [Countable G] in
theorem slotFiber_O_zero {m : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (a : WordSlot) (ha : a.letter.kind=.O) (g : Fin (m+1)→G) (x y : ChartTestValue G) (h : G) :
    slotFiber C α p a g x y h=0 := by
  simp [slotFiber,slotBracketAux,timedOf,ha,localExpandedBracket,smoothBracketValue]

theorem slotFiber_sum (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (hp : p*p=p)
    (a : WordSlot) (ha : a.letter.kind=.H ∨ a.letter.kind=.Y ∨ a.letter.kind=.O)
    (hl : noDifferentialWord a.leftWord) (hr : noDifferentialWord a.rightWord)
    {m : ℕ} (hm : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=m)
    (x y : ChartTestValue G) (h : G) :
    Summable (fun g : Fin (m+1)→G => slotFiber (R.connection τ) α p a g x y h) ∧
      (∑' g : Fin (m+1)→G,slotFiber (R.connection τ) α p a g x y h) =
        slotNormalValue (R.connection τ) α p a x y h := by
  rcases ha with ha|ha|ha
  · have hpos : 0 < m := by
      rw [wordIntervals_append,wordIntervals_append,show wordIntervals [a.letter]=1 from by simp [wordIntervals,ha,OperatorKind.intervalCount]] at hm
      omega
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    obtain ⟨hs,he⟩ := slotFiber_H_sum R τ α p hp a ha hm hl hr x y h
    refine ⟨hs,?_⟩
    rw [he,slotNormalValue_H _ _ _ a ha]
    simp only [evaluate_cutoff_canonical,evaluate_derivCutoff_canonical]
  · have hpos : 0 < m := by
      rw [wordIntervals_append,wordIntervals_append,show wordIntervals [a.letter]=1 from by simp [wordIntervals,ha,OperatorKind.intervalCount]] at hm
      omega
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    obtain ⟨hs,he⟩ := slotFiber_Y_sum R τ α p a ha hm hl hr x y h
    refine ⟨hs,?_⟩
    rw [he,slotNormalValue_Y _ _ _ a ha]
    simp only [evaluate_cutoff_canonical,evaluate_derivCutoff_canonical]
  · simp_rw [slotFiber_O_zero _ _ _ a ha]
    simp [slotNormalValue,WordSlot.replace,d0Replacement,d1Replacement,replacement,ha]

end Novikov.PathCalculus
