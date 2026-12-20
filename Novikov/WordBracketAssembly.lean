module

public import Novikov.CutWordEvaluation

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Novikov.IntegratedWords Novikov.Formal Novikov.Formal.Ser MeasureTheory
open scoped BigOperators NNReal

variable {G : Type*} [Group G]

omit [Group G] in
theorem expandedWordSign_append (p q : List (ExpandedOperator G)) :
    expandedWordSign (p++q) = expandedWordSign p*expandedWordSign q := by simp [expandedWordSign]

theorem paritySign_operatorSign (a : OperatorLetter) : Novikov.IntegratedWords.paritySign a=operatorSign a := by rcases a with ⟨k,s⟩; cases k <;> rfl

omit [Group G] in
theorem expandedAssigned_sign (u : ℕ→ℝ≥0) (g : ℕ→G) (w : OperatorWord) (i j : ℕ) :
    expandedWordSign (expandAssignedAux u g w i j) = operatorWordSign w := by
  induction w generalizing i j with
  | nil => rfl
  | cons a w ih =>
    rw [expandAssignedAux_cons,expandedWordSign_append,expandedOf_sign,ih,paritySign_operatorSign]
    rfl

theorem actual_wordBracket_slots {m : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (s : Side)
    (w : OperatorWord) (u : Times m) (b : Fin (m+1)→G) (x y : ChartTestValue G) :
    let C := R.connection τ
    let f : SmoothChart G := ⟨x.form.charts,x.form.smooth⟩
    let g : SmoothChart G := ⟨y.form.charts,y.form.smooth⟩
    wordScalar C (⟨.D,s⟩::w) u b x y - operatorWordSign w*wordScalar C (w++[⟨.D,s⟩]) u b x y =
      ((wordSlots w).map (slotBracketAux C s [.translation (b 0)] [] (timeFunction u) (incrementFunction b) 0 1 x y f g)).sum := by
  dsimp only
  let C := R.connection τ
  let f : SmoothChart G := ⟨x.form.charts,x.form.smooth⟩
  let g : SmoothChart G := ⟨y.form.charts,y.form.smooth⟩
  let W := expandAssignedAux (timeFunction u) (incrementFunction b) w 0 1
  have h := actual_expandedWordBracket R τ s [.translation (b 0)] [] W x y f g
  have he := expandedWordBracket_slots C s [.translation (b 0)] [] (timeFunction u) (incrementFunction b) w 0 1 x y f g
  change expandedWordBracket C s [.translation (b 0)] [] x y f g W = _ at he
  rw [← he,← h]
  have hsign : expandedWordSign W = operatorWordSign w := expandedAssigned_sign _ _ _ _ _
  rw [hsign]
  have hleft : wordScalar C (⟨.D,s⟩::w) u b x y =
      expandedPairValue C ([.translation (b 0)]++[.letter (.differential s)]++W++[]) x y f g := by
    rw [wordScalar,expandedWord_eq,expandAssignedAux_cons]
    simp only [expandedOf,OperatorKind.intervalCount,Nat.add_zero,List.append_nil,List.cons_append,List.nil_append]
    rfl
  have hright : wordScalar C (w++[⟨.D,s⟩]) u b x y =
      expandedPairValue C ([.translation (b 0)]++W++[.letter (.differential s)]++[]) x y f g := by
    rw [wordScalar,expandedWord_eq,expandAssignedAux_append]
    simp only [expandAssignedAux_cons,expandedOf,OperatorKind.intervalCount,Nat.add_zero,List.append_nil,List.cons_append,List.nil_append]
    rfl
  rw [hleft,hright]

theorem actual_totalWordBracket_slots {m : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (w : OperatorWord) (u : Times m) (b : Fin (m+1)→G) (x y : ChartTestValue G) :
    let C := R.connection τ
    let f : SmoothChart G := ⟨x.form.charts,x.form.smooth⟩
    let g : SmoothChart G := ⟨y.form.charts,y.form.smooth⟩
    (wordScalar C (⟨.D,.x⟩::w) u b x y - operatorWordSign w*wordScalar C (w++[⟨.D,.x⟩]) u b x y) +
    (wordScalar C (⟨.D,.y⟩::w) u b x y - operatorWordSign w*wordScalar C (w++[⟨.D,.y⟩]) u b x y) =
    ((wordSlots w).map fun a => slotBracketAux C .x [.translation (b 0)] [] (timeFunction u) (incrementFunction b) 0 1 x y f g a +
      slotBracketAux C .y [.translation (b 0)] [] (timeFunction u) (incrementFunction b) 0 1 x y f g a).sum := by
  dsimp only
  rw [actual_wordBracket_slots R τ .x,actual_wordBracket_slots R τ .y]
  exact (List.sum_map_add ..).symm

theorem cutoff_totalWordBracket_integral {m : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (w : OperatorWord) (b : Fin (m+1)→G) (x y : ChartTestValue G) :
    let C := R.connection τ
    let f : SmoothChart G := ⟨x.form.charts,x.form.smooth⟩
    let g : SmoothChart G := ⟨y.form.charts,y.form.smooth⟩
    (∫ u in orthant m, cutoff (totalTime u)*((wordScalar C (⟨.D,.x⟩::w) u b x y - operatorWordSign w*wordScalar C (w++[⟨.D,.x⟩]) u b x y) +
      (wordScalar C (⟨.D,.y⟩::w) u b x y - operatorWordSign w*wordScalar C (w++[⟨.D,.y⟩]) u b x y))) =
      ((wordSlots w).map fun a => ∫ u in orthant m, cutoff (totalTime u)*
      (slotBracketAux C .x [.translation (b 0)] [] (timeFunction u) (incrementFunction b) 0 1 x y f g a +
       slotBracketAux C .y [.translation (b 0)] [] (timeFunction u) (incrementFunction b) 0 1 x y f g a)).sum := by
  dsimp only
  let C := R.connection τ
  let f : SmoothChart G := ⟨x.form.charts,x.form.smooth⟩
  let g : SmoothChart G := ⟨y.form.charts,y.form.smooth⟩
  let F := fun a (u : Times m) => cutoff (totalTime u)*
    (slotBracketAux C .x [.translation (b 0)] [] (timeFunction u) (incrementFunction b) 0 1 x y f g a +
     slotBracketAux C .y [.translation (b 0)] [] (timeFunction u) (incrementFunction b) 0 1 x y f g a)
  have hF (a : WordSlot) : IntegrableOn (F a) (orthant m) := by
    have h₁ := cutoff_slotBracket_integrable R τ .x a b x y
    have h₂ := cutoff_slotBracket_integrable R τ .y a b x y
    refine IntegrableOn.congr_fun (h₁.add h₂) ?_ (orthant_measurable m)
    intro u hu
    change cutoff (totalTime u)*slotBracketAux C .x [.translation (b 0)] [] (timeFunction u) (incrementFunction b) 0 1 x y f g a +
      cutoff (totalTime u)*slotBracketAux C .y [.translation (b 0)] [] (timeFunction u) (incrementFunction b) 0 1 x y f g a = F a u
    unfold F
    ring
  have hsum (L : List WordSlot) :
      IntegrableOn (fun u => (L.map fun a=>F a u).sum) (orthant m) ∧
      (∫ u in orthant m,(L.map fun a=>F a u).sum)=(L.map fun a=>∫ u in orthant m,F a u).sum := by
    induction L with
    | nil => simp
    | cons a L ih =>
      constructor
      · exact (hF a).add ih.1
      · simp only [List.map_cons,List.sum_cons]
        rw [integral_add (hF a) ih.1,ih.2]
  have hEq (u : Times m) : cutoff (totalTime u)*((wordScalar C (⟨.D,.x⟩::w) u b x y - operatorWordSign w*wordScalar C (w++[⟨.D,.x⟩]) u b x y) +
      (wordScalar C (⟨.D,.y⟩::w) u b x y - operatorWordSign w*wordScalar C (w++[⟨.D,.y⟩]) u b x y)) =
      ((wordSlots w).map fun a=>F a u).sum := by
    rw [actual_totalWordBracket_slots R τ w u b x y]
    change cutoff (totalTime u) * ((wordSlots w).map fun a=>slotBracketAux C .x [.translation (b 0)] [] (timeFunction u) (incrementFunction b) 0 1 x y f g a + slotBracketAux C .y [.translation (b 0)] [] (timeFunction u) (incrementFunction b) 0 1 x y f g a).sum = _
    exact (List.sum_map_mul_left ..).symm
  have he := funext hEq
  rw [he]
  exact (hsum (wordSlots w)).2

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

local instance instNormedAlgebraRealWordBracketAssembly : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

def totalBracketFiber {m : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (w : OperatorWord) (b : Fin (m+1)→G) (x y : ChartTestValue G) (h : G) : A :=
  (((∫ u in orthant m, cutoff (totalTime u)*((wordScalar C (⟨.D,.x⟩::w) u b x y - operatorWordSign w*wordScalar C (w++[⟨.D,.x⟩]) u b x y) +
    (wordScalar C (⟨.D,.y⟩::w) u b x y - operatorWordSign w*wordScalar C (w++[⟨.D,.y⟩]) u b x y))):ℝ):ℂ) • coefficientAt α p (List.ofFn b) h

omit [CompleteSpace A] in
theorem totalBracketFiber_slots {m : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (w : OperatorWord) (b : Fin (m+1)→G) (x y : ChartTestValue G) (h : G) :
    totalBracketFiber (R.connection τ) α p w b x y h =
      ((wordSlots w).map fun a=>slotFiber (R.connection τ) α p a b x y h).sum := by
  unfold totalBracketFiber
  rw [cutoff_totalWordBracket_integral R τ w b x y]
  generalize wordSlots w = L
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons,Complex.ofReal_add,add_smul,ih]
    rfl

omit [CompleteSpace A] in
theorem slotNormalValue_sum (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (w : OperatorWord) (x y : ChartTestValue G) (h : G) :
    ((wordSlots w).map fun a=>slotNormalValue C α p a x y h).sum =
      ((signedReplacements d0Replacement w).map fun r=>evalCutWord C α p r x y h).sum +
      ((signedReplacements d1Replacement w).map fun r=>evalCutWord C α p r x y h).sum +
      ((replacements w).map fun r=>evalDerivCutWord C α p r x y h).sum := by
  rw [← wordSlots_replace,← wordSlots_replace,replacements_eq_slots]
  generalize wordSlots w = L
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons,List.sum_cons,ih,slotNormalValue]
    simp only [List.flatMap_cons,List.map_append,List.sum_append]
    abel

variable [Countable G]

theorem totalBracketFiber_sum {m : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (hp : p*p=p)
    (w : OperatorWord) (hw : ∀ a∈w,a.kind=.H ∨ a.kind=.Y ∨ a.kind=.O) (hm : wordIntervals w=m)
    (x y : ChartTestValue G) (h : G) :
    let C := R.connection τ
    Summable (fun b : Fin (m+1)→G => totalBracketFiber C α p w b x y h) ∧
      (∑' b : Fin (m+1)→G,totalBracketFiber C α p w b x y h) =
      ((signedReplacements d0Replacement w).map fun r=>evalCutWord C α p r x y h).sum +
      ((signedReplacements d1Replacement w).map fun r=>evalCutWord C α p r x y h).sum +
      ((replacements w).map fun r=>evalDerivCutWord C α p r x y h).sum := by
  dsimp only
  let C := R.connection τ
  have hslot (a : WordSlot) (ha : a∈wordSlots w) :
      Summable (fun g : Fin (m+1)→G=>slotFiber C α p a g x y h) ∧
      (∑' g : Fin (m+1)→G,slotFiber C α p a g x y h)=slotNormalValue C α p a x y h := by
    have he := wordSlots_word w a ha
    have hh : a.letter∈w := by rw [← he]; simp
    have hl : noDifferentialWord a.leftWord := by
      intro b hb hD
      have hb' : b∈w := by rw [← he]; simp [hb]
      have hh := hw b hb'
      rw [hD] at hh
      simp at hh
    have hr : noDifferentialWord a.rightWord := by
      intro b hb hD
      have hb' : b∈w := by rw [← he]; simp [hb]
      have hh := hw b hb'
      rw [hD] at hh
      simp at hh
    have hn : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=m := by
      rw [show a.leftWord++[a.letter]++a.rightWord=a.leftWord++a.letter::a.rightWord from by simp,he,hm]
    exact slotFiber_sum R τ α p hp a (hw a.letter hh) hl hr hn x y h
  have hl (L : List WordSlot) (hL : ∀ a∈L,a∈wordSlots w) :
      Summable (fun g : Fin (m+1)→G => (L.map fun a=>slotFiber C α p a g x y h).sum) ∧
      (∑' g : Fin (m+1)→G,(L.map fun a=>slotFiber C α p a g x y h).sum) =
        (L.map fun a=>slotNormalValue C α p a x y h).sum := by
    induction L with
    | nil => simp
    | cons a L ih =>
      obtain ⟨h₁,h₂⟩ := hslot a (hL a (by simp))
      obtain ⟨h₃,h₄⟩ := ih (fun b hb=>hL b (by simp [hb]))
      refine ⟨h₁.add h₃,?_⟩
      simp only [List.map_cons,List.sum_cons]
      rw [h₁.tsum_add h₃,h₂,h₄]
  obtain ⟨hs,he⟩ := hl (wordSlots w) (fun _ h=>h)
  simp_rw [totalBracketFiber_slots R τ α p w] at *
  rw [← slotNormalValue_sum]
  exact ⟨hs,he⟩

end Novikov.PathCalculus
