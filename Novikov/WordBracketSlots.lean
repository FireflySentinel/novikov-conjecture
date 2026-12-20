module

public import Novikov.WordSlots

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Novikov.IntegratedWords
open scoped NNReal

variable {G : Type*} [Group G]

theorem expandedWordBracket_append (C : ChartConnection G) (s : Side)
    (p q u v : List (ExpandedOperator G)) (x y : ChartTestValue G) (f g : SmoothChart G) :
    expandedWordBracket C s p q x y f g (u++v) =
      expandedWordBracket C s p (v++q) x y f g u +
      expandedWordSign u * expandedWordBracket C s (p++u) q x y f g v := by
  induction u generalizing p with
  | nil => simp [expandedWordBracket,expandedWordSign]
  | cons a u ih =>
    simp only [List.cons_append,expandedWordBracket,ih,expandedWordSign,List.map_cons,List.prod_cons,List.append_assoc,List.nil_append]
    ring

def afterLetter {G : Type*} (a : OperatorLetter) (g : G) : List (ExpandedOperator G) :=
  if a.kind.intervalCount=1 then [.translation g] else []

theorem expandedOf_eq {G : Type*} (g : G) (a : OperatorLetter) (u : ℝ≥0) :
    expandedOf g a u = .letter (timedOf a u) :: afterLetter a g := by
  rcases a with ⟨k,s⟩; cases k <;> rfl

theorem expandedOf_sign {G : Type*} (g : G) (a : OperatorLetter) (u : ℝ≥0) :
    expandedWordSign (expandedOf g a u) = Novikov.IntegratedWords.paritySign a := by
  rcases a with ⟨k,s⟩
  cases k <;> simp [expandedOf,timedOf,expandedWordSign,ExpandedOperator.sign,TimedOperator.odd,Novikov.IntegratedWords.paritySign]

theorem expandedWordBracket_of (C : ChartConnection G) (s : Side) (p q : List (ExpandedOperator G))
    (a : OperatorLetter) (u : ℝ≥0) (b : G) (x y : ChartTestValue G) (f g : SmoothChart G) :
    expandedWordBracket C s p q x y f g (expandedOf b a u) =
      localExpandedBracket C s p (afterLetter a b++q) (.letter (timedOf a u)) x y f g := by
  rw [expandedOf_eq,expandedWordBracket]
  rcases a with ⟨k,t⟩
  cases k <;> simp [afterLetter,OperatorKind.intervalCount,expandedWordBracket,localExpandedBracket]

def slotBracketAux (C : ChartConnection G) (s : Side) (p q : List (ExpandedOperator G))
    (u : ℕ→ℝ≥0) (b : ℕ→G) (i j : ℕ) (x y : ChartTestValue G) (f g : SmoothChart G)
    (a : WordSlot) : ℝ :=
  let k := wordIntervals a.leftWord
  let l := a.letter.kind.intervalCount
  a.sign * localExpandedBracket C s (p++expandAssignedAux u b a.leftWord i j)
    (afterLetter a.letter (b (j+k)) ++ expandAssignedAux u b a.rightWord (i+k+l) (j+k+l) ++ q)
    (.letter (timedOf a.letter (u (i+k)))) x y f g

theorem slotBracketAux_prepend (C : ChartConnection G) (s : Side) (p q : List (ExpandedOperator G))
    (u : ℕ→ℝ≥0) (b : ℕ→G) (i j : ℕ) (x y : ChartTestValue G) (f g : SmoothChart G)
    (a : OperatorLetter) (z : WordSlot) :
    slotBracketAux C s p q u b i j x y f g (z.prepend a) =
      Novikov.IntegratedWords.paritySign a * slotBracketAux C s (p++expandedOf (b j) a (u i)) q u b
        (i+a.kind.intervalCount) (j+a.kind.intervalCount) x y f g z := by
  unfold slotBracketAux WordSlot.prepend
  simp only [show wordIntervals (a::z.leftWord)=a.kind.intervalCount+wordIntervals z.leftWord from rfl,
    expandAssignedAux_cons,List.append_assoc,Nat.add_assoc,mul_assoc]

theorem expandedWordBracket_slots (C : ChartConnection G) (s : Side) (p q : List (ExpandedOperator G))
    (u : ℕ→ℝ≥0) (b : ℕ→G) (w : OperatorWord) (i j : ℕ) (x y : ChartTestValue G) (f g : SmoothChart G) :
    expandedWordBracket C s p q x y f g (expandAssignedAux u b w i j) =
      ((wordSlots w).map (slotBracketAux C s p q u b i j x y f g)).sum := by
  induction w generalizing i j p with
  | nil => rfl
  | cons a w ih =>
    rw [expandAssignedAux_cons,expandedWordBracket_append,expandedWordBracket_of,expandedOf_sign,ih]
    simp only [wordSlots,List.map_cons,List.sum_cons,List.map_map,Function.comp_def,slotBracketAux_prepend]
    rw [List.sum_map_mul_left]
    simp [slotBracketAux,wordIntervals,expandAssignedAux,timeAssignmentAux,expandWordAux,List.append_assoc]

end Novikov.PathCalculus
