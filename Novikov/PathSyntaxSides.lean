module

public import Novikov.ExpandedTime
public import Novikov.PathGradedTrace

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open ScalarStep IntegratedWords
open scoped NNReal

variable {G : Type*} [Group G]

omit [Group G] in
theorem letters_append (l r : List (ScalarStep G)) : letters (l++r)=letters l++letters r := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [letters,ih]

omit [Group G] in
theorem outer_append (l r : List (ScalarStep G)) : outer (l++r)=outer l+outer r := by
  induction l with
  | nil => simp [outer]
  | cons a l ih => cases a <;> simp [outer,ih,Nat.add_comm,Nat.add_left_comm]

omit [Group G] in
theorem letters_reverse (l : List (ScalarStep G)) : letters l.reverse=(letters l).reverse := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [letters_append,letters,ih]

omit [Group G] in
theorem outer_reverse (l : List (ScalarStep G)) : outer l.reverse=outer l := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [outer_append,outer,ih]

omit [Group G] in
theorem traceFactorWeight_reverse (l : List (SingleLetter G)) : traceFactorWeight l.reverse=traceFactorWeight l := by
  simp [traceFactorWeight,List.map_reverse]

omit [Group G] in
theorem intervalNumber_reverse (l : List (SingleLetter G)) : intervalNumber l.reverse=intervalNumber l := by
  have he (w z : List (SingleLetter G)) : intervalNumber (w++z)=intervalNumber w+intervalNumber z := by
    induction w with
    | nil => simp [intervalNumber]
    | cons b w ih => cases b <;> simp [intervalNumber,ih,Nat.add_comm,Nat.add_left_comm]
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons,he,ih]
    cases a <;> simp [intervalNumber,Nat.add_comm]

def timedWeight (w : TimedWord) : ℕ := (w.map fun a=>(Atom.mk a 0).kind.weight).sum

def timedExceptions (w : TimedWord) : ℕ := (w.map fun a=>(Atom.mk a 0).kind.exceptional).sum

theorem side_weights (w : List (ExpandedOperator G)) :
    traceFactorWeight (letters (program .x w)) + traceFactorWeight (letters (program .y w)) +
      outer (program .x w) + outer (program .y w) = timedWeight (w.filterMap ExpandedOperator.timed) := by
  simp only [program,ite_true,show Side.y ≠ Side.x from by decide,ite_false,List.map_reverse,letters_reverse,outer_reverse,traceFactorWeight_reverse]
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | translation g => simpa [ExpandedOperator.stepFor,ExpandedOperator.timed,List.filterMap_cons,letters,outer,traceFactorWeight,SingleLetter.factorDegree] using ih
    | letter a =>
      cases a with
      | interval k s u =>
        cases k <;> cases s <;> simp [ExpandedOperator.stepFor,TimedOperator.onSide,TimedOperator.side,TimedOperator.odd,
          ExpandedOperator.timed,letters,outer,traceFactorWeight,SingleLetter.factorDegree,timedWeight,Atom.kind,OperatorKind.weight] at * <;> omega
      | differential s | curvature s =>
        cases s <;> simp [ExpandedOperator.stepFor,TimedOperator.onSide,TimedOperator.side,TimedOperator.odd,
          ExpandedOperator.timed,letters,outer,traceFactorWeight,SingleLetter.factorDegree,timedWeight,Atom.kind,OperatorKind.weight] at * <;> omega

theorem side_intervals (w : List (ExpandedOperator G)) :
    intervalNumber (letters (program .x w)) + intervalNumber (letters (program .y w)) = timedCount (w.filterMap ExpandedOperator.timed) := by
  simp only [program,ite_true,show Side.y ≠ Side.x from by decide,ite_false,List.map_reverse,letters_reverse,intervalNumber_reverse]
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | translation g => exact ih
    | letter a =>
      cases a with
      | interval k s u =>
        cases k <;> cases s <;> simp [ExpandedOperator.stepFor,TimedOperator.onSide,TimedOperator.side,TimedOperator.odd,
          ExpandedOperator.timed,letters,intervalNumber,timedCount,Atom.kind,OperatorKind.intervalCount] at * <;> omega
      | differential s | curvature s =>
        cases s <;> simp [ExpandedOperator.stepFor,TimedOperator.onSide,TimedOperator.side,TimedOperator.odd,
          ExpandedOperator.timed,letters,intervalNumber,timedCount,Atom.kind,OperatorKind.intervalCount] at * <;> assumption

theorem side_exceptions (w : List (ExpandedOperator G)) :
    outer (program .x w)+outer (program .y w) ≤ timedExceptions (w.filterMap ExpandedOperator.timed) := by
  simp only [program,ite_true,show Side.y ≠ Side.x from by decide,ite_false,List.map_reverse,outer_reverse]
  induction w with
  | nil => exact le_rfl
  | cons a w ih =>
    cases a with
    | translation g => exact ih
    | letter a =>
      cases a with
      | interval k s u =>
        cases k <;> cases s <;> simp [ExpandedOperator.stepFor,TimedOperator.onSide,TimedOperator.side,TimedOperator.odd,
          ExpandedOperator.timed,outer,timedExceptions,Atom.kind,OperatorKind.exceptional] at * <;> omega
      | differential s | curvature s =>
        cases s <;> simp [ExpandedOperator.stepFor,TimedOperator.onSide,TimedOperator.side,TimedOperator.odd,
          ExpandedOperator.timed,outer,timedExceptions,Atom.kind,OperatorKind.exceptional] at * <;> omega

theorem timedWeight_timeAssignmentAux (u : ℕ→ℝ≥0) (w : OperatorWord) (b : ℕ) :
    timedWeight (timeAssignmentAux u w b) = wordWeight w := by
  induction w generalizing b with
  | nil => rfl
  | cons a w ih =>
    rcases a with ⟨k,s⟩
    cases k <;> simp [timeAssignmentAux,timedWeight,wordWeight,Atom.kind,OperatorKind.weight] at * <;> rw [← ih]

theorem timedExceptions_timeAssignmentAux (u : ℕ→ℝ≥0) (w : OperatorWord) (b : ℕ) :
    timedExceptions (timeAssignmentAux u w b) = wordExceptions w := by
  induction w generalizing b with
  | nil => rfl
  | cons a w ih =>
    rcases a with ⟨k,s⟩
    cases k <;> simp [timeAssignmentAux,timedExceptions,wordExceptions,Atom.kind,OperatorKind.exceptional] at * <;> rw [← ih]

theorem expandedWord_syntax {m c : ℕ} (q : IntegratedWord m) (u : Times m) (g : Fin (m+1)→G)
    (hq : SyntaxBound c q.word) :
    let w := expandWord (timeAssignment q.word u) g
    let x := program .x w
    let y := program .y w
    intervalNumber (letters x)+intervalNumber (letters y)=m ∧
    traceFactorWeight (letters x)+traceFactorWeight (letters y)+outer x+outer y ≤ m+c ∧
    outer x+outer y ≤ c := by
  dsimp only
  have hw := side_weights (expandWord (timeAssignment q.word u) g)
  have he := side_exceptions (expandWord (timeAssignment q.word u) g)
  have hi := side_intervals (expandWord (timeAssignment q.word u) g)
  rw [expandWord_timed,timeAssignment,timedWeight_timeAssignmentAux] at hw
  rw [expandWord_timed,timeAssignment,timedExceptions_timeAssignmentAux] at he
  rw [expandWord_timed,timedCount_timeAssignment] at hi
  exact ⟨hi,hw.trans_le (by simpa [q.length_eq] using hq.2),he.trans hq.1⟩


omit [Group G] in
theorem letters_length_le (l : List (ScalarStep G)) : (letters l).length ≤ l.length := by
  induction l with
  | nil => simp [letters]
  | cons a l ih => cases a <;> simp [letters] <;> omega

omit [Group G] in
theorem expandWordAux_length (g : ℕ→G) (w : TimedWord) (b : ℕ) :
    (expandWordAux g w b).length=w.length+timedCount w := by
  induction w generalizing b with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | interval k s u => cases k <;> simp [expandWordAux,timedCount_cons,Atom.kind,OperatorKind.intervalCount,ih] <;> omega
    | differential s | curvature s => simp [expandWordAux,timedCount_cons,Atom.kind,OperatorKind.intervalCount,ih,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

theorem timeAssignmentAux_length (u : ℕ→ℝ≥0) (w : OperatorWord) (b : ℕ) :
    (timeAssignmentAux u w b).length=w.length := by
  induction w generalizing b with
  | nil => rfl
  | cons a w ih => rcases a with ⟨k,s⟩; cases k <;> simp [timeAssignmentAux,ih]

theorem expandedWord_length {m : ℕ} (q : IntegratedWord m) (u : Times m) (g : Fin (m+1)→G) :
    (expandWord (timeAssignment q.word u) g).length=q.word.length+m+1 := by
  simp only [expandWord,List.length_cons,expandWordAux_length,timedCount_timeAssignment]
  rw [timeAssignment,timeAssignmentAux_length]

theorem program_letters_length (w : List (ExpandedOperator G)) (s : Side) : (letters (program s w)).length ≤ w.length := by
  refine (letters_length_le _).trans_eq ?_
  unfold program
  split_ifs <;> simp

def noDifferentialWord (w : OperatorWord) : Prop := ∀ a∈w,a.kind ≠ .D

theorem timeAssignmentAux_noDifferential (u : ℕ→ℝ≥0) (w : OperatorWord) (b : ℕ) (h : noDifferentialWord w) :
    ∀ a∈timeAssignmentAux u w b, ∀ s, a ≠ .differential s := by
  induction w generalizing b with
  | nil => simp [timeAssignmentAux]
  | cons a w ih =>
    rcases a with ⟨k,s⟩
    have hk := h ⟨k,s⟩ (by simp)
    have htail : noDifferentialWord w := fun a ha=>h a (by simp [ha])
    cases k <;> simp [timeAssignmentAux,hk] at *
    all_goals exact ih _ htail

theorem expandedProgram_noDifferential {m : ℕ} (q : IntegratedWord m) (u : Times m) (g : Fin (m+1)→G)
    (h : noDifferentialWord q.word) (s : Side) :
    ∀ a∈program s (expandWord (timeAssignment q.word u) g), a ≠ .diff := by
  intro a ha he
  unfold program at ha
  obtain ⟨b,hb,hb'⟩ := List.mem_map.mp ha
  have hb₀ : b∈expandWord (timeAssignment q.word u) g := by split_ifs at hb <;> simpa using hb
  have htimed := ExpandedOperator.diff_rank (hb'.trans he)
  have hm : TimedOperator.differential s∈timeAssignment q.word u := by
    rw [← expandWord_timed (timeAssignment q.word u) g]
    exact List.mem_filterMap.mpr ⟨b,hb₀,htimed⟩
  exact timeAssignmentAux_noDifferential _ q.word 0 h _ hm s rfl

end Novikov.PathCalculus
