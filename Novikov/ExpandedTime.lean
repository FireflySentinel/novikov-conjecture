module

public import Novikov.ExpandedSides

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open scoped NNReal
open ScalarStep IntegratedWords

variable {G : Type*} [Group G] {m : ℕ}

def timedCount (w : TimedWord) : ℕ := (w.map fun a => (Atom.mk a 0).kind.intervalCount).sum

theorem timedCount_cons (a : TimedOperator) (w : TimedWord) :
    timedCount (a::w) = (Atom.mk a 0).kind.intervalCount + timedCount w := rfl

theorem elapsed_map_step (s : Side) (w : List (ExpandedOperator G)) :
    elapsed (letters (w.map (ExpandedOperator.stepFor s))) =
      wordTime (w.filterMap ExpandedOperator.timed) s := by
  induction w with
  | nil => simp [elapsed,letters,wordTime]
  | cons a w ih =>
    rw [List.map_cons,List.filterMap_cons]
    cases a with
    | translation g =>
      simpa [letters,ExpandedOperator.stepFor,ExpandedOperator.timed,elapsed,
        SingleLetter.duration] using ih
    | letter a =>
      unfold elapsed wordTime at ih
      cases a with
      | interval k t u =>
        cases s <;> cases t <;> cases k <;>
          simp [ExpandedOperator.stepFor,ExpandedOperator.timed,TimedOperator.onSide,
            TimedOperator.time,TimedOperator.side,TimedOperator.odd,letters,elapsed,
            SingleLetter.duration,wordTime,ih]
      | differential t | curvature t =>
        cases s <;> cases t <;>
          simp [ExpandedOperator.stepFor,ExpandedOperator.timed,TimedOperator.onSide,
            TimedOperator.time,TimedOperator.side,TimedOperator.odd,letters,elapsed,
            SingleLetter.duration,wordTime,ih]

theorem intervalNumber_map_step (s : Side) (w : List (ExpandedOperator G)) :
    intervalNumber (letters (w.map (ExpandedOperator.stepFor s))) ≤
      timedCount (w.filterMap ExpandedOperator.timed) := by
  induction w with
  | nil => exact le_rfl
  | cons a w ih =>
    rw [List.map_cons,List.filterMap_cons]
    cases a with
    | translation g => exact ih
    | letter a =>
      cases a with
      | interval k t u =>
        cases s <;> cases t <;> cases k <;>
          simp [ExpandedOperator.stepFor,ExpandedOperator.timed,TimedOperator.onSide,
            TimedOperator.side,TimedOperator.odd,letters,intervalNumber,timedCount_cons,Atom.kind,
            OperatorKind.intervalCount] <;> omega
      | differential t | curvature t =>
        cases s <;> cases t <;>
          simp [ExpandedOperator.stepFor,ExpandedOperator.timed,TimedOperator.onSide,
            TimedOperator.side,TimedOperator.odd,letters,intervalNumber,timedCount_cons,Atom.kind,
            OperatorKind.intervalCount,ih]

theorem elapsed_program (s : Side) (w : List (ExpandedOperator G)) :
    elapsed (letters (program s w)) = wordTime (w.filterMap ExpandedOperator.timed) s := by
  rw [program,elapsed_map_step]
  split
  · rfl
  · simp [wordTime]

theorem intervalNumber_program (s : Side) (w : List (ExpandedOperator G)) :
    intervalNumber (letters (program s w)) ≤ timedCount (w.filterMap ExpandedOperator.timed) := by
  rw [program]
  apply (intervalNumber_map_step s _).trans
  split
  · exact le_rfl
  · simp [timedCount]

theorem timedCount_timeAssignmentAux (u : ℕ → ℝ≥0) (w : OperatorWord) (b : ℕ) :
    timedCount (timeAssignmentAux u w b) = wordIntervals w := by
  induction w generalizing b with
  | nil => rfl
  | cons a w ih =>
    rcases a with ⟨k,s⟩
    unfold wordIntervals at *
    cases k <;> simp [timeAssignmentAux,timedCount_cons,Atom.kind,ih]

theorem timedCount_timeAssignment (q : IntegratedWord m) (u : Times m) :
    timedCount (timeAssignment q.word u) = m :=
  (timedCount_timeAssignmentAux _ _ _).trans q.length_eq

theorem intervalNumber_expand (q : IntegratedWord m) (u : Times m) (g : Fin (m+1) → G) (s : Side) :
    intervalNumber (letters (program s (expandWord (timeAssignment q.word u) g))) ≤ m := by
  apply (intervalNumber_program s _).trans
  rw [expandWord_timed,timedCount_timeAssignment]

def intervalTime (u : ℕ → ℝ≥0) (s : Side) (l : List Side) (b : ℕ) : ℝ :=
  ∑ i : Fin l.length, if l[i.val] = s then (u (b+i.val) : ℝ) else 0

theorem intervalTime_cons (u : ℕ → ℝ≥0) (s t : Side) (l : List Side) (b : ℕ) :
    intervalTime u s (t::l) b = (if s = t then (u b : ℝ) else 0) + intervalTime u s l (b+1) := by
  unfold intervalTime
  erw [Fin.sum_univ_succ (n:=l.length)]
  simp [eq_comm (a:=s),Nat.add_assoc,Nat.add_comm 1]

theorem wordTime_assignment (u : ℕ → ℝ≥0) (s : Side) (w : OperatorWord) (b : ℕ) :
    (wordTime (timeAssignmentAux u w b) s : ℝ) = intervalTime u s (intervalSides w) b := by
  induction w generalizing b with
  | nil =>
    have h : intervalTime u s [] b = 0 := by
      unfold intervalTime
      let : IsEmpty (Fin ([] : List Side).length) := ⟨fun i => Fin.elim0 i⟩
      exact Finset.sum_of_isEmpty _
    simpa [timeAssignmentAux,wordTime,intervalSides] using h.symm
  | cons a w ih =>
    rcases a with ⟨k,t⟩
    unfold wordTime at *
    simp only [TimedOperator.time] at ih
    cases k <;> simp [timeAssignmentAux,TimedOperator.time,OperatorKind.intervalCount,
        intervalSides,intervalTime_cons,ih,apply_ite (fun t : ℝ≥0 => (t:ℝ))]

theorem wordTime_sideTime (q : IntegratedWord m) (u : Times m) (hu : u ∈ orthant m) (s : Side) :
    (wordTime (timeAssignment q.word u) s : ℝ) = IntegratedWords.sideTime q s u := by
  rw [timeAssignment,wordTime_assignment,intervalTime,IntegratedWords.sideTime]
  have he := (intervalSides_length q.word).trans q.length_eq
  refine Fintype.sum_equiv (finCongr he) _ _ ?_
  intro i
  have hi : i.val < m := i.isLt.trans_eq he
  simp [IntegratedWord.intervalSide,hi,Real.coe_toNNReal _ (hu _),Fin.cast]

theorem elapsed_expand (q : IntegratedWord m) (u : Times m) (hu : u ∈ orthant m)
    (g : Fin (m+1) → G) (s : Side) :
    elapsed (letters (program s (expandWord (timeAssignment q.word u) g))) =
    IntegratedWords.sideTime q s u := by
  rw [elapsed_program,expandWord_timed,wordTime_sideTime q u hu]

end Novikov.PathCalculus
