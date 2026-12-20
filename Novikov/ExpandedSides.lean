module

public import NovikovDefinitions.KernelEstimates

public import Novikov.ScalarWord
public import Novikov.PathNormalForm

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open scoped NNReal
open ScalarStep IntegratedWords

variable {G : Type*} [Group G] {m : ℕ}









theorem ExpandedOperator.acts_first (C : ChartConnection G) (a : ExpandedOperator G) :
    acts C (a.stepFor .x) = smoothFirst C a := by
  cases a with
  | translation g => rfl
  | letter a =>
    cases a with
    | interval k s u => cases s <;> cases k <;> rfl
    | differential s | curvature s => cases s <;> rfl

theorem ExpandedOperator.acts_second (C : ChartConnection G) (a : ExpandedOperator G) :
    acts C (a.stepFor .y) = smoothSecond C a := by
  cases a with
  | translation g => rfl
  | letter a =>
    cases a with
    | interval k s u => cases s <;> cases k <;> rfl
    | differential s | curvature s => cases s <;> rfl

theorem ScalarStep.run_append (C : ChartConnection G) (l k : List (ScalarStep G)) :
    run C (l ++ k) = (run C l).comp (run C k) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.cons_append,run,ih]
    rfl

theorem run_first (C : ChartConnection G) (w : List (ExpandedOperator G)) :
    run C (program .x w) = smoothFirstWord C w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change run C (a.stepFor .x :: program .x w) = _
    rw [run,ih,a.acts_first,smoothFirstWord]

theorem run_second (C : ChartConnection G) (w : List (ExpandedOperator G)) :
    run C (program .y w) = smoothSecondWord C w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have he : program .y (a :: w) = program .y w ++ [a.stepFor .y] := by
      simp [program]
    rw [he,run_append,ih,run,a.acts_second]
    rfl

omit [Group G] in
theorem expandWordAux_timed (g : ℕ → G) (w : TimedWord) (i : ℕ) :
    (expandWordAux g w i).filterMap ExpandedOperator.timed = w := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp [expandWordAux,List.filterMap_cons,ExpandedOperator.timed,ih]

theorem expandWord_timed (w : TimedWord) (g : Fin (m+1) → G) :
    (expandWord w g).filterMap ExpandedOperator.timed = w := by
  simp [expandWord,List.filterMap_cons,ExpandedOperator.timed,expandWordAux_timed]

def TimedOperator.rank (a : TimedOperator) := (Atom.mk a 0).rank

def TimedNormal (l : TimedWord) : Prop :=
  l.Pairwise fun a b => a.rank ≤ b.rank

theorem IsNormal.timed {l : AtomWord} (h : IsNormal l) : TimedNormal (l.map Atom.op) := by
  exact List.pairwise_map.mpr h

theorem ExpandedOperator.moving_rank {a : ExpandedOperator G} {s : Side}
    (h : (a.stepFor s).moving) : ∃ b, a.timed = some b ∧ b.rank = 1 := by
  cases a with
  | translation g => exact False.elim h
  | letter a =>
    refine ⟨a,rfl,?_⟩
    cases a with
    | interval k t u => rfl
    | curvature t => rfl
    | differential t =>
      cases t <;> cases s <;> exact False.elim h

theorem ExpandedOperator.diff_rank {a : ExpandedOperator G} {s : Side}
    (h : a.stepFor s = .diff) : a.timed = some (.differential s) := by
  cases a with
  | translation g => cases h
  | letter a =>
    cases a with
    | interval k t u =>
      simp only [stepFor,TimedOperator.onSide] at h
      split_ifs at h
    | curvature t => cases t <;> cases s <;> cases h
    | differential t => cases t <;> cases s <;> first | rfl | cases h

theorem program_ordered (s : Side) (w : List (ExpandedOperator G))
    (hw : TimedNormal (w.filterMap ExpandedOperator.timed)) :
    Ordered (program s w) := by
  have h := List.pairwise_filterMap.mp hw
  unfold Ordered program
  rw [List.pairwise_map]
  cases s with
  | x =>
    rw [ite_eq_left rfl]
    refine h.imp ?_
    intro a b hab ha hb
    obtain ⟨c,hc,hr⟩ := ExpandedOperator.moving_rank ha
    have H := hab c hc _ (ExpandedOperator.diff_rank hb)
    rw [hr] at H
    exact (show ¬ 1 ≤ (TimedOperator.differential .x).rank by decide) H
  | y =>
    rw [ite_eq_right (by decide),List.pairwise_reverse]
    refine h.imp ?_
    intro a b hab hb ha
    obtain ⟨c,hc,hr⟩ := ExpandedOperator.moving_rank hb
    have H := hab _ (ExpandedOperator.diff_rank ha) c hc
    rw [hr] at H
    exact (show ¬ (TimedOperator.differential .y).rank ≤ 1 by decide) H

theorem expandWord_ordered (s : Side) (w : TimedWord) (g : Fin (m+1) → G)
    (hw : TimedNormal w) : Ordered (program s (expandWord w g)) :=
  program_ordered _ _ (by rwa [expandWord_timed])

omit [Group G] in
theorem ScalarStep.mem_interval_letters (l : List (ScalarStep G)) (k : IntervalKind) (u : ℝ≥0) :
    SingleLetter.interval k u ∈ letters l ↔ ScalarStep.single (.interval k u) ∈ l := by
  induction l with
  | nil => simp [letters]
  | cons a l ih =>
    cases a <;> simp [letters,ih]

theorem ExpandedOperator.interval_timed {a : ExpandedOperator G} {s : Side}
    {k : IntervalKind} {u : ℝ≥0} (h : a.stepFor s = .single (.interval k u)) :
    a.timed = some (.interval k s u) := by
  cases a with
  | translation g => cases h
  | letter a =>
    cases a with
    | interval k' t u' =>
      by_cases he : t = s
      · subst t
        simp [stepFor,TimedOperator.onSide,TimedOperator.side] at h
        obtain ⟨rfl,rfl⟩ := h
        rfl
      · cases t <;> cases s <;> cases k' <;> first | exact (he rfl).elim | cases h
    | curvature t | differential t => cases t <;> cases s <;> cases h

theorem program_lengths {u : Times m} {w : List (ExpandedOperator G)}
    (h : TimedLengths u (w.filterMap ExpandedOperator.timed)) (s : Side) :
    WithLengths u (letters (program s w)) := by
  intro k t ht
  rw [mem_interval_letters,program,List.mem_map] at ht
  obtain ⟨a,ha,he⟩ := ht
  apply h k s t
  refine List.mem_filterMap.mpr ⟨a,?_,ExpandedOperator.interval_timed he⟩
  split_ifs at ha
  · exact ha
  · exact List.mem_reverse.mp ha

theorem expandWord_lengths (u : Times m) (hu : u ∈ orthant m)
    (q : IntegratedWord m) (g : Fin (m+1) → G) (s : Side) :
    WithLengths u (letters (program s (expandWord (timeAssignment q.word u) g))) :=
  program_lengths (by rw [expandWord_timed]; exact timeAssignment_with_lengths u hu q) s

end Novikov.PathCalculus
