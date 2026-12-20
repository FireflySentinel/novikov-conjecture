module

public import Novikov.Variation

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open scoped NNReal
open IntegratedWords ScalarStep

variable {G : Type*} {m : ℕ}

def ExpandedOperator.increment : ExpandedOperator G → Option G
  | .translation g => some g
  | .letter _ => none

def intervalsAux (g : ℕ → G) : TimedWord → ℕ → List (Interval G)
  | [], _ => []
  | .interval _ s u :: w, i => ⟨s,u,g i⟩ :: intervalsAux g w (i+1)
  | _ :: w, i => intervalsAux g w i

def intervals [One G] (w : TimedWord) (g : Fin (m+1) → G) : List (Interval G) :=
  intervalsAux (fun i => if h : i < m+1 then g ⟨i,h⟩ else 1) w 1

theorem intervalsAux_map (g : ℕ → G) (w : TimedWord) (i : ℕ) :
    (intervalsAux g w i).map Interval.next =
    (expandWordAux g w i).filterMap ExpandedOperator.increment := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp [intervalsAux,expandWordAux,List.filterMap_cons,ExpandedOperator.increment,ih]

theorem expandWordAux_increments (g : ℕ → G) (w : TimedWord) (i : ℕ)
    (h : timedCount w = m) :
    (expandWordAux g w i).filterMap ExpandedOperator.increment =
    List.ofFn (fun j : Fin m => g (i+j.val)) := by
  induction w generalizing i m with
  | nil =>
    have hm : m = 0 := h.symm
    rw [hm,List.ofFn_zero]
    rfl
  | cons a w ih =>
    cases a with
    | interval k s u =>
      have he : timedCount w + 1 = m := by
        rw [timedCount_cons] at h
        cases k <;> simp [Atom.kind,OperatorKind.intervalCount] at h <;> omega
      clear h
      subst m
      rw [List.ofFn_succ]
      simp only [expandWordAux, List.filterMap_cons,ExpandedOperator.increment,
        Fin.val_zero,Fin.val_succ,Nat.add_zero,ih (i+1) rfl]
      simp [Nat.add_assoc,Nat.add_comm 1]
    | differential s | curvature s =>
      simp only [expandWordAux,List.filterMap_cons,ExpandedOperator.increment]
      exact ih i (by simpa [timedCount_cons,Atom.kind,OperatorKind.intervalCount] using h)

variable [Group G]

theorem expandWord_increments (w : TimedWord) (g : Fin (m+1) → G) (h : timedCount w = m) :
    (expandWord w g).filterMap ExpandedOperator.increment = List.ofFn g := by
  rw [List.ofFn_succ]
  simp only [expandWord,List.filterMap_cons,ExpandedOperator.increment]
  rw [expandWordAux_increments _ w _ h]
  congr 2
  funext i
  simp [Nat.add_comm 1]
  rfl

theorem intervals_increments (w : TimedWord) (g : Fin (m+1) → G) (h : timedCount w = m) :
    g 0 :: (intervals w g).map Interval.next = List.ofFn g := by
  rw [intervals,intervalsAux_map,← expandWord_increments w g h]
  rfl

theorem total_prod (b : G) (l : List (Interval G)) : total b l = b * (l.map Interval.next).prod := by
  induction l generalizing b with
  | nil => simp [total]
  | cons i l ih => simp [total,ih,mul_assoc]

theorem total_intervals (w : TimedWord) (g : Fin (m+1) → G) (h : timedCount w = m) :
    total (g 0) (intervals w g) = (List.ofFn g).prod := by
  rw [total_prod,← intervals_increments w g h,List.prod_cons]

theorem sideTime_intervalsAux (g : ℕ → G) (w : TimedWord) (i : ℕ) (b : G) (s : Side) :
    Path.sideTime s (prefixes b (intervalsAux g w i)) = wordTime w s := by
  induction w generalizing i b with
  | nil => simp [Path.sideTime,intervalsAux,prefixes,wordTime]
  | cons a w ih =>
    have hf : (wordTime (a::w) s:ℝ) = a.time s + (wordTime w s : ℝ) := by
      simp [wordTime]
    rw [hf]
    cases a <;> simp [intervalsAux,prefixes,Path.sideTime,ih,TimedOperator.time,-prefixes_mul,
      apply_ite (fun t : ℝ≥0 => (t:ℝ))]

theorem sideTime_prefixes (q : IntegratedWord m) (u : Times m) (hu : u ∈ orthant m)
    (g : Fin (m+1) → G) (s : Side) :
    Path.sideTime s (prefixes (g 0) (intervals (timeAssignment q.word u) g)) =
      IntegratedWords.sideTime q s u := by
  rw [intervals,sideTime_intervalsAux,wordTime_sideTime q u hu]

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open ScalarStep IntegratedWords

variable {G : Type*} [SeminormedGroup G] {m : ℕ}

theorem step_cost (s : Side) (w : List (ExpandedOperator G)) :
    ((letters (w.map (ExpandedOperator.stepFor s))).map SingleLetter.cost).sum =
      ((w.filterMap ExpandedOperator.increment).map norm).sum := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons,List.filterMap_cons]
    cases a with
    | translation g =>
      cases s <;> simp [ExpandedOperator.stepFor,letters,SingleLetter.cost,
        norm_inv',ExpandedOperator.increment,ih]
    | letter a =>
      cases a with
      | interval k t u =>
        cases s <;> cases t <;> cases k <;>
          simp [ExpandedOperator.stepFor,ExpandedOperator.increment,TimedOperator.onSide,
            TimedOperator.side,TimedOperator.odd,letters,SingleLetter.cost,ih]
      | differential t | curvature t =>
        cases s <;> cases t <;>
          simp [ExpandedOperator.stepFor,ExpandedOperator.increment,TimedOperator.onSide,
            TimedOperator.side,TimedOperator.odd,letters,SingleLetter.cost,ih]

theorem program_cost (s : Side) (w : List (ExpandedOperator G)) :
    ((letters (program s w)).map SingleLetter.cost).sum =
      ((w.filterMap ExpandedOperator.increment).map norm).sum := by
  rw [program,step_cost]
  split
  · rfl
  · simp

theorem expandedSide_cost (q : IntegratedWord m) (u : Times m) (g : Fin (m+1) → G) (s : Side) :
    ((letters (expandedSide q u g s)).map SingleLetter.cost).sum = ∑ i, ‖g i‖ := by
  rw [expandedSide,program_cost,expandWord_increments _ _ (timedCount_timeAssignment q u)]
  simp [List.map_ofFn,List.sum_ofFn,Function.comp_def,Fin.sum_univ_succ]

theorem kernelSide_endV (q : IntegratedWord m) (u : Times m) (g : Fin (m+1) → G)
    (hu : u ∈ orthant m) (ht : ∀ s, 2 ≤ IntegratedWords.sideTime q s u) (s : Side) :
    pathVariation dist (kernelSide q u g hu ht s).path ≤ ∑ i, ‖g i‖ :=
  (kernelSide q u g hu ht s).pathVariation_le.trans_eq (expandedSide_cost q u g s)

theorem kernelSide_output_weight (q : IntegratedWord m) (u : Times m) (g : Fin (m+1) → G)
    (hu : u ∈ orthant m) (ht : ∀ s, 2 ≤ IntegratedWords.sideTime q s u) (s : Side)
    (J : (kernelSide q u g hu ht s).Monomial) {κ ζ : ℝ} (hκ : 0 ≤ κ) (hζ : 0 ≤ ζ) (n : ℕ) :
    ((kernelSide q u g hu ht s).output J).weight κ ζ n (pathVariation dist) ≤
      Real.exp (κ * ∑ i, ‖g i‖) * (ζ*n)^J.card := by
  rw [RowIndex.weight,SmoothedWord.output_path,SmoothedWord.output,RowIndex.ofPath_monomial,
    Finset.card_map]
  gcongr
  exact kernelSide_endV q u g hu ht s

end Novikov.PathCalculus
