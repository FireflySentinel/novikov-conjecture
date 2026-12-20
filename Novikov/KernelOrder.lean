module

public import Novikov.Increments
public import Novikov.Orders

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open ScalarStep IntegratedWords

variable {G : Type*} [Group G] {m : ℕ}

def ScalarStep.advance (p : Path G) : ScalarStep G → Path G
  | .single (.translate g) => p.translate g⁻¹
  | .single (.interval _ u) => p.append 1 u
  | _ => p

theorem FullChart.terminal_steps (c : FullChart G) (l : List (ScalarStep G)) :
    (c.terminal (letters l)).2.path = l.foldl advance c.2.path := by
  induction l generalizing c with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | single a =>
      rw [letters,terminal_cons,ih,List.foldl_cons]
      cases a with
      | curvature => rfl
      | interval k u => simp [advance,next,Chart.append_path]
      | translate g => simp [advance,next]
    | _ => exact ih c

theorem advance_letter (s : Side) (p : Path G) (a : TimedOperator) :
    advance p (a.onSide s) =
    match a with
    | .interval _ t u => p.appendOn s t 1 u
    | _ => p := by
  cases a with
  | interval k t u => cases t <;> cases k <;> cases s <;> rfl
  | curvature t | differential t => cases t <;> cases s <;> rfl

theorem program_first_aux (f : ℕ → G) (w : TimedWord) (p : Path G) (b : ℕ) :
    (program .x (expandWordAux f w b)).foldl advance p =
    rawX p (intervalsAux f w b) := by
  induction w generalizing b p with
  | nil => rfl
  | cons a w ih =>
    have hc (a : TimedOperator) (l : List (ExpandedOperator G)) :
        (program .x (.letter a :: l)).foldl advance p =
        (program .x l).foldl advance (advance p (a.onSide .x)) := rfl
    have he (l : List (ExpandedOperator G)) (x : Path G) :
        (program .x (.translation (f b) :: l)).foldl advance x =
        (program .x l).foldl advance (x.translate (f b)⁻¹) := rfl
    cases a with
    | interval k t u => rw [expandWordAux,hc,advance_letter,he,ih,intervalsAux,rawX]
    | curvature t | differential t =>
      simp only [expandWordAux,intervalsAux,hc,advance_letter,ih]

theorem program_second_aux (f : ℕ → G) (w : TimedWord) (p : Path G) (b : ℕ) (g : G) :
    (program .y (.translation g :: expandWordAux f w b)).foldl advance p =
    rawY g (intervalsAux f w b) p := by
  induction w generalizing b g with
  | nil => simp [program,expandWordAux,intervalsAux,rawY,ExpandedOperator.stepFor,advance]
  | cons a w ih =>
    have hc (a : TimedOperator) (l : List (ExpandedOperator G)) :
        (program .y (.translation g :: .letter a :: l)).foldl advance p =
          (advance ((program .y l).foldl advance p) (a.onSide .y)).translate g := by
      simp [program,ExpandedOperator.stepFor,advance]
    have he (l : List (ExpandedOperator G)) :
        (program .y (.translation g :: l)).foldl advance p =
          ((program .y l).foldl advance p).translate g := by
      simp [program,ExpandedOperator.stepFor,advance]
    cases a with
    | interval k t u =>
      rw [expandWordAux,hc,advance_letter,ih,intervalsAux,rawY]
    | curvature t | differential t =>
      simp only [expandWordAux,hc,advance_letter,intervalsAux,← ih,he]

theorem terminal_first_order (w : TimedWord) (g : Fin (m+1) → G) (h : timedCount w = m)
    (c : FullChart G) :
    (c.terminal (letters (program .x (expandWord w g)))).2.path =
      (c.2.path.concatenate .x (prefixes (g 0) (intervals w g))).translate (List.ofFn g).prod⁻¹ := by
  rw [FullChart.terminal_steps, ← total_intervals w g h,← rawX_prefixes]
  exact program_first_aux _ _ (c.2.path.translate (g 0)⁻¹) _

theorem terminal_second_order (w : TimedWord) (g : Fin (m+1) → G) (h : timedCount w = m)
    (c : FullChart G) :
    (c.terminal (letters (program .y (expandWord w g)))).2.path =
      (c.2.path.translate (List.ofFn g).prod).concatenate .y (prefixes (g 0) (intervals w g)).reverse := by
  rw [FullChart.terminal_steps, ← total_intervals w g h,← rawY_prefixes]
  exact program_second_aux _ _ _ _ _

theorem kernelSide_first_order (q : IntegratedWord m) (u : Times m) (g : Fin (m+1) → G)
    (hu : u ∈ orthant m) (ht : ∀ s, 2 ≤ IntegratedWords.sideTime q s u) (x : RowIndex G) :
    ((kernelSide q u g hu ht .x).path.translate (List.ofFn g).prod) =
      x.path.concatenate .x (prefixes (g 0) (intervals (timeAssignment q.word u) g)) := by
  rw [← SmoothedWord.terminal_eq _ x]
  change ((x.full.terminal (letters (expandedSide q u g .x))).2.path.translate _) = _
  rw [expandedSide,terminal_first_order _ _ (timedCount_timeAssignment q u),
      Path.translate_translate,mul_inv_cancel,Path.translate_one]
  rfl

theorem kernelSide_second_order (q : IntegratedWord m) (u : Times m) (g : Fin (m+1) → G)
    (hu : u ∈ orthant m) (ht : ∀ s, 2 ≤ IntegratedWords.sideTime q s u) (y : RowIndex G) :
    (kernelSide q u g hu ht .y).path =
    (y.path.translate (List.ofFn g).prod).concatenate .y
      (prefixes (g 0) (intervals (timeAssignment q.word u) g)).reverse := by
  rw [← SmoothedWord.terminal_eq _ y]
  exact terminal_second_order _ _ (timedCount_timeAssignment q u) y.full

end Novikov.PathCalculus
