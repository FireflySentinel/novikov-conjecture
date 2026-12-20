module

public import Novikov.ExpandedCommutator
public import Novikov.TimeFaces

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open scoped NNReal

def timedOf (a : OperatorLetter) (u : ℝ≥0) : TimedOperator :=
  match a.kind with
  | .H => .interval .H a.side u
  | .Y => .interval .Y a.side u
  | .K => .interval .K a.side u
  | .L => .interval .L a.side u
  | .D => .differential a.side
  | .O => .curvature a.side

theorem timeAssignmentAux_cons (u : ℕ→ℝ≥0) (a : OperatorLetter) (w : OperatorWord) (i : ℕ) :
    timeAssignmentAux u (a::w) i = timedOf a (u i) :: timeAssignmentAux u w (i+a.kind.intervalCount) := by
  rcases a with ⟨k,s⟩
  cases k <;> rfl

theorem timeAssignmentAux_append (u : ℕ→ℝ≥0) (l r : OperatorWord) (i : ℕ) :
    timeAssignmentAux u (l++r) i = timeAssignmentAux u l i ++ timeAssignmentAux u r (i+wordIntervals l) := by
  induction l generalizing i with
  | nil => simp [timeAssignmentAux,wordIntervals]
  | cons a l ih =>
    rw [show wordIntervals (a::l)=a.kind.intervalCount+wordIntervals l from rfl]
    simp only [List.cons_append,timeAssignmentAux_cons,ih,Nat.add_assoc]

def expandedOf {G : Type*} (g : G) (a : OperatorLetter) (u : ℝ≥0) : List (ExpandedOperator G) :=
  match a.kind with
  | .H | .Y | .K | .L => [.letter (timedOf a u),.translation g]
  | .D | .O => [.letter (timedOf a u)]

def expandAssignedAux {G : Type*} (u : ℕ→ℝ≥0) (g : ℕ→G) (w : OperatorWord) (i j : ℕ) : List (ExpandedOperator G) :=
  expandWordAux g (timeAssignmentAux u w i) j

theorem expandAssignedAux_cons {G : Type*} (u : ℕ→ℝ≥0) (g : ℕ→G) (a : OperatorLetter) (w : OperatorWord) (i j : ℕ) :
    expandAssignedAux u g (a::w) i j = expandedOf (g j) a (u i) ++
      expandAssignedAux u g w (i+a.kind.intervalCount) (j+a.kind.intervalCount) := by
  rcases a with ⟨k,s⟩
  cases k <;> rfl

theorem expandAssignedAux_append {G : Type*} (u : ℕ→ℝ≥0) (g : ℕ→G) (l r : OperatorWord) (i j : ℕ) :
    expandAssignedAux u g (l++r) i j =
      expandAssignedAux u g l i j ++ expandAssignedAux u g r (i+wordIntervals l) (j+wordIntervals l) := by
  induction l generalizing i j with
  | nil => simp [expandAssignedAux,timeAssignmentAux,expandWordAux,wordIntervals]
  | cons a l ih =>
    rw [show wordIntervals (a::l)=a.kind.intervalCount+wordIntervals l from rfl]
    simp only [List.cons_append,expandAssignedAux_cons,ih,List.append_assoc,Nat.add_assoc]

theorem expandAssignedAux_congr {G : Type*} (u v : ℕ→ℝ≥0) (g g' : ℕ→G) (w : OperatorWord) (i j : ℕ)
    (hu : ∀ k, i ≤ k → k < i+wordIntervals w → u k=v k)
    (hg : ∀ k, j ≤ k → k < j+wordIntervals w → g k=g' k) :
    expandAssignedAux u g w i j = expandAssignedAux v g' w i j := by
  induction w generalizing i j with
  | nil => rfl
  | cons a w ih =>
    rw [expandAssignedAux_cons,expandAssignedAux_cons]
    have ht : expandAssignedAux u g w (i+a.kind.intervalCount) (j+a.kind.intervalCount) =
        expandAssignedAux v g' w (i+a.kind.intervalCount) (j+a.kind.intervalCount) := by
      apply ih
      · intro k hk hk'; apply hu k (by omega); simp [wordIntervals] at *; omega
      · intro k hk hk'; apply hg k (by omega); simp [wordIntervals] at *; omega
    rw [ht]
    rcases a with ⟨k,s⟩
    cases k <;> simp [expandedOf,timedOf,OperatorKind.intervalCount] at *
    all_goals
      exact ⟨hu i le_rfl (by simp [wordIntervals,OperatorKind.intervalCount]),
        hg j le_rfl (by simp [wordIntervals,OperatorKind.intervalCount])⟩

theorem expandAssignedAux_shift {G : Type*} (u : ℕ→ℝ≥0) (g : ℕ→G) (w : OperatorWord) (i j k l : ℕ) :
    expandAssignedAux u g w (i+k) (j+l) =
      expandAssignedAux (fun r => u (r+k)) (fun r => g (r+l)) w i j := by
  induction w generalizing i j with
  | nil => rfl
  | cons a w ih =>
    simp only [expandAssignedAux_cons]
    rw [show i+k+a.kind.intervalCount=i+a.kind.intervalCount+k by omega,
      show j+l+a.kind.intervalCount=j+a.kind.intervalCount+l by omega,ih]

theorem expandAssignedAux_noDifferential {G : Type*} (u : ℕ→ℝ≥0) (g : ℕ→G) (w : OperatorWord) (i j : ℕ)
    (hw : ∀ a∈w, a.kind ≠ .D) :
    ∀ a∈expandAssignedAux u g w i j, a.noDifferential := by
  induction w generalizing i j with
  | nil => simp [expandAssignedAux,timeAssignmentAux,expandWordAux]
  | cons a w ih =>
    intro b hb
    rw [expandAssignedAux_cons] at hb
    rcases List.mem_append.mp hb with hb|hb
    · have ha := hw a (by simp)
      rcases a with ⟨k,s⟩
      cases k <;> simp [expandedOf,timedOf] at hb
      all_goals first
        | exact False.elim (ha rfl)
        | rcases hb with rfl|rfl <;> trivial
    · exact ih _ _ (fun a ha => hw a (by simp [ha])) b hb

variable {G : Type*} [Group G]

theorem translation_O_chart (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (g : G)
    (f : ChartFamily G) (hf : chartSmooth f) :
    (R.connection τ).O (translationOperator g f) = translationOperator g ((R.connection τ).O f) := by
  let C := R.connection τ
  have ht : chartSmooth (translationOperator g f) := fun n labels => hf n _
  rw [← C.D_square _ ht,← C.D_square f hf]
  rw [translation_D_chart R τ g f,translation_D_chart R τ g (C.D f)]

theorem actual_translationCurvature (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (s : Side)
    (p q : List (ExpandedOperator G)) (a : G) (x y : ChartTestValue G) (f g : SmoothChart G) :
    expandedPairValue (R.connection τ) (p++[.translation a,.letter (.curvature s)]++q) x y f g =
      expandedPairValue (R.connection τ) (p++[.letter (.curvature s),.translation a]++q) x y f g := by
  have hF : chartSmooth (evaluateFirst (R.connection τ) q f) := by
    rw [← smoothFirstWord_eval]; exact (smoothFirstWord (R.connection τ) q f).property
  have hG : chartSmooth (evaluateSecond (R.connection τ) p g) := by
    rw [← smoothSecondWord_eval]; exact (smoothSecondWord (R.connection τ) p g).property
  have h1 (F : ChartFamily G) (hf : chartSmooth F) :
      evaluateFirst (R.connection τ) [.translation a,.letter (.curvature s)] F =
      evaluateFirst (R.connection τ) [.letter (.curvature s),.translation a] F := by
    cases s
    · change translationOperator a ((R.connection τ).O F) = (R.connection τ).O (translationOperator a F)
      exact (translation_O_chart R τ a F hf).symm
    · rfl
  have h2 (F : ChartFamily G) (hf : chartSmooth F) :
      evaluateSecond (R.connection τ) [.translation a,.letter (.curvature s)] F =
      evaluateSecond (R.connection τ) [.letter (.curvature s),.translation a] F := by
    cases s
    · rfl
    · change (R.connection τ).O (translationOperator a⁻¹ F) = translationOperator a⁻¹ ((R.connection τ).O F)
      exact translation_O_chart R τ a⁻¹ F hf
  simp only [expandedPairValue,evaluateFirst_append,evaluateSecond_append]
  rw [h1 _ hF,h2 _ hG]

open Novikov.IntegratedWords

def timeFunction {m : ℕ} (u : Times m) : ℕ→ℝ≥0 := fun i => if h : i < m then Real.toNNReal (u ⟨i,h⟩) else 0

def incrementFunction {G : Type*} [Group G] {m : ℕ} (g : Fin (m+1)→G) : ℕ→G :=
  fun i => if h : i < m+1 then g ⟨i,h⟩ else 1

theorem expandedWord_eq {G : Type*} [Group G] {m : ℕ} (w : OperatorWord)
    (u : Times m) (g : Fin (m+1)→G) :
    expandWord (timeAssignment w u) g = .translation (g 0) ::
      expandAssignedAux (timeFunction u) (incrementFunction g) w 0 1 := rfl

theorem timeFunction_insertNth_same {n : ℕ} (i : Fin (n+1)) (t : ℝ) (u : Times n) :
    timeFunction (i.insertNth t u) i.val = Real.toNNReal t := by
  simp [timeFunction,i.isLt]

theorem timeFunction_insertNth_other {n : ℕ} (i : Fin (n+1)) (t t' : ℝ) (u : Times n) (k : ℕ)
    (hk : k ≠ i.val) :
    timeFunction (i.insertNth t u) k = timeFunction (i.insertNth t' u) k := by
  unfold timeFunction
  split_ifs with h
  · let j : Fin (n+1) := ⟨k,h⟩
    have hj : j ≠ i := fun he => hk (congrArg Fin.val he)
    obtain ⟨j',he⟩ := Fin.exists_succAbove_eq hj
    change Real.toNNReal ((i.insertNth t u : Times (n+1)) j) = Real.toNNReal ((i.insertNth t' u : Times (n+1)) j)
    rw [← he]
    simp
  · rfl

def intervalPosition (l r : OperatorWord) (a : OperatorLetter) (ha : a.kind.intervalCount=1)
    {n : ℕ} (hlen : wordIntervals (l++[a]++r)=n+1) : Fin (n+1) :=
  ⟨wordIntervals l,by rw [wordIntervals_append,wordIntervals_append,show wordIntervals [a] = 1 from ha] at hlen; omega⟩

def firstContext {G : Type*} [Group G] (l : OperatorWord) {n : ℕ} (u : Times (n+1)) (g : Fin (n+2)→G) :
    List (ExpandedOperator G) :=
  .translation (g 0) :: expandAssignedAux (timeFunction u) (incrementFunction g) l 0 1

def lastContext {G : Type*} [Group G] (l r : OperatorWord) {n : ℕ} (u : Times (n+1)) (g : Fin (n+2)→G) :
    List (ExpandedOperator G) :=
  .translation (incrementFunction g (1+wordIntervals l)) ::
    expandAssignedAux (timeFunction u) (incrementFunction g) r (wordIntervals l+1) (1+wordIntervals l+1)

theorem expandedWord_insert_split {G : Type*} [Group G] (l r : OperatorWord) (a : OperatorLetter)
    (ha : a.kind.intervalCount=1) {n : ℕ} (hlen : wordIntervals (l++[a]++r)=n+1)
    (v : Times n) (g : Fin (n+2)→G) (t : ℝ) :
    let i := intervalPosition l r a ha hlen
    expandWord (timeAssignment (l++[a]++r) (i.insertNth t v)) g =
      firstContext l (i.insertNth 0 v) g ++ [.letter (timedOf a (Real.toNNReal t))] ++
        lastContext l r (i.insertNth 0 v) g := by
  let i := intervalPosition l r a ha hlen
  let U := timeFunction (i.insertNth t v)
  let V := timeFunction (i.insertNth 0 v)
  let γ := incrementFunction g
  have hi : i.val=wordIntervals l := rfl
  have hleft : expandAssignedAux U γ l 0 1 = expandAssignedAux V γ l 0 1 := by
    apply expandAssignedAux_congr
    · intro k h₀ hk
      apply timeFunction_insertNth_other
      rw [hi]
      omega
    · intros; rfl
  have hright : expandAssignedAux U γ r (wordIntervals l+1) (1+wordIntervals l+1) =
      expandAssignedAux V γ r (wordIntervals l+1) (1+wordIntervals l+1) := by
    apply expandAssignedAux_congr
    · intro k hk _
      apply timeFunction_insertNth_other
      rw [hi]
      omega
    · intros; rfl
  have hsame : U (wordIntervals l) = Real.toNNReal t := by
    rw [← hi]
    exact timeFunction_insertNth_same i t v
  have hmid : expandedOf (γ (1+wordIntervals l)) a (U (wordIntervals l)) =
      [.letter (timedOf a (Real.toNNReal t)),.translation (γ (1+wordIntervals l))] := by
    rw [hsame]
    rcases a with ⟨k,s⟩
    cases k <;> first | rfl | exact False.elim (by simp [OperatorKind.intervalCount] at ha)
  change expandWord (timeAssignment (l++[a]++r) (i.insertNth t v)) g = _
  rw [expandedWord_eq,expandAssignedAux_append,expandAssignedAux_append]
  change ExpandedOperator.translation (g 0) :: (expandAssignedAux U γ l 0 1 ++
      expandAssignedAux U γ [a] (0+wordIntervals l) (1+wordIntervals l) ++
      expandAssignedAux U γ r (0+wordIntervals (l++[a])) (1+wordIntervals (l++[a]))) = _
  rw [expandAssignedAux_cons]
  simp only [wordIntervals_append,show wordIntervals [a] = 1 from ha,Nat.zero_add,expandAssignedAux,timeAssignmentAux,
    expandWordAux,List.append_nil,Nat.add_assoc] at *
  rw [hleft,hright,hmid]
  simp [firstContext,lastContext,V,γ,List.append_assoc,Nat.add_assoc,expandAssignedAux,i]

end Novikov.PathCalculus
