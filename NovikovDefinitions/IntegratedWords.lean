module

public import NovikovDefinitions.OperatorWords
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace Novikov.IntegratedWords

open Novikov.PathCalculus Set Filter
open scoped Topology BigOperators

abbrev Times (m : ℕ) := Fin m → ℝ

def orthant (m : ℕ) : Set (Times m) := {u | ∀ i, 0 ≤ u i}

def totalTime {m : ℕ} (u : Times m) : ℝ := ∑ i, u i

def coordDeriv {m : ℕ} (i : Fin m) (f : Times m → ℝ) (u : Times m) : ℝ :=
  derivWithin (fun t => f (Function.update u i t)) (Ici 0) (u i)

def coordDerivs {m : ℕ} : List (Fin m) → (Times m → ℝ) → Times m → ℝ
  | [], f => f
  | i::l, f => coordDeriv i (coordDerivs l f)

structure IntegratedWord (m : ℕ) where
  word : OperatorWord
  length_eq : wordIntervals word = m
  multiplier : Times m → ℝ

abbrev RawSeries := (m : ℕ) → List (IntegratedWord m)

def IsAdmissible (s : RawSeries) : Prop :=
  ∃ (T : ℝ) (c : ℕ) (C : ℕ → ℝ), 0 ≤ T ∧ (∀ j, 0 ≤ C j) ∧
    (∀ m j, ((s m).length : ℝ) ≤ (C j)^(m+1)) ∧
    ∀ m q, q ∈ s m → SyntaxBound c q.word ∧ ContDiffOn ℝ (⊤ : ℕ∞) q.multiplier (orthant m) ∧
      (∀ u ∈ orthant m, T < totalTime u → q.multiplier u = 0) ∧
      ∀ l u, u ∈ orthant m → |coordDerivs l q.multiplier u| ≤ (C l.length)^(m+1)

abbrev AdmissibleSeries := {s : RawSeries // IsAdmissible s}

def intervalSides : OperatorWord → List Side
  | [] => []
  | q::w => if q.kind.intervalCount = 1 then q.side::intervalSides w else intervalSides w

def IntegratedWord.intervalSide {m : ℕ} (q : IntegratedWord m) (i : Fin m) : Side :=
  (intervalSides q.word)[i.val]'(by
    have h (w : OperatorWord) : (intervalSides w).length = wordIntervals w := by
      induction w with
      | nil => rfl
      | cons a w ih =>
        rcases a with ⟨k,s⟩
        cases k <;> simp [intervalSides,wordIntervals,OperatorKind.intervalCount,ih] <;> omega
    rw [h,q.length_eq]
    exact i.isLt)

def sideTime {m : ℕ} (q : IntegratedWord m) (s : Side) (u : Times m) : ℝ :=
  ∑ i, if q.intervalSide i = s then u i else 0

def HasTotalSupport (s : RawSeries) (T : ℝ) : Prop :=
  ∀ m q, q ∈ s m → ∀ u ∈ orthant m, totalTime u < T → q.multiplier u = 0

def HasSideSupport (s : RawSeries) (ξ : Side) (T : ℝ) : Prop :=
  ∀ m q, q ∈ s m → ∀ u ∈ orthant m, sideTime q ξ u < T → q.multiplier u = 0

def frontTimes {m n : ℕ} (u : Times (m+n)) : Times m := fun i => u (Fin.castAdd n i)

def backTimes {m n : ℕ} (u : Times (m+n)) : Times n := fun i => u (Fin.natAdd m i)

def IntegratedWord.cast {m n : ℕ} (h : m = n) (q : IntegratedWord m) : IntegratedWord n := h ▸ q

structure FamilyWord (B : Type*) (m : ℕ) where
  word : OperatorWord
  length_eq : wordIntervals word = m
  multiplier : B → Times m → ℝ

abbrev RawFamily (B : Type*) := (m : ℕ) → List (FamilyWord B m)

def FamilyWord.atParam {B : Type*} {m : ℕ} (q : FamilyWord B m) (b : B) : IntegratedWord m :=
  ⟨q.word,q.length_eq,q.multiplier b⟩

def familyAt {B : Type*} (s : RawFamily B) (b : B) : RawSeries := fun m => (s m).map fun q => q.atParam b

def IsAdmissibleFamily {B : Type*} [TopologicalSpace B] (s : RawFamily B) : Prop :=
  ∃ (T : ℝ) (c : ℕ) (C : ℕ → ℝ), 0 ≤ T ∧ (∀ j, 0 ≤ C j) ∧
    (∀ m j, ((s m).length:ℝ) ≤ C j^(m+1)) ∧
    ∀ m q, q ∈ s m → SyntaxBound c q.word ∧
      (∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (q.multiplier b) (orthant m)) ∧
      (∀ b u, u ∈ orthant m → T < totalTime u → q.multiplier b u = 0) ∧
      (∀ b l u, u ∈ orthant m → |coordDerivs l (q.multiplier b) u| ≤ C l.length^(m+1)) ∧
      (∀ l u, u ∈ orthant m → Continuous fun b => coordDerivs l (q.multiplier b) u)

def constantFamily (B : Type*) (s : RawSeries) : RawFamily B := fun m =>
  (s m).map fun q => ⟨q.word,q.length_eq,fun _ => q.multiplier⟩

def sumRaw (a b : RawSeries) : RawSeries := fun m => a m++b m

def negRaw (a : RawSeries) : RawSeries := fun m => (a m).map fun q => {q with multiplier := fun u => -q.multiplier u}

def concatWord {m n : ℕ} (a : IntegratedWord m) (b : IntegratedWord n) : IntegratedWord (m+n) where
  word := a.word ++ b.word
  length_eq := by
    rw [wordIntervals,List.map_append,List.sum_append]
    exact congrArg₂ (·+·) a.length_eq b.length_eq
  multiplier := fun u => a.multiplier (frontTimes u)*b.multiplier (backTimes u)

def mulRaw (a b : RawSeries) : RawSeries := fun m =>
  (Finset.HasAntidiagonal.antidiagonal m).toList.attach.flatMap fun p =>
    (a p.1.1).flatMap fun x => (b p.1.2).map fun y =>
      (concatWord x y).cast (Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_toList.mp p.2))

def reverseTimes {m : ℕ} (u : Times m) : Times m := fun i => u i.rev

def adjointLetter (q : OperatorLetter) : OperatorLetter := {q with side := q.side.other}

def adjointWord : OperatorWord → OperatorWord := fun w => w.reverse.map adjointLetter

def starWord {m : ℕ} (q : IntegratedWord m) : IntegratedWord m where
  word := adjointWord q.word
  length_eq := by
    refine Eq.trans ?_ q.length_eq
    simp [adjointWord,wordIntervals,adjointLetter,List.map_map,Function.comp_def]
  multiplier := fun u => q.multiplier (reverseTimes u)

def starRaw (a : RawSeries) : RawSeries := fun m => (a m).map starWord

def zeroRaw : RawSeries := fun _ => []

def oneRaw : RawSeries := fun m =>
  if h : m = 0 then [⟨[],by simpa [wordIntervals] using h.symm,fun _ => 1⟩] else []

end Novikov.IntegratedWords
