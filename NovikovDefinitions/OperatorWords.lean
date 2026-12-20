module

public import NovikovDefinitions.ChartOperations

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Finset Function
open scoped BigOperators ContDiff NNReal Classical

namespace Novikov.PathCalculus

inductive IntervalKind where
  | H | Y | K | L
  deriving DecidableEq

inductive OperatorKind where
  | H | Y | K | L | D | O
  deriving DecidableEq

def OperatorKind.weight : OperatorKind → ℕ
  | .H | .K => 0
  | .Y | .L | .D => 1
  | .O => 2

def OperatorKind.exceptional : OperatorKind → ℕ
  | .K | .L | .D => 1
  | _ => 0

def OperatorKind.intervalCount : OperatorKind → ℕ
  | .H | .Y | .K | .L => 1
  | _ => 0

structure OperatorLetter where
  kind : OperatorKind
  side : Side
  deriving DecidableEq

abbrev OperatorWord := List OperatorLetter

def wordWeight (w : OperatorWord) : ℕ := (w.map (·.kind.weight)).sum

def wordExceptions (w : OperatorWord) : ℕ := (w.map (·.kind.exceptional)).sum

def wordIntervals (w : OperatorWord) : ℕ := (w.map (·.kind.intervalCount)).sum

def SyntaxBound (c : ℕ) (w : OperatorWord) : Prop :=
  wordExceptions w ≤ c ∧ wordWeight w ≤ wordIntervals w + c

def Side.other : Side → Side
  | .x => .y
  | .y => .x

inductive TimedOperator where
  | interval (kind : IntervalKind) (side : Side) (u : ℝ≥0)
  | differential (side : Side)
  | curvature (side : Side)
  deriving DecidableEq

abbrev TimedWord := List TimedOperator

def TimedOperator.time (a : TimedOperator) (s : Side) : ℝ≥0 :=
  match a with
  | .interval _ r u => if s = r then u else 0
  | _ => 0

def TimedOperator.other : TimedOperator → TimedOperator
  | .interval k s u => .interval k s.other u
  | .differential s => .differential s.other
  | .curvature s => .curvature s.other

def wordTime (w : TimedWord) (s : Side) : ℝ≥0 := (w.map fun a => a.time s).sum

def wordOther (w : TimedWord) : TimedWord := w.reverse.map TimedOperator.other

inductive SingleLetter (G : Type*) where
  | translate (g : G)
  | interval (kind : IntervalKind) (u : ℝ≥0)
  | curvature

end Novikov.PathCalculus

