module

public import NovikovDefinitions.PathOperators
public import NovikovDefinitions.IntegratedWords
public import NovikovDefinitions.CrossedProduct
public import NovikovDefinitions.FormParity

@[expose] public section

noncomputable section

open scoped NNReal ContDiff

namespace Novikov.PathCalculus

open MeasureTheory

variable {G : Type*} [Group G]

def parityOperator (f : ChartFamily G) : ChartFamily G := fun n labels v => Gr.barFun (f n labels v)

def translationOperator (g : G) (f : ChartFamily G) : ChartFamily G :=
  fun n labels => f n (fun i => g⁻¹ * labels i)

def timeAssignmentAux (u : ℕ → ℝ≥0) : OperatorWord → ℕ → TimedWord
  | [], _ => []
  | a :: w, k =>
    match a.kind with
    | .H => .interval .H a.side (u k) :: timeAssignmentAux u w (k+1)
    | .Y => .interval .Y a.side (u k) :: timeAssignmentAux u w (k+1)
    | .K => .interval .K a.side (u k) :: timeAssignmentAux u w (k+1)
    | .L => .interval .L a.side (u k) :: timeAssignmentAux u w (k+1)
    | .D => .differential a.side :: timeAssignmentAux u w k
    | .O => .curvature a.side :: timeAssignmentAux u w k

def timeAssignment {m : ℕ} (w : OperatorWord) (u : Fin m → ℝ) : TimedWord :=
  timeAssignmentAux (fun i => if h : i < m then Real.toNNReal (u ⟨i,h⟩) else 0) w 0

inductive ExpandedOperator (G : Type*) where
  | letter (a : TimedOperator)
  | translation (g : G)

def expandWordAux (g : ℕ → G) : TimedWord → ℕ → List (ExpandedOperator G)
  | [], _ => []
  | a :: w, k => match a with
    | .interval _ _ _ => .letter a :: .translation (g k) :: expandWordAux g w (k+1)
    | _ => .letter a :: expandWordAux g w k

def expandWord {m : ℕ} (w : TimedWord) (g : Fin (m+1) → G) : List (ExpandedOperator G) :=
  .translation (g 0) :: expandWordAux (fun i => if h : i < m+1 then g ⟨i,h⟩ else 1) w 1

def applyTimed (C : ChartConnection G) (a : TimedOperator) : ChartFamily G → ChartFamily G :=
  match a with
  | .interval .H _ u => C.H u
  | .interval .Y _ u => C.Y u
  | .interval .K _ u => C.K u
  | .interval .L _ u => C.L u
  | .differential _ => C.D
  | .curvature _ => C.O

def TimedOperator.side : TimedOperator → Side
  | .interval _ s _ => s
  | .differential s => s
  | .curvature s => s

def TimedOperator.odd : TimedOperator → Bool
  | .interval .H _ _ | .interval .L _ _ | .differential _ => true
  | _ => false

def applyFirst (C : ChartConnection G) : ExpandedOperator G → ChartFamily G → ChartFamily G
  | .translation g => translationOperator g
  | .letter a => if a.side = .x then applyTimed C a else if a.odd then parityOperator else id

def applySecond (C : ChartConnection G) : ExpandedOperator G → ChartFamily G → ChartFamily G
  | .translation g => translationOperator g⁻¹
  | .letter a => if a.side = .y then applyTimed C a else id

def evaluateFirst (C : ChartConnection G) (w : List (ExpandedOperator G)) (f : ChartFamily G) : ChartFamily G :=
  w.foldr (applyFirst C) f

def evaluateSecond (C : ChartConnection G) (w : List (ExpandedOperator G)) (f : ChartFamily G) : ChartFamily G :=
  w.foldl (fun q a => applySecond C a q) f

structure ChartTestValue (G : Type*) [Group G] where
  form : TestForm G
  n : ℕ
  labels : Fin (n+1) → G
  v : Fin n → ℝ
  valid : validCutCoordinates v
  monomial : Finset ℤ

def ChartTestValue.evaluate (q : ChartTestValue G) (f : ChartFamily G) : ℝ := f q.n q.labels (cutCoordinates q.v) q.monomial

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

def groupCoefficient (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (l : List G) : G × A :=
  l.foldl (fun (b,a) g => (b*g, a * α b (p g))) (1,1)

def coefficientAt (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (l : List G) (h : G) : A := by
  classical
  exact if (groupCoefficient α p l).1 = h then (groupCoefficient α p l).2 else 0

def evaluateTerm {m : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (q : IntegratedWords.IntegratedWord m) (u : Fin m → ℝ) (g : Fin (m+1) → G)
    (x y : ChartTestValue G) (h : G) : A :=
  let w := expandWord (timeAssignment q.word u) g
  let r := x.evaluate (evaluateFirst C w x.form.charts) * y.evaluate (evaluateSecond C w y.form.charts)
  ((r : ℝ) : ℂ) • coefficientAt α p (List.ofFn g) h

def evaluateIntegratedWord {m : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (q : IntegratedWords.IntegratedWord m) (x y : ChartTestValue G) (h : G) : A :=
  ∫ u in IntegratedWords.orthant m, ((q.multiplier u : ℝ) : ℂ) • (∑' g : Fin (m+1) → G, evaluateTerm C α p q u g x y h)

def evaluateSeries (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (s : IntegratedWords.RawSeries) (x y : ChartTestValue G) (h : G) : A :=
  ∑' m, ((s m).map fun q => evaluateIntegratedWord C α p q x y h).sum

end Novikov.PathCalculus
