module

public import Novikov.PathTimeDerivative

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr
open scoped NNReal

variable {G : Type*} [Group G]

def ExpandedOperator.sign : ExpandedOperator G→ℝ
  | .translation _ => 1
  | .letter a => if a.odd then -1 else 1

def expandedWordSign (w : List (ExpandedOperator G)) : ℝ := (w.map ExpandedOperator.sign).prod

def expandedPairValue (C : ChartConnection G) (w : List (ExpandedOperator G))
    (x y : ChartTestValue G) (f g : SmoothChart G) : ℝ :=
  x.evaluate (evaluateFirst C w f)*y.evaluate (evaluateSecond C w g)

def localExpandedBracket (C : ChartConnection G) (s : Side) (p q : List (ExpandedOperator G))
    (a : ExpandedOperator G) (x y : ChartTestValue G) (f g : SmoothChart G) : ℝ :=
  match a with
  | .translation _ => 0
  | .letter a =>
    smoothBracketValue C s a ((smoothProbe x).comp (smoothFirstWord C p))
      ((smoothProbe y).comp (smoothSecondWord C q)) (smoothFirstWord C q f) (smoothSecondWord C p g)

theorem parity_translation (g : G) (f : ChartFamily G) :
    parityOperator (translationOperator g f) = translationOperator g (parityOperator f) := rfl

theorem actual_translationBracket (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (s : Side)
    (p q : List (ExpandedOperator G)) (a : G) (x y : ChartTestValue G) (f g : SmoothChart G) :
    expandedPairValue (R.connection τ) (p++[.letter (.differential s),.translation a]++q) x y f g =
      expandedPairValue (R.connection τ) (p++[.translation a,.letter (.differential s)]++q) x y f g := by
  simp only [expandedPairValue,evaluateFirst_append,evaluateSecond_append]
  have hF (w : ChartFamily G) : evaluateFirst (R.connection τ) [.letter (.differential s),.translation a] w =
      evaluateFirst (R.connection τ) [.translation a,.letter (.differential s)] w := by
    cases s <;> simp [evaluateFirst,applyFirst,applyTimed,TimedOperator.side,TimedOperator.odd,translation_D_chart,parity_translation]
  have hG (w : ChartFamily G) : evaluateSecond (R.connection τ) [.letter (.differential s),.translation a] w =
      evaluateSecond (R.connection τ) [.translation a,.letter (.differential s)] w := by
    cases s <;> simp [evaluateSecond,applySecond,applyTimed,TimedOperator.side,translation_D_chart]
  rw [hF,hG]

theorem actual_localExpandedBracket (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (s : Side)
    (p q : List (ExpandedOperator G)) (a : ExpandedOperator G) (x y : ChartTestValue G) (f g : SmoothChart G) :
    expandedPairValue (R.connection τ) (p++[.letter (.differential s),a]++q) x y f g -
      a.sign * expandedPairValue (R.connection τ) (p++[a,.letter (.differential s)]++q) x y f g =
      localExpandedBracket (R.connection τ) s p q a x y f g := by
  cases a with
  | translation a =>
    rw [actual_translationBracket R τ s p q a x y f g]
    simp [ExpandedOperator.sign,localExpandedBracket]
  | letter a =>
    exact actual_contextBracket (R.connection τ) s a p q x y f g

def expandedWordBracket (C : ChartConnection G) (s : Side) (p q : List (ExpandedOperator G))
    (x y : ChartTestValue G) (f g : SmoothChart G) : List (ExpandedOperator G)→ℝ
  | [] => 0
  | a::w => localExpandedBracket C s p (w++q) a x y f g +
      a.sign * expandedWordBracket C s (p++[a]) q x y f g w

theorem actual_expandedWordBracket (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (s : Side)
    (p q w : List (ExpandedOperator G)) (x y : ChartTestValue G) (f g : SmoothChart G) :
    expandedPairValue (R.connection τ) (p++[.letter (.differential s)]++w++q) x y f g -
      expandedWordSign w * expandedPairValue (R.connection τ) (p++w++[.letter (.differential s)]++q) x y f g =
      expandedWordBracket (R.connection τ) s p q x y f g w := by
  induction w generalizing p with
  | nil => simp [expandedWordSign,expandedWordBracket]
  | cons a w ih =>
    have hlocal := actual_localExpandedBracket R τ s p (w++q) a x y f g
    have hrest := ih (p++[a])
    rw [expandedWordBracket]
    rw [← hlocal,← hrest]
    simp only [expandedWordSign,List.map_cons,List.prod_cons,List.append_assoc,List.cons_append,List.nil_append]
    ring

theorem actual_crossCurvatureH (C : ChartConnection G) (s : Side) (u : ℝ≥0)
    (p q : List (ExpandedOperator G)) (x y : ChartTestValue G) (f g : SmoothChart G) :
    smoothContextPairValue C p q [.curvature s.other,.interval .H s u] x y f g =
      smoothContextPairValue C p q [.interval .H s u,.curvature s.other] x y f g := by
  rw [smoothContextPairValue_eq,smoothContextPairValue_eq]
  cases s <;> simp [Side.other,smoothPairValue,smoothFirstWord,smoothSecondWord,smoothFirst,smoothSecond,
    TimedOperator.side,TimedOperator.odd,smoothParity_applyTimed]

theorem actual_totalBracket_H (C : ChartConnection G) (s : Side) (u : ℝ≥0)
    (p q : List (ExpandedOperator G)) (x y : ChartTestValue G) (f g : SmoothChart G) :
    localExpandedBracket C .x p q (.letter (.interval .H s u)) x y f g +
      localExpandedBracket C .y p q (.letter (.interval .H s u)) x y f g =
      smoothTimeDerivativePair C s .K u ((smoothProbe x).comp (smoothFirstWord C p)) ((smoothProbe y).comp (smoothSecondWord C q))
        (smoothFirstWord C q f) (smoothSecondWord C p g) +
      smoothContextPairValue C p q [.interval .Y s u] x y f g := by
  rw [smoothContextPairValue_eq]
  cases s <;> simp [localExpandedBracket,smoothBracketValue]

theorem actual_totalBracket_Y (C : ChartConnection G) (s : Side) (u : ℝ≥0)
    (p q : List (ExpandedOperator G)) (x y : ChartTestValue G) (f g : SmoothChart G) :
    localExpandedBracket C .x p q (.letter (.interval .Y s u)) x y f g +
      localExpandedBracket C .y p q (.letter (.interval .Y s u)) x y f g =
      smoothContextPairValue C p q [.curvature .x,.interval .H s u] x y f g -
      smoothContextPairValue C p q [.interval .H s u,.curvature .x] x y f g +
      (smoothContextPairValue C p q [.curvature .y,.interval .H s u] x y f g -
       smoothContextPairValue C p q [.interval .H s u,.curvature .y] x y f g) +
      (if s = .x then 1 else -1) *
      smoothTimeDerivativePair C s .L u ((smoothProbe x).comp (smoothFirstWord C p)) ((smoothProbe y).comp (smoothSecondWord C q))
        (smoothFirstWord C q f) (smoothSecondWord C p g) := by
  have hcross := actual_crossCurvatureH C s u p q x y f g
  cases s <;>
    simp only [Side.other] at hcross <;>
    rw [hcross] <;>
    simp [localExpandedBracket,smoothBracketValue,smoothContextPairValue_eq]

end Novikov.PathCalculus
