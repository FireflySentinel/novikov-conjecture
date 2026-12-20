module

public import Novikov.PathParity

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr
open scoped NNReal ContDiff

variable {G : Type*} [Group G]

theorem ChartConnection.O_smooth (C : ChartConnection G) (f : ChartFamily G) (hf : chartSmooth f) :
    chartSmooth (C.O f) := fun n labels =>
  ((Gr.GCD.oneForm (C.smooth n labels)).d (by simp)).mul (hf n labels)

theorem ChartConnection.K_smooth (C : ChartConnection G) (u : ℝ≥0) (f : ChartFamily G) (hf : chartSmooth f) :
    chartSmooth (C.K u f) := fun n _labels =>
  evalAtTime_smooth (gcd_horizontal _ (weightedPullback_smooth _ _ _ (C.smooth (n+1) _) (hf (n+1) _))) _ _

theorem ChartConnection.H_smooth (C : ChartConnection G) (u : ℝ≥0) (f : ChartFamily G) (hf : chartSmooth f) :
    chartSmooth (C.H u f) := fun n _labels =>
  evalAtTime_smooth (gcd_ins _ (weightedPullback_smooth _ _ _ (C.smooth (n+1) _) (hf (n+1) _))) _ _

theorem ChartConnection.Y_smooth (C : ChartConnection G) (u : ℝ≥0) (f : ChartFamily G) (hf : chartSmooth f) :
    chartSmooth (C.Y u f) := by
  intro n labels
  apply evalAtTime_smooth
  apply Gr.GCD.neg
  apply Gr.GCD.mul
  · exact curvatureIntegral_smooth _ _ (pulledConnectionCoeff_smooth _ _ _ (C.smooth (n+1) _))
  · exact gcd_ins _ (weightedPullback_smooth _ _ _ (C.smooth (n+1) _) (hf (n+1) _))

theorem ChartConnection.L_smooth (C : ChartConnection G) (u : ℝ≥0) (f : ChartFamily G) (hf : chartSmooth f) :
    chartSmooth (C.L u f) := by
  intro n labels
  apply evalAtTime_smooth
  apply Gr.GCD.mul
  · exact curvatureIntegral_smooth _ _ (pulledConnectionCoeff_smooth _ _ _ (C.smooth (n+1) _))
  · exact gcd_horizontal _ (weightedPullback_smooth _ _ _ (C.smooth (n+1) _) (hf (n+1) _))

theorem ChartConnection.timeDerivativeK_smooth (C : ChartConnection G) (u : ℝ≥0) (f : ChartFamily G) (hf : chartSmooth f) :
    chartSmooth (C.timeDerivativeK u f) := fun n _labels =>
  evalAtTime_smooth (gcd_gpd _ (gcd_horizontal _ (weightedPullback_smooth _ _ _ (C.smooth (n+1) _) (hf (n+1) _)))) _ _

theorem ChartConnection.timeDerivativeL_smooth (C : ChartConnection G) (u : ℝ≥0) (f : ChartFamily G) (hf : chartSmooth f) :
    chartSmooth (C.timeDerivativeL u f) := by
  intro n labels
  apply evalAtTime_smooth
  apply gcd_gpd
  apply Gr.GCD.mul
  · exact curvatureIntegral_smooth _ _ (pulledConnectionCoeff_smooth _ _ _ (C.smooth (n+1) _))
  · exact gcd_horizontal _ (weightedPullback_smooth _ _ _ (C.smooth (n+1) _) (hf (n+1) _))

theorem applyTimed_smooth (C : ChartConnection G) (a : TimedOperator) (f : ChartFamily G) (hf : chartSmooth f) :
    chartSmooth (applyTimed C a f) := by
  cases a with
  | differential s => exact C.D_smooth f hf
  | curvature s => exact C.O_smooth f hf
  | interval k s u =>
      cases k
      · exact C.H_smooth u f hf
      · exact C.Y_smooth u f hf
      · exact C.K_smooth u f hf
      · exact C.L_smooth u f hf

theorem weightedPullback_add (S : Finset ℤ) (j : ℤ) (c : (ℤ→ℝ)→ℤ→ℝ) (f g : LocalForm) (v : ℤ→ℝ) :
    weightedPullback S j c (f+g) v = weightedPullback S j c f v + weightedPullback S j c g v := by
  simp [weightedPullback,motionPullback,motionHorizontal,motionVertical,horizontal,Pi.add_apply,omitAxis_add,
    mul_add, smul_add]
  abel

theorem ChartConnection.D_add (C : ChartConnection G) (f g : ChartFamily G) (hf : chartSmooth f) (hg : chartSmooth g) :
    C.D (f+g) = C.D f+C.D g := by
  funext n labels v
  unfold ChartConnection.D covariant
  simp only [Pi.add_apply]
  have h := Gr.d_add ((hf n labels).of_le (by simp)) ((hg n labels).of_le (by simp)) v
  change Gr.d (f n labels + g n labels) v = _ at h
  rw [h]
  rw [mul_add]
  abel

theorem ChartConnection.K_add (C : ChartConnection G) (u : ℝ≥0) (f g : ChartFamily G) :
    C.K u (f+g) = C.K u f+C.K u g := by
  funext n labels v
  simp [ChartConnection.K,evalAtTime,weightedK,horizontal,Pi.add_apply,weightedPullback_add,omitAxis_add]

theorem ChartConnection.H_add (C : ChartConnection G) (u : ℝ≥0) (f g : ChartFamily G) :
    C.H u (f+g) = C.H u f+C.H u g := by
  funext n labels v
  simp [ChartConnection.H,evalAtTime,weightedH,vertical,Pi.add_apply,weightedPullback_add]

theorem ChartConnection.Y_add (C : ChartConnection G) (u : ℝ≥0) (f g : ChartFamily G) :
    C.Y u (f+g) = C.Y u f+C.Y u g := by
  funext n labels v
  simp [ChartConnection.Y,evalAtTime,weightedY,weightedH,vertical,Pi.add_apply,weightedPullback_add,mul_add]
  abel

theorem ChartConnection.L_add (C : ChartConnection G) (u : ℝ≥0) (f g : ChartFamily G) :
    C.L u (f+g) = C.L u f+C.L u g := by
  funext n labels v
  simp [ChartConnection.L,evalAtTime,weightedL,weightedK,horizontal,Pi.add_apply,weightedPullback_add,omitAxis_add,mul_add]

theorem applyTimed_add (C : ChartConnection G) (a : TimedOperator) (f g : ChartFamily G) (hf : chartSmooth f) (hg : chartSmooth g) :
    applyTimed C a (f+g) = applyTimed C a f+applyTimed C a g := by
  cases a with
  | differential s => exact C.D_add f g hf hg
  | curvature s => funext n labels v; simp [applyTimed,ChartConnection.O,mul_add]
  | interval k s u =>
    cases k
    · exact C.H_add u f g
    · exact C.Y_add u f g
    · exact C.K_add u f g
    · exact C.L_add u f g

def smoothCharts (G : Type*) [Group G] : AddSubgroup (ChartFamily G) where
  carrier := {f | chartSmooth f}
  zero_mem' := fun _n _labels => Gr.GCD.const 0
  add_mem' := fun hf hg n labels => (hf n labels).add (hg n labels)
  neg_mem' := fun hf n labels => (hf n labels).neg

abbrev SmoothChart (G : Type*) [Group G] := smoothCharts G

def smoothApply (C : ChartConnection G) (a : TimedOperator) : SmoothChart G →+ SmoothChart G where
  toFun f := ⟨applyTimed C a f,applyTimed_smooth C a f f.property⟩
  map_add' f g := Subtype.ext (applyTimed_add C a f g f.property g.property)
  map_zero' := by
    apply Subtype.ext
    have h := applyTimed_add C a (0 : ChartFamily G) 0 (smoothCharts G).zero_mem (smoothCharts G).zero_mem
    simp only [add_zero] at h
    change applyTimed C a 0 = 0
    exact (add_left_cancel (show applyTimed C a 0 + 0 = applyTimed C a 0 + applyTimed C a 0 by simpa using h)).symm

def smoothParity : SmoothChart G →+ SmoothChart G where
  toFun f := ⟨parityOperator f,fun n labels => (f.property n labels).bar⟩
  map_zero' := by apply Subtype.ext; funext n labels v; simp [parityOperator_def]
  map_add' f g := by apply Subtype.ext; funext n labels v; simp [parityOperator_def]

def smoothTranslation (g : G) : SmoothChart G →+ SmoothChart G where
  toFun f := ⟨translationOperator g f,fun n labels => f.property n _⟩
  map_zero' := by apply Subtype.ext; rfl
  map_add' f h := by apply Subtype.ext; rfl

def smoothFirst (C : ChartConnection G) (a : ExpandedOperator G) : SmoothChart G →+ SmoothChart G :=
  match a with
  | .translation g => smoothTranslation g
  | .letter a => if a.side = .x then smoothApply C a else if a.odd then smoothParity else AddMonoidHom.id _

def smoothSecond (C : ChartConnection G) (a : ExpandedOperator G) : SmoothChart G →+ SmoothChart G :=
  match a with
  | .translation g => smoothTranslation g⁻¹
  | .letter a => if a.side = .y then smoothApply C a else AddMonoidHom.id _

theorem smoothFirst_apply (C : ChartConnection G) (a : ExpandedOperator G) (f : SmoothChart G) :
    ((smoothFirst C a f : SmoothChart G) : ChartFamily G) = applyFirst C a f := by
  cases a with
  | translation g => rfl
  | letter a => simp only [smoothFirst,applyFirst]; split_ifs <;> rfl

theorem smoothSecond_apply (C : ChartConnection G) (a : ExpandedOperator G) (f : SmoothChart G) :
    ((smoothSecond C a f : SmoothChart G) : ChartFamily G) = applySecond C a f := by
  cases a with
  | translation g => rfl
  | letter a => simp only [smoothSecond,applySecond]; split_ifs <;> rfl

def smoothFirstWord (C : ChartConnection G) : List (ExpandedOperator G) → SmoothChart G →+ SmoothChart G
  | [] => AddMonoidHom.id _
  | a::w => (smoothFirst C a).comp (smoothFirstWord C w)

def smoothSecondWord (C : ChartConnection G) : List (ExpandedOperator G) → SmoothChart G →+ SmoothChart G
  | [] => AddMonoidHom.id _
  | a::w => (smoothSecondWord C w).comp (smoothSecond C a)

theorem smoothFirstWord_eval (C : ChartConnection G) (w : List (ExpandedOperator G)) (f : SmoothChart G) :
    ((smoothFirstWord C w f : SmoothChart G) : ChartFamily G) = evaluateFirst C w f := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [smoothFirstWord,AddMonoidHom.comp_apply,smoothFirst_apply,ih,evaluateFirst]

theorem smoothSecondWord_eval (C : ChartConnection G) (w : List (ExpandedOperator G)) (f : SmoothChart G) :
    ((smoothSecondWord C w f : SmoothChart G) : ChartFamily G) = evaluateSecond C w f := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih => simp [smoothSecondWord,AddMonoidHom.comp_apply,ih,smoothSecond_apply,evaluateSecond]

def smoothProbe (q : ChartTestValue G) : SmoothChart G →+ ℝ where
  toFun f := q.evaluate f
  map_zero' := by simp [ChartTestValue.evaluate]
  map_add' f g := chartTestValue_eval_add q f g

theorem smoothParity_square (f : SmoothChart G) : smoothParity (smoothParity f) = f :=
  Subtype.ext (parityOperator_square (f : ChartFamily G))

theorem smoothParity_applyTimed (C : ChartConnection G) (a : TimedOperator) (f : SmoothChart G) :
    smoothParity (smoothApply C a f) = if a.odd then -smoothApply C a (smoothParity f) else smoothApply C a (smoothParity f) := by
  cases a with
  | differential t => exact Subtype.ext (parity_D_chart C f f.property)
  | curvature t => exact Subtype.ext (parity_O C f)
  | interval k t u =>
    cases k
    · exact Subtype.ext (parity_H C u f)
    · exact Subtype.ext (parity_Y C u f)
    · exact Subtype.ext (parity_K C u f)
    · exact Subtype.ext (parity_L C u f)

def smoothTimeDerivative (C : ChartConnection G) (k : IntervalKind) (u : ℝ≥0) (f : SmoothChart G) : SmoothChart G :=
  if k = .K then ⟨C.timeDerivativeK u f,C.timeDerivativeK_smooth u f f.property⟩
  else ⟨C.timeDerivativeL u f,C.timeDerivativeL_smooth u f f.property⟩

theorem smoothD_square (C : ChartConnection G) (t : Side) (f : SmoothChart G) :
    smoothApply C (.differential t) (smoothApply C (.differential t) f) = smoothApply C (.curvature t) f :=
  Subtype.ext (C.D_square f f.property)

theorem smoothD_O_commute (C : ChartConnection G) (s t : Side) (f : SmoothChart G) :
    smoothApply C (.differential s) (smoothApply C (.curvature t) f) =
      smoothApply C (.curvature t) (smoothApply C (.differential s) f) :=
  Subtype.ext (C.D_O_commute f f.property)

theorem smoothDH (C : ChartConnection G) (s : Side) (u : ℝ≥0) (f : SmoothChart G) :
    smoothApply C (.differential s) (smoothApply C (.interval .H s u) f) +
      smoothApply C (.interval .H s u) (smoothApply C (.differential s) f) =
      smoothTimeDerivative C .K u f + smoothApply C (.interval .Y s u) f :=
  Subtype.ext (C.DH_commutator u f f.property)

theorem smoothDY (C : ChartConnection G) (s : Side) (u : ℝ≥0) (f : SmoothChart G) :
    smoothApply C (.differential s) (smoothApply C (.interval .Y s u) f) -
      smoothApply C (.interval .Y s u) (smoothApply C (.differential s) f) =
      smoothApply C (.curvature s) (smoothApply C (.interval .H s u) f) -
      smoothApply C (.interval .H s u) (smoothApply C (.curvature s) f) +
      smoothTimeDerivative C .L u f :=
  Subtype.ext (C.DY_commutator u f f.property)

theorem smoothDK (C : ChartConnection G) (s : Side) (u : ℝ≥0) (f : SmoothChart G) :
    smoothApply C (.differential s) (smoothApply C (.interval .K s u) f) -
      smoothApply C (.interval .K s u) (smoothApply C (.differential s) f) =
      -smoothApply C (.interval .L s u) f :=
  Subtype.ext (C.DK_commutator u f f.property)

theorem smoothDL (C : ChartConnection G) (s : Side) (u : ℝ≥0) (f : SmoothChart G) :
    smoothApply C (.differential s) (smoothApply C (.interval .L s u) f) +
      smoothApply C (.interval .L s u) (smoothApply C (.differential s) f) =
      -(smoothApply C (.curvature s) (smoothApply C (.interval .K s u) f) -
        smoothApply C (.interval .K s u) (smoothApply C (.curvature s) f)) :=
  Subtype.ext (C.DL_commutator u f f.property)

def smoothPairValue (C : ChartConnection G) (w : TimedWord) (x y : SmoothChart G →+ ℝ) (f g : SmoothChart G) : ℝ :=
  x (smoothFirstWord C (w.map ExpandedOperator.letter) f) *
    y (smoothSecondWord C (w.map ExpandedOperator.letter) g)

def smoothTimeDerivativePair (C : ChartConnection G) (s : Side) (k : IntervalKind) (u : ℝ≥0)
    (x y : SmoothChart G →+ ℝ) (f g : SmoothChart G) : ℝ :=
  match s with
  | .x => x (smoothTimeDerivative C k u f) * y g
  | .y => x (if k = .K then f else smoothParity f) * y (smoothTimeDerivative C k u g)

def smoothBracketValue (C : ChartConnection G) (s : Side) (a : TimedOperator)
    (x y : SmoothChart G →+ ℝ) (f g : SmoothChart G) : ℝ :=
  match a with
  | .interval k t u =>
    if s = t then
      let v := fun w => smoothPairValue C w x y f g
      match k with
      | .H => smoothTimeDerivativePair C t .K u x y f g + v [.interval .Y t u]
      | .Y => v [.curvature t, .interval .H t u] - v [.interval .H t u, .curvature t] +
          (if s = .x then 1 else -1) * smoothTimeDerivativePair C t .L u x y f g
      | .K => (if s = .x then -1 else 1) * v [.interval .L t u]
      | .L => (if s = .x then -1 else 1) *
          (v [.curvature t, .interval .K t u] - v [.interval .K t u, .curvature t])
    else 0
  | .differential t => if s = t then 2 * smoothPairValue C [.curvature t] x y f g else 0
  | .curvature _ => 0

theorem smooth_localBracket (C : ChartConnection G) (s : Side) (a : TimedOperator)
    (x y : SmoothChart G →+ ℝ) (f g : SmoothChart G) :
    smoothPairValue C [.differential s,a] x y f g -
      (if a.odd then -1 else 1) * smoothPairValue C [a,.differential s] x y f g =
      smoothBracketValue C s a x y f g := by
  have hDH (q : SmoothChart G →+ ℝ) (s : Side) (u : ℝ≥0) (F : SmoothChart G) :=
    congrArg q (smoothDH C s u F)
  have hDY (q : SmoothChart G →+ ℝ) (s : Side) (u : ℝ≥0) (F : SmoothChart G) :=
    congrArg q (smoothDY C s u F)
  have hDK (q : SmoothChart G →+ ℝ) (s : Side) (u : ℝ≥0) (F : SmoothChart G) :=
    congrArg q (smoothDK C s u F)
  have hDL (q : SmoothChart G →+ ℝ) (s : Side) (u : ℝ≥0) (F : SmoothChart G) :=
    congrArg q (smoothDL C s u F)
  simp only [map_add,map_sub,map_neg] at hDH hDY hDK hDL
  cases s <;> cases a with
  | differential t =>
    cases t <;>
      simp [smoothPairValue,smoothBracketValue,smoothFirstWord,smoothSecondWord,smoothFirst,
        smoothSecond,TimedOperator.side,TimedOperator.odd,smoothD_square,smoothParity_square,smoothParity_applyTimed]
    all_goals ring
  | curvature t =>
    cases t <;>
      simp [smoothPairValue,smoothBracketValue,smoothFirstWord,smoothSecondWord,smoothFirst,
        smoothSecond,TimedOperator.side,TimedOperator.odd,smoothD_O_commute,smoothParity_applyTimed]
  | interval k t u =>
    cases t <;> cases k <;>
      simp [smoothPairValue,smoothBracketValue,smoothTimeDerivativePair,smoothFirstWord,smoothSecondWord,
        smoothFirst,smoothSecond,TimedOperator.side,TimedOperator.odd,smoothParity_square,smoothParity_applyTimed] <;>
      first
      | rw [← add_mul, hDH x _ u f]
        ring
      | rw [← sub_mul, hDY x _ u f]
        ring
      | rw [← sub_mul, hDK x _ u f]
        ring
      | rw [← add_mul, hDL x _ u f]
        ring
      | rw [← mul_add, add_comm _ (y (smoothApply C (.differential .y) (smoothApply C (.interval .H .y u) g))),hDH y _ u g]
        ring
      | rw [← mul_sub, ← neg_sub,hDY y _ u g]
        ring
      | rw [← mul_sub, ← neg_sub,hDK y _ u g]
        ring
      | rw [← mul_add, add_comm _ (y (smoothApply C (.differential .y) (smoothApply C (.interval .L .y u) g))),hDL y _ u g]
        ring

def smoothContextPairValue (C : ChartConnection G) (p q : List (ExpandedOperator G))
    (w : TimedWord) (x y : ChartTestValue G) (f g : SmoothChart G) : ℝ :=
  let l := p ++ w.map ExpandedOperator.letter ++ q
  x.evaluate (evaluateFirst C l f) * y.evaluate (evaluateSecond C l g)

theorem smoothContextPairValue_eq (C : ChartConnection G) (p q : List (ExpandedOperator G))
    (w : TimedWord) (x y : ChartTestValue G) (f g : SmoothChart G) :
    smoothContextPairValue C p q w x y f g =
      smoothPairValue C w ((smoothProbe x).comp (smoothFirstWord C p)) ((smoothProbe y).comp (smoothSecondWord C q))
        (smoothFirstWord C q f) (smoothSecondWord C p g) := by
  simp only [smoothContextPairValue,smoothPairValue,AddMonoidHom.comp_apply]
  change _ = x.evaluate _ * y.evaluate _
  simp only [smoothFirstWord_eval,smoothSecondWord_eval,evaluateFirst_append,evaluateSecond_append]

theorem actual_contextBracket (C : ChartConnection G) (s : Side) (a : TimedOperator)
    (p q : List (ExpandedOperator G)) (x y : ChartTestValue G) (f g : SmoothChart G) :
    smoothContextPairValue C p q [.differential s,a] x y f g -
      (if a.odd then -1 else 1) * smoothContextPairValue C p q [a,.differential s] x y f g =
      smoothBracketValue C s a ((smoothProbe x).comp (smoothFirstWord C p)) ((smoothProbe y).comp (smoothSecondWord C q))
        (smoothFirstWord C q f) (smoothSecondWord C p g) := by
  rw [smoothContextPairValue_eq,smoothContextPairValue_eq,smooth_localBracket]

end Novikov.PathCalculus
