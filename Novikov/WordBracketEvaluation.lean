module

public import Novikov.WordBracketSlots
public import Novikov.PathIntegralInterchange

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Novikov.IntegratedWords Novikov.Formal Novikov.Formal.Ser MeasureTheory Set
open scoped NNReal

variable {G : Type*} [Group G]

def assignedPairValue (C : ChartConnection G) (w : OperatorWord) (p q : List (ExpandedOperator G))
    (u : ℕ→ℝ≥0) (b : ℕ→G) (i j : ℕ) (x y : ChartTestValue G) (f g : SmoothChart G) : ℝ :=
  expandedPairValue C (p++expandAssignedAux u b w i j++q) x y f g

omit [Group G] in
theorem timedOf_sign (a : OperatorLetter) (u : ℝ≥0) :
    (ExpandedOperator.letter (timedOf a u) : ExpandedOperator G).sign = Novikov.IntegratedWords.paritySign a := by
  rcases a with ⟨k,s⟩; cases k <;> rfl

theorem actual_afterLetterDifferential (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (a : OperatorLetter) (b : G) (s : Side) (p q : List (ExpandedOperator G))
    (x y : ChartTestValue G) (f g : SmoothChart G) :
    expandedPairValue (R.connection τ) (p++afterLetter a b++[.letter (.differential s)]++q) x y f g =
      expandedPairValue (R.connection τ) (p++[.letter (.differential s)]++afterLetter a b++q) x y f g := by
  by_cases ha : a.kind.intervalCount=1
  · simp only [afterLetter,ha,ite_true]
    simpa [List.append_assoc] using (actual_translationBracket R τ s p q b x y f g).symm
  · simp [afterLetter,ha]

theorem slotBracketAux_eq_words (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (s : Side)
    (p q : List (ExpandedOperator G)) (u : ℕ→ℝ≥0) (b : ℕ→G) (i j : ℕ)
    (x y : ChartTestValue G) (f g : SmoothChart G) (a : WordSlot) :
    slotBracketAux (R.connection τ) s p q u b i j x y f g a =
      a.sign * (assignedPairValue (R.connection τ) (a.leftWord++[⟨.D,s⟩,a.letter]++a.rightWord) p q u b i j x y f g -
       Novikov.IntegratedWords.paritySign a.letter * assignedPairValue (R.connection τ) (a.leftWord++[a.letter,⟨.D,s⟩]++a.rightWord) p q u b i j x y f g) := by
  let C := R.connection τ
  let k := wordIntervals a.leftWord
  let l := a.letter.kind.intervalCount
  let P := p++expandAssignedAux u b a.leftWord i j
  let Q := expandAssignedAux u b a.rightWord (i+k+l) (j+k+l)++q
  let A := timedOf a.letter (u (i+k))
  let B := afterLetter a.letter (b (j+k))
  have he := actual_localExpandedBracket R τ s P (B++Q) (.letter A) x y f g
  have hsign : (ExpandedOperator.letter A : ExpandedOperator G).sign = Novikov.IntegratedWords.paritySign a.letter := timedOf_sign a.letter _
  change a.sign * localExpandedBracket C s P (B++expandAssignedAux u b a.rightWord (i+k+l) (j+k+l)++q) (.letter A) x y f g = _
  rw [List.append_assoc]
  change a.sign * localExpandedBracket C s P (B++Q) (.letter A) x y f g = _
  rw [← he,hsign]
  have hswap := actual_afterLetterDifferential R τ a.letter (b (j+k)) s (P++[.letter A]) Q x y f g
  have h₁ : assignedPairValue C (a.leftWord++[⟨.D,s⟩,a.letter]++a.rightWord) p q u b i j x y f g =
      expandedPairValue C (P++[.letter (.differential s),.letter A]++(B++Q)) x y f g := by
    simp only [assignedPairValue,expandAssignedAux_append,expandAssignedAux_cons,expandedOf_eq,
      OperatorKind.intervalCount,Nat.add_zero,P,Q,A,B,k,l,List.append_assoc,List.cons_append,List.nil_append]
    rfl
  have h₂ : assignedPairValue C (a.leftWord++[a.letter,⟨.D,s⟩]++a.rightWord) p q u b i j x y f g =
      expandedPairValue C (P++[.letter A]++B++[.letter (.differential s)]++Q) x y f g := by
    simp only [assignedPairValue,expandAssignedAux_append,expandAssignedAux_cons,expandedOf_eq,
      OperatorKind.intervalCount,Nat.add_zero,P,Q,A,B,k,l,List.append_assoc,List.cons_append,List.nil_append]
    rfl
  rw [h₁,h₂]
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hswap ⊢
  rw [hswap]

def wordScalar {m : ℕ} (C : ChartConnection G) (w : OperatorWord) (u : Times m)
    (b : Fin (m+1)→G) (x y : ChartTestValue G) : ℝ :=
  expandedPairValue C (expandWord (timeAssignment w u) b) x y ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩

theorem wordScalar_continuousOn {m : ℕ} (C : ChartConnection G) (w : OperatorWord)
    (b : Fin (m+1)→G) (x y : ChartTestValue G) :
    ContinuousOn (fun u : Times m => wordScalar C w u b x y) (orthant m) := by
  let W := expandedParamWord w b
  have hx := evaluateParamFirst_smooth C W (expandedParamWord_smooth w b) (JointChartSmooth.fixed x.form.smooth)
  have hy := evaluateParamSecond_smooth C W (expandedParamWord_smooth w b) (JointChartSmooth.fixed y.form.smooth)
  have hx' := (hx x.n x.labels x.monomial).parameter (cutCoordinates x.v)
  have hy' := (hy y.n y.labels y.monomial).parameter (cutCoordinates y.v)
  apply (hx'.continuous.mul hy'.continuous).continuousOn.congr
  intro u hu
  have hw := expandedParamWord_nonneg w b u hu
  change wordScalar C w u b x y = x.evaluate (evaluateParamFirst C W u x.form.charts) * y.evaluate (evaluateParamSecond C W u y.form.charts)
  rw [evaluateParamFirst_eq C W u hw,evaluateParamSecond_eq C W u hw,expandedParamWord_specialize]
  rfl

theorem cutoff_wordScalar_integrable {m : ℕ} (C : ChartConnection G) (w : OperatorWord)
    (b : Fin (m+1)→G) (x y : ChartTestValue G) :
    IntegrableOn (fun u => cutoff (totalTime u)*wordScalar C w u b x y) (orthant m) := by
  let F := fun u => cutoff (totalTime u)*wordScalar C w u b x y
  have hc : ContinuousOn F (orthant m) :=
    (cutoff_smooth.continuous.comp_continuousOn (continuous_finsetSum _ fun i _ => continuous_apply i).continuousOn).mul
      (wordScalar_continuousOn C w b x y)
  have hi : IntegrableOn F (timeSimplex m 7) := (hc.mono inter_subset_left).integrableOn_compact (timeSimplex_isCompact m 7)
  apply IntegrableOn.congr_fun (hi.integrable_indicator (measurableSet_timeSimplex m 7)).integrableOn _ (orthant_measurable m)
  intro u hu
  by_cases ht : totalTime u ≤ 7
  · exact indicator_of_mem (show u∈timeSimplex m 7 from ⟨hu,ht⟩) F
  · rw [indicator_of_notMem (show u∉timeSimplex m 7 from fun hh=>ht hh.2)]
    simp [cutoff_zero (lt_of_not_ge ht).le]

end Novikov.PathCalculus
