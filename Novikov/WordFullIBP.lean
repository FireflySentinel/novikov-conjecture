module

public import Novikov.WordSliceIBP
public import Novikov.WordBracketEvaluation

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Novikov.IntegratedWords Novikov.Formal Novikov.Formal.Ser MeasureTheory Set
open scoped NNReal

variable {G : Type*} [Group G]

theorem assignedPairValue_eq_wordScalar {m : ℕ} (C : ChartConnection G) (w : OperatorWord)
    (u : Times m) (g : Fin (m+1)→G) (x y : ChartTestValue G) :
    assignedPairValue C w [.translation (g 0)] [] (timeFunction u) (incrementFunction g) 0 1 x y
      ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩ = wordScalar C w u g x y := by
  rw [wordScalar,expandedWord_eq]
  simp [assignedPairValue]

theorem cutoff_slotBracket_integrable {m : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (s : Side)
    (a : WordSlot) (g : Fin (m+1)→G) (x y : ChartTestValue G) :
    IntegrableOn (fun u : Times m => cutoff (totalTime u) *
      slotBracketAux (R.connection τ) s [.translation (g 0)] [] (timeFunction u) (incrementFunction g) 0 1 x y
       ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩ a) (orthant m) := by
  let C := R.connection τ
  let F := fun u : Times m => cutoff (totalTime u)*wordScalar C (a.leftWord++[⟨.D,s⟩,a.letter]++a.rightWord) u g x y
  let H := fun u : Times m => cutoff (totalTime u)*wordScalar C (a.leftWord++[a.letter,⟨.D,s⟩]++a.rightWord) u g x y
  have hF : IntegrableOn F (orthant m) := cutoff_wordScalar_integrable C _ g x y
  have hH : IntegrableOn H (orthant m) := cutoff_wordScalar_integrable C _ g x y
  apply IntegrableOn.congr_fun ((hF.sub (hH.const_mul (Novikov.IntegratedWords.paritySign a.letter))).const_mul a.sign) _ (orthant_measurable m)
  intro u hu
  change a.sign*(F u-Novikov.IntegratedWords.paritySign a.letter*H u) =
    cutoff (totalTime u)*slotBracketAux C s [.translation (g 0)] [] (timeFunction u) (incrementFunction g) 0 1 x y
      ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩ a
  rw [slotBracketAux_eq_words,assignedPairValue_eq_wordScalar,assignedPairValue_eq_wordScalar]
  simp [F,H]
  ring

theorem deriv_cutoff_wordScalar_integrable {m : ℕ} (C : ChartConnection G) (w : OperatorWord)
    (b : Fin (m+1)→G) (x y : ChartTestValue G) :
    IntegrableOn (fun u => deriv cutoff (totalTime u)*wordScalar C w u b x y) (orthant m) := by
  let F := fun u => deriv cutoff (totalTime u)*wordScalar C w u b x y
  have hc : ContinuousOn F (orthant m) :=
    ((cutoff_smooth.continuous_deriv (by simp)).comp_continuousOn
      (continuous_finsetSum _ fun i _ => continuous_apply i).continuousOn).mul (wordScalar_continuousOn C w b x y)
  have hi : IntegrableOn F (timeSimplex m 7) := (hc.mono inter_subset_left).integrableOn_compact (timeSimplex_isCompact m 7)
  apply IntegrableOn.congr_fun (hi.integrable_indicator (measurableSet_timeSimplex m 7)).integrableOn _ (orthant_measurable m)
  intro u hu
  by_cases ht : totalTime u ≤ 7
  · exact indicator_of_mem (show u∈timeSimplex m 7 from ⟨hu,ht⟩) F
  · rw [indicator_of_notMem (show u∉timeSimplex m 7 from fun hh=>ht hh.2)]
    simp [cutoff_deriv_zero_of_gt (lt_of_not_ge ht)]

def intervalOperatorKind : IntervalKind→OperatorKind
  | .H => .H
  | .Y => .Y
  | .K => .K
  | .L => .L

theorem intervalOperatorKind_count (k : IntervalKind) : (intervalOperatorKind k).intervalCount=1 := by cases k <;> rfl

theorem wordScalar_replace_interval {n : ℕ} (C : ChartConnection G) (a : WordSlot)
    (ha : a.letter.kind.intervalCount=1) (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=n+1)
    (k : IntervalKind) (v : Times n) (g : Fin (n+2)→G) (t : ℝ) (x y : ChartTestValue G) :
    let i := intervalPosition a.leftWord a.rightWord a.letter ha hlen
    wordScalar C (a.leftWord++[⟨intervalOperatorKind k,a.letter.side⟩]++a.rightWord) (i.insertNth t v) g x y =
      smoothContextPairValue C (firstContext a.leftWord (i.insertNth 0 v) g) (lastContext a.leftWord a.rightWord (i.insertNth 0 v) g)
        [.interval k a.letter.side (Real.toNNReal t)] x y ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩ := by
  let a' : OperatorLetter := ⟨intervalOperatorKind k,a.letter.side⟩
  have ha' : a'.kind.intervalCount=1 := intervalOperatorKind_count k
  have hlen' : wordIntervals (a.leftWord++[a']++a.rightWord)=n+1 := by
    rw [wordIntervals_append,wordIntervals_append,show wordIntervals [a']=1 from ha']
    rw [wordIntervals_append,wordIntervals_append,show wordIntervals [a.letter]=1 from ha] at hlen
    exact hlen
  let i := intervalPosition a.leftWord a.rightWord a.letter ha hlen
  have hi : intervalPosition a.leftWord a.rightWord a' ha' hlen' = i := Fin.ext rfl
  have he := expandedWord_insert_split a.leftWord a.rightWord a' ha' hlen' v g t
  dsimp only at he
  rw [hi] at he
  change wordScalar C _ (i.insertNth t v) g x y = _
  unfold wordScalar
  rw [he]
  have hkind : timedOf a' (Real.toNNReal t) = .interval k a.letter.side (Real.toNNReal t) := by cases k <;> rfl
  rw [hkind]
  rfl

theorem cutoff_zeroFaceScalar_integrable {n : ℕ} (C : ChartConnection G) (w : OperatorWord)
    (i : Fin (n+1)) (g : Fin (n+2)→G) (x y : ChartTestValue G) :
    IntegrableOn (fun v => cutoff (totalTime v)*wordScalar C w (i.insertNth 0 v) g x y) (orthant n) := by
  let F := fun v => cutoff (totalTime v)*wordScalar C w (i.insertNth 0 v) g x y
  have hW := (wordScalar_continuousOn C w g x y).comp (faceMap_smooth i).continuous.continuousOn
    (fun v hv => faceMap_orthant i v hv)
  have hc : ContinuousOn F (orthant n) :=
    (cutoff_smooth.continuous.comp_continuousOn (continuous_finsetSum _ fun i _=>continuous_apply i).continuousOn).mul hW
  have hi : IntegrableOn F (timeSimplex n 7) := (hc.mono inter_subset_left).integrableOn_compact (timeSimplex_isCompact n 7)
  apply IntegrableOn.congr_fun (hi.integrable_indicator (measurableSet_timeSimplex n 7)).integrableOn _ (orthant_measurable n)
  intro u hu
  by_cases ht : totalTime u≤7
  · exact indicator_of_mem (show u∈timeSimplex n 7 from ⟨hu,ht⟩) F
  · rw [indicator_of_notMem (show u∉timeSimplex n 7 from fun hh=>ht hh.2)]
    simp [cutoff_zero (lt_of_not_ge ht).le]

theorem slot_H_integral_allTimes (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (a : WordSlot)
    (ha : a.letter.kind = .H) {n : ℕ} (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=n+1)
    (hl : ∀ b∈a.leftWord,b.kind≠.D) (hr : ∀ b∈a.rightWord,b.kind≠.D)
    (g : Fin (n+2)→G) (x y : ChartTestValue G) :
    let i := intervalPosition a.leftWord a.rightWord a.letter (by simp [ha,OperatorKind.intervalCount]) hlen
    let C := R.connection τ
    let f : SmoothChart G := ⟨x.form.charts,x.form.smooth⟩
    let z : SmoothChart G := ⟨y.form.charts,y.form.smooth⟩
    let wY := a.leftWord++[⟨.Y,a.letter.side⟩]++a.rightWord
    let wK := a.leftWord++[⟨.K,a.letter.side⟩]++a.rightWord
    (∫ u in orthant (n+1), cutoff (totalTime u) *
      (slotBracketAux C .x [.translation (g 0)] [] (timeFunction u) (incrementFunction g) 0 1 x y f z a +
       slotBracketAux C .y [.translation (g 0)] [] (timeFunction u) (incrementFunction g) 0 1 x y f z a)) =
      a.sign * ((∫ u in orthant (n+1), cutoff (totalTime u)*wordScalar C wY u g x y) -
        (∫ v in orthant n, cutoff (totalTime v)*wordScalar C wK (i.insertNth 0 v) g x y) -
        ∫ u in orthant (n+1), deriv cutoff (totalTime u)*wordScalar C wK u g x y) := by
  dsimp only
  have hi : a.letter.kind.intervalCount=1 := by simp [ha,OperatorKind.intervalCount]
  let i := intervalPosition a.leftWord a.rightWord a.letter hi hlen
  let C := R.connection τ
  let f : SmoothChart G := ⟨x.form.charts,x.form.smooth⟩
  let z : SmoothChart G := ⟨y.form.charts,y.form.smooth⟩
  let wY := a.leftWord++[⟨.Y,a.letter.side⟩]++a.rightWord
  let wK := a.leftWord++[⟨.K,a.letter.side⟩]++a.rightWord
  let A := fun u : Times (n+1) => cutoff (totalTime u) *
    (slotBracketAux C .x [.translation (g 0)] [] (timeFunction u) (incrementFunction g) 0 1 x y f z a +
     slotBracketAux C .y [.translation (g 0)] [] (timeFunction u) (incrementFunction g) 0 1 x y f z a)
  let B := fun u : Times (n+1) => cutoff (totalTime u)*wordScalar C wY u g x y
  let E := fun u : Times (n+1) => deriv cutoff (totalTime u)*wordScalar C wK u g x y
  let F := fun v : Times n => cutoff (totalTime v)*wordScalar C wK (i.insertNth 0 v) g x y
  have hA : IntegrableOn A (orthant (n+1)) := by
    have h₁ := cutoff_slotBracket_integrable R τ .x a g x y
    have h₂ := cutoff_slotBracket_integrable R τ .y a g x y
    refine IntegrableOn.congr_fun (h₁.add h₂) ?_ (orthant_measurable _)
    intro u hu
    change cutoff (totalTime u)*slotBracketAux C .x [.translation (g 0)] [] (timeFunction u) (incrementFunction g) 0 1 x y f z a +
        cutoff (totalTime u)*slotBracketAux C .y [.translation (g 0)] [] (timeFunction u) (incrementFunction g) 0 1 x y f z a = A u
    unfold A
    ring
  have hB : IntegrableOn B (orthant (n+1)) := cutoff_wordScalar_integrable C wY g x y
  have hE : IntegrableOn E (orthant (n+1)) := deriv_cutoff_wordScalar_integrable C wK g x y
  have hF : IntegrableOn F (orthant n) := cutoff_zeroFaceScalar_integrable C wK i g x y
  have hinner {M : Times (n+1)→ℝ} (hM : IntegrableOn M (orthant (n+1))) :
      IntegrableOn (fun v => ∫ t in Ici (0:ℝ), M (i.insertNth t v)) (orthant n) := by
    let e : ℝ × Times n ≃ᵐ Times (n+1) := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
    have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => (volume : Measure ℝ).restrict (Ici 0)) i).symm
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i)
    rw [← orthant_measure n,← orthant_measure (n+1)] at he
    exact (he.integrable_comp_of_integrable hM).integral_prod_right
  have hBe := hinner hB
  have hEe := hinner hE
  have hslice (v : Times n) (hv : v∈orthant n) :
    (∫ t in Ici (0:ℝ), A (i.insertNth t v)) = a.sign*((∫ t in Ici (0:ℝ), B (i.insertNth t v))-F v-
      ∫ t in Ici (0:ℝ), E (i.insertNth t v)) := by
    let p := firstContext a.leftWord (i.insertNth 0 v) g
    let q := lastContext a.leftWord a.rightWord (i.insertNth 0 v) g
    have hp := firstContext_noDifferential a.leftWord (i.insertNth 0 v) g hl
    have hq := lastContext_noDifferential a.leftWord a.rightWord (i.insertNth 0 v) g hr
    have hs := slot_H_slice_integral R τ a ha hlen hl hr v hv g x y
    have hB' : (∫ t in Ici (0:ℝ), B (i.insertNth t v)) =
      ∫ t in Ici (0:ℝ), cutoff (totalTime v+t)*smoothContextPairValue C p q [.interval .Y a.letter.side (Real.toNNReal t)] x y f z := by
      apply setIntegral_congr_fun measurableSet_Ici
      intro t ht
      change B (i.insertNth t v) = _
      unfold B
      rw [totalTime_insert]
      have hh := wordScalar_replace_interval C a hi hlen .Y v g t x y
      change wordScalar C wY (i.insertNth t v) g x y = _ at hh
      rw [hh]
    have hE' : (∫ t in Ici (0:ℝ), E (i.insertNth t v)) =
      ∫ t in Ici (0:ℝ), deriv cutoff (totalTime v+t)*contextRealIntervalValue C p q a.letter.side .K t x y f z := by
      apply setIntegral_congr_fun measurableSet_Ici
      intro t ht
      change E (i.insertNth t v) = _
      unfold E
      rw [totalTime_insert]
      have hw := wordScalar_replace_interval C a hi hlen .K v g t x y
      change wordScalar C wK (i.insertNth t v) g x y = _ at hw
      rw [hw]
      have hh := contextRealIntervalValue_eq C p q a.letter.side .K (Or.inl rfl) (Real.toNNReal t) x y f z
      rw [Real.coe_toNNReal _ ht] at hh
      change deriv cutoff (totalTime v+t)*smoothContextPairValue C p q [.interval .K a.letter.side (Real.toNNReal t)] x y f z =
        deriv cutoff (totalTime v+t)*contextRealIntervalValue C p q a.letter.side .K t x y f z
      rw [hh]
    have hF' : F v = cutoff (totalTime v)*expandedPairValue C (p++q) x y f z := by
      unfold F
      have hw := wordScalar_replace_interval C a hi hlen .K v g 0 x y
      change wordScalar C wK (i.insertNth 0 v) g x y = _ at hw
      rw [hw]
      simp only [Real.toNNReal_zero]
      rw [actual_contextK_zero R τ a.letter.side p q hp hq x y]
      simp [smoothContextPairValue,expandedPairValue,C,f,z]
    rw [hB',hE',hF']
    exact hs
  change (∫ u in orthant (n+1), A u) = a.sign*((∫ u in orthant (n+1), B u)-(∫ v in orthant n,F v)-∫ u in orthant (n+1), E u)
  rw [integral_orthant_slice i A hA,integral_orthant_slice i B hB,integral_orthant_slice i E hE]
  have hsub := integral_sub (hBe.sub hF) hEe
  change (∫ v in orthant n, ((∫ t in Ici (0:ℝ),B (i.insertNth t v))-F v) - ∫ t in Ici (0:ℝ),E (i.insertNth t v)) =
    (∫ v in orthant n, (∫ t in Ici (0:ℝ), B (i.insertNth t v))-F v) - ∫ v in orthant n, ∫ t in Ici (0:ℝ), E (i.insertNth t v) at hsub
  rw [← integral_sub hBe hF,← hsub,← integral_const_mul]
  exact setIntegral_congr_fun (orthant_measurable _) hslice

theorem smoothContextPairValue_expanded (C : ChartConnection G) (p q : List (ExpandedOperator G))
    (w : TimedWord) (x y : ChartTestValue G) (f g : SmoothChart G) :
    smoothContextPairValue C p q w x y f g = expandedPairValue C (p++w.map ExpandedOperator.letter++q) x y f g := rfl

theorem wordScalar_replace_curvatureBefore {n : ℕ} (C : ChartConnection G) (a : WordSlot)
    (ha : a.letter.kind.intervalCount=1) (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=n+1)
    (k : Side) (v : Times n) (g : Fin (n+2)→G) (t : ℝ) (x y : ChartTestValue G) :
    let i := intervalPosition a.leftWord a.rightWord a.letter ha hlen
    wordScalar C (a.leftWord++[⟨.O,k⟩,⟨.H,a.letter.side⟩]++a.rightWord) (i.insertNth t v) g x y =
      smoothContextPairValue C (firstContext a.leftWord (i.insertNth 0 v) g) (lastContext a.leftWord a.rightWord (i.insertNth 0 v) g)
        [.curvature k,.interval .H a.letter.side (Real.toNNReal t)] x y ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩ := by
  let i := intervalPosition a.leftWord a.rightWord a.letter ha hlen
  let o : OperatorLetter := ⟨.O,k⟩
  let b : OperatorLetter := ⟨.H,a.letter.side⟩
  have hh : wordIntervals ((a.leftWord++[o])++[b]++a.rightWord)=n+1 := by
    repeat rw [wordIntervals_append]
    rw [show wordIntervals [o]=0 from rfl,show wordIntervals [b]=1 from rfl,add_zero]
    rw [wordIntervals_append,wordIntervals_append,show wordIntervals [a.letter]=1 from ha] at hlen
    exact hlen
  have hi : intervalPosition (a.leftWord++[o]) a.rightWord b rfl hh = i := by
    apply Fin.ext
    change wordIntervals (a.leftWord++[o])=wordIntervals a.leftWord
    rw [wordIntervals_append,show wordIntervals [o]=0 from rfl,add_zero]
  have he := expandedWord_insert_split (a.leftWord++[o]) a.rightWord b rfl hh v g t
  dsimp only at he
  rw [hi] at he
  have hP : firstContext (a.leftWord++[o]) (i.insertNth 0 v) g =
      firstContext a.leftWord (i.insertNth 0 v) g ++ [.letter (.curvature k)] := by
    simp only [firstContext,expandAssignedAux_append,expandAssignedAux_cons,expandedOf_eq,List.cons_append]
    rfl
  have hQ : lastContext (a.leftWord++[o]) a.rightWord (i.insertNth 0 v) g =
      lastContext a.leftWord a.rightWord (i.insertNth 0 v) g := by
    simp only [lastContext,wordIntervals_append,show wordIntervals [o]=0 from rfl,add_zero]
  rw [hP,hQ] at he
  have hw : a.leftWord++[o,b]++a.rightWord=(a.leftWord++[o])++[b]++a.rightWord := by simp
  change wordScalar C (a.leftWord++[o,b]++a.rightWord) (i.insertNth t v) g x y = _
  rw [hw,wordScalar,he]
  rw [show timedOf b (Real.toNNReal t)=.interval .H a.letter.side (Real.toNNReal t) from rfl]
  rw [smoothContextPairValue_expanded]
  simp only [List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append]
  rfl

theorem wordScalar_replace_curvatureAfter {n : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (a : WordSlot)
    (ha : a.letter.kind.intervalCount=1) (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=n+1)
    (k : Side) (v : Times n) (g : Fin (n+2)→G) (t : ℝ) (x y : ChartTestValue G) :
    let i := intervalPosition a.leftWord a.rightWord a.letter ha hlen
    let C := R.connection τ
    wordScalar C (a.leftWord++[⟨.H,a.letter.side⟩,⟨.O,k⟩]++a.rightWord) (i.insertNth t v) g x y =
      smoothContextPairValue C (firstContext a.leftWord (i.insertNth 0 v) g) (lastContext a.leftWord a.rightWord (i.insertNth 0 v) g)
        [.interval .H a.letter.side (Real.toNNReal t),.curvature k] x y ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩ := by
  let i := intervalPosition a.leftWord a.rightWord a.letter ha hlen
  let o : OperatorLetter := ⟨.O,k⟩
  let b : OperatorLetter := ⟨.H,a.letter.side⟩
  have hh : wordIntervals (a.leftWord++[b]++(o::a.rightWord))=n+1 := by
    rw [wordIntervals_append,wordIntervals_append,show wordIntervals [b]=1 from rfl,
        show wordIntervals (o::a.rightWord)=wordIntervals a.rightWord from by simp [wordIntervals,o,OperatorKind.intervalCount]]
    rw [wordIntervals_append,wordIntervals_append,show wordIntervals [a.letter]=1 from ha] at hlen
    exact hlen
  have hi : intervalPosition a.leftWord (o::a.rightWord) b rfl hh = i := Fin.ext rfl
  have he := expandedWord_insert_split a.leftWord (o::a.rightWord) b rfl hh v g t
  dsimp only at he
  rw [hi] at he
  have hw : a.leftWord++[b,o]++a.rightWord=a.leftWord++[b]++(o::a.rightWord) := by simp
  let p := firstContext a.leftWord (i.insertNth 0 v) g
  let z := incrementFunction g (1+wordIntervals a.leftWord)
  let q := expandAssignedAux (timeFunction (i.insertNth 0 v)) (incrementFunction g) a.rightWord
    (wordIntervals a.leftWord+1) (1+wordIntervals a.leftWord+1)
  have hQ : lastContext a.leftWord (o::a.rightWord) (i.insertNth 0 v) g =
      .translation z :: .letter (.curvature k) :: q := by
    simp only [lastContext,expandAssignedAux_cons,expandedOf_eq,o,OperatorKind.intervalCount,add_zero]
    rfl
  rw [hQ] at he
  change wordScalar (R.connection τ) (a.leftWord++[b,o]++a.rightWord) (i.insertNth t v) g x y = _
  rw [hw,wordScalar,he]
  have hswap := actual_translationCurvature R τ k
    (p++[.letter (.interval .H a.letter.side (Real.toNNReal t))]) q z x y
    ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩
  rw [show timedOf b (Real.toNNReal t)=.interval .H a.letter.side (Real.toNNReal t) from rfl]
  change expandedPairValue (R.connection τ) (p++[.letter (.interval .H a.letter.side (Real.toNNReal t))]++
    (.translation z::.letter (.curvature k)::q)) x y ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩ = _
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hswap ⊢
  rw [hswap,smoothContextPairValue_expanded]
  simp only [List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append]
  rfl

theorem slot_Y_integral_allTimes (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (a : WordSlot)
    (ha : a.letter.kind = .Y) {n : ℕ} (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=n+1)
    (hl : ∀ b∈a.leftWord,b.kind≠.D) (hr : ∀ b∈a.rightWord,b.kind≠.D)
    (g : Fin (n+2)→G) (x y : ChartTestValue G) :
    let C := R.connection τ
    let f : SmoothChart G := ⟨x.form.charts,x.form.smooth⟩
    let z : SmoothChart G := ⟨y.form.charts,y.form.smooth⟩
    let w₁ := fun k : Side => a.leftWord++[⟨.O,k⟩,⟨.H,a.letter.side⟩]++a.rightWord
    let w₂ := fun k : Side => a.leftWord++[⟨.H,a.letter.side⟩,⟨.O,k⟩]++a.rightWord
    let wL := a.leftWord++[⟨.L,a.letter.side⟩]++a.rightWord
    (∫ u in orthant (n+1), cutoff (totalTime u) *
      (slotBracketAux C .x [.translation (g 0)] [] (timeFunction u) (incrementFunction g) 0 1 x y f z a +
       slotBracketAux C .y [.translation (g 0)] [] (timeFunction u) (incrementFunction g) 0 1 x y f z a)) =
      a.sign * ((∫ u in orthant (n+1), cutoff (totalTime u)*wordScalar C (w₁ .x) u g x y) -
        (∫ u in orthant (n+1), cutoff (totalTime u)*wordScalar C (w₂ .x) u g x y) +
        ((∫ u in orthant (n+1), cutoff (totalTime u)*wordScalar C (w₁ .y) u g x y) -
        (∫ u in orthant (n+1), cutoff (totalTime u)*wordScalar C (w₂ .y) u g x y)) +
        (if a.letter.side = .x then -1 else 1) *
        ∫ u in orthant (n+1), deriv cutoff (totalTime u)*wordScalar C wL u g x y) := by
  dsimp only
  have hi : a.letter.kind.intervalCount=1 := by simp [ha,OperatorKind.intervalCount]
  let i := intervalPosition a.leftWord a.rightWord a.letter hi hlen
  let C := R.connection τ
  let f : SmoothChart G := ⟨x.form.charts,x.form.smooth⟩
  let z : SmoothChart G := ⟨y.form.charts,y.form.smooth⟩
  let w₁ := fun k : Side => a.leftWord++[⟨.O,k⟩,⟨.H,a.letter.side⟩]++a.rightWord
  let w₂ := fun k : Side => a.leftWord++[⟨.H,a.letter.side⟩,⟨.O,k⟩]++a.rightWord
  let wL := a.leftWord++[⟨.L,a.letter.side⟩]++a.rightWord
  let A := fun u : Times (n+1) => cutoff (totalTime u) *
    (slotBracketAux C .x [.translation (g 0)] [] (timeFunction u) (incrementFunction g) 0 1 x y f z a +
     slotBracketAux C .y [.translation (g 0)] [] (timeFunction u) (incrementFunction g) 0 1 x y f z a)
  let B := fun (k : Side) (u : Times (n+1)) => cutoff (totalTime u)*wordScalar C (w₁ k) u g x y
  let H := fun (k : Side) (u : Times (n+1)) => cutoff (totalTime u)*wordScalar C (w₂ k) u g x y
  let E := fun u : Times (n+1) => deriv cutoff (totalTime u)*wordScalar C wL u g x y
  let c : ℝ := if a.letter.side = .x then -1 else 1
  have hA : IntegrableOn A (orthant (n+1)) := by
    have h₁ := cutoff_slotBracket_integrable R τ .x a g x y
    have h₂ := cutoff_slotBracket_integrable R τ .y a g x y
    refine IntegrableOn.congr_fun (h₁.add h₂) ?_ (orthant_measurable _)
    intro u hu
    change cutoff (totalTime u)*slotBracketAux C .x [.translation (g 0)] [] (timeFunction u) (incrementFunction g) 0 1 x y f z a +
        cutoff (totalTime u)*slotBracketAux C .y [.translation (g 0)] [] (timeFunction u) (incrementFunction g) 0 1 x y f z a = A u
    unfold A
    ring
  have hB (k : Side) : IntegrableOn (B k) (orthant (n+1)) := cutoff_wordScalar_integrable C _ g x y
  have hH (k : Side) : IntegrableOn (H k) (orthant (n+1)) := cutoff_wordScalar_integrable C _ g x y
  have hE : IntegrableOn E (orthant (n+1)) := deriv_cutoff_wordScalar_integrable C wL g x y
  have hinner {M : Times (n+1)→ℝ} (hM : IntegrableOn M (orthant (n+1))) :
      IntegrableOn (fun v => ∫ t in Ici (0:ℝ), M (i.insertNth t v)) (orthant n) := by
    let e : ℝ × Times n ≃ᵐ Times (n+1) := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
    have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => (volume : Measure ℝ).restrict (Ici 0)) i).symm
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i)
    rw [← orthant_measure n,← orthant_measure (n+1)] at he
    exact (he.integrable_comp_of_integrable hM).integral_prod_right
  let B' (k : Side) := fun v => ∫ t in Ici (0:ℝ), B k (i.insertNth t v)
  let H' (k : Side) := fun v => ∫ t in Ici (0:ℝ), H k (i.insertNth t v)
  let E' := fun v => ∫ t in Ici (0:ℝ), E (i.insertNth t v)
  have hB' (k : Side) : IntegrableOn (B' k) (orthant n) := hinner (hB k)
  have hH' (k : Side) : IntegrableOn (H' k) (orthant n) := hinner (hH k)
  have hE' : IntegrableOn E' (orthant n) := hinner hE
  have hslice (v : Times n) (hv : v∈orthant n) :
    (∫ t in Ici (0:ℝ), A (i.insertNth t v)) =
      a.sign*((B' .x v-H' .x v)+(B' .y v-H' .y v)+c*E' v) := by
    let p := firstContext a.leftWord (i.insertNth 0 v) g
    let q := lastContext a.leftWord a.rightWord (i.insertNth 0 v) g
    have hs := slot_Y_slice_integral R τ a ha hlen hl hr v hv g x y
    have hBe (k : Side) : B' k v = ∫ t in Ici (0:ℝ), cutoff (totalTime v+t)*
        smoothContextPairValue C p q [.curvature k,.interval .H a.letter.side (Real.toNNReal t)] x y f z := by
      apply setIntegral_congr_fun measurableSet_Ici
      intro t ht
      change B k (i.insertNth t v) = _
      unfold B
      rw [totalTime_insert]
      have hh := wordScalar_replace_curvatureBefore C a hi hlen k v g t x y
      change wordScalar C (w₁ k) (i.insertNth t v) g x y = _ at hh
      rw [hh]
    have hHe (k : Side) : H' k v = ∫ t in Ici (0:ℝ), cutoff (totalTime v+t)*
        smoothContextPairValue C p q [.interval .H a.letter.side (Real.toNNReal t),.curvature k] x y f z := by
      apply setIntegral_congr_fun measurableSet_Ici
      intro t ht
      change H k (i.insertNth t v) = _
      unfold H
      rw [totalTime_insert]
      have hh := wordScalar_replace_curvatureAfter R τ a hi hlen k v g t x y
      change wordScalar C (w₂ k) (i.insertNth t v) g x y = _ at hh
      rw [hh]
    have hEe : E' v = ∫ t in Ici (0:ℝ), deriv cutoff (totalTime v+t)*contextRealIntervalValue C p q a.letter.side .L t x y f z := by
      apply setIntegral_congr_fun measurableSet_Ici
      intro t ht
      change E (i.insertNth t v) = _
      unfold E
      rw [totalTime_insert]
      have hw := wordScalar_replace_interval C a hi hlen .L v g t x y
      change wordScalar C wL (i.insertNth t v) g x y = _ at hw
      rw [hw]
      have hh := contextRealIntervalValue_eq C p q a.letter.side .L (Or.inr rfl) (Real.toNNReal t) x y f z
      rw [Real.coe_toNNReal _ ht] at hh
      change deriv cutoff (totalTime v+t)*smoothContextPairValue C p q [.interval .L a.letter.side (Real.toNNReal t)] x y f z =
        deriv cutoff (totalTime v+t)*contextRealIntervalValue C p q a.letter.side .L t x y f z
      rw [hh]
    rw [hBe,hBe,hHe,hHe,hEe]
    exact hs
  change (∫ u in orthant (n+1), A u) = a.sign*((∫ u in orthant (n+1),B .x u)-(∫ u in orthant (n+1),H .x u)+
    ((∫ u in orthant (n+1),B .y u)-(∫ u in orthant (n+1),H .y u))+c*∫ u in orthant (n+1),E u)
  rw [integral_orthant_slice i A hA,integral_orthant_slice i (B .x) (hB .x),integral_orthant_slice i (B .y) (hB .y),
    integral_orthant_slice i (H .x) (hH .x),integral_orthant_slice i (H .y) (hH .y),integral_orthant_slice i E hE]
  change (∫ v in orthant n, ∫ t in Ici (0:ℝ), A (i.insertNth t v)) = a.sign*((∫ v in orthant n,B' .x v)-(∫ v in orthant n,H' .x v)+
    ((∫ v in orthant n,B' .y v)-(∫ v in orthant n,H' .y v))+c*∫ v in orthant n,E' v)
  have hd₁ := integral_sub (hB' .x) (hH' .x)
  have hd₂ := integral_sub (hB' .y) (hH' .y)
  have hadd := integral_add ((hB' .x).sub (hH' .x)) ((hB' .y).sub (hH' .y))
  have htotal := integral_add (((hB' .x).sub (hH' .x)).add ((hB' .y).sub (hH' .y))) (hE'.const_mul c)
  change (∫ v in orthant n, (B' .x v-H' .x v)+(B' .y v-H' .y v)) =
    (∫ v in orthant n,B' .x v-H' .x v)+(∫ v in orthant n,B' .y v-H' .y v) at hadd
  change (∫ v in orthant n, (B' .x v-H' .x v)+(B' .y v-H' .y v)+c*E' v) =
    (∫ v in orthant n,(B' .x v-H' .x v)+(B' .y v-H' .y v))+(∫ v in orthant n,c*E' v) at htotal
  rw [← hd₁,← hd₂,← integral_const_mul,← hadd,← htotal,← integral_const_mul]
  exact setIntegral_congr_fun (orthant_measurable _) hslice

end Novikov.PathCalculus
