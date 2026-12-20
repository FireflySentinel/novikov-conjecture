module

public import Novikov.PathTerminalBound

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped NNReal BigOperators

variable {G : Type*} [Group G]

def traceExtractions (n : ℕ) : List (SingleLetter G) → List AxisExtraction
  | [] => []
  | .interval k u :: l =>
    ⟨n,u,match k with | .H | .Y => true | .K | .L => false⟩ :: traceExtractions (n+1) l
  | _::l => traceExtractions n l

theorem traceExtractions_eq (C : ChartConnection G) (p : TraceChart G) (l : List (SingleLetter G)) :
    wordExtractions (compileTrace C p l) = traceExtractions p.n l := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | translate g => exact ih _
    | curvature => exact ih _
    | interval k u =>
      simp only [compileTrace,TraceChart.compileStep,TraceChart.next,Option.toList_some,List.singleton_append,wordExtractions,List.filterMap_cons,weightedStep,
        traceExtractions]
      exact congrArg (fun q => _::q) (ih ⟨p.n+1,Fin.snoc p.labels 1⟩)

def extractionCuts (l : List AxisExtraction) (v : ℤ→ℝ) : ℤ→ℝ :=
  l.foldl (fun v e => update v e.axis e.time) v

theorem extractQuery_cuts (l : List AxisExtraction) (f : ℤ→ℝ) (I : Finset ℤ) (q : ExtractionValue)
    (h : extractQuery l f I = some q) : q.cuts = extractionCuts l f := by
  induction l generalizing f I q with
  | nil => simp [extractQuery] at h; subst q; rfl
  | cons e l ih =>
    unfold extractQuery at h
    by_cases he : e.axis∈I
    · simp [he] at h
    · simp only [he,ite_false] at h
      by_cases he' : e.vertical
      · rw [ite_eq_left he'] at h
        obtain ⟨r,hr,heq⟩ := Option.map_eq_some_iff.mp h
        subst q
        change r.cuts = extractionCuts l (update f e.axis e.time)
        exact ih _ _ r hr
      · rw [ite_eq_right he'] at h
        exact ih _ _ _ h

omit [Group G] in
theorem traceExtractions_oldCuts (n : ℕ) (l : List (SingleLetter G)) (v : ℤ→ℝ) (i : ℤ)
    (hi : i  <  (n:ℤ)) :
    extractionCuts (traceExtractions n l) v i = v i := by
  induction l generalizing n v with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | translate g => exact ih _ _ hi
    | curvature => exact ih _ _ hi
    | interval k u =>
      change extractionCuts (traceExtractions (n+1) l) (update v n u) i = v i
      rw [ih _ _ (by omega),update_of_ne (by omega)]

omit [Group G] in
theorem traceExtractions_newCuts (n : ℕ) (l : List (SingleLetter G)) (v : ℤ→ℝ) (i : ℤ)
    (hi : (n:ℤ) ≤ i) (hi' : i < ((n+intervalNumber l:ℕ):ℤ)) :
    0 ≤ extractionCuts (traceExtractions n l) v i := by
  induction l generalizing n v with
  | nil => simp [intervalNumber] at hi'; omega
  | cons a l ih =>
    cases a with
    | translate g => exact ih _ _ hi hi'
    | curvature => exact ih _ _ hi hi'
    | interval k u =>
      change 0 ≤ extractionCuts (traceExtractions (n+1) l) (update v n u) i
      by_cases h : i=(n:ℤ)
      · rw [traceExtractions_oldCuts (n+1) _ _ i (by omega),h,update_self]
        exact NNReal.coe_nonneg _
      · exact ih _ _ (by omega) (by simp only [intervalNumber] at hi'; omega)

omit [Group G] in
theorem traceExtractions_length (n : ℕ) (l : List (SingleLetter G)) :
    (traceExtractions n l).length = intervalNumber l := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih => cases a  <;> simp [traceExtractions,intervalNumber,ih]

omit [Group G] in
theorem extractedCoordinates_absoluteChronological (n : ℕ) (l : List (SingleLetter G))
    (v : Fin n → ℝ) (hv : validCutCoordinates v) :
    absoluteChronological n (intervalNumber l)
      (shearCoordinates (cumulativeShears n (intervalNumber l)) (extractionCuts (traceExtractions n l) (cutCoordinates v))) := by
  let m := intervalNumber l
  let z := extractionCuts (traceExtractions n l) (cutCoordinates v)
  have hold (i : ℤ) (hi : 0 ≤ i) (hi' : i < (n:ℤ)) :
      shearCoordinates (cumulativeShears n m) z i = v ⟨i.toNat,by omega⟩ := by
    rw [cumulativeShears_coordinates,ite_eq_right (show ¬((n:ℤ) ≤ i  ∧  i < (n:ℤ)+(m:ℤ)) by omega)]
    unfold z
    rw [traceExtractions_oldCuts n l (cutCoordinates v) i hi',cutCoordinates,dite_eq_left ⟨hi,by omega⟩]
  have hnew (r : ℕ) (hr : r < m) : 0 ≤ z (n+r:ℕ) := traceExtractions_newCuts n l _ _ (by omega) (by omega)
  have hsum (i : ℤ) (hi : (n:ℤ) ≤ i) (hi' : i < ((n+m:ℕ):ℤ)) :
      shearCoordinates (cumulativeShears n m) z i =
        ∑ r ∈ Finset.range ((i-(n:ℤ)).toNat+1), z (n+r:ℕ) := by
    have h := cumulativeShears_coordinates (n:ℤ) m z i
    rw [h,ite_eq_left ⟨hi,by omega⟩]
    push_cast
    rfl
  refine ⟨?_,?_,?_,?_⟩
  · intro i j hi hij hj
    rw [hold i hi (by omega),hold j (by omega) hj]
    apply hv.1
    change i.toNat ≤ j.toNat
    omega
  · intro i hi hi'
    rw [hold i hi hi']
    exact hv.2 _
  · intro i hi hi'
    rw [hsum i hi hi']
    apply Finset.sum_nonneg
    intro r hr
    exact hnew r (by have := Finset.mem_range.mp hr; omega)
  · intro i j hi hij hj
    rw [hsum i hi (by omega),hsum j (by omega) hj]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.range_mono (by omega)
    · intro r hr _
      exact hnew r (by have := Finset.mem_range.mp hr; omega)

theorem extractQuery_absoluteChronological (C : ChartConnection G) (p : TraceChart G) (l : List (SingleLetter G))
    (v : Fin p.n → ℝ) (hv : validCutCoordinates v) (I : Finset ℤ) (q : ExtractionValue)
    (h : extractQuery (wordExtractions (compileTrace C p l)) (cutCoordinates v) I = some q) :
    absoluteChronological p.n (intervalNumber l) (shearCoordinates (cumulativeShears p.n (intervalNumber l)) q.cuts) := by
  rw [traceExtractions_eq] at h
  rw [extractQuery_cuts _ _ _ _ h]
  exact extractedCoordinates_absoluteChronological p.n l v hv

end Novikov.PathCalculus
