module

public import Novikov.PathFiniteChartOperators

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped NNReal ContDiff BigOperators

variable {G : Type*} [Group G]

def replaceWordTimes (n : ℕ) (u : ℤ→ℝ≥0) : List (SingleLetter G) → List (SingleLetter G)
  | [] => []
  | .interval k _ :: l => .interval k (u n) :: replaceWordTimes (n+1) u l
  | a :: l => a :: replaceWordTimes n u l

omit [Group G] in
theorem replaceWordTimes_intervalNumber (n : ℕ) (u : ℤ→ℝ≥0) (l : List (SingleLetter G)) :
    intervalNumber (replaceWordTimes n u l)=intervalNumber l := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih => cases a <;> simp [replaceWordTimes,intervalNumber,ih]

omit [Group G] in
theorem replaceWordTimes_factorWeight (n : ℕ) (u : ℤ→ℝ≥0) (l : List (SingleLetter G)) :
    traceFactorWeight (replaceWordTimes n u l)=traceFactorWeight l := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih => cases a with
    | translate g => simpa [replaceWordTimes,traceFactorWeight,SingleLetter.factorDegree] using ih n
    | curvature => simp [replaceWordTimes,traceFactorWeight,SingleLetter.factorDegree] at *; rw [ih]
    | interval k t => cases k <;> simp [replaceWordTimes,traceFactorWeight,SingleLetter.factorDegree] at * <;> rw [ih]

omit [Group G] in
theorem replaceWordTimes_length (n : ℕ) (u : ℤ→ℝ≥0) (l : List (SingleLetter G)) :
    (replaceWordTimes n u l).length=l.length := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih => cases a <;> simp [replaceWordTimes,ih]

def AxisExtraction.shape (e : AxisExtraction) : ℤ×Bool := (e.axis,e.vertical)

omit [Group G] in
theorem traceExtractions_replace_shape (n : ℕ) (u : ℤ→ℝ≥0) (l : List (SingleLetter G)) :
    (traceExtractions n (replaceWordTimes n u l)).map AxisExtraction.shape=(traceExtractions n l).map AxisExtraction.shape := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih => cases a <;> simp [replaceWordTimes,traceExtractions,AxisExtraction.shape,ih]

omit [Group G] in
theorem traceExtractions_replace_time (n : ℕ) (u : ℤ→ℝ≥0) (l : List (SingleLetter G)) :
    ∀ e∈traceExtractions n (replaceWordTimes n u l),e.time=(u e.axis:ℝ) := by
  induction l generalizing n with
  | nil => simp [replaceWordTimes,traceExtractions]
  | cons a l ih =>
    cases a with
    | translate g => exact ih n
    | curvature => exact ih n
    | interval k t =>
      intro e he
      simp only [replaceWordTimes,traceExtractions,List.mem_cons] at he
      rcases he with rfl|he
      · rfl
      · exact ih (n+1) e he

theorem terminalTrace_replace_times (p : TraceChart G) (u : ℤ→ℝ≥0) (l : List (SingleLetter G)) :
    terminalTrace p (replaceWordTimes p.n u l)=terminalTrace p l := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih => cases a <;> exact ih _

theorem WordBody.flipList_shape (a : WordBody) (l r : List AxisExtraction)
    (h : l.map AxisExtraction.shape=r.map AxisExtraction.shape) : a.flipList l=a.flipList r := by
  induction l generalizing a r with
  | nil => have hr : r=[] := List.map_eq_nil_iff.mp h.symm; subst r; rfl
  | cons e l ih =>
    cases r with
    | nil => simp at h
    | cons e' r =>
      simp only [List.map_cons,List.cons.injEq,AxisExtraction.shape,Prod.mk.injEq] at h
      rcases h with ⟨⟨_,hv⟩,ht⟩
      change (a.flip e.vertical).flipList l=(a.flip e'.vertical).flipList r
      rw [hv,ih _ _ ht]

theorem deferredBodies_replace_times (C : ChartConnection G) (p : TraceChart G) (u : ℤ→ℝ≥0) (l : List (SingleLetter G)) :
    deferredBodies (compileTrace C p (replaceWordTimes p.n u l))=deferredBodies (compileTrace C p l) := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | translate g => exact ih _
    | curvature =>
      simp only [replaceWordTimes,compileTrace,TraceChart.compileStep,Option.toList_some,List.singleton_append,TraceChart.next,deferredBodies]
      rw [ih p]
      congr 1
      apply WordBody.flipList_shape
      simp only [traceExtractions_eq]
      exact traceExtractions_replace_shape _ _ _
    | interval k t =>
      simp only [replaceWordTimes,compileTrace,TraceChart.compileStep,Option.toList_some,List.singleton_append,TraceChart.next,deferredBodies,weightedStep]
      rw [ih ⟨p.n+1,Fin.snoc p.labels 1⟩]
      congr 1
      apply WordBody.flipList_shape
      simp only [traceExtractions_eq]
      exact traceExtractions_replace_shape _ _ _

def ExtractionValue.signature (q : ExtractionValue) : ℤ×Finset ℤ := (q.sign,q.monomial)

def extractSignature : List (ℤ×Bool) → Finset ℤ → Option (ℤ×Finset ℤ)
  | [],I => some (1,I)
  | (j,b)::l,I => if j∈I then none else if b then
      (extractSignature l (insert j I)).map (fun q=>((-1:ℤ)^((insert j I).filter (· < j)).card*q.1,q.2))
    else extractSignature l I

theorem extractQuery_signature (l : List AxisExtraction) (v : ℤ→ℝ) (I : Finset ℤ) :
    (extractQuery l v I).map ExtractionValue.signature = extractSignature (l.map AxisExtraction.shape) I := by
  induction l generalizing v I with
  | nil => rfl
  | cons e l ih =>
    by_cases hi : e.axis∈I
    · simp [extractQuery,extractSignature,AxisExtraction.shape,hi]
    · cases hv : e.vertical
      · simp only [extractQuery,extractSignature,AxisExtraction.shape,List.map_cons,hi,hv,ite_false]
        exact ih _ _
      · simp only [extractQuery,extractSignature,AxisExtraction.shape,List.map_cons,hi,hv,ite_false,ite_true,Option.map_map]
        rw [← ih (update v e.axis e.time) (insert e.axis I)]
        cases extractQuery l (update v e.axis e.time) (insert e.axis I) <;> rfl

theorem extractionCuts_fixed (l : List AxisExtraction) (v : ℤ→ℝ) (h : ∀ e∈l,e.time=v e.axis) :
    extractionCuts l v=v := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    change extractionCuts l (update v e.axis e.time)=v
    rw [h e (by simp),update_eq_self]
    exact ih (fun x hx=>h x (by simp [hx]))

omit [Group G] in
theorem traceExtractions_axis_upper (n : ℕ) (l : List (SingleLetter G)) :
    ∀ e∈traceExtractions n l,e.axis < ((n+intervalNumber l:ℕ):ℤ) := by
  induction l generalizing n with
  | nil => simp [traceExtractions]
  | cons a l ih =>
    cases a with
    | translate g => exact ih n
    | curvature => exact ih n
    | interval k u =>
      intro e he
      simp only [traceExtractions,List.mem_cons] at he
      rcases he with rfl|he
      · simp [intervalNumber]
      · have h := ih (n+1) e he
        simp only [intervalNumber]; omega

def compiledCoefficientForm (C : ChartConnection G) (p : TraceChart G) (l : List (SingleLetter G)) (f : ChartFamily G) : LocalForm :=
    let b := deferredBodies (compileTrace C p l)
    (bodyFactors b).prod*bodyPullbackList b (f (terminalTrace p l).n (terminalTrace p l).labels)

def wordTimeCoordinateForm (C : ChartConnection G) (p : TraceChart G) (l : List (SingleLetter G)) (f : ChartFamily G) : LocalForm :=
  fun v=>⟨fun I => match extractSignature ((traceExtractions p.n l).map AxisExtraction.shape) I with
    | none => 0
    | some (σ,J) => σ • compiledCoefficientForm C p l f v J⟩

theorem compiledCoefficientForm_replace_times (C : ChartConnection G) (p : TraceChart G) (u : ℤ→ℝ≥0)
    (l : List (SingleLetter G)) (f : ChartFamily G) :
    compiledCoefficientForm C p (replaceWordTimes p.n u l) f=compiledCoefficientForm C p l f := by
  unfold compiledCoefficientForm
  rw [deferredBodies_replace_times,terminalTrace_replace_times]

theorem wordTimeCoordinateForm_actual (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (p : TraceChart G) (l : List (SingleLetter G)) (f : ChartFamily G) (w : ℤ→ℝ)
    (hw : ∀ i, (p.n:ℤ) ≤ i → i < ((p.n+intervalNumber l:ℕ):ℤ) → 0 ≤ w i) (I : Finset ℤ) :
    wordTimeCoordinateForm (R.connection τ) p l f w I =
      applySingleWord (R.connection τ) (replaceWordTimes p.n (fun i=>Real.toNNReal (w i)) l) f p.n p.labels w I := by
  let C := R.connection τ
  let u := fun i=>Real.toNNReal (w i)
  let l' := replaceWordTimes p.n u l
  let es := traceExtractions p.n l'
  have hfin : FiniteConnection C := ⟨R.finiteAxes τ,R.finiteDependence τ⟩
  have hshape : es.map AxisExtraction.shape=(traceExtractions p.n l).map AxisExtraction.shape := traceExtractions_replace_shape _ _ _
  have htimes (e : AxisExtraction) (he : e∈es) : e.time=w e.axis := by
    have hlow := traceExtractions_axes p.n l' e he
    have hupper := traceExtractions_axis_upper p.n l' e he
    rw [show intervalNumber l'=intervalNumber l from replaceWordTimes_intervalNumber _ _ _] at hupper
    rw [traceExtractions_replace_time p.n u l e he]
    exact Real.coe_toNNReal _ (hw e.axis hlow hupper)
  have hcuts : extractionCuts es w=w := extractionCuts_fixed es w htimes
  change wordTimeCoordinateForm C p l f w I=applySingleWord C l' f p.n p.labels w I
  rw [compileTrace_product_formula C hfin p l' f]
  change wordTimeCoordinateForm C p l f w I=extractList (wordExtractions (compileTrace C p l')) (compiledCoefficientForm C p l' f) w I
  rw [traceExtractions_eq,show traceExtractions p.n l'=es from rfl,compiledCoefficientForm_replace_times]
  rw [extractList_evaluation]
  have hs := extractQuery_signature es w I
  rw [hshape] at hs
  cases hq : extractQuery es w I with
  | none =>
    rw [hq] at hs
    simp only [Option.map_none] at hs
    change (match extractSignature ((traceExtractions p.n l).map AxisExtraction.shape) I with | none => 0 | some (σ,J) => σ • compiledCoefficientForm C p l f w J)=0
    rw [← hs]
  | some z =>
    have hz := extractQuery_cuts es w I z hq
    rw [hcuts] at hz
    rw [hq] at hs
    simp only [Option.map_some] at hs
    change (match extractSignature ((traceExtractions p.n l).map AxisExtraction.shape) I with | none => 0 | some (σ,J) => σ • compiledCoefficientForm C p l f w J)=z.sign • compiledCoefficientForm C p l f z.cuts z.monomial
    rw [← hs,hz]
    rfl

end Novikov.PathCalculus
