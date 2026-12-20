module

public import Novikov.PathTraceAbsolute
public import Novikov.PathFactorEstimates

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped BigOperators NNReal

variable {G : Type*} [Group G]

def SingleLetter.factorDegree : SingleLetter G → ℕ
  | .interval .Y _ | .interval .L _ => 1
  | .curvature => 2
  | _ => 0

def compileTraceGraded (C : ChartConnection G) (p : TraceChart G) : List (SingleLetter G) → List (ℕ × WordStep)
  | [] => []
  | a::l => ((p.compileStep C a).toList.map fun w => (a.factorDegree,w)) ++ compileTraceGraded C (p.next a) l

theorem compileTraceGraded_steps (C : ChartConnection G) (p : TraceChart G) (l : List (SingleLetter G)) :
    (compileTraceGraded C p l).map Prod.snd = compileTrace C p l := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih => simp [compileTraceGraded,compileTrace,List.map_map,Function.comp_def,ih]

def gradedStep (x : ℕ × WordStep) : Prop :=
  x.1≤2 ∧ ∀ v, FormDegree x.1 (x.2.body.coefficient v)

omit [Group G] in
theorem weightedBody_degree (S : Finset ℤ) (j : ℤ) (c : (ℤ→ℝ)→ℤ→ℝ) (k : IntervalKind) (u : ℝ≥0) :
    gradedStep ((SingleLetter.interval k u : SingleLetter G).factorDegree,weightedStep S j c k u) := by
  cases k with
  | H => exact ⟨by change (0:ℕ)≤2; decide,fun v => FormDegree.scalar _⟩
  | K => exact ⟨by change (0:ℕ)≤2; decide,fun v => FormDegree.scalar _⟩
  | Y =>
    refine ⟨by change (1:ℕ)≤2; decide,?_⟩
    intro v
    exact (FormDegree.oneForm _).mul (FormDegree.scalar (transportWeight j (pulledConnectionCoeff S j c) v))
  | L =>
    refine ⟨by change (1:ℕ)≤2; decide,?_⟩
    intro v
    exact (FormDegree.oneForm _).mul (FormDegree.scalar (transportWeight j (pulledConnectionCoeff S j c) v))

theorem compileTraceGraded_degrees (C : ChartConnection G) (p : TraceChart G) (l : List (SingleLetter G)) :
    ∀ x∈compileTraceGraded C p l, gradedStep x := by
  induction l generalizing p with
  | nil => simp [compileTraceGraded]
  | cons a l ih =>
    intro x hx
    simp only [compileTraceGraded,List.mem_append] at hx
    rcases hx with hx|hx
    · cases a with
      | translate g => simp [TraceChart.compileStep] at hx
      | curvature =>
        simp [TraceChart.compileStep] at hx
        subst x
        refine ⟨by change (2:ℕ)≤2; decide,?_⟩
        intro v
        exact FormDegree.d (fun w => FormDegree.oneForm (C.coeff p.n p.labels w)) v
      | interval k u =>
        simp [TraceChart.compileStep] at hx
        subst x
        exact weightedBody_degree (G:=G) _ _ _ k u
    · exact ih _ x hx

def gradedBody (x : ℕ × WordBody) : Prop :=
  x.1≤2 ∧ ∀ v, FormDegree x.1 (x.2.coefficient v)

theorem WordBody.flip_degree (b : WordBody) (p : Bool) (k : ℕ)
    (h : ∀ v, FormDegree k (b.coefficient v)) :
    ∀ v, FormDegree k ((b.flip p).coefficient v) := by
  intro v
  cases b <;> cases p <;> first | exact h v | exact (h v).bar

theorem WordBody.flipList_degree (b : WordBody) (l : List AxisExtraction) (k : ℕ)
    (h : ∀ v, FormDegree k (b.coefficient v)) :
    ∀ v, FormDegree k ((b.flipList l).coefficient v) := by
  induction l generalizing b with
  | nil => exact h
  | cons e l ih => exact ih (b.flip e.vertical) (b.flip_degree e.vertical k h)

def deferredGradedBodies : List (ℕ × WordStep) → List (ℕ × WordBody)
  | [] => []
  | x::l => (x.1,x.2.body.flipList (wordExtractions (l.map Prod.snd))) :: deferredGradedBodies l

theorem deferredGradedBodies_bodies (l : List (ℕ × WordStep)) :
    (deferredGradedBodies l).map Prod.snd = deferredBodies (l.map Prod.snd) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [deferredGradedBodies,deferredBodies,ih]

theorem deferredGradedBodies_degrees (l : List (ℕ × WordStep)) (hl : ∀ x∈l, gradedStep x) :
    ∀ x∈deferredGradedBodies l, gradedBody x := by
  induction l with
  | nil => simp [deferredGradedBodies]
  | cons a l ih =>
    intro x hx
    simp only [deferredGradedBodies,List.mem_cons] at hx
    rcases hx with rfl|hx
    · obtain ⟨h1,h2⟩ := hl a (by simp)
      exact ⟨h1,a.2.body.flipList_degree _ _ h2⟩
    · exact ih (fun x hx => hl x (by simp [hx])) x hx

theorem WordBody.pullback_degree (b : WordBody) (k : ℕ) (f : LocalForm)
    (hf : ∀ v, FormDegree k (f v)) : ∀ v, FormDegree k (b.pullback f v) := by
  cases b with
  | multiplication c => exact hf
  | motion S j c => exact FormDegree.motion hf _ _

def gradedFactors : List (ℕ × WordBody) → List (ℕ × LocalForm)
  | [] => []
  | x::l => (x.1,x.2.coefficient) :: ((gradedFactors l).map fun y => (y.1,x.2.pullback y.2))

theorem gradedFactors_forms (l : List (ℕ × WordBody)) :
    (gradedFactors l).map Prod.snd = bodyFactors (l.map Prod.snd) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [gradedFactors,List.map_cons,bodyFactors,List.cons.injEq,true_and,List.map_map,Function.comp_def]
    rw [← ih,List.map_map]
    rfl

theorem gradedFactors_degrees (l : List (ℕ × WordBody)) (hl : ∀ x∈l, gradedBody x) :
    ∀ x∈gradedFactors l, x.1≤2 ∧ ∀ v, FormDegree x.1 (x.2 v) := by
  induction l with
  | nil => simp [gradedFactors]
  | cons a l ih =>
    intro x hx
    simp only [gradedFactors,List.mem_cons] at hx
    rcases hx with rfl|hx
    · exact hl a (by simp)
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      obtain ⟨h1,h2⟩ := ih (fun x hx => hl x (by simp [hx])) y hy
      exact ⟨h1,a.2.pullback_degree y.1 y.2 h2⟩

def traceGradedFactors (C : ChartConnection G) (p : TraceChart G) (l : List (SingleLetter G)) : List (ℕ × LocalForm) :=
  gradedFactors (deferredGradedBodies (compileTraceGraded C p l))

theorem traceGradedFactors_forms (C : ChartConnection G) (p : TraceChart G) (l : List (SingleLetter G)) :
    (traceGradedFactors C p l).map Prod.snd = bodyFactors (deferredBodies (compileTrace C p l)) := by
  rw [traceGradedFactors,gradedFactors_forms,deferredGradedBodies_bodies,compileTraceGraded_steps]

theorem traceGradedFactors_degrees (C : ChartConnection G) (p : TraceChart G) (l : List (SingleLetter G)) :
    ∀ x∈traceGradedFactors C p l, x.1≤2 ∧ ∀ v, FormDegree x.1 (x.2 v) :=
  gradedFactors_degrees _ (deferredGradedBodies_degrees _ (compileTraceGraded_degrees C p l))

theorem shearPullback_degree (i j : ℤ) (c : ℝ) {k : ℤ} {f : LocalForm} (hf : ∀ v,FormDegree k (f v)) (v : ℤ → ℝ) :
    FormDegree k (shearPullback i j c f v) := by
  change FormDegree k (f (shearCuts i j c v) + c • (Gr.dv j * Gr.ins i (f (shearCuts i j c v))))
  have h := (FormDegree.dv j).mul ((hf (shearCuts i j c v)).ins i)
  rw [show 1+(k-1)=k by omega] at h
  exact (hf _).add (h.smul c)

theorem absoluteTimeForm_degree (n : ℤ) (m : ℕ) {k : ℤ} {f : LocalForm} (hf : ∀ v,FormDegree k (f v)) (v : ℤ → ℝ) :
    FormDegree k (absoluteTimeForm n m f v) := by
  unfold absoluteTimeForm
  have h (l : List (ℤ×ℤ×ℝ)) (v : ℤ→ℝ) : FormDegree k (shearSequence l f v) := by
    induction l generalizing v with
    | nil => exact hf v
    | cons a l ih =>
      change FormDegree k (shearPullback a.1 a.2.1 a.2.2 (shearSequence l f) v)
      exact shearPullback_degree a.1 a.2.1 a.2.2 ih v
  exact h _ _

theorem absoluteTimeForm_one (n : ℤ) (m : ℕ) :
    absoluteTimeForm n m (1:LocalForm) = 1 := by
  unfold absoluteTimeForm
  have h (l : List (ℤ×ℤ×ℝ)) : shearSequence l (1:LocalForm)=1 := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      change shearPullback a.1 a.2.1 a.2.2 (shearSequence l 1)=_
      rw [ih]
      funext v
      exact shearForm_one _ _ _
  exact h _

theorem absoluteTimeForm_listProd (n : ℤ) (m : ℕ) (l : List LocalForm) (v : ℤ→ℝ) :
    absoluteTimeForm n m l.prod v = (l.map fun f => absoluteTimeForm n m f v).prod := by
  induction l with
  | nil => simp [absoluteTimeForm_one]
  | cons a l ih =>
    simp only [List.prod_cons,List.map_cons,absoluteTimeForm_mul,Pi.mul_apply,ih]

theorem traceGradedFactors_absolute_bound (C : ChartConnection G) (p : TraceChart G) (l : List (SingleLetter G))
    (v : ℤ → ℝ) (I : Finset ℤ) (D : ℝ) (hD : 1≤D)
    (hcoeff : ∀ x∈traceGradedFactors C p l, ∀ J, |absoluteTimeForm p.n (intervalNumber l) x.2 v J|≤D) :
    |absoluteTimeForm p.n (intervalNumber l) (bodyFactors (deferredBodies (compileTrace C p l))).prod v I| ≤
      D^((traceGradedFactors C p l).length+I.card) * (I.card:ℝ)^((3/4:ℝ)*I.card) := by
  let L := traceGradedFactors C p l
  let L' := L.map (fun x => (x.1,absoluteTimeForm p.n (intervalNumber l) x.2 v))
  have hb : ∀ x∈L', x.1≤2 ∧ FormDegree x.1 x.2 ∧ ∀ J, |x.2 J|≤D := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨h1,h2⟩ := traceGradedFactors_degrees C p l y hy
    exact ⟨h1,absoluteTimeForm_degree _ _ h2 v,hcoeff y hy⟩
  have he : absoluteTimeForm p.n (intervalNumber l) (bodyFactors (deferredBodies (compileTrace C p l))).prod v = (L'.map Prod.snd).prod := by
    rw [← traceGradedFactors_forms,absoluteTimeForm_listProd]
    simp [L',L,List.map_map,Function.comp_def]
  rw [he]
  simpa [L'] using actualCoefficientProduct_bound L' I D hD hb

def traceFactorWeight (l : List (SingleLetter G)) : ℕ := (l.map SingleLetter.factorDegree).sum

theorem compileTraceGraded_weight (C : ChartConnection G) (p : TraceChart G) (l : List (SingleLetter G)) :
    ((compileTraceGraded C p l).map Prod.fst).sum = traceFactorWeight l := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih =>
    cases a <;> simp [compileTraceGraded,TraceChart.compileStep,TraceChart.next,traceFactorWeight,SingleLetter.factorDegree,ih]

theorem compileTraceGraded_length_le (C : ChartConnection G) (p : TraceChart G) (l : List (SingleLetter G)) :
    (compileTraceGraded C p l).length ≤ l.length := by
  induction l generalizing p with
  | nil => simp [compileTraceGraded]
  | cons a l ih =>
    cases a with
    | translate g =>
      change (compileTraceGraded C (p.next (.translate g)) l).length ≤ l.length+1
      exact (ih _).trans (Nat.le_succ _)
    | curvature =>
      change (compileTraceGraded C p l).length+1 ≤ l.length+1
      exact Nat.succ_le_succ (ih p)
    | interval k u =>
      change (compileTraceGraded C (p.next (.interval k u)) l).length+1 ≤ l.length+1
      exact Nat.succ_le_succ (ih _)

theorem deferredGradedBodies_fst (l : List (ℕ×WordStep)) :
    (deferredGradedBodies l).map Prod.fst = l.map Prod.fst := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [deferredGradedBodies,ih]

theorem gradedFactors_fst (l : List (ℕ×WordBody)) :
    (gradedFactors l).map Prod.fst = l.map Prod.fst := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [gradedFactors,List.map_map,Function.comp_def,ih]

theorem traceGradedFactors_weight (C : ChartConnection G) (p : TraceChart G) (l : List (SingleLetter G)) :
    ((traceGradedFactors C p l).map Prod.fst).sum = traceFactorWeight l := by
  rw [traceGradedFactors,gradedFactors_fst,deferredGradedBodies_fst,compileTraceGraded_weight]

theorem traceGradedFactors_length_le (C : ChartConnection G) (p : TraceChart G) (l : List (SingleLetter G)) :
    (traceGradedFactors C p l).length ≤ l.length := by
  have h := congrArg List.length (gradedFactors_fst (deferredGradedBodies (compileTraceGraded C p l)))
  have h' := congrArg List.length (deferredGradedBodies_fst (compileTraceGraded C p l))
  simp only [List.length_map] at h h'
  exact (h.trans h').trans_le (compileTraceGraded_length_le C p l)

theorem traceGradedFactors_absolute_degree (C : ChartConnection G) (p : TraceChart G) (l : List (SingleLetter G))
    (v : ℤ→ℝ) : FormDegree (traceFactorWeight l)
      (absoluteTimeForm p.n (intervalNumber l) (bodyFactors (deferredBodies (compileTrace C p l))).prod v) := by
  rw [← traceGradedFactors_forms,absoluteTimeForm_listProd,← traceGradedFactors_weight C p l]
  simp only [List.map_map,Function.comp_def]
  have hprod (L : List (ℕ×LocalForm))
      (hL : ∀ x∈L,∀ w,FormDegree x.1 (x.2 w)) :
      FormDegree ((L.map Prod.fst).sum : ℕ)
        ((L.map fun x => absoluteTimeForm p.n (intervalNumber l) x.2 v).prod) := by
    induction L with
    | nil => simpa [Gr.one_eq_scalar] using FormDegree.scalar 1
    | cons a L ih =>
      simp only [List.map_cons,List.sum_cons,List.prod_cons,Nat.cast_add]
      exact (absoluteTimeForm_degree _ _ (hL a (by simp)) v).mul (ih (fun x hx => hL x (by simp [hx])))
  exact hprod _ (fun x hx => (traceGradedFactors_degrees C p l x hx).2)

theorem traceGradedFactors_absolute_uniform_bound (C : ChartConnection G) (p : TraceChart G) (l : List (SingleLetter G))
    (v : ℤ→ℝ) (I : Finset ℤ) (D : ℝ) (hD : 1≤D)
    (hcoeff : ∀ x∈traceGradedFactors C p l,∀ J, |absoluteTimeForm p.n (intervalNumber l) x.2 v J|≤D) :
    |absoluteTimeForm p.n (intervalNumber l) (bodyFactors (deferredBodies (compileTrace C p l))).prod v I| ≤
      D^(l.length+traceFactorWeight l) * (1+(traceFactorWeight l:ℝ))^((3/4:ℝ)*traceFactorWeight l) := by
  by_cases hI : I.card=traceFactorWeight l
  · have h := traceGradedFactors_absolute_bound C p l v I D hD hcoeff
    apply h.trans
    rw [hI]
    gcongr
    · exact traceGradedFactors_length_le C p l
    · linarith
  · rw [traceGradedFactors_absolute_degree C p l v I (by exact_mod_cast hI),abs_zero]
    positivity

end Novikov.PathCalculus
