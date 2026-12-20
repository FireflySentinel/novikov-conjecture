module

public import Novikov.PathPrefixFactors

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped BigOperators

def SignedForm (f g : LocalForm) : Prop := f=g ∨ f=-g

theorem FormDegree.bar_signed {k : ℕ} {f : LocalForm} (hf : ∀ v, FormDegree k (f v)) :
    SignedForm (fun v => Gr.bar (f v)) f := by
  rcases neg_one_pow_eq_or ℤ k with h|h
  · left
    funext v; ext I
    by_cases hI : I.card=k
    · simp [Gr.bar_apply,hI,h]
    · rw [Gr.bar_apply,hf v I (by exact_mod_cast hI),smul_zero]
  · right
    funext v; ext I
    by_cases hI : I.card=k
    · simp [Gr.bar_apply,hI,h]
    · rw [Gr.bar_apply,hf v I (by exact_mod_cast hI),smul_zero]
      change 0 = (-f v) I
      rw [Gr.neg_apply,hf v I (by exact_mod_cast hI),neg_zero]

theorem SignedForm.trans {f g h : LocalForm} (hfg : SignedForm f g) (hgh : SignedForm g h) :
    SignedForm f h := by rcases hfg with rfl|rfl  <;> rcases hgh with rfl|rfl  <;> simp [SignedForm]

theorem WordBody.flip_signed (b : WordBody) (o : Bool) (k : ℕ)
    (h : ∀ v, FormDegree k (b.coefficient v)) :
    SignedForm (b.flip o).coefficient b.coefficient := by
  cases o
  · cases b  <;> exact Or.inl rfl
  · have H := FormDegree.bar_signed h
    cases b  <;> exact H

theorem WordBody.flipList_signed (b : WordBody) (l : List AxisExtraction) (k : ℕ)
    (h : ∀ v, FormDegree k (b.coefficient v)) :
    SignedForm (b.flipList l).coefficient b.coefficient := by
  induction l generalizing b with
  | nil => exact Or.inl rfl
  | cons e l ih =>
    change SignedForm ((b.flip e.vertical).flipList l).coefficient b.coefficient
    exact (ih _ (b.flip_degree e.vertical k h)).trans (b.flip_signed e.vertical k h)

variable {G : Type*} [Group G]

def PrefixFactor.origin (C : ChartConnection G) (n m : ℕ) (a : PrefixFactor) : Prop :=
    a.motions ≤ m  ∧ 
      ∃ labels : Fin (n+a.motions+1)→G,
        SignedForm a.coefficient (Gr.d (C.form (n+a.motions) labels)) ∨
        (a.motions < m  ∧  ∃ k : IntervalKind,
          SignedForm a.coefficient ((weightedBody (chartAxes (n+a.motions)) (n+a.motions:ℕ)
            (C.coeff (n+a.motions+1) (Fin.snoc labels 1)) k).coefficient))

theorem tracePrefixFactors_origin (C : ChartConnection G) (n r : ℕ) (p : TraceChart G) (l : List (SingleLetter G))
    (hp : p.n=n+r) :
    ∀ a∈prefixFactors r (deferredGradedBodies (compileTraceGraded C p l)), a.origin C n (r+intervalNumber l) := by
  induction l generalizing r p with
  | nil => simp [compileTraceGraded,deferredGradedBodies,prefixFactors]
  | cons b l ih =>
    rcases p with ⟨d,labels⟩
    change d=n+r at hp
    subst d
    cases b with
    | translate g =>
      exact ih r ⟨n+r,fun i=>g⁻¹*labels i⟩ rfl
    | curvature =>
      intro x hx
      let body := WordBody.multiplication (Gr.d (C.form (n+r) labels))
      let l' := compileTraceGraded C ⟨n+r,labels⟩ l
      change x∈(⟨2,r,(body.flipList (wordExtractions (l'.map Prod.snd))).coefficient⟩ :
        PrefixFactor) :: prefixFactors (r+(body.flipList (wordExtractions (l'.map Prod.snd))).motionCount) (deferredGradedBodies l') at hx
      rcases List.mem_cons.mp hx with rfl|hx
      · refine ⟨by simp [intervalNumber],labels,Or.inl ?_⟩
        exact body.flipList_signed _ 2 (fun v => FormDegree.d (fun w => FormDegree.oneForm _) v)
      · rw [WordBody.flipList_motionCount] at hx
        exact ih r ⟨n+r,labels⟩ rfl x hx
    | interval k u =>
      intro x hx
      let body := weightedBody (chartAxes (n+r)) (n+r:ℕ) (C.coeff (n+r+1) (Fin.snoc labels 1)) k
      let l' := compileTraceGraded C ⟨n+r+1,Fin.snoc labels 1⟩ l
      change x∈(⟨(SingleLetter.interval k u : SingleLetter G).factorDegree,r,(body.flipList (wordExtractions (l'.map Prod.snd))).coefficient⟩ :
        PrefixFactor) :: prefixFactors (r+(body.flipList (wordExtractions (l'.map Prod.snd))).motionCount) (deferredGradedBodies l') at hx
      rcases List.mem_cons.mp hx with rfl|hx
      · refine ⟨by simp [intervalNumber],labels,Or.inr ⟨by simp [intervalNumber],k,?_⟩⟩
        have h := (weightedBody_degree (G:=G) (chartAxes (n+r)) (n+r:ℕ) (C.coeff (n+r+1) (Fin.snoc labels 1)) k u).2
        exact body.flipList_signed _ _ h
      · rw [WordBody.flipList_motionCount] at hx
        have h := ih (r+1) ⟨n+r+1,Fin.snoc labels 1⟩ (by rfl) x (by exact hx)
        simpa [intervalNumber,add_assoc,add_comm,add_left_comm] using h

theorem gradedFactor_origin (C : ChartConnection G) (p : TraceChart G) (l : List (SingleLetter G))
    (x : ℕ × LocalForm) (hx : x∈traceGradedFactors C p l) :
    ∃ a : PrefixFactor, a.origin C p.n (intervalNumber l)  ∧  x = a.pullback p.n := by
  rw [← traceGradedFactors_prefix] at hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  exact ⟨a,by simpa using tracePrefixFactors_origin C p.n 0 p l (by simp) a ha,rfl⟩

end Novikov.PathCalculus
