module

public import Novikov.PathGradedTrace

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped BigOperators

def WordBody.motionCount : WordBody → ℕ
  | .multiplication _ => 0
  | .motion _ _ _ => 1

def WordBody.correctAxes (n : ℕ) : WordBody → Prop
  | .multiplication _ => True
  | .motion S j _ => S=chartAxes n ∧ j=(n:ℤ)

def correctBodyAxes (n : ℕ) : List (ℕ × WordBody) → Prop
  | [] => True
  | a::l => a.2.correctAxes n ∧ correctBodyAxes (n+a.2.motionCount) l

def WordStep.correctAxes (n : ℕ) (b : WordStep) : Prop := b.body.correctAxes n

def correctStepAxes (n : ℕ) : List (ℕ × WordStep) → Prop
  | [] => True
  | a::l => a.2.correctAxes n ∧ correctStepAxes (n+a.2.body.motionCount) l

theorem WordBody.flip_axes (b : WordBody) (p : Bool) (n : ℕ) :
    (b.flip p).correctAxes n = b.correctAxes n := by cases b <;> rfl

theorem WordBody.flip_motionCount (b : WordBody) (p : Bool) :
    (b.flip p).motionCount = b.motionCount := by cases b <;> rfl

theorem WordBody.flipList_axes (b : WordBody) (l : List AxisExtraction) (n : ℕ) :
    (b.flipList l).correctAxes n = b.correctAxes n := by
  induction l generalizing b with
  | nil => rfl
  | cons e l ih =>
    rw [show b.flipList (e::l) = (b.flip e.vertical).flipList l from rfl,ih,WordBody.flip_axes]

theorem WordBody.flipList_motionCount (b : WordBody) (l : List AxisExtraction) :
    (b.flipList l).motionCount = b.motionCount := by
  induction l generalizing b with
  | nil => rfl
  | cons e l ih => rw [show b.flipList (e::l) = (b.flip e.vertical).flipList l from rfl,ih,WordBody.flip_motionCount]

theorem deferredGradedBodies_axes (n : ℕ) (l : List (ℕ × WordStep)) (h : correctStepAxes n l) :
    correctBodyAxes n (deferredGradedBodies l) := by
  induction l generalizing n with
  | nil => trivial
  | cons a l ih =>
    simp only [correctStepAxes,WordStep.correctAxes] at h
    simp only [deferredGradedBodies,correctBodyAxes,WordBody.flipList_axes,WordBody.flipList_motionCount]
    exact ⟨h.1,ih _ h.2⟩

variable {G : Type*} [Group G]

theorem compileTraceGraded_axes (C : ChartConnection G) (p : TraceChart G) (l : List (SingleLetter G)) :
    correctStepAxes p.n (compileTraceGraded C p l) := by
  induction l generalizing p with
  | nil => trivial
  | cons a l ih =>
    cases a with
    | translate g =>
      change correctStepAxes p.n (compileTraceGraded C (p.next (.translate g)) l)
      exact ih (p.next (.translate g))
    | interval k u =>
      change ((chartAxes p.n=chartAxes p.n ∧ (p.n:ℤ)=p.n) ∧ correctStepAxes (p.n+1) (compileTraceGraded C (p.next (.interval k u)) l))
      exact ⟨⟨rfl,rfl⟩,ih (p.next (.interval k u))⟩
    | curvature => exact ⟨trivial,ih _⟩

structure PrefixFactor where
  degree : ℕ
  motions : ℕ
  coefficient : LocalForm

def prefixFactors (r : ℕ) : List (ℕ × WordBody) → List PrefixFactor
  | [] => []
  | a::l => ⟨a.1,r,a.2.coefficient⟩ :: prefixFactors (r+a.2.motionCount) l

def PrefixFactor.pullback (n : ℕ) (a : PrefixFactor) : ℕ × LocalForm :=
  (a.degree,concatMotionPullback n a.motions a.coefficient)

theorem prefixFactors_pullback (n r : ℕ) (l : List (ℕ × WordBody)) (hl : correctBodyAxes (n+r) l) :
    (prefixFactors r l).map (PrefixFactor.pullback n) =
      (gradedFactors l).map (fun a => (a.1,concatMotionPullback n r a.2)) := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    simp only [prefixFactors,gradedFactors,List.map_cons,List.cons.injEq,PrefixFactor.pullback,true_and,List.map_map,Function.comp_def]
    have ha := hl.1
    have hl' := hl.2
    rw [Nat.add_assoc] at hl'
    rw [ih _ hl']
    cases hb : a.2 with
    | multiplication c =>
      simp only [WordBody.motionCount,add_zero,WordBody.pullback]
      rfl
    | motion S j c =>
      rw [hb] at ha
      obtain ⟨hs,hj⟩ := ha
      subst S
      subst j
      simp only [WordBody.motionCount,WordBody.pullback,concatMotionPullback_succ]

theorem traceGradedFactors_prefix (C : ChartConnection G) (p : TraceChart G) (l : List (SingleLetter G)) :
    (prefixFactors 0 (deferredGradedBodies (compileTraceGraded C p l))).map (PrefixFactor.pullback p.n) =
      traceGradedFactors C p l := by
  have h := prefixFactors_pullback p.n 0 _ (by simpa using deferredGradedBodies_axes p.n _ (compileTraceGraded_axes C p l))
  rw [h]
  change (gradedFactors (deferredGradedBodies (compileTraceGraded C p l))).map (fun a => a) = _
  simp [traceGradedFactors]

theorem shearPullback_freeAxis (i j : ℤ) (c : ℝ) (f : LocalForm) (hf : FreeAxis i f) :
    shearPullback i j c f = f := by
  funext v
  unfold shearPullback shearCuts
  rw [hf.2]
  have hi : Gr.ins i (f v) = 0 := by
    have h := hf.1 v
    change Gr.omitAxis i (f v) = f v at h
    rw [← h,Gr.ins_omitAxis]
  simp [shearForm,hi]

theorem shearPullback_preserves_freeAxis (i j k : ℤ) (c : ℝ) (hki : k≠i) (hkj : k≠j)
    (f : LocalForm) (hf : FreeAxis k f) : FreeAxis k (shearPullback i j c f) := by
  have hd : Gr.omitAxis k (Gr.dv j : Gr ℝ) = Gr.dv j := by
    ext I
    by_cases h : k∈I
    · simp [Gr.omitAxis_apply,h,Gr.dv_apply,show I≠{j} from fun e => hkj (by simpa [e] using h)]
    · simp [Gr.omitAxis_apply,h]
  have ho (g : Gr ℝ) : Gr.omitAxis k (c • g) = c • Gr.omitAxis k g := by
    ext I; by_cases h : k∈I <;> simp [Gr.omitAxis_apply,h]
  refine ⟨?_,?_⟩
  · intro v
    change Gr.omitAxis k (shearForm i j c (f (shearCuts i j c v))) = _
    unfold shearForm
    rw [omitAxis_add,ho,Gr.omitAxis_mul,hd,Gr.omitAxis_ins_comm hki]
    rw [show Gr.omitAxis k (f (shearCuts i j c v)) = f (shearCuts i j c v) from hf.1 _]
    rfl
  · intro v t
    have h : shearCuts i j c (update v k t) = update (shearCuts i j c v) k t := by
      unfold shearCuts
      rw [update_of_ne hki.symm,update_of_ne hkj.symm,update_comm hki.symm]
    unfold shearPullback
    rw [h,hf.2]

theorem absoluteTimeForm_of_extra_free (n : ℤ) (m : ℕ) (f : LocalForm)
    (hf : ∀ k, n+(m:ℤ)≤k → FreeAxis k f) :
    ∀ r : ℕ, absoluteTimeForm n (m+r) f = absoluteTimeForm n m f := by
  have hfree (s : ℕ) (k : ℤ) (hk : n+(s:ℤ)≤k) (h : FreeAxis k f) :
      FreeAxis k (absoluteTimeForm n s f) := by
    induction s using Nat.twoStepInduction with
    | zero => exact h
    | one => exact h
    | more s _ ih =>
      have he : absoluteTimeForm n (s+2) f =
          shearPullback (n+(s:ℤ)+1) (n+(s:ℤ)) (-1) (absoluteTimeForm n (s+1) f) := by
        simp [absoluteTimeForm,inverseShears,cumulativeShears,shearSequence]
      rw [he]
      exact shearPullback_preserves_freeAxis _ _ _ _ (by omega) (by omega) _ (ih (by omega))
  intro r
  induction r with
  | zero => rfl
  | succ r ih =>
    by_cases hz : m+r=0
    · have hm : m=0 := by omega
      have hr : r=0 := by omega
      subst m; subst r; rfl
    · obtain ⟨s,hs⟩ : ∃ s, m+r=s+1 := ⟨m+r-1,by omega⟩
      have he : absoluteTimeForm n (m+(r+1)) f =
        shearPullback (n+(s:ℤ)+1) (n+(s:ℤ)) (-1) (absoluteTimeForm n (m+r) f) := by
        rw [show m+(r+1)=s+2 by omega,hs]
        simp [absoluteTimeForm,inverseShears,cumulativeShears,shearSequence]
      rw [he]
      have hh : FreeAxis (n+(s:ℤ)+1) (absoluteTimeForm n (m+r) f) :=
        hfree (m+r) _ (by omega) (hf _ (by omega))
      rw [shearPullback_freeAxis _ _ _ _ hh,ih]

end Novikov.PathCalculus
